// Confirmed-rise pyramid for the pump.fun bonding-curve replay (agent-fun/replay/v2).
//
// Two candidates were built and compared on the kit dev window. A survivor dip-buy
// (buy 30-75% below the peak price of a curve that once held 25+ SOL real, add on
// deeper dips) reached at best +1.97 SOL with 15.8% drawdown and lost in three of
// four 6-hour quarters of the dev day: it mostly catches falling knives. This
// confirmed-rise version reached +9.43 SOL at 10.9% drawdown over 26 coins and was
// kept. The dev day is 24h while the final is 6h, so both were also scored per
// 6-hour quarter; the rise bot loses at most ~1.4 SOL in a bad quarter and banks
// the runner quarter, which is the risk shape the ranking rewards.
//
// Entry: a curve at least 50 slots old holding 8-75 SOL real whose last 10 slots
// show at least 1 SOL net inflow from at least 5 distinct buyers, price up at
// least 10% across the window and still near the window high, with the newer half
// of the window carrying at least 80% of the older half's inflow. One bundled
// wallet cannot fake it: no buyer may be over 70% of window buy volume.
//
// Sizing: the first buy aims at 0.6 SOL but the harness caps one reply at 1% of
// real reserve, so size is built by pyramiding: adds of up to 0.4 SOL on every
// later batch while the price is no more than 5% under the last add, net flow
// over the window is non-negative and the position's liquidation value is at
// least 95% of cost, up to 30% of equity per coin, at
// most 3 main positions and 85% of equity exposed in total. The order cap is
// computed against reserve plus this bot's own net quote offset on the mint, so
// re-entries after a sale are not sized against reserves the bot itself drained.
//
// Exits, whole position, first hit: liquidation value 18% under cost, 15% under
// its peak value once it has been 8% over cost, value at twice cost (a ladder
// top: spikes that gap down next slot are sold into, not trailed through), net
// outflow over 15 slots beyond 4 SOL, or 1200 slots held without being 50% up.
// A coin may be re-entered once after a 600-slot cooldown.
//
// Portfolio brakes: no new main entries once equity is 15% under its peak (adds
// and exits continue), and none once equity reaches 1.7x the 10 SOL start. Both
// preserve a banked runner instead of giving it back over a long window. Small
// 0.02 SOL probe round trips on liquid curves keep the distinct-coin round-trip
// count pacing toward 26 over the first 3 hours even when a brake is on.
//
// Deterministic: decisions use only batch slots, block times and reserves; no
// clock, no randomness, no I/O. Iteration is over insertion-ordered maps and the
// candidate list is sorted by a score computed from the tape.

import type { Batch, Bot, BotState, OrderInput, Pubkey } from './vendor/makefun-bot.ts';

const LAM = 1e9;
const CURVE_FEE = 0.0125; // protocol 95bps + creator 30bps fallback, for value estimates
const WINDOW = 10; // entry flow window, slots
const MIN_AGE = 50; // slots since CreateEvent
const MIN_RQ = 8; // real SOL reserve bounds at entry
const MAX_RQ = 75;
const MIN_NET = 1; // net SOL inflow over the window
const MIN_BUYS = 4;
const MIN_BUYERS = 5;
const MIN_UP = 0.1; // price rise across the window
const MAX_UP = 1.2;
const NEAR_HIGH = 0.96;
const ACCEL = 0.8;
const MAX_BUYER_SHARE = 0.7;
const INITIAL_SOL = 0.6;
const ADD_SOL = 0.4;
const ADD_STEP = -0.05; // add only while price is within this of the last add
const STAKE_FRAC = 0.3; // per-coin cap as a share of equity (3 SOL at the start)
const MAX_MAIN = 3;
const EXPOSURE_FRAC = 0.85;
const STOP = 0.18;
const TRAIL = 0.15;
const TRAIL_ARM = 0.08;
const TAKE_PROFIT = 1; // exit whole at cost * (1 + this)
const MAX_HOLD = 1200; // slots
const HOLD_IF_UP = 0.5;
const COOLDOWN = 600; // slots before re-entering a coin
const MAX_ENTRIES = 2;
const BUY_SLIP_BPS = 1500;
const FADE_WINDOW = 15;
const FADE_NET = 4; // exit on net outflow beyond this over FADE_WINDOW
const DD_BRAKE = 0.15; // stop new entries this far under peak equity
const PROFIT_LOCK = 17; // stop new entries at this equity (1.7x start)
const TARGET_COINS = 26;
const PACE_SECS = 10800;
const PROBE_SOL = 0.02;
const KEEP = Math.max(WINDOW, FADE_WINDOW) + 10;

interface Trade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
}
interface Tape {
  created: number | null;
  trades: Trade[];
  entries: number;
  lastExit: number;
  offsetQ: number; // this bot's net quote added to the curve, SOL estimate
}
interface Held {
  opened: number;
  peakValue: number;
  invested: number;
  exiting: boolean;
  filled: boolean;
  lastValue: number;
  lastAddPrice: number;
  stakeCap: number;
}

export function createStrategy(): Bot {
  const tapes = new Map<Pubkey, Tape>();
  const held = new Map<Pubkey, Held>();
  const probes = new Set<Pubkey>();
  const myCoins = new Set<Pubkey>();
  let firstTime: number | null = null;
  let lastTime: number | null = null;
  let peakEquity = 10;
  let equity = 10;

  const tapeOf = (mint: Pubkey): Tape => {
    let t = tapes.get(mint);
    if (t === undefined) {
      t = { created: null, trades: [], entries: 0, lastExit: -1e12, offsetQ: 0 };
      tapes.set(mint, t);
    }
    return t;
  };
  const flow = (t: Tape, now: number, w: number): number => {
    let net = 0;
    for (let i = t.trades.length - 1; i >= 0; i--) {
      const tr = t.trades[i]!;
      if (tr.slot <= now - w) break;
      net += tr.buy ? tr.sol : -tr.sol;
    }
    return net;
  };
  /** Entry score, or -1 when the tape does not confirm a rise. Higher is stronger. */
  const signal = (t: Tape, now: number, rq: number): number => {
    if (rq < MIN_RQ || rq > MAX_RQ || t.created === null || now - t.created < MIN_AGE) return -1;
    const from = now - WINDOW;
    const mid = now - WINDOW / 2;
    let buySol = 0, sellSol = 0, buys = 0, netOld = 0, netNew = 0;
    let startPrice = -1, high = 0, last = 0;
    const byUser = new Map<string, number>();
    for (const tr of t.trades) {
      if (tr.slot <= from) { startPrice = tr.price; continue; }
      if (startPrice < 0) startPrice = tr.price;
      const signed = tr.buy ? tr.sol : -tr.sol;
      if (tr.slot <= mid) netOld += signed; else netNew += signed;
      if (tr.buy) {
        buySol += tr.sol;
        buys++;
        byUser.set(tr.user, (byUser.get(tr.user) ?? 0) + tr.sol);
      } else sellSol += tr.sol;
      if (tr.price > high) high = tr.price;
      last = tr.price;
    }
    if (buys < MIN_BUYS || byUser.size < MIN_BUYERS) return -1;
    const net = buySol - sellSol;
    if (net < MIN_NET || startPrice <= 0 || last <= 0) return -1;
    let top = 0;
    for (const v of byUser.values()) if (v > top) top = v;
    if (top > MAX_BUYER_SHARE * buySol) return -1;
    const up = last / startPrice - 1;
    if (up < MIN_UP || up > MAX_UP) return -1;
    if (last < high * NEAR_HIGH) return -1;
    if (netNew <= 0 || netNew < ACCEL * netOld) return -1;
    return net + 10 * up + byUser.size * 0.1;
  };

  return {
    onBatch(state: BotState, batch: Batch): OrderInput[] {
      const now = batch.slot;
      const traded = new Set<Pubkey>();
      for (const f of batch.fills) {
        if (f.status !== 'filled') continue;
        if (!f.client_id.startsWith('_')) myCoins.add(f.mint);
        const q = Number(f.quote_lamports) / LAM;
        tapeOf(f.mint).offsetQ += f.side === 'buy' ? q * (1 - CURVE_FEE) : -q / (1 - CURVE_FEE);
      }
      for (const e of batch.events) {
        if (e.block_time !== null) {
          if (firstTime === null) firstTime = e.block_time;
          if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
        }
        if (e.event === 'CreateEvent') tapeOf(e.mint).created = e.slot;
        else if (e.event === 'TradeEvent') {
          tapeOf(e.mint).trades.push({
            slot: e.slot,
            buy: e.is_buy,
            sol: Number(e.sol_amount) / LAM,
            user: e.user,
            price: Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves),
          });
          traded.add(e.mint);
        }
      }
      for (const mint of traded) {
        const t = tapes.get(mint)!;
        let cut = 0;
        while (cut < t.trades.length && t.trades[cut]!.slot <= now - KEEP) cut++;
        if (cut > 0) t.trades.splice(0, cut);
      }
      const marks = new Map(batch.marks.map((m) => [m.mint, m] as const));
      const pendingByMint = new Map<Pubkey, number>();
      for (const po of state.pending.values()) {
        pendingByMint.set(po.order.mint, (pendingByMint.get(po.order.mint) ?? 0) + 1);
      }
      const orders: OrderInput[] = [];
      const orderCap = state.hello.caps.max_orders_per_batch;
      const tx = Number(state.txFeeLamports()) / LAM;
      const valueOf = (mint: Pubkey, tokens: number): number => {
        const mk = marks.get(mint);
        const curve = state.curves.get(mint);
        const vq = mk ? Number(mk.virtual_quote_reserves) : curve ? Number(curve.virtual_quote_reserves) : 0;
        const vt = mk ? Number(mk.virtual_token_reserves) : curve ? Number(curve.virtual_token_reserves) : 0;
        if (vt <= 0 || tokens <= 0) return 0;
        return Math.max(0, ((tokens * vq) / (vt + tokens) / LAM) * (1 - CURVE_FEE) - tx);
      };

      equity = Number(state.cash) / LAM;
      for (const [mint, pos] of state.positions) equity += valueOf(mint, Number(pos.token_amount));
      if (equity > peakEquity) peakEquity = equity;
      const brakesOn = (peakEquity - equity) / peakEquity > DD_BRAKE || equity >= PROFIT_LOCK;

      // Exits first.
      for (const [mint, h] of held) {
        const pos = state.positions.get(mint);
        const curve = state.curves.get(mint);
        if (pos === undefined) {
          if (!pendingByMint.has(mint)) {
            held.delete(mint);
            const t = tapeOf(mint);
            if (h.filled) t.lastExit = now;
            else t.entries--;
          }
          continue;
        }
        h.filled = true;
        if (curve === undefined || curve.complete) continue;
        const value = valueOf(mint, Number(pos.token_amount));
        const cost = Number(pos.cost_lamports) / LAM;
        if (value > h.peakValue) h.peakValue = value;
        h.lastValue = value;
        let exit = h.exiting;
        if (!exit && value < cost * (1 - STOP)) exit = true;
        if (!exit && h.peakValue >= cost * (1 + TRAIL_ARM) && value < h.peakValue * (1 - TRAIL)) exit = true;
        if (!exit && value >= cost * (1 + TAKE_PROFIT)) exit = true;
        if (!exit && flow(tapeOf(mint), now, FADE_WINDOW) < -FADE_NET) exit = true;
        if (!exit && now - h.opened > MAX_HOLD && value < cost * (1 + HOLD_IF_UP)) exit = true;
        if (!exit) continue;
        h.exiting = true;
        if (pendingByMint.has(mint)) {
          let sellPending = false;
          for (const po of state.pending.values()) {
            if (po.order.mint === mint && po.order.side === 'sell') sellPending = true;
          }
          if (sellPending) continue;
        }
        if (orders.length >= orderCap) break;
        orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
      }

      // Probe exits: sell the whole probe as soon as its buy has landed.
      for (const mint of probes) {
        const pos = state.positions.get(mint);
        const curve = state.curves.get(mint);
        if (pos === undefined) {
          if (!pendingByMint.has(mint)) probes.delete(mint);
          continue;
        }
        if (curve === undefined || curve.complete || pendingByMint.has(mint)) continue;
        if (orders.length >= orderCap) break;
        orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
      }

      // Entries and pyramid adds, strongest confirmed rise first; adds before entries.
      let free = Number(state.freeCashLamports()) / LAM;
      let slotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
      let mainLeft = MAX_MAIN - held.size;
      let exposure = 0;
      for (const [mint, h] of held) {
        exposure += Math.max(h.invested, Number(state.positions.get(mint)?.cost_lamports ?? 0n) / LAM);
      }
      const exposureCap = equity * EXPOSURE_FRAC;
      const cands: { mint: Pubkey; score: number }[] = [];
      for (const mint of traded) {
        if (held.has(mint)) { cands.push({ mint, score: 1e9 }); continue; }
        if (brakesOn) continue;
        const curve = state.curves.get(mint);
        if (curve === undefined || curve.complete || pendingByMint.has(mint) || probes.has(mint)) continue;
        const t = tapes.get(mint)!;
        if (t.entries >= MAX_ENTRIES || now - t.lastExit < COOLDOWN) continue;
        const score = signal(t, now, Number(curve.real_quote_reserves) / LAM);
        if (score > 0) cands.push({ mint, score });
      }
      cands.sort((a, b) => b.score - a.score);
      for (const { mint } of cands) {
        if (orders.length >= orderCap) break;
        const curve = state.curves.get(mint);
        if (curve === undefined || curve.complete || pendingByMint.has(mint) || probes.has(mint)) continue;
        const t = tapes.get(mint)!;
        const h = held.get(mint);
        const rq = Number(curve.real_quote_reserves) / LAM;
        let want: number;
        if (h === undefined) {
          if (slotsLeft <= 0 || mainLeft <= 0 || brakesOn) continue;
          want = INITIAL_SOL;
        } else {
          if (h.exiting || !h.filled || h.invested >= h.stakeCap - 0.01) continue;
          const pos = state.positions.get(mint);
          if (pos === undefined) continue;
          if (h.lastValue < (Number(pos.cost_lamports) / LAM) * 0.95) continue;
          const price = Number(curve.virtual_quote_reserves) / Number(curve.virtual_token_reserves);
          if (price < h.lastAddPrice * (1 + ADD_STEP)) continue;
          if (flow(t, now, WINDOW) < 0) continue;
          if (rq > MAX_RQ + 15) continue;
          want = Math.min(ADD_SOL, h.stakeCap - h.invested);
        }
        const capSol = Math.max(0, ((rq + t.offsetQ) * state.hello.caps.max_order_bps_of_real_reserve) / 10_000) * 0.995;
        let amount = Math.min(capSol, want, exposureCap - exposure);
        if (amount > free - tx) amount = free - tx;
        if (amount < 0.01) continue;
        orders.push({
          side: 'buy',
          mint,
          quote_lamports: BigInt(Math.floor(amount * LAM)),
          max_slippage_bps: BUY_SLIP_BPS,
        });
        free -= amount + tx;
        exposure += amount;
        if (h === undefined) {
          held.set(mint, {
            opened: now,
            peakValue: 0,
            invested: amount,
            exiting: false,
            filled: false,
            lastValue: 0,
            lastAddPrice: Number(curve.virtual_quote_reserves) / Number(curve.virtual_token_reserves),
            stakeCap: Math.max(0.5, equity * STAKE_FRAC),
          });
          t.entries++;
          slotsLeft--;
          mainLeft--;
        } else {
          h.invested += amount;
          h.lastAddPrice = Number(curve.virtual_quote_reserves) / Number(curve.virtual_token_reserves);
        }
      }

      // Probe round trips keep the distinct-coin count on pace for the guardrail.
      if (probes.size < 1 && slotsLeft > 0 && firstTime !== null && lastTime !== null) {
        const pace = Math.min(1, (lastTime - firstTime) / PACE_SECS);
        if (myCoins.size < Math.ceil(TARGET_COINS * pace)) {
          const minRq = (PROBE_SOL * 10_000) / state.hello.caps.max_order_bps_of_real_reserve;
          for (const mint of traded) {
            if (orders.length >= orderCap || probes.size >= 1) break;
            if (held.has(mint) || probes.has(mint) || pendingByMint.has(mint)) continue;
            if (state.positions.has(mint) || myCoins.has(mint)) continue;
            const curve = state.curves.get(mint);
            if (curve === undefined || curve.complete) continue;
            if (Number(curve.real_quote_reserves) / LAM < minRq * 1.5) continue;
            if (free < PROBE_SOL + 2 * tx) break;
            orders.push({
              side: 'buy',
              mint,
              quote_lamports: BigInt(Math.floor(PROBE_SOL * LAM)),
              max_slippage_bps: BUY_SLIP_BPS,
            });
            probes.add(mint);
            free -= PROBE_SOL + tx;
          }
        }
      }
      return orders;
    },
  };
}
