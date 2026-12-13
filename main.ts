// Pump.fun 6h free paper replay entry: confirmed-rise pyramid (see strategy.ts).
// The grader runs `node /bot/main.ts`; the SDK shim is vendored byte for byte
// from the kit's sdk/ts/makefun-bot.ts.

import { runBot } from './vendor/makefun-bot.ts';
import { createStrategy } from './strategy.ts';

await runBot(createStrategy());
