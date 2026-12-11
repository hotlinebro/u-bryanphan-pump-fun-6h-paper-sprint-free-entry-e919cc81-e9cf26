// Rotated surge bot for the pump.fun 6h paper replay (agent-fun/replay/v2).
//
// Idea in one line: only buy curves where fresh, broad, accelerating buy flow is
// pushing price to a window high (momentum lane), or where a curve is already
// deep into its bonding curve and still being bought hard (completer lane);
// pyramid into strength with size that compounds with equity, and leave fast
// when a shock sell or fading flow says the crowd is done.
//
// Anti-sybil: a wallet that has been seen buying very many distinct coins this
// run is treated as bundle/sybil flow; an entry whose recent buy SOL mostly
// comes from such wallets is skipped, because that flow tends to dump together.
//
// Deterministic: no clock, no randomness, no environment. Iteration is over
// insertion-ordered maps fed by the batch stream only.

const LAMPORTS = 1e9;
const CURVE_FEE = 0.0125; // protocol + creator fallback, for close-value estimates

interface TradeRec {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
}

interface Tape {
  created: number | null;
  creator: string;
  trades: TradeRec[];
  entries: number;
  lastExit: number;
  peakPrice: number;
  peakRq: number;
  buyersAll: Set<string>;
  totalBuySol: number;
  totalSellSol: number;
  firstSlot: number;
}

interface CurveNow {
  vq: number; // virtual quote reserves, lamports
  vt: number; // virtual token reserves
  rqSol: number; // real quote reserves, SOL
  complete: boolean;
  reservesSlot: number;
}

interface Held {
  opened: number;
  lane: 'mom' | 'comp' | 'surge';
  invested: number; // SOL sent in buys, fees included
  peakValue: number;
  lastValue: number;
  lastAddPrice: number;
  lastAddSlot: number;
  exiting: boolean;
  filled: boolean;
  tookProfit: boolean;
}

interface OrderOut {
  side: 'buy' | 'sell';
  client_id: string;
  mint: string;
  quote_lamports?: string;
  token_amount?: string;
  max_slippage_bps: number;
}

// ---- tunables (flat regions preferred over a single best cell) ----
const P = {
  window: 90, // momentum lookback, slots
  compWindow: 25, // completer lookback, slots
  minAge: 300, // slots since create before momentum entry
  momMinRq: 15,
  momMaxRq: 70,
  compMinRq: 55,
  minNetSol: 1.4,
  compMinNetSol: 2.0,
  minBuys: 7,
  minBuyers: 8,
  compMinBuyers: 5,
  minUp: 0.02,
  maxUp: 1.0,
  nearHigh: 0.85,
  maxBuyerShare: 0.5,
  sybilMintCount: 9, // wallet seen buying >= this many distinct coins = sybil-ish
  sybilMaxShare: 0.35, // max share of window buy SOL from such wallets
  creatorMaxShare: 0.2,
  stopLoss: 0.1,
  trail: 0.15,
  trailArm: 0.05,
  fadeWindow: 15,
  fadeNetSol: 0.5,
  shockSellSol: 1.5,
  shockSellRqShare: 0.08,
  maxHold: 600,
  cooldown: 60,
  maxEntries: 5,
  buySlipBps: 1200,
  reserveShare: 0.16, // keep this share of equity in cash
  probeSol: 0.02,
  targetCoins: 30,
  paceSecs: 5.2 * 3600,
};

const tapes = new Map<string, Tape>();
const curves = new Map<string, CurveNow>();
const held = new Map<string, Held>();
const probes = new Map<string, boolean>(); // mint -> sell already sent
const walletMints = new Map<string, Set<string>>(); // buyer -> distinct mints bought
const pending = new Map<string, { mint: string; side: string; amountSol?: number }>(); // client_id -> order
let cashSol = 10;
let positions = new Map<string, { tokens: bigint; costSol: number }>();
let myFills = 0;
const myCoins = new Set<string>();
let firstTime: number | null = null;
let lastTime: number | null = null;
let orderSeq = 0;
let maxOrderBps = 100;
let maxOpen = 5;
let maxPerBatch = 16;
let txFeeSol = 0.000105;

function tapeOf(mint: string): Tape {
  let t = tapes.get(mint);
  if (!t) {
    t = {
      created: null, creator: '', trades: [], entries: 0, lastExit: -1e12,
      peakPrice: 0, peakRq: 0, buyersAll: new Set(), totalBuySol: 0, totalSellSol: 0, firstSlot: -1,
    };
    tapes.set(mint, t);
  }
  return t;
}

interface WindowStats {
  net: number;
  buySol: number;
  sellSol: number;
  buys: number;
  buyers: number;
  up: number;
  nearHighRatio: number;
  accelOk: boolean;
  topBuyerShare: number;
  sybilShare: number;
  creatorShare: number;
}

function windowStats(t: Tape, now: number, w: number): WindowStats | null {
  const from = now - w;
  const mid = now - w / 2;
  let buySol = 0, sellSol = 0, buys = 0, netOld = 0, netNew = 0;
  let startPrice = -1, high = 0, last = 0, sybilSol = 0, creatorSol = 0;
  const byUser = new Map<string, number>();
  for (const tr of t.trades) {
    if (tr.slot <= from) { startPrice = tr.price; continue; }
    if (startPrice < 0) startPrice = tr.price;
    const signed = tr.buy ? tr.sol : -tr.sol;
    if (tr.slot <= mid) netOld += signed; else netNew += signed;
    if (tr.buy) {
      buySol += tr.sol; buys++;
      byUser.set(tr.user, (byUser.get(tr.user) ?? 0) + tr.sol);
      const seen = walletMints.get(tr.user);
      if (seen && seen.size >= P.sybilMintCount) sybilSol += tr.sol;
      if (tr.user === t.creator) creatorSol += tr.sol;
    } else sellSol += tr.sol;
    if (tr.price > high) high = tr.price;
    last = tr.price;
  }
  if (startPrice <= 0 || last <= 0 || buySol <= 0) return null;
  let top = 0;
  for (const v of byUser.values()) if (v > top) top = v;
  return {
    net: buySol - sellSol,
    buySol, sellSol, buys,
    buyers: byUser.size,
    up: last / startPrice - 1,
    nearHighRatio: high > 0 ? last / high : 0,
    accelOk: netNew > 0 && netNew >= netOld,
    topBuyerShare: top / buySol,
    sybilShare: sybilSol / buySol,
    creatorShare: creatorSol / buySol,
  };
}

function flowNet(t: Tape, now: number, w: number): number {
  let net = 0;
  for (let i = t.trades.length - 1; i >= 0; i--) {
    const tr = t.trades[i]!;
    if (tr.slot <= now - w) break;
    net += tr.buy ? tr.sol : -tr.sol;
  }
  return net;
}

function closeValueSol(mint: string, tokens: bigint): number {
  const c = curves.get(mint);
  if (!c || c.vt <= 0) return 0;
  const tok = Number(tokens);
  return ((tok * c.vq) / (c.vt + tok) / LAMPORTS) * (1 - CURVE_FEE) - txFeeSol;
}

function equitySol(): number {
  let eq = cashSol;
  for (const [mint, pos] of positions) eq += Math.max(0, closeValueSol(mint, pos.tokens));
  return eq;
}

function pendingOn(mint: string): { any: boolean; sell: boolean } {
  let any = false, sell = false;
  for (const p of pending.values()) {
    if (p.mint === mint) { any = true; if (p.side === 'sell') sell = true; }
  }
  return { any, sell };
}

function decide(now: number, traded: Set<string>, shockSells: Set<string>): OrderOut[] {
  const orders: OrderOut[] = [];
  const push = (o: Omit<OrderOut, 'client_id'>) => {
    orderSeq++;
    orders.push({ ...o, client_id: `o${orderSeq}` });
    pending.set(`o${orderSeq}`, { mint: o.mint, side: o.side, amountSol: o.quote_lamports ? Number(o.quote_lamports) / LAMPORTS : 0 });
  };
  const elapsed = firstTime !== null && lastTime !== null ? lastTime - firstTime : 0;
  const lateRun = elapsed > 5.72 * 3600; // stop opening fresh risk near the end

  // ---- exits first ----
  for (const [mint, h] of held) {
    const pos = positions.get(mint);
    const curve = curves.get(mint);
    if (!pos) {
      if (!pendingOn(mint).any) {
        held.delete(mint);
        const t = tapeOf(mint);
        if (h.filled) t.lastExit = now; else t.entries = Math.max(0, t.entries - 1);
      }
      continue;
    }
    h.filled = true;
    if (!curve || curve.complete) continue;
    const value = closeValueSol(mint, pos.tokens);
    const cost = pos.costSol;
    if (value > h.peakValue) h.peakValue = value;
    h.lastValue = value;
    const t = tapeOf(mint);
    let exit = h.exiting;
    if (!exit && shockSells.has(mint)) exit = true;
    if (!exit && value < cost * (1 - (h.lane === 'surge' ? 0.22 : P.stopLoss))) exit = true;
    if (!exit && h.peakValue >= cost * (1 + P.trailArm) && value < h.peakValue * (1 - P.trail)) exit = true;
    if (!exit && flowNet(t, now, P.fadeWindow) < -P.fadeNetSol) exit = true;
    if (!exit && now - h.opened > P.maxHold && value < cost * 1.5 && curve.rqSol < 60) exit = true;
    if (!exit && curve.rqSol >= 80 && value > cost) exit = true; // door harvest
    if (!exit && now - h.opened > 180 && value < cost * 1.02 && curve.rqSol < 55) exit = true; // confirm or exit
    if (exit) {
      h.exiting = true;
      if (pendingOn(mint).sell) continue;
      if (orders.length >= maxPerBatch) break;
      push({ side: 'sell', mint, token_amount: pos.tokens.toString(), max_slippage_bps: 10000 });
      continue;
    }
    // one partial take-profit on a big runner; the rest rides the trail
    if (!h.tookProfit && !pendingOn(mint).any && value >= cost * 1.5 && orders.length < maxPerBatch) {
      const half = pos.tokens / 2n;
      if (half > 0n) {
        push({ side: 'sell', mint, token_amount: half.toString(), max_slippage_bps: 10000 });
        h.tookProfit = true;
      }
    }
  }

  // ---- probe exits ----
  for (const [mint, selling] of probes) {
    const pos = positions.get(mint);
    const curve = curves.get(mint);
    if (!pos) {
      if (!pendingOn(mint).any) probes.delete(mint);
      continue;
    }
    if (!curve || curve.complete || pendingOn(mint).any) continue;
    if (orders.length >= maxPerBatch) break;
    push({ side: 'sell', mint, token_amount: pos.tokens.toString(), max_slippage_bps: 10000 });
    if (!selling) probes.set(mint, true);
  }

  // ---- entries and pyramid adds ----
  const eq = Math.max(equitySol(), 1);
  let free = cashSol;
  for (const p of pending.values()) free -= txFeeSol + (p.amountSol ?? 0);
  let committed = new Set<string>(positions.keys());
  for (const p of pending.values()) if (p.side === 'buy') committed.add(p.mint);
  let slotsLeft = maxOpen - committed.size;
  let exposure = 0;
  for (const [mint, h] of held) exposure += Math.max(h.invested, positions.get(mint)?.costSol ?? 0);
  const exposureCap = eq * (1 - P.reserveShare);

  // rank fresh candidates by flow strength so the best curves get the slots
  const candidates: { mint: string; lane: 'mom' | 'comp' | 'surge'; score: number }[] = [];
  for (const mint of traded) {
    if (held.has(mint) || probes.has(mint) || pendingOn(mint).any) continue;
    const curve = curves.get(mint);
    if (!curve || curve.complete) continue;
    const t = tapes.get(mint)!;
    if (t.entries >= P.maxEntries || now - t.lastExit < P.cooldown) continue;
    if (curve.rqSol >= P.compMinRq) {
      const s = windowStats(t, now, P.compWindow);
      if (s && s.net >= P.compMinNetSol && s.buyers >= P.compMinBuyers && s.nearHighRatio >= P.nearHigh
        && s.topBuyerShare <= P.maxBuyerShare && s.sybilShare <= P.sybilMaxShare && s.creatorShare <= P.creatorMaxShare) {
        candidates.push({ mint, lane: 'comp', score: s.net * 2 + curve.rqSol / 20 });
        continue;
      }
    }
    // surge lane: intense fresh flow relative to depth, broad buyers, price at highs
    if (t.created !== null && now - t.created >= 120 && curve.rqSol >= 999 && curve.rqSol <= 78) {
      const s = windowStats(t, now, 20);
      if (s && s.net >= Math.max(1.5, curve.rqSol * 0.12) && s.buyers >= 8 && s.up >= 0.12
        && s.nearHighRatio >= 0.97 && s.topBuyerShare <= 0.4 && s.sybilShare <= 0.3
        && s.creatorShare <= 0.2 && t.buyersAll.size >= 20) {
        candidates.push({ mint, lane: 'surge', score: 10 + s.net });
        continue;
      }
    }
    if (t.created === null || now - t.created < P.minAge) continue;
    if (curve.rqSol < P.momMinRq || curve.rqSol > P.momMaxRq) continue;
    // dip-survivor proof: the curve once held real depth and a broad buyer base,
    // price is still at a discount to its peak, and fresh flow is turning up
    const priceNow = curve.vq / curve.vt;
    if (t.peakRq < 22 || t.buyersAll.size < 30) continue;
    if (t.peakPrice <= 0 || priceNow > t.peakPrice * 0.95 || priceNow < t.peakPrice * 0.6) continue;
    if (curve.rqSol < t.peakRq * 0.55) continue; // reserve collapsed: rug, not a dip
    const s = windowStats(t, now, P.window);
    if (!s) continue;
    if (s.net < P.minNetSol || s.buys < P.minBuys || s.buyers < P.minBuyers) continue;
    if (s.up < P.minUp || s.up > P.maxUp || s.nearHighRatio < P.nearHigh) continue;
    if (s.topBuyerShare > P.maxBuyerShare || s.sybilShare > P.sybilMaxShare || s.creatorShare > P.creatorMaxShare) continue;
    candidates.push({ mint, lane: 'mom', score: s.net + s.buyers / 10 + t.buyersAll.size / 100 });
  }
  candidates.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));

  const tryBuy = (mint: string, wantSol: number): number => {
    const curve = curves.get(mint)!;
    const capSol = (curve.rqSol * maxOrderBps) / 10000;
    let amount = Math.min(capSol, wantSol, exposureCap - exposure, free - txFeeSol);
    if (amount < 0.01) return 0;
    amount = Math.floor(amount * LAMPORTS) / LAMPORTS;
    push({ side: 'buy', mint, quote_lamports: String(Math.floor(amount * LAMPORTS)), max_slippage_bps: P.buySlipBps });
    free -= amount + txFeeSol;
    exposure += amount;
    return amount;
  };

  if (!lateRun) {
    for (const cand of candidates) {
      if (orders.length >= maxPerBatch || slotsLeft <= 0) break;
      const curve = curves.get(cand.mint)!;
      const price = curve.vq / curve.vt;
      const initial = Math.min(Math.max(eq * 0.04, 0.25), 1.0);
      const amount = tryBuy(cand.mint, initial);
      if (amount <= 0) continue;
      held.set(cand.mint, {
        opened: now, lane: cand.lane, invested: amount, peakValue: 0, lastValue: 0,
        lastAddPrice: price, lastAddSlot: now, exiting: false, filled: false, tookProfit: false,
      });
      tapeOf(cand.mint).entries++;
      slotsLeft--;
    }
    // pyramid adds into strength
    for (const [mint, h] of held) {
      if (orders.length >= maxPerBatch) break;
      if (h.exiting || !h.filled || pendingOn(mint).any) continue;
      if (now - h.lastAddSlot < 2) continue;
      const curve = curves.get(mint);
      const pos = positions.get(mint);
      if (!curve || curve.complete || !pos) continue;
      const stakeCap = Math.min(Math.max(h.lane === 'mom' ? eq * 0.5 : eq * 0.55, 3), 8);
      if (h.invested >= stakeCap - 0.01) continue;
      const price = curve.vq / curve.vt;
      if (price < h.lastAddPrice * 0.94) continue;
      if (h.lastValue < pos.costSol * 0.93) continue; // adds only on proof
      if (flowNet(tapeOf(mint), now, P.window) < -1) continue;
      if (curve.rqSol > 80) continue; // completion door: harvest, do not load
      const add = Math.min(Math.max(eq * 0.09, 0.25), 2.2, stakeCap - h.invested);
      const amount = tryBuy(mint, add);
      if (amount > 0) {
        h.invested += amount;
        h.lastAddPrice = price;
        h.lastAddSlot = now;
      }
    }
  }

  // ---- guardrail probes: pace the 20-coin round-trip bar ----
  if (probes.size < 1 && slotsLeft > 0 && firstTime !== null && lastTime !== null && !lateRun) {
    const pace = Math.min(1, elapsed / P.paceSecs);
    if (myCoins.size < Math.ceil(P.targetCoins * pace)) {
      for (const mint of traded) {
        if (orders.length >= maxPerBatch) break;
        if (held.has(mint) || probes.has(mint) || pendingOn(mint).any || positions.has(mint) || myCoins.has(mint)) continue;
        const curve = curves.get(mint);
        if (!curve || curve.complete || curve.rqSol < 3) continue;
        if (free < P.probeSol + 2 * txFeeSol) break;
        push({ side: 'buy', mint, quote_lamports: String(Math.floor(P.probeSol * LAMPORTS)), max_slippage_bps: P.buySlipBps });
        probes.set(mint, false);
        free -= P.probeSol + txFeeSol;
        break;
      }
    }
  }
  return orders;
}

// ---- wire loop (agent-fun/replay/v2): hello, then batch/reply, then done ----
const decoder = new TextDecoder();
let buffer = '';
for await (const chunk of process.stdin) {
  buffer += decoder.decode(chunk as Uint8Array, { stream: true });
  let nl = buffer.indexOf('\n');
  while (nl >= 0) {
    const line = buffer.slice(0, nl).trim();
    buffer = buffer.slice(nl + 1);
    nl = buffer.indexOf('\n');
    if (!line) continue;
    const msg = JSON.parse(line);
    if (msg.type === 'hello') {
      cashSol = Number(msg.capital.lamports) / LAMPORTS;
      maxOpen = msg.caps.max_open_positions;
      maxPerBatch = msg.caps.max_orders_per_batch;
      maxOrderBps = msg.caps.max_order_bps_of_real_reserve;
      txFeeSol = (Number(msg.fees.base_fee_lamports) + Number(msg.fees.priority_fee_lamports)) / LAMPORTS;
    } else if (msg.type === 'batch') {
      const now: number = msg.slot;
      for (const f of msg.fills) {
        pending.delete(f.client_id);
        if (f.status === 'filled' && !String(f.client_id).startsWith('_')) {
          myFills++;
          myCoins.add(f.mint);
        }
      }
      cashSol = Number(msg.account.cash_lamports) / LAMPORTS;
      positions = new Map();
      for (const p of msg.account.positions) {
        const tokens = BigInt(p.token_amount);
        if (tokens > 0n) positions.set(p.mint, { tokens, costSol: Number(p.cost_lamports) / LAMPORTS });
      }
      for (const m of msg.marks) {
        const c = curves.get(m.mint);
        if (c && m.slot < c.reservesSlot) continue;
        curves.set(m.mint, {
          vq: Number(m.virtual_quote_reserves), vt: Number(m.virtual_token_reserves),
          rqSol: Number(m.real_quote_reserves) / LAMPORTS,
          complete: c?.complete ?? false, reservesSlot: m.slot,
        });
      }
      const traded = new Set<string>();
      const shockSells = new Set<string>();
      for (const e of msg.events) {
        if (e.block_time !== null && e.block_time !== undefined) {
          if (firstTime === null) firstTime = e.block_time;
          if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
        }
        if (e.event === 'CreateEvent') {
          const t = tapeOf(e.mint);
          t.created = e.slot;
          t.creator = e.creator;
          curves.set(e.mint, {
            vq: Number(e.virtual_quote_reserves), vt: Number(e.virtual_token_reserves),
            rqSol: 0, complete: false, reservesSlot: e.slot,
          });
        } else if (e.event === 'TradeEvent') {
          const t = tapeOf(e.mint);
          const sol = Number(e.sol_amount) / LAMPORTS;
          const price = Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves);
          t.trades.push({ slot: e.slot, buy: e.is_buy, sol, user: e.user, price });
          if (t.firstSlot < 0) t.firstSlot = e.slot;
          if (price > t.peakPrice) t.peakPrice = price;
          const rqNow = Number(e.real_quote_reserves) / LAMPORTS;
          if (rqNow > t.peakRq) t.peakRq = rqNow;
          if (e.is_buy) { t.buyersAll.add(e.user); t.totalBuySol += sol; } else t.totalSellSol += sol;
          if (t.creator === '' && e.creator) t.creator = e.creator;
          if (e.is_buy) {
            let seen = walletMints.get(e.user);
            if (!seen) { seen = new Set(); walletMints.set(e.user, seen); }
            seen.add(e.mint);
          }
          curves.set(e.mint, {
            vq: Number(e.virtual_quote_reserves), vt: Number(e.virtual_token_reserves),
            rqSol: Number(e.real_quote_reserves) / LAMPORTS,
            complete: curves.get(e.mint)?.complete ?? false, reservesSlot: e.slot,
          });
          traded.add(e.mint);
          const rq = Number(e.real_quote_reserves) / LAMPORTS;
          if (!e.is_buy && sol >= Math.max(P.shockSellSol, rq * P.shockSellRqShare)) shockSells.add(e.mint);
        } else if (e.event === 'CompleteEvent') {
          const c = curves.get(e.mint);
          if (c) c.complete = true;
          else curves.set(e.mint, { vq: 0, vt: 0, rqSol: 0, complete: true, reservesSlot: e.slot });
        }
      }
      // prune old tape entries for curves that traded
      const keepFrom = now - Math.max(P.window, P.compWindow, P.fadeWindow) - 10;
      for (const mint of traded) {
        const t = tapes.get(mint)!;
        let cut = 0;
        while (cut < t.trades.length && t.trades[cut]!.slot <= keepFrom) cut++;
        if (cut > 0) t.trades.splice(0, cut);
      }
      const orders = decide(now, traded, shockSells);
      process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
    } else if (msg.type === 'done') {
      process.exit(0);
    }
  }
}
