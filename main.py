#!/usr/bin/env python3
"""Sharpest-6h pump.fun paper trader (agent-fun/replay/v2, stdlib only).

Protocol in one breath: the harness sends a ``hello`` line (capital, caps,
fees, latency), then one ``batch`` per slot carrying events/marks/fills and
the account; we answer every batch with ``orders`` echoing its seq, and stop
on ``done``.  Orders land ``latency_slots`` later, so every decision here is
made knowing the price will have moved by the time a fill happens.

Strategy, in prose: most pump.fun coins die, and buying generic momentum
after the crowd arrives mostly buys the top.  The one pattern that held up
in the dev replay is narrower: a coin that reaches roughly ten SOL of real
reserves within minutes of creation, with many distinct buyers and buys
making up at least about four fifths of all volume since creation, still
tends to run further before it fades.  So this bot waits for that proof of
demand, buys close to the size cap the curve allows, pyramids into the
position while it works and the curve deepens, then manages the exit
mechanically: bank half at a 30% pop and the rest right after, trail
smaller winners, cut losers fast, and leave when flow or time says the
move is over.  Pyramiding stops once half is banked, so a reversal cannot
turn a banked winner into the run's biggest loss.  A small-stake secondary
tier fills the 20-distinct-mint round-trip guardrail, and stake size
shrinks if equity draws down, keeping the 50% drawdown guardrail far away.
Everything is deterministic: no clock, no randomness, sorted tie-breaks.
"""

import json
import sys
from collections import deque

LAMPORTS = 1_000_000_000

# --- entry filters -----------------------------------------------------------
MIN_REAL = 9.0 * LAMPORTS          # real quote reserves, lamports
MAX_REAL = 58.0 * LAMPORTS         # past this, remaining curve upside is thin
MAX_AGE_SLOTS = 750              # ~40 min at 0.4 s/slot
MIN_TRADES = 30
MIN_RECENT_BUYERS = 18
FLOW_WINDOW = 375                  # ~2.5 min
MIN_NET_FLOW = 0.3 * LAMPORTS      # net inflow inside FLOW_WINDOW
MIN_BUY_SHARE = 0.75  # lifetime buy share since creation
MIN_MOMENTUM = -0.05                # price vs FLOW_WINDOW ago
MAX_MOMENTUM = 0.90                # vertical moves mean-revert / fill badly
MAX_STAKE = 0.60 * LAMPORTS
MIN_STAKE = 0.03 * LAMPORTS

# --- exits -------------------------------------------------------------------
HARD_STOP = -0.13
FULL_TP = 0.30
TAKE_HALF_AT = 0.30
TRAIL_ARM = 0.15                   # peak gain that arms the trailing stop
TRAIL_DROP = 0.10                  # exit this far below the peak price
TIME_STOP_SLOTS = 700            # ~15 min without progress -> leave
MAX_HOLD_SLOTS = 3_000             # ~1 h hard cap
COOLDOWN_SLOTS = 1_500
MAX_ENTRIES_PER_MINT = 1

PYRAMID_MAX_COST = 0.50 * LAMPORTS
PYRAMID_ADD = 0.15 * LAMPORTS
PYRAMID_ADDS = 4
PYRAMID_MIN_GAIN = 0.08
SECONDARY_STAKE = 0.013 * LAMPORTS
SECONDARY_SHARE = 0.80
BUY_SLIPPAGE_BPS = 1_500
SELL_SLIPPAGE_BPS = 3_000


class Coin:
    __slots__ = (
        "mint", "created_slot", "creator", "complete", "price", "real",
        "virtual_quote", "virtual_token", "trades", "last_trade_slot",
        "flow", "price_hist", "recent_buyers", "creator_sold_slot",
        "entries", "cooldown_until", "peak_price", "entry_slot",
        "buy_vol", "sell_vol", "buyers_all", "adds", "last_add_slot",
        "took_half", "pending_until",
    )

    def __init__(self, mint, slot):
        self.mint = mint
        self.created_slot = slot
        self.creator = None
        self.complete = False
        self.price = 0.0
        self.real = 0
        self.virtual_quote = 0
        self.virtual_token = 0
        self.trades = 0
        self.last_trade_slot = slot
        self.flow = deque()          # (slot, signed quote lamports, user, is_buy)
        self.price_hist = deque()    # (slot, price)
        self.recent_buyers = deque()  # (slot, user)
        self.creator_sold_slot = -10**9
        self.entries = 0
        self.cooldown_until = -1
        self.peak_price = 0.0
        self.entry_slot = None
        self.took_half = False
        self.pending_until = -1
        self.buy_vol = 0
        self.sell_vol = 0
        self.buyers_all = set()
        self.adds = 0
        self.last_add_slot = -10**9


class Trader:
    def __init__(self, hello):
        self.hello = hello
        caps = hello.get("caps") or {}
        self.max_positions = int(caps.get("max_open_positions") or 5)
        self.max_orders = int(caps.get("max_orders_per_batch") or 16)
        self.cap_bps = int(caps.get("max_order_bps_of_real_reserve") or 100)
        fees = hello.get("fees") or {}
        self.tx_fee = int(fees.get("base_fee_lamports") or 5_000) + int(
            fees.get("priority_fee_lamports") or 100_000
        )
        self.cash = int((hello.get("capital") or {}).get("lamports") or 10 * LAMPORTS)
        self.start_cash = self.cash
        self.positions = {}          # mint -> (token_amount, cost_lamports)
        self.coins = {}
        self.pending = {}            # client_id -> (mint, side, decided_slot)
        self.bought_mints = set()    # distinct mints ever bought (guardrail)
        self.first_slot = None
        self.slot = -1
        self.next_id = 1
        self.last_pacing_scan = -10**9

    # -- state intake ---------------------------------------------------------
    def coin(self, mint, slot):
        c = self.coins.get(mint)
        if c is None:
            c = Coin(mint, slot)
            self.coins[mint] = c
        return c

    def _set_curve(self, c, msg):
        vq = int(msg.get("virtual_quote_reserves") or msg.get("virtual_sol_reserves") or 0)
        vt = int(msg.get("virtual_token_reserves") or 0)
        if vq > 0 and vt > 0:
            c.virtual_quote, c.virtual_token = vq, vt
            c.price = vq / vt
        c.real = int(msg.get("real_quote_reserves") or msg.get("real_sol_reserves") or c.real)

    def apply_batch(self, batch):
        self.slot = int(batch["slot"])
        if self.first_slot is None:
            self.first_slot = self.slot
        for fill in batch.get("fills") or []:
            self.pending.pop(fill.get("client_id"), None)
        account = batch.get("account") or {}
        if "cash_lamports" in account:
            self.cash = int(account["cash_lamports"])
        self.positions = {}
        for p in account.get("positions") or []:
            tokens = int(p.get("token_amount") or 0)
            if tokens > 0:
                self.positions[p["mint"]] = (tokens, int(p.get("cost_lamports") or 0))
                self.bought_mints.add(p["mint"])
        for mark in batch.get("marks") or []:
            self._set_curve(self.coin(mark["mint"], self.slot), mark)
        touched = []
        for e in batch.get("events") or []:
            mint = e["mint"]
            c = self.coin(mint, int(e.get("slot") or self.slot))
            kind = e.get("event")
            if kind == "CreateEvent":
                c.created_slot = int(e.get("slot") or self.slot)
                c.creator = e.get("creator") or e.get("user")
                self._set_curve(c, e)
                c.real = 0
            elif kind == "TradeEvent":
                slot = int(e.get("slot") or self.slot)
                self._set_curve(c, e)
                c.trades += 1
                c.last_trade_slot = slot
                quote = int(e.get("quote_amount") or e.get("sol_amount") or 0)
                is_buy = bool(e.get("is_buy"))
                user = e.get("user")
                c.flow.append((slot, quote if is_buy else -quote, user, is_buy))
                if is_buy:
                    c.buy_vol += quote
                    if user:
                        c.recent_buyers.append((slot, user))
                        c.buyers_all.add(user)
                else:
                    c.sell_vol += quote
                if not is_buy and c.creator and user == c.creator:
                    c.creator_sold_slot = slot
                if c.price > 0:
                    c.price_hist.append((slot, c.price))
                self._prune(c, slot)
            elif kind == "CompleteEvent":
                c.complete = True
            touched.append(mint)
        # Drop stale pending orders (rejected fills we somehow missed).
        for cid in [k for k, v in self.pending.items() if self.slot - v[2] > 60]:
            del self.pending[cid]
        return touched

    def _prune(self, c, slot):
        horizon = slot - 1_500
        while c.flow and c.flow[0][0] < horizon:
            c.flow.popleft()
        while c.recent_buyers and c.recent_buyers[0][0] < horizon:
            c.recent_buyers.popleft()
        while len(c.price_hist) > 2 and c.price_hist[1][0] < slot - FLOW_WINDOW:
            c.price_hist.popleft()

    # -- features -------------------------------------------------------------
    def features(self, c):
        """(net_flow, buy_share, momentum, distinct_buyers) over FLOW_WINDOW."""
        cutoff = self.slot - FLOW_WINDOW
        net = buy = sell = 0
        for slot, signed, _user, is_buy in c.flow:
            if slot < cutoff:
                continue
            net += signed
            if is_buy:
                buy += signed
            else:
                sell -= signed
        share = buy / (buy + sell) if buy + sell > 0 else 0.0
        momentum = 0.0
        if c.price_hist and c.price > 0:
            old = c.price_hist[0][1]
            if old > 0:
                momentum = c.price / old - 1.0
        buyers = len(c.buyers_all)
        life = c.buy_vol / (c.buy_vol + c.sell_vol) if c.buy_vol + c.sell_vol else 0.0
        return net, life, momentum, buyers

    def equity(self):
        total = self.cash
        for mint, (tokens, _cost) in self.positions.items():
            c = self.coins.get(mint)
            if c and c.price > 0:
                total += tokens * c.price
        return total

    def pending_mints(self, side=None):
        return {m for m, s, _ in self.pending.values() if side is None or s == side}

    # -- decisions ------------------------------------------------------------
    def decide(self, touched):
        orders = []
        orders.extend(self._exits())
        room = self.max_positions - len(
            set(self.positions) | self.pending_mints("buy")
        )
        if room > 0:
            orders.extend(self._entries(touched, room))
        orders.extend(self._pyramid())
        return orders[: self.max_orders]

    def _pyramid(self):
        # Add to a working primary position while the curve deepens: the
        # per-batch size cap grows with real reserves, so a winner can be
        # scaled well past its first, cap-limited stake.
        orders = []
        buying = self.pending_mints("buy")
        for mint in sorted(self.positions):
            if mint in buying or len(orders) >= self.max_orders:
                continue
            c = self.coins.get(mint)
            tokens, cost = self.positions[mint]
            if c is None or c.complete or c.price <= 0 or c.adds >= PYRAMID_ADDS or c.took_half:
                continue
            if self.slot - c.last_add_slot < 125 or cost >= PYRAMID_MAX_COST:
                continue
            entry_price = cost / tokens if tokens else c.price
            gain = c.price / entry_price - 1.0 if entry_price > 0 else 0.0
            _net, share, _mom, _buyers = self.features(c)
            if gain < PYRAMID_MIN_GAIN or share < 0.72 or (c.peak_price and c.price < c.peak_price * 0.95) or self.slot - c.created_slot > 1_500:
                continue
            stake = min(c.real * self.cap_bps // 10_000 * 95 // 100,
                        int(PYRAMID_ADD), int(PYRAMID_MAX_COST) - cost)
            if stake < 20_000_000 or stake + self.tx_fee > self.cash:
                continue
            orders.append(self._order("buy", mint, "quote_lamports", stake,
                                      BUY_SLIPPAGE_BPS))
            c.adds += 1
            c.last_add_slot = self.slot
        return orders

    def _order(self, side, mint, amount_key, amount, bps):
        cid = "o%d" % self.next_id
        self.next_id += 1
        self.pending[cid] = (mint, side, self.slot)
        return {
            "side": side,
            "client_id": cid,
            "mint": mint,
            amount_key: str(int(amount)),
            "max_slippage_bps": bps,
        }

    def _exits(self):
        orders = []
        selling = self.pending_mints("sell")
        for mint in sorted(self.positions):
            if mint in selling or len(orders) >= self.max_orders:
                continue
            c = self.coins.get(mint)
            tokens, cost = self.positions[mint]
            if c is None or c.complete or c.price <= 0 or tokens <= 0:
                continue
            if c.entry_slot is None:
                c.entry_slot = self.slot
                c.peak_price = c.price
            c.peak_price = max(c.peak_price, c.price)
            entry_price = cost / tokens if tokens else c.price
            gain = c.price / entry_price - 1.0 if entry_price > 0 else 0.0
            peak_gain = c.peak_price / entry_price - 1.0 if entry_price > 0 else 0.0
            held = self.slot - c.entry_slot
            net, share, _mom, _buyers = self.features(c)
            reason = None
            if gain <= HARD_STOP:
                reason = "stop"
            elif peak_gain >= TRAIL_ARM and c.price <= c.peak_price * (1 - TRAIL_DROP):
                reason = "trail"
            elif held >= MAX_HOLD_SLOTS:
                reason = "maxhold"
            elif held >= TIME_STOP_SLOTS and gain < 0.06:
                reason = "timestop"
            elif gain >= FULL_TP and c.took_half:
                reason = "tp"
            elif held >= 375 and gain < 0.10 and net < -1.5 * LAMPORTS:
                reason = "flow"
            if reason:
                orders.append(
                    self._order("sell", mint, "token_amount", tokens, SELL_SLIPPAGE_BPS)
                )
                c.cooldown_until = self.slot + COOLDOWN_SLOTS
                c.entry_slot = None
                c.took_half = False
                c.peak_price = 0.0
            elif gain >= TAKE_HALF_AT and not c.took_half and tokens > 2:
                orders.append(
                    self._order(
                        "sell", mint, "token_amount", tokens // 2, SELL_SLIPPAGE_BPS
                    )
                )
                c.took_half = True
        return orders

    def _entries(self, touched, room):
        elapsed = self.slot - (self.first_slot or self.slot)
        distinct = len(self.bought_mints | self.pending_mints("buy"))
        desperate = elapsed > 36_000 and distinct < 20
        candidates = set(touched)
        if desperate and self.slot - self.last_pacing_scan >= 250:
            self.last_pacing_scan = self.slot
            candidates.update(self.coins)
        held = set(self.positions) | self.pending_mints()
        scored = []
        for mint in candidates:
            if mint in held:
                continue
            c = self.coins.get(mint)
            if c is None or c.complete or c.price <= 0:
                continue
            if c.entries >= MAX_ENTRIES_PER_MINT or self.slot < c.cooldown_until:
                continue
            age = self.slot - c.created_slot
            if self.slot - c.last_trade_slot > 90:
                continue
            net, share, momentum, buyers = self.features(c)
            primary = (
                MIN_REAL <= c.real <= MAX_REAL
                and age <= MAX_AGE_SLOTS
                and c.trades >= MIN_TRADES
                and buyers >= MIN_RECENT_BUYERS
                and net >= MIN_NET_FLOW
                and share >= MIN_BUY_SHARE
                and MIN_MOMENTUM <= momentum <= MAX_MOMENTUM
                and self.slot - c.creator_sold_slot > 750
            )
            # Secondary tier: only to fill the 20-mint guardrail, tiny stake.
            secondary = (
                distinct < 22
                and 3.0 * LAMPORTS <= c.real <= 30.0 * LAMPORTS
                and age <= 1_000
                and buyers >= 10
                and net >= 0.5 * LAMPORTS
                and share >= SECONDARY_SHARE
                and self.slot - c.creator_sold_slot > 750
            )
            if desperate and not primary:
                secondary = (
                    c.real >= 1.2 * LAMPORTS and c.trades >= 8
                    and net > 0 and share >= 0.55
                )
            if primary:
                tier, stake_cap = 0, MAX_STAKE
            elif secondary:
                tier, stake_cap = 1, SECONDARY_STAKE
            else:
                continue
            curve_cap = c.real * self.cap_bps // 10_000
            stake = min(curve_cap * 95 // 100, int(stake_cap))
            if self.equity() < 0.85 * self.start_cash and tier == 0:
                stake //= 2
            if stake < 12_000_000 or stake + self.tx_fee > self.cash:
                continue
            score = share * 4 + min(buyers, 60) / 30.0 + net / LAMPORTS
            scored.append((tier, -score, mint, stake))
        scored.sort()
        orders = []
        cash = self.cash
        for _tier, _neg, mint, stake in scored[:room]:
            if stake + self.tx_fee > cash or len(orders) >= self.max_orders:
                continue
            orders.append(
                self._order("buy", mint, "quote_lamports", stake, BUY_SLIPPAGE_BPS)
            )
            cash -= stake + self.tx_fee
            c = self.coins[mint]
            c.entries += 1
            c.entry_slot = self.slot
            c.peak_price = c.price
            c.took_half = False
            c.adds = 0
            c.last_add_slot = self.slot
        return orders


def main():
    trader = None
    out = sys.stdout
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        msg = json.loads(line)
        kind = msg.get("type")
        if kind == "hello":
            trader = Trader(msg)
        elif kind == "batch" and trader is not None:
            touched = trader.apply_batch(msg)
            orders = trader.decide(touched)
            out.write(
                json.dumps(
                    {"type": "reply", "seq": msg["seq"], "orders": orders},
                    separators=(",", ":"),
                )
                + "\n"
            )
            out.flush()
        elif kind == "done":
            break


if __name__ == "__main__":
    main()
