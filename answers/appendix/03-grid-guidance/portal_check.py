"""Independent partition for late first visits to the upper goal.
The count is the number of particles whose first exit from the larger cut
is at the upper gate. With a fixed count, the required player crossings
must already have been written by time a. See README.md for the argument.
"""

import sys, time
from collections import defaultdict
from itertools import combinations
from verify import (
    encode,
    START,
    FLOWERS,
    DELTA,
    CELLS,
    neighbors,
    distance,
    Solver,
    CardEnc,
)


def gate_facts(horizon, walk, spark_step, pool):
    clauses = []
    inner = {p for p in CELLS if p[0] <= 4} | {(5, 2), (5, 4)}
    outlets = [(5, 2), (5, 4)]
    groups = [
        [((4, 2), (5, 2))],
        [(p, q) for p in [(5, 2)] for q in neighbors[p] if q not in inner],
        [((3, 4), (4, 4))],
        [(p, q) for p in [(5, 4)] for q in neighbors[p] if q not in inner],
    ]
    ledgers = []
    for group, edges in enumerate(groups):
        ledger = []
        for t in range(1, horizon):
            event = pool.id(("trigger", group, t))
            items = [walk[0, t, p, q] for p, q in edges if (0, t, p, q) in walk]
            clauses.append([-event, *items])
            for v in items:
                clauses.append([-v, event])
            prev = ledger[-1] if ledger else []
            level = [pool.id(("counted", group, t, k)) for k in range(3)]
            for k, v in enumerate(level):
                old = [prev[k]] if prev else []
                clauses.append([-v, *old, event])
                if k:
                    clauses.append([-v, *old] + ([prev[k - 1]] if prev else []))
            ledger.append(level)
        ledgers.append(ledger)
    modes = [pool.id(("upper", i)) for i in range(1, 4)]
    for i in range(1, 4):
        prev = None
        for t in range(1, horizon + 1):
            events = []
            for k, out in enumerate(outlets):
                for q in neighbors[out]:
                    if q in inner or (i, t, out, q) not in spark_step:
                        continue
                    ev = spark_step[i, t, out, q]
                    events.append(ev)
                    clauses.append(
                        [
                            -ev,
                            *([prev] if prev else []),
                            modes[i - 1] if k == 0 else -modes[i - 1],
                        ]
                    )
            cur = pool.id(("first-exit", i, t))
            clauses.append([-cur, *events, *([prev] if prev else [])])
            if prev:
                clauses.append([-prev, cur])
            for ev in events:
                clauses.append([-ev, cur])
            prev = cur
        clauses.append([prev])
    for grp, edges in enumerate(groups):
        for t in range(1, horizon):
            out = []
            for i, g in enumerate(FLOWERS, 1):
                # If the (upstream/downstream) write for this particle happens at t+1
                # or later, its arrow is usable at t+2 or later.
                forced = min(distance[q][g] for p, q in edges) + t + 2 > horizon
                if not forced:
                    continue
                out.append(modes[i - 1] if grp < 2 else -modes[i - 1])
            for k in range(1, len(out) + 1):
                for ss in combinations(out, k):
                    clauses.append([-v for v in ss] + [ledgers[grp][t - 1][k - 1]])
    return clauses, modes


def route_constraint(horizon, first_top, k, player, pool):
    tgoal = FLOWERS[0]
    inner = {p for p in CELLS if p[0] <= 4} | {(5, 2), (5, 4)}
    need = (k, k, 3 - k, 3 - k)

    def label(p, q):
        if (p, q) == ((4, 2), (5, 2)):
            return 0
        if p == (5, 2) and q not in inner:
            return 1
        if (p, q) == ((3, 4), (4, 4)):
            return 2
        if p == (5, 4) and q not in inner:
            return 3
        return -1

    labels = {(p, q): label(p, q) for p in CELLS for q in [p, *neighbors[p]]}
    assert all(
        first_top + distance[tgoal][p] + 2 + min(distance[q][g] for g in FLOWERS)
        > horizon
        for (p, q), i in labels.items()
        if i >= 0
    )
    layers = [{(START, (0, 0, 0, 0))}]
    predecessors = []
    for t in range(1, first_top + 1):
        table = defaultdict(list)
        for state in layers[-1]:
            p, v = state
            for q in [p, *neighbors[p]]:
                if distance[q][tgoal] > first_top - t or (
                    t < first_top and q in FLOWERS
                ):
                    continue
                j = labels[p, q]
                new = v
                if j >= 0 and v[j] < need[j]:
                    new = v[:j] + (v[j] + 1,) + v[j + 1 :]
                table[q, new].append(state)
        predecessors.append(table)
        layers.append(set(table))
    viable = {(tgoal, need)}
    clauses = []
    for t in range(first_top, 0, -1):
        before = set()
        bypos = defaultdict(list)
        for state in viable:
            var = pool.id(("dfa", t, state))
            p, v = state
            bypos[p].append(var)
            prev = predecessors[t - 1].get(state, [])
            clauses.append([-var, *[pool.id(("dfa", t - 1, x)) for x in prev]])
            clauses.append([-var, player[0, t, p]])
            before.update(prev)
        for p in CELLS:
            if (0, t, p) in player:
                clauses.append([-player[0, t, p], *bypos[p]])
        viable = before
    return clauses


def solve(horizon, first_top, k):
    clauses, walk, player, spark_step, ids = encode(horizon)
    ex, modes = gate_facts(horizon, walk, spark_step, ids)
    clauses += ex
    clauses += route_constraint(horizon, first_top, k, player, ids)

    clauses += CardEnc.equals(modes, bound=k, vpool=ids).clauses
    n = time.monotonic()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        result = s.solve()
        print(horizon, first_top, k, result, round(time.monotonic() - n, 3), flush=True)
        if result:
            model = set(s.get_model())
            seq = []
            for u in range(1, horizon + 1):
                if any(ids.id(("release", i, u)) in model for i in range(1, 4)):
                    seq.append("E")
                p, q = next(
                    (p, q)
                    for p in CELLS
                    for q in [p, *neighbors[p]]
                    if walk.get((0, u, p, q)) in model
                )
                seq.append(
                    next(
                        (
                            k
                            for k, (dx, dy) in DELTA.items()
                            if q == (p[0] + dx, p[1] + dy)
                        ),
                        "W",
                    )
                )
            print("".join(seq), flush=True)
    return result


if __name__ == "__main__":
    horizon, first_top = map(int, sys.argv[1:3])
    for k in [3, 0, 1, 2]:
        if solve(horizon, first_top, k):
            break
