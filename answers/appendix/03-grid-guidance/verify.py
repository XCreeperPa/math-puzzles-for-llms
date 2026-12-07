"""Trace Garden III, original rules. Reproduce the bounded SAT calculation.
Python >= 3.10, python-sat==1.9.dev25. See README.md for usage.
"""

import argparse
from collections import deque
from math import comb
from multiprocessing import Pool
from itertools import combinations, groupby, permutations
from pathlib import Path
from time import monotonic
import json

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

START = (1, 4)
FLOWERS = ((9, 1), (9, 4), (9, 6))
ROCKS = {(4, 0), (4, 1), (4, 3), (4, 5), (4, 6), (4, 7), (7, 2), (7, 3), (7, 5)}
FRAGILE = {(2, 4), (3, 4), (4, 2), (5, 2), (5, 4), (6, 4), (5, 6), (6, 6)}
DELTA = {"U": (0, -1), "D": (0, 1), "L": (-1, 0), "R": (1, 0)}

CELLS = [(x, y) for y in range(8) for x in range(11) if (x, y) not in ROCKS]
neighbors = {
    p: [q for dx, dy in DELTA.values() if (q := (p[0] + dx, p[1] + dy)) in CELLS]
    for p in CELLS
}
distance = {}
for p in CELLS:
    d = {p: 0}
    q = deque([p])
    while q:
        u = q.popleft()
        for v in neighbors[u]:
            if v not in d:
                d[v] = d[u] + 1
                q.append(v)
    distance[p] = d


def encode(horizon):
    """Encode a win by the horizon, using one Boolean formula in conjunctive normal form."""
    pool = IDPool()
    clauses = []

    def make(tag):
        return pool.id(tag)

    def one(v):
        clauses.append(v)
        if len(v) > 1:
            clauses.extend(
                CardEnc.atmost(
                    v, bound=1, vpool=pool, encoding=EncType.seqcounter
                ).clauses
            )

    player = {}
    particle = {}
    arrow = {}
    walk = {}
    particle_step = {}
    # Every mobile object has exactly one position at each tick.
    for t in range(horizon + 1):
        for i, dest in enumerate([None, *FLOWERS]):
            vs = []
            for p in CELLS:
                if distance[START][p] + (1 if i and p != START else 0) > t or (
                    i and distance[p][dest] > horizon - t
                ):
                    continue
                lit = make(("pos", i, t, p))
                (particle if i else player)[(i, t, p)] = lit
                vs.append(lit)
            one(vs)
    # Joint endpoints determine the unique action on each layer.
    for t in range(1, horizon + 1):
        if t < horizon:
            act = [make(("action", t, d)) for d in "UDLRW"]
            one(act)
        for p in CELLS:
            for i in range(4):
                data = particle if i else player
                if (i, t - 1, p) not in data:
                    continue
                before = data[i, t - 1, p]
                edges = []
                for q in [p, *neighbors[p]]:
                    if (i, t, q) not in data:
                        continue
                    after = data[i, t, q]
                    step = make(("edge", i, t, p, q))
                    (particle_step if i else walk)[i, t, p, q] = step
                    clauses.extend(
                        [[-step, before], [-step, after], [-before, -after, step]]
                    )
                    edges.append(step)
                    if not i and t < horizon:
                        d = next(
                            (
                                k
                                for k, (dx, dy) in DELTA.items()
                                if q == (p[0] + dx, p[1] + dy)
                            ),
                            "W",
                        )
                        clauses.append([-step, act["UDLRW".index(d)]])
                clauses.append([-before, *edges])
            for q in neighbors[p]:
                readers = [
                    particle_step[i, t, p, q]
                    for i in range(1, 4)
                    if (i, t, p, q) in particle_step
                ]
                # A read needs the arrow left on the previous tick.
                if t == 1:
                    clauses.extend([[-lit] for lit in readers])
                else:
                    clauses.extend([[-lit, arrow[t - 1, p, q]] for lit in readers])
                if p in FRAGILE:
                    for k, l in enumerate(readers):
                        for r in readers[:k]:
                            clauses.append([-l, -r])
                if t > 1 and p != START:
                    exemptions = readers if p in FRAGILE else []
                    for i in range(1, 4):
                        if p != FLOWERS[i - 1] and (i, t, p, p) in particle_step:
                            clauses.append(
                                [
                                    -particle_step[i, t, p, p],
                                    -arrow[t - 1, p, q],
                                    *exemptions,
                                ]
                            )
            # Arrow update: the player writes last; otherwise an unread arrow persists.
            if t == horizon:
                continue
            for q in neighbors[p]:
                lit = arrow[t, p, q] = make(("arrow", t, p, q))
                writers = [
                    walk[0, t, p, r] for r in neighbors[p] if (0, t, p, r) in walk
                ]
                write = walk.get((0, t, p, q))
                if write:
                    clauses.append([-write, lit])
                if t == 1:
                    clauses.append([-lit] + ([write] if write else []))
                    continue
                prev = arrow[t - 1, p, q]
                clauses.append([-lit, prev] + ([write] if write else []))
                for w in writers:
                    if w != write:
                        clauses.append([-w, -lit])
                consume = (
                    [
                        particle_step[i, t, p, q]
                        for i in range(1, 4)
                        if (i, t, p, q) in particle_step
                    ]
                    if p in FRAGILE
                    else []
                )
                for l in consume:
                    clauses.append([-l, -lit] + ([write] if write else []))
                clauses.append([-prev, *writers, *consume, lit])
        for i, data in [(0, player), (1, particle), (2, particle), (3, particle)]:
            for q in CELLS:
                end = data.get((i, t, q))
                if end:
                    edges = particle_step if i else walk
                    clauses.append(
                        [
                            -end,
                            *[
                                edges[i, t, p, q]
                                for p in [q, *neighbors[q]]
                                if (i, t, p, q) in edges
                            ],
                        ]
                    )
    # Park a consumed particle on its designated goal for all later ticks.
    for i, g in enumerate(FLOWERS, 1):
        clauses.append([player[0, t, g] for t in range(horizon) if (0, t, g) in player])
        for t in range(horizon):
            if (i, t, g) in particle:
                clauses.append([-particle[i, t, g], particle[i, t + 1, g]])
    for i, target in enumerate(FLOWERS, 1):
        for j, g in enumerate(FLOWERS, 1):
            if i == j:
                continue
            for t in range(1, horizon + 1):
                v = particle.get((i, t, g))
                if v:
                    clauses.append(
                        [-v] + ([particle[j, t, g]] if (j, t, g) in particle else [])
                    )
    # Choose true injection times and the release order of goal-labelled particles.
    order = {
        (i, j): make(("earlier", i, j)) for i in range(1, 4) for j in range(i + 1, 4)
    }

    def earlier(i, j):
        return order[i, j] if i < j else -order[j, i]

    active = {}
    for t in range(1, horizon + 1):
        flags = []
        for i in range(1, 4):
            prev = active.get((i, t - 1))
            v = active[i, t] = make(("launched", i, t))
            rel = make(("release", i, t))
            flags.append(rel)
            clauses.extend([[-rel, v], [-v, rel] + ([prev] if prev else [])])
            if prev:
                clauses.extend([[-prev, v], [-rel, -prev]])
            for j in range(1, 4):
                if i == j:
                    continue
                other = active.get((j, t - 1))
                if other:
                    clauses.append([-rel, -other, earlier(j, i)])
                    if (j, t - 1, START) in particle:
                        clauses.append([-rel, -other, -particle[j, t - 1, START]])
            for q in neighbors[START]:
                if (i, t, START, q) in particle_step:
                    clauses.append([-particle_step[i, t, START, q], v])
                if t > 1 and (i, t, START, START) in particle_step:
                    clauses.append(
                        [
                            -v,
                            -particle_step[i, t, START, START],
                            -arrow[t - 1, START, q],
                        ]
                    )
        for k, r in enumerate(flags):
            for z in flags[:k]:
                clauses.append([-r, -z])
        # With several particles on a fragile cell only the oldest may leave.
        for p in FRAGILE:
            for i in range(1, 4):
                for j in range(1, 4):
                    if i == j or (j, t - 1, p) not in particle:
                        continue
                    for q in neighbors[p]:
                        if (i, t, p, q) in particle_step:
                            clauses.append(
                                [
                                    -particle_step[i, t, p, q],
                                    -particle[j, t - 1, p],
                                    earlier(i, j),
                                ]
                            )
        for j, g in enumerate(FLOWERS, 1):
            for i in range(1, 4):
                if i != j and (i, t, g) in particle:
                    clauses.append(
                        [-particle[i, t, g], earlier(j, i)]
                        + ([particle[j, t - 1, g]] if (j, t - 1, g) in particle else [])
                    )
    # Every solution spends one tick after a flower's incoming arrow is written.
    # Two cuts across which every successful particle must pass. Each displayed boundary has only fragile exits.
    cuts = [
        {p for p in CELLS if p[0] <= 3} | {(4, 2)},
        {p for p in CELLS if p[0] <= 4} | {(5, 2), (5, 4)},
    ]
    for cutnum, cut in enumerate(cuts):
        edges = [(p, q) for p in cut for q in neighbors[p] if q not in cut]
        assert all(p in FRAGILE for p, q in edges)
        hist = []
        for t in range(1, horizon):
            steps = [walk[0, t, p, q] for p, q in edges if (0, t, p, q) in walk]
            step = make(("cross", cutnum, t))
            clauses.append([-step, *steps])
            for lit in steps:
                clauses.append([-lit, step])
            prev = hist
            hist = [make(("quota", cutnum, t, k)) for k in range(3)]
            for k, v in enumerate(hist):
                # Force the count indicator false unless >= k+1 writes have occurred.
                old = [prev[k]] if prev else []
                clauses.append([-v, *old, step])
                if k:
                    clauses.append([-v, *old] + ([prev[k - 1]] if prev else []))
            # A particle outside the cut at tick t+1 consumed one of these writes.
            out = []
            for i, g in enumerate(FLOWERS, 1):
                v = make(("outside", cutnum, t, i))
                out.append(v)
                for p in CELLS:
                    if p not in cut and (i, t + 1, p) in particle:
                        clauses.append([-particle[i, t + 1, p], v])
                if min(distance[q][g] for p, q in edges) > horizon - (t + 1):
                    clauses.append([v])
            for k in range(1, 4):
                for subset in combinations(out, k):
                    clauses.append([-lit for lit in subset] + [hist[k - 1]])
    return clauses, walk, player, particle_step, pool


def schedules(horizon):
    """All first-visit times with enough travel time between successive flowers."""
    for order in permutations(FLOWERS):
        first, middle, last = order
        ab = distance[first][middle]
        bc = distance[middle][last]
        for a in range(distance[START][first], horizon - ab - bc):
            for b in range(a + ab, horizon - bc):
                for c in range(b + bc, horizon):
                    yield order, (a, b, c)


def configure(horizon, solver_name, direct_only=False):
    # A worker reuses the same formula, but starts a new solver for each group.
    global formula, moves, positions, ids, engine, limit, use_portals
    formula, moves, positions, _, ids = encode(horizon)
    engine = solver_name
    limit = horizon
    use_portals = not direct_only and horizon == 34 and engine == "cadical195"


def first_visit(order, times):
    for goal, tick in zip(order, times):
        yield positions[0, tick, goal]
        for earlier_tick in range(tick):
            literal = positions.get((0, earlier_tick, goal))
            if literal is not None:
                yield -literal


def decode(model):
    true_literals = set(model)
    sequence = []
    p = START
    for tick in range(1, limit + 1):
        if any(ids.id(("release", i, tick)) in true_literals for i in range(1, 4)):
            sequence.append("E")
        q = next(
            q for q in [p, *neighbors[p]] if moves.get((0, tick, p, q)) in true_literals
        )
        sequence.append(
            next(
                (k for k, (dx, dy) in DELTA.items() if q == (p[0] + dx, p[1] + dy)), "W"
            )
        )
        p = q
    return "".join(sequence)


def solve_group(group):
    order, time_triples = group
    a = time_triples[0][0]
    if use_portals and order == FLOWERS and a in (25, 26, 27):
        from portal_check import solve

        for upper_count in range(4):
            if solve(limit, a, upper_count):
                raise RuntimeError("A late first-visit case has a winning model")
        return dict(
            result="UNSAT",
            order=order,
            first=a,
            schedules=len(time_triples),
            method="four portal counts",
        )
    with Solver(name=engine, bootstrap_with=formula) as solver:
        solver.add_clause([positions[0, a, order[0]]])
        for t in range(a):
            for goal in order:
                lit = positions.get((0, t, goal))
                if lit is not None:
                    solver.add_clause([-lit])
        for goal in order[1:]:
            lit = positions.get((0, a, goal))
            if lit is not None:
                solver.add_clause([-lit])
        for times in time_triples:
            assumptions = []
            for goal, t in zip(order[1:], times[1:]):
                assumptions.append(positions[0, t, goal])
                assumptions.extend(
                    -positions[0, u, goal]
                    for u in range(a + 1, t)
                    if (0, u, goal) in positions
                )
            if solver.solve(assumptions=assumptions):
                return dict(
                    result="SAT",
                    order=order,
                    times=times,
                    witness=decode(solver.get_model()),
                )
    return dict(result="UNSAT", order=order, first=a, schedules=len(time_triples))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("horizon", type=int, help="paid action limit, including waits")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument(
        "--dimacs", type=Path, help="export the entire unpartitioned formula then exit"
    )
    parser.add_argument(
        "--witness", help="check a complete action string against the formula"
    )
    parser.add_argument(
        "--direct",
        action="store_true",
        help="solve every time triple directly without the late-visit partition",
    )
    args = parser.parse_args()
    if args.workers < 1 or args.horizon < 1:
        parser.error("horizon and workers must be positive")
    if args.dimacs:
        clauses, _, _, _, pool = encode(args.horizon)
        with args.dimacs.open("w", encoding="ascii", newline="\n") as f:
            print("p cnf", pool.top, len(clauses), file=f)
            for clause in clauses:
                print(*clause, 0, file=f)
        return
    if args.witness:
        configure(args.horizon, args.solver)
        p = START
        tick = 0
        release = False
        with Solver(name=engine, bootstrap_with=formula) as solver:
            for action in args.witness:
                if action == "E":
                    if release:
                        parser.error("two consecutive injections")
                    release = True
                    continue
                if action not in "URDLW":
                    parser.error("unknown action")
                dx, dy = DELTA.get(action, (0, 0))
                q = (p[0] + dx, p[1] + dy)
                tick += 1
                if (0, tick, p, q) not in moves:
                    parser.error("illegal move or horizon")
                solver.add_clause([moves[0, tick, p, q]])
                flags = [ids.id(("release", i, tick)) for i in range(1, 4)]
                if release:
                    solver.add_clause(flags)
                else:
                    for flag in flags:
                        solver.add_clause([-flag])
                p = q
                release = False
            if release or tick != args.horizon:
                parser.error("witness length mismatch")
            if not solver.solve():
                raise SystemExit("witness rejected")
            print("SAT: entire witness accepted")
        return
    groups = []
    for (order, a), items in groupby(
        schedules(args.horizon), key=lambda s: (s[0], s[1][0])
    ):
        groups.append((order, [times for _, times in items]))
    groups.sort(key=lambda group: (-group[1][0][0], -len(group[1])))
    total = sum(len(times) for _, times in groups)
    arithmetic_total = 0
    for fst, mid, last in permutations(FLOWERS):
        d = distance[START][fst] + distance[fst][mid] + distance[mid][last]
        arithmetic_total += (
            comb(args.horizon + 2 - d, 3) if args.horizon >= d + 1 else 0
        )
    if total != arithmetic_total:
        raise RuntimeError("Incomplete first-visit enumeration")
    start = monotonic()
    count = 0
    print(
        json.dumps(dict(horizon=args.horizon, groups=len(groups), schedules=total)),
        flush=True,
    )
    with Pool(
        args.workers,
        initializer=configure,
        initargs=(args.horizon, args.solver, args.direct),
    ) as workers:
        for result in workers.imap_unordered(solve_group, groups):
            print(json.dumps(result), flush=True)
            if result["result"] == "SAT":
                return
            count += result["schedules"]
    assert count == total
    print(
        json.dumps(
            dict(
                result="UNSAT",
                horizon=args.horizon,
                schedules=count,
                seconds=round(monotonic() - start, 2),
            )
        )
    )


if __name__ == "__main__":
    main()
