"""SAT encoder (PySAT / CaDiCaL) for Problem 3, exact rules.

Variable layers: S_t (t=0..H) is the state after t charged steps and after the
optional free injection at boundary t.  S_t contains guide position, markers,
three particle slots (injection order), count injected, and hit flags.
Boundary 0 injection is encoded directly in S_0.
"""
import sys, time, argparse
from pysat.solvers import Solver
from pysat.formula import CNF

sys.path.insert(0, '.')
from sim import VERTICES, VINDEX, N, S, TARGETS, B, DIR_LIST, nbr

Sidx = VINDEX[S]
Tidx = [VINDEX[t] for t in TARGETS]
Bidx_set = {VINDEX[b] for b in B}
NB = [[-1] * 4 for _ in range(N)]
for vi, v in enumerate(VERTICES):
    for di, d in enumerate(DIR_LIST):
        w = nbr(v, d)
        if w in VINDEX:
            NB[vi][di] = VINDEX[w]
# state encoding for a particle: 0=N, 1=X, 2+v=vertex v
def pidx(v):
    if v == -1: return 0
    if v == -2: return 1
    return 2 + v
NX = N + 2


class Enc:
    def __init__(self, sink=None):
        self.nv = 0
        self.clauses = []
        self.sink = sink

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        if self.sink is None:
            self.clauses.append(list(lits))
        else:
            self.sink(list(lits))

    def eq(self, a, b):
        self.add(-a, b)
        self.add(-b, a)

    def exactly_one(self, lits):
        self.add(*lits)
        self.at_most_one(lits)

    def at_most_one(self, lits):
        # sequential counter
        if len(lits) <= 1:
            return
        prev = None
        for x in lits[:-1]:
            s = self.new()
            self.add(-x, s)
            if prev is not None:
                self.add(-prev, s)
                self.add(-x, -prev)
            prev = s
        self.add(-lits[-1], -prev)


def build(H, sink=None):
    E = Enc(sink)
    new = E.new
    # ----- state layers S_t -----
    G = []
    P = []
    M = []
    C = []
    HIT = []
    for t in range(H + 1):
        Gt = [new() for _ in range(N)]
        E.exactly_one(Gt)
        G.append(Gt)
        Pt = []
        for i in range(3):
            arr = [new() for _ in range(NX)]
            E.exactly_one(arr)
            Pt.append(arr)
        P.append(Pt)
        Mt = []
        for v in range(N):
            arr = [new() for _ in range(5)]
            E.exactly_one(arr)
            # forbid invalid marker directions at v
            for c in range(1, 5):
                if NB[v][c - 1] < 0:
                    E.add(-arr[c])
            Mt.append(arr)
        M.append(Mt)
        Ct = [new() for _ in range(4)]
        E.exactly_one(Ct)
        C.append(Ct)
        HIT.append([new() for _ in range(3)])
    A = []  # action layers ACT[t] for t=0..H-1
    INJ = []  # injection at boundary t+1, t=0..H-1
    COND = []  # feasibility literal conjunction for injection at boundary t+1
    # ----- initial state S_0 -----
    E.add(G[0][Sidx])
    for v in range(N):
        E.add(M[0][v][0])
    for j in range(3):
        E.add(-HIT[0][j])
    # C0 in {0,1}; P0 slot0 = s iff C0=1
    E.add(-C[0][2], -C[0][3])
    E.eq(P[0][0][2 + Sidx], C[0][1])
    E.eq(P[0][0][0], C[0][0])
    for s in range(NX):
        if s not in (2 + Sidx, 0):
            E.add(-P[0][0][s])
    for i in (1, 2):
        E.add(P[0][i][0])
    # ----- transitions -----
    for t in range(H):
        act = [new() for _ in range(5)]  # 0 W, 1 U, 2 R, 3 D, 4 L
        E.exactly_one(act)
        A.append(act)
        inj = new()
        INJ.append(inj)
        # --- particle phase ---
        MM = []      # marker layers after each particle
        HH = []      # hit layers after each particle
        Q = []       # final position of each slot after particle phase
        Min_prev = M[t]
        Hin_prev = HIT[t]
        for i in range(3):
            Pin = P[t][i]
            Min = Min_prev
            Hin = Hin_prev
            Qout = [new() for _ in range(NX)]
            E.exactly_one(Qout)
            MMout = []
            for u in range(N):
                arr = [new() for _ in range(5)]
                E.exactly_one(arr)
                for c in range(1, 5):
                    if NB[u][c - 1] < 0:
                        E.add(-arr[c])
                MMout.append(arr)
            Hs = [new() for _ in range(3)]
            # y[v][c] = (Pin = v) and (Min[v] = c)
            y = [[new() for _ in range(5)] for _ in range(N)]
            for v in range(N):
                pv = Pin[2 + v]
                for c in range(5):
                    E.add(-y[v][c], pv)
                    E.add(-y[v][c], Min[v][c])
                    E.add(-pv, -Min[v][c], y[v][c])
            # inactive slots keep position
            E.add(-Pin[0], Qout[0])
            E.add(-Pin[1], Qout[1])
            # position after particle
            for v in range(N):
                for c in range(5):
                    yv = y[v][c]
                    if c == 0:
                        E.add(-yv, Qout[2 + v])
                    else:
                        w = NB[v][c - 1]
                        if w in Tidx:
                            j = Tidx.index(w)
                            E.add(-yv, Hin[j], Qout[1])
                            E.add(-yv, -Hin[j], Qout[2 + w])
                        else:
                            E.add(-yv, Qout[2 + w])
            # marker erasure on B
            for u in range(N):
                if u in Bidx_set:
                    ys = [y[u][c] for c in range(1, 5)]
                    e = new()
                    for yy in ys:
                        E.add(-yy, e)
                    E.add(-e, *ys)
                    E.add(-Min[u][0], MMout[u][0])
                    E.add(-e, MMout[u][0])
                    E.add(-MMout[u][0], Min[u][0], e)
                    for c in range(1, 5):
                        E.add(-MMout[u][c], Min[u][c])
                        E.add(-MMout[u][c], -e)
                        E.add(-Min[u][c], e, MMout[u][c])
                else:
                    for c in range(5):
                        E.eq(MMout[u][c], Min[u][c])
            # hit flags
            for j in range(3):
                ys = []
                for v in range(N):
                    for c in range(1, 5):
                        if NB[v][c - 1] == Tidx[j]:
                            ys.append(y[v][c])
                h = new()
                for yy in ys:
                    E.add(-yy, h)
                E.add(-h, *ys)  # if ys empty this forces -h
                E.add(-Hin[j], Hs[j])
                E.add(-h, Hs[j])
                E.add(-Hs[j], Hin[j], h)
            MM.append(MMout)
            HH.append(Hs)
            Q.append(Qout)
            Min_prev = MMout
            Hin_prev = Hs
        # --- guide write + move ---
        # w[u][a] = G[t]=u and act=a (a=1..4)
        wvar = [[new() for _ in range(5)] for _ in range(N)]
        for u in range(N):
            for a in range(1, 5):
                w = wvar[u][a]
                E.add(-w, G[t][u])
                E.add(-w, act[a])
                E.add(-G[t][u], -act[a], w)
        M3 = MM[2]
        # guide position
        for u in range(N):
            for a in range(1, 5):
                nb = NB[u][a - 1]
                if nb >= 0:
                    E.add(-G[t][u], -act[a], G[t + 1][nb])
                else:
                    E.add(-G[t][u], -act[a])
            E.add(-G[t][u], -act[0], G[t + 1][u])
        # marker after guide write -> M[t+1]
        for u in range(N):
            Mw = [wvar[u][a] for a in range(1, 5)]
            # c = 0
            E.add(-M[t + 1][u][0], M3[u][0])
            for w in Mw:
                E.add(-M[t + 1][u][0], -w)
            E.add(-M3[u][0], M[t + 1][u][0], *Mw)
            for c in range(1, 5):
                E.add(-M[t + 1][u][c], M3[u][c], wvar[u][c])
                for a in range(1, 5):
                    if a != c:
                        E.add(-M[t + 1][u][c], -wvar[u][a])
                E.add(-M3[u][c], M[t + 1][u][c], *Mw)
                E.add(-wvar[u][c], M[t + 1][u][c])
        # hit after step
        for j in range(3):
            E.eq(HIT[t + 1][j], HH[2][j])
        # literals: C[t] < 3 and s unoccupied after the particle phase
        COND.append([-C[t][3]] + [-Q[i][2 + Sidx] for i in range(3)])
        # --- injection at boundary t+1 ---
        for k in range(4):
            # C[t+1]=C[t] when no injection
            E.add(-C[t][k], inj, C[t + 1][k])
            if k < 3:
                # C[t+1]=C[t]+1 when injecting (the exactly-one layer also
                # forces the old value false)
                E.add(-C[t][k], -inj, C[t + 1][k + 1])
            else:
                E.add(-C[t][k], -inj)
        # converse implications (redundant but improve propagation)
        for k in range(4):
            E.add(-C[t + 1][k], inj, C[t][k])
            if k > 0:
                E.add(-C[t + 1][k], -inj, C[t][k - 1])
        for i in range(3):
            for k in range(4):
                ck = C[t][k]
                if k < i:
                    # slot not yet injected: must be N
                    E.add(-ck, P[t + 1][i][0])
                elif k == i:
                    # if no injection, the new slot stays empty (N)
                    E.add(-ck, inj, P[t + 1][i][0])
                    # if injecting, the new slot holds s
                    E.add(-ck, -inj, P[t + 1][i][2 + Sidx])
                else:  # k > i: slot already injected, position = Q[i]
                    for s in range(NX):
                        E.add(-ck, -Q[i][s], P[t + 1][i][s])
                        E.add(-ck, Q[i][s], -P[t + 1][i][s])
        # injection precondition: fewer than 3 injected and s empty after particle phase
        E.add(-inj, -C[t][3])
        for i in range(3):
            E.add(-inj, -Q[i][2 + Sidx])
    # ----- goal -----
    for j in range(3):
        E.add(HIT[H][j])
    return E, {'G': G, 'P': P, 'M': M, 'C': C, 'HIT': HIT, 'A': A, 'INJ': INJ,
               'COND': COND, 'H': H}


def extract(model, info):
    mset = set(model)
    H = info['H']
    actions = []
    # initial injection from C[0]
    for k in range(4):
        if info['C'][0][k] in mset:
            c0 = k
    injs = []
    for t in range(H):
        a = None
        for idx in range(5):
            if info['A'][t][idx] in mset:
                a = ['W', 'U', 'R', 'D', 'L'][idx]
        actions.append(a)
        injs.append(info['INJ'][t] in mset)
    return c0, actions, injs


def solve_h(H, timeout=None, verbosity=0, solver_name='cadical153', extra=None,
            exact=False, early=False, stream=False):
    info = {}
    t0 = time.time()
    if stream:
        solver0 = Solver(name=solver_name)
        E, info = build(H, sink=solver0.add_clause)
    else:
        E, info = build(H)
        solver0 = None
    if extra:
        extra(E, info)
    if exact:
        # First time all three targets are hit is step H.
        E.add(info['A'][H - 1][0])              # final guide action W (after the third hit)
        E.add(-info['INJ'][H - 1])              # no injection after the final hit
        E.add(-info['HIT'][H - 1][0], -info['HIT'][H - 1][1], -info['HIT'][H - 1][2])
    if early:
        # Every feasible injection boundary is used, except after the final hit.
        E.add(info['C'][0][1])
        for t in range(H - 1):
            E.add(*[-l for l in info['COND'][t]], info['INJ'][t])
    if stream:
        solver = solver0
    else:
        solver = Solver(name=solver_name, bootstrap_with=E.clauses, use_timer=True)
    if timeout:
        solver.solve_limited(expect_interrupt=True) if False else None
    r = solver.solve()
    dt = time.time() - t0
    if verbosity:
        print('H=%d vars=%d clauses=%d result=%s time=%.2fs' %
              (H, E.nv, len(E.clauses) if not stream else -1,
               'SAT' if r else 'UNSAT', dt), flush=True)
    if r:
        model = solver.get_model()
        c0, acts, injs = extract(model, info)
        solver.delete()
        return True, {'H': H, 'c0': c0, 'actions': acts, 'injs': injs, 'time': dt,
                      'nvars': E.nv, 'nclauses': len(E.clauses) if not stream else -1,
                      'solver': solver_name}
    solver.delete()
    return False, {'H': H, 'time': dt, 'nvars': E.nv,
                   'nclauses': len(E.clauses) if not stream else -1,
                   'solver': solver_name}


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('H', type=int, nargs='?', default=14)
    ap.add_argument('--solver', default='cadical153')
    ap.add_argument('--out', default=None)
    ap.add_argument('--exact', action='store_true')
    ap.add_argument('--early', action='store_true')
    ap.add_argument('--stream', action='store_true')
    args = ap.parse_args()
    ok, info = solve_h(args.H, solver_name=args.solver, verbosity=1, exact=args.exact,
                       early=args.early, stream=args.stream)
    if ok:
        print('SAT c0=', info['c0'])
        print('actions:', ' '.join(info['actions']))
        print('injs after steps:', ''.join('1' if x else '0' for x in info['injs']))
        if args.out:
            import json
            with open(args.out, 'w') as f:
                json.dump(info, f)
    else:
        print('UNSAT for H=%d in %.2fs' % (args.H, info['time']))
