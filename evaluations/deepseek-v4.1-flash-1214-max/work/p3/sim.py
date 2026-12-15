"""Exact simulator for Problem 3 (guided walk with erasable direction markers).

Conventions:
  * Coordinates (x, y), x right, y down.  U = (0,-1), R = (1,0), D = (0,1), L = (-1,0).
  * s = (1,4); targets in the order T1=(9,1), T2=(9,4), T3=(9,6).
  * B (one-shot marker vertices) = {(4,2),(5,2),(2,4),(3,4),(5,4),(6,4),(5,6),(6,6)}.
  * A charged step is one of U,R,D,L,W.  'E' is a free injection action.
"""
from __future__ import annotations

DIRS = {'U': (0, -1), 'R': (1, 0), 'D': (0, 1), 'L': (-1, 0)}
DIR_LIST = ['U', 'R', 'D', 'L']
S = (1, 4)
TARGETS = [(9, 1), (9, 4), (9, 6)]
B = {(4, 2), (5, 2), (2, 4), (3, 4), (5, 4), (6, 4), (5, 6), (6, 6)}
W, H = 11, 8
OBSTACLES = {(x, y) for x in range(W) for y in range(H) if (x == 4 and y not in (2, 4))}
OBSTACLES |= {(7, 2), (7, 3), (7, 5)}
VERTICES = [(x, y) for y in range(H) for x in range(W) if (x, y) not in OBSTACLES]
VINDEX = {v: i for i, v in enumerate(VERTICES)}
N = len(VERTICES)


def inside(v):
    return 0 <= v[0] < W and 0 <= v[1] < H


def nbr(v, d):
    dx, dy = DIRS[d]
    return (v[0] + dx, v[1] + dy)


class State:
    __slots__ = ('g', 'mark', 'p', 'hit', 'inj')

    def __init__(self, g=S, mark=None, p=None, hit=0, inj=0):
        self.g = g
        self.mark = bytes(mark) if mark is not None else bytes(N)   # 0 none, 1..4 dirs
        self.p = tuple(p) if p is not None else (None, None, None)  # None = not injected
        self.hit = hit
        self.inj = inj

    def key(self):
        return (self.g, self.mark, self.p, self.hit, self.inj)

    def copy(self):
        return State(self.g, self.mark, self.p, self.hit, self.inj)


def mark_of(state, v):
    return state.mark[VINDEX[v]]


def set_mark(state, v, code):
    arr = bytearray(state.mark)
    arr[VINDEX[v]] = code
    state.mark = bytes(arr)


def simulate(actions, start=None, verbose=False, stop_at_goal=True):
    """Replay an action string of U,R,D,L,W,E.

    Returns (ok, charged_steps, state, message).  charged_steps counts only
    U/R/D/L/W steps executed up to and including the step on which the last
    target is first hit.  If stop_at_goal, extra trailing charged steps are
    not executed.
    """
    st = start.copy() if start is not None else State()
    steps = 0
    log = []
    for a in actions:
        if a == 'E':
            if st.inj >= 3:
                return False, steps, st, 'E: all particles already injected'
            if S in st.p:
                return False, steps, st, 'E: s occupied by an active particle'
            lst = list(st.p)
            lst[st.inj] = S
            st.p = tuple(lst)
            st.inj += 1
            log.append(('E', 'inject p%d at s' % st.inj, steps, st.copy()))
            continue
        if a == 'W':
            gpos = st.g
        else:
            gpos = nbr(st.g, a)
            if not inside(gpos) or gpos in OBSTACLES:
                return False, steps, st, 'guide move %s into obstacle/outside from %s' % (a, st.g)
        # --- particle phase, injection order ---
        cur_p = list(st.p)
        new_p = list(st.p)
        hit = st.hit
        mark = st.mark
        for i, pos in enumerate(cur_p):
            if pos is None:
                continue
            v = pos
            code = mark[VINDEX[v]]
            if code == 0:
                continue
            d = DIR_LIST[code - 1]
            wv = nbr(v, d)
            assert wv in VINDEX, (v, d)
            if v in B:
                arr = bytearray(mark)
                arr[VINDEX[v]] = 0
                mark = bytes(arr)
            # target check (could a particle enter a target that is already hit -> just passes)
            for ti, t in enumerate(TARGETS):
                if wv == t and not (hit >> ti) & 1:
                    hit |= 1 << ti
                    new_p[i] = None   # particle removed
                    break
            else:
                new_p[i] = wv
        # --- guide write + move ---
        if a != 'W':
            arr = bytearray(mark)
            arr[VINDEX[st.g]] = DIR_LIST.index(a) + 1
            mark = bytes(arr)
            st.g = gpos
        st.p = tuple(new_p)
        st.hit = hit
        st.mark = mark
        steps += 1
        log.append((a, 'step %d' % steps, steps, st.copy()))
        if stop_at_goal and hit == 7:
            return True, steps, st, 'all targets hit at step %d' % steps
    ok = all((st.hit >> i) & 1 for i in range(3))
    return ok, steps, st, ('all targets hit' if ok else 'targets not all hit')

if __name__ == '__main__':
    print('vertices', N, 'obstacles', len(OBSTACLES))
    print('B subset check', B <= set(VERTICES))
