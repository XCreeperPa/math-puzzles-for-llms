"""Replay the 36-step solution with the exact simulator and print a verifiable log.

Run:  python verify_solution.py
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import State, S, TARGETS, B, DIR_LIST, nbr, VINDEX, OBSTACLES, inside

ACTIONS = "EUREUERRRURRRRDDDLLLLUULRUWDLRDRDRRRDDW"


def fmt(v):
    return 's' if v == S else ('T' if v in TARGETS else str(v))


def replay(actions, verbose=True):
    st = State()
    charged = 0
    third_step = None
    if verbose:
        print("step action guide   particles                 hitmask  event")
    # boundary 0 injection
    it = iter(actions)
    for a in actions:
        if a == 'E':
            assert st.inj < 3, 'too many injections'
            assert S not in st.p, 'E while s occupied'
            lst = list(st.p)
            lst[st.inj] = S
            st.p = tuple(lst)
            st.inj += 1
            if verbose:
                print('  %-4s    %-7s %-25s %s       inject p%d at s' %
                      ('E', fmt(st.g), ' '.join(fmt(x) if x else '-' for x in st.p),
                       format(st.hit, '03b'), st.inj))
            continue
        old_hit = st.hit
        # use simulator's exact transition by replaying this single action
        from sim import simulate
        ok, steps, st2, msg = simulate([a], start=st)
        assert ok or 'targets not all hit' in msg, msg
        st = st2
        charged += 1
        hit_now = st.hit != old_hit
        if st.hit == 7 and third_step is None:
            third_step = charged
        if verbose:
            print('%3d  %-4s   %-7s %-25s %s       %s' %
                  (charged, a, fmt(st.g), ' '.join(fmt(x) if x else '-' for x in st.p),
                   format(st.hit, '03b'), 'HIT' if hit_now else ''))
        if third_step is not None:
            break
    return third_step, st


if __name__ == '__main__':
    # structural checks on the action string
    tokens = ACTIONS
    assert set(tokens) <= set('URDLWE')
    assert tokens.count('E') == 3
    third, st = replay(tokens)
    assert third == 36, third
    assert st.hit == 7 and st.inj == 3 and st.p == (None, None, None)
    print()
    print('VERIFIED: 36 charged steps, third target hit at step', third)
    print('charged steps =', sum(1 for c in tokens if c != 'E'))
    print('target hit mask =', st.hit, '(T1=(9,1), T2=(9,4), T3=(9,6))')
