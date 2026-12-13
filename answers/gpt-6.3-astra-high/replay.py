"""逐步按原题规则回放，可用第一个命令行参数替换操作串。"""
import sys

def replay(word):
    s = (1, 4)
    targets = {(9, 1), (9, 4), (9, 6)}
    special = {(4, 2), (5, 2), (2, 4), (3, 4), (5, 4), (6, 4), (5, 6), (6, 6)}
    directions = dict(U=(0, -1), R=(1, 0), D=(0, 1), L=(-1, 0))
    marks, particles = {}, []
    leader, t = s, 0
    for op in word:
        if op == 'E':
            assert len(particles) < 3 and s not in particles
            particles.append(s)
            print('E', t, particles)
            continue
        t += 1
        for i, u in enumerate(particles):
            if u not in marks:
                continue
            q = marks[u]
            if u in special:
                del marks[u]
            if q in targets:
                print('hit', t, i+1, q)
                targets.remove(q)
                q = None
            particles[i] = q
        if op != 'W':
            dx, dy = directions[op]
            x, y = leader[0]+dx, leader[1]+dy
            assert 0 <= x < 11 and 0 <= y < 8
            assert x != 4 or y in {2, 4}
            assert x != 7 or y not in {2, 3, 5}
            marks[leader] = (x, y)
            leader = (x, y)
        print(t, op, leader, particles)
        if not targets:
            return t
    raise ValueError('尚未全部命中')

if __name__ == '__main__':
    print('steps', replay(sys.argv[1] if len(sys.argv)>1 else 'URRUREREREURULLDDLRURWDLLRRURRRDDDDDRW'))

