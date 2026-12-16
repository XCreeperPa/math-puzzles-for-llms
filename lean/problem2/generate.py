"""Emit exact fixed-point certificates. Coordinates are in millionths."""
from math import isqrt
from pathlib import Path

D = 10**6
H = D // 2

def build(n):
    ops = []
    def go(i, x, y):
        if (x, y) != pos[i]:
            ops.append(f"g {i} {x} {y}")
            pos[i] = x, y

    pos = [(0 if not i else i*D, i*D) for i in range(n)]
    N = n*D
    def out(i):
        go(i, N-2*D, 0)
        go(i, N-2*D, -(n-i if i else n-1)*D)

    # Isolate the square, then peel one bar at a time.
    go(n-1, 0, N-D)
    for i in reversed(range(n-1)):
        go(i, max(1,i)*D, (i+1)*D)
    go(n-1, 0, 0)
    out(n-1)
    for k in range(2,n-2):
        i = n-k
        for j in range(i):
            go(j, max(1,j)*D, j*D)
        go(i, D, N-D)
        ops.append(f"r {i}")
        pos[i] = 0, N-k*D
        for j in reversed(range(i)):
            go(j, max(1,j)*D, (j+k)*D)
        go(i, 0, 0)
        out(i)

    # Inward rounding keeps every corner in the closed disk.
    a = isqrt((2*n-1)*H**2)
    b = isqrt((n-1)*D**2) if n > 3 else a
    ys = [H-a, b-H]
    if n > 3:
        ys.insert(1, (b-a)//2)
    m = len(ys)
    for i, y in enumerate(ys):
        go(i, N//2-(n-max(i,1))*H, N//2+y-H)
    gap = min(v-u-D for u,v in zip(ys,ys[1:]))
    rounds = 1
    while True:
        # pi < 3.1416, angular step <= p/q
        p, q = 3927, 2500*rounds
        if (N-D)*p*q + (a-D)*p*p <= 2*gap*q*q:
            break
        rounds += 1
    ops.append(f"s {rounds}")
    for i,y in enumerate(ys):
        pos[i] = N//2-y-H, N//2-(n-max(i,1))*H
    for i in reversed(range(1,m)):
        go(i, (m-1-i)*D, pos[i][1])
    for i in range(m):
        go(i, N-2*D, pos[i][1])
        go(i, N-2*D, -(n-max(1,i))*D)
    return ops, len(ops)-1+m*rounds

if __name__ == "__main__":
    lines, costs = [], []
    for n in range(3, 43):
        ops, steps = build(n)
        lines += [f"case {n} {steps}", *ops]
        costs.append(steps)
    out = Path(__file__).with_name(".lake")
    out.mkdir(exist_ok=True)
    (out / "cases.txt").write_text("\n".join(lines)+"\n", encoding="ascii")
    print(f"{len(costs)} cases, {sum(costs)} moves")
