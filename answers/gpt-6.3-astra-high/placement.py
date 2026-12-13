"""按 1/5 为单位，用整数检验 SVG 所列两组顶点。"""
from itertools import combinations

def sub(a,b):
    return a[0]-b[0], a[1]-b[1]

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]

def norm(a):
    return dot(a,a)

def edges(p):
    return list(zip(p, p[1:]+p[:1]))

def separate(p,q):
    for a,b in edges(p)+edges(q):
        x,y = sub(b,a)
        n = (-y,x)
        u = [dot(z,n) for z in p]
        v = [dot(z,n) for z in q]
        if max(u)<=min(v) or max(v)<=min(u):
            return True
    return False

def clear_of_circle(p):
    # 顶点逆时针。先排除圆心在内部的情形，再逐边验距离。
    outside = False
    for a,b in edges(p):
        u, v = sub(b,a), sub((10,35),a)
        cross = u[0]*v[1]-u[1]*v[0]
        outside |= cross < 0
        t = dot(u,v)
        if t<=0:
            assert norm(v)>=100
        elif t>=norm(u):
            assert norm(sub(v,u))>=100
        else:
            assert cross**2>=100*norm(u)
    assert outside

base = dict(B=[(0,15),(10,15),(10,25),(0,25)],
            D=[(0,0),(30,0),(10,15),(0,15)],
            F=[(30,0),(45,0),(45,20)])
for i,more in enumerate([
    dict(A=[(20,20),(45,20),(45,45),(20,45)],
         C=[(10,15),(30,0),(36,8),(16,23)],
         G=[(20,20),(36,8),(45,20)]),
    dict(A=[(10,15),(30,0),(45,20),(25,35)],
         C=[(20,35),(45,35),(45,45),(20,45)],
         G=[(25,35),(45,20),(45,35)])],1):
    polys = {**base, **more}
    for name,p in polys.items():
        assert all(0<=x<=45 and 0<=y<=45 for x,y in p)
        lengths = sorted(norm(sub(a,b)) for a,b in edges(p))
        if name in 'ABC':
            a,b,c,d = p
            assert sub(b,a)==sub(c,d) and dot(sub(b,a),sub(d,a))==0
            assert lengths==dict(A=[625]*4,B=[100]*4,C=[100,100,625,625])[name]
        elif name in 'FG':
            assert lengths==[225,400,625]
        else:
            assert p==[(0,0),(30,0),(10,15),(0,15)]
        clear_of_circle(p)
    for p,q in combinations(polys.values(),2):
        assert separate(p,q)
    print(i, 'OK')
