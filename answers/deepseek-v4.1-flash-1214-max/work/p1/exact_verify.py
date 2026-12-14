"""精确有理数验证两个候选解 (不依赖浮点/shapely)。
- 形状: 边长、直角性、面积
- 越界: 顶点坐标在 [0,9] (凸包 -> 整体在内)
- 两两内部不交: 凸多边形分离轴定理 (SAT), 精确 Fraction 比较
- 圆盘: 圆心到每个多边形的最短平方距离 >= 4, 圆心在 [2,7]^2
"""
from fractions import Fraction as Q
import math

def pts(s):
    return [(Q(x),Q(y)) for x,y in s]

def vsub(a,b): return (a[0]-b[0], a[1]-b[1])
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def d2(a,b): return (a[0]-b[0])**2+(a[1]-b[1])**2

def area(poly):
    n=len(poly); s=Q(0)
    for i in range(n):
        x1,y1=poly[i]; x2,y2=poly[(i+1)%n]; s+=x1*y2-x2*y1
    return abs(s)/2

def convex_ccw(poly):
    # ensure CCW
    n=len(poly); s=Q(0)
    for i in range(n):
        x1,y1=poly[i]; x2,y2=poly[(i+1)%n]; s+=x1*y2-x2*y1
    return poly if s>0 else poly[::-1]

def sat_disjoint_interiors(P, R):
    """返回 True 若两个凸多边形内部不交 (允许边界接触). 使用 Separating Axis Theorem."""
    P=convex_ccw(P); R=convex_ccw(R)
    for poly in (P,R):
        n=len(poly)
        for i in range(n):
            a=poly[i]; b=poly[(i+1)%n]
            axis=(b[1]-a[1], -(b[0]-a[0]))  # normal
            pa=[dot(p,axis) for p in P]; ra=[dot(p,axis) for p in R]
            if max(pa) <= min(ra) or max(ra) <= min(pa):
                return True
    return False

def dist2_point_seg(c,a,b):
    ab=vsub(b,a); ac=vsub(c,a)
    L2=dot(ab,ab)
    t=dot(ac,ab)/L2
    if t<0: t=Q(0)
    if t>1: t=Q(1)
    foot=(a[0]+t*ab[0], a[1]+t*ab[1])
    return d2(c,foot)

def dist2_point_poly(c, poly):
    poly=convex_ccw(poly); n=len(poly)
    # inside?
    inside=all(cross(vsub(poly[(i+1)%n],poly[i]), vsub(c,poly[i]))>=0 for i in range(n))
    if inside: return Q(0)
    return min(dist2_point_seg(c, poly[i], poly[(i+1)%n]) for i in range(n))

def verify(name, A,B,C,D,E,F,G, disk):
    shapes={'A':pts(A),'B':pts(B),'C':pts(C),'D':pts(D),'F':pts(F),'G':pts(G)}
    print('='*20, name)
    ok=True
    # inside square
    for k,poly in shapes.items():
        if not all(0<=x<=9 and 0<=y<=9 for x,y in poly):
            print('OUTSIDE', k); ok=False
    cx,cy=disk
    if not (Q(2)<=cx<=Q(7) and Q(2)<=cy<=Q(7)):
        print('DISK CENTER OUT OF RANGE'); ok=False
    # shape properties
    spec={'A':('square',5),'B':('square',2),'C':('rect',(5,2)),'D':('trap',(2,6,3,5)),'F':('tri',(3,4,5)),'G':('tri',(3,4,5))}
    for k,poly in shapes.items():
        n=len(poly); sides=[d2(poly[i],poly[(i+1)%n]) for i in range(n)]
        if k in ('A','B'):
            s=spec[k][1]; okk=all(v==Q(s*s) for v in sides)
        elif k=='C':
            ss=sorted(sides); okk=ss==sorted([Q(25),Q(25),Q(4),Q(4)])
        elif k=='D':
            ss=sorted(sides); okk=ss==sorted([Q(4),Q(36),Q(9),Q(25)])
        else:
            ss=sorted(sides); okk=ss==sorted([Q(9),Q(16),Q(25)])
        good_area=area(poly)=={'A':Q(25),'B':Q(4),'C':Q(10),'D':Q(12),'F':Q(6),'G':Q(6)}[k]
        print(k,'side^2',[str(v) for v in sides],'area',area(poly),'shape-ok',okk,'area-ok',good_area)
        ok=ok and okk and good_area
    # pairwise
    keys=list(shapes)
    for i in range(len(keys)):
        for j in range(i+1,len(keys)):
            dis=sat_disjoint_interiors(shapes[keys[i]], shapes[keys[j]])
            if not dis:
                print('OVERLAP interiors:',keys[i],keys[j]); ok=False
    # disk
    for k,poly in shapes.items():
        d2min=dist2_point_poly((cx,cy), poly)
        print('disk to',k,'min dist^2 =',d2min,'>=4:',d2min>=4)
        ok = ok and d2min>=4
    # uncovered area
    total=sum(area(p) for p in shapes.values())+Q(0)
    print('sum polygon areas (exact):',total,'; 63?',total==Q(63))
    print('ALL EXACT CHECKS PASSED' if ok else 'SOME CHECK FAILED')
    return ok

# Solution 1
A1=[(0,3),(4,0),(7,4),(3,7)]
B1=[(3,7),(5,7),(5,9),(3,9)]
C1=[(7,0),(9,0),(9,5),(7,5)]
D1=[(0,3),(0,9),(3,9),(3,7)]
F1=[(0,0),(4,0),(0,3)]
G1=[(4,0),(7,4),(7,0)]
E1=(Q(7),Q(7))
# Solution 2
A2=[(0,0),(5,0),(5,5),(0,5)]
B2=[(4,7),(6,7),(6,9),(4,9)]
C2=[(Q(22,5),Q(29,5)),(Q(37,5),Q(9,5)),(Q(9),Q(3)),(Q(6),Q(7))]
D2=[(6,7),(6,9),(9,9),(9,3)]
F2=[(Q(5),Q(0)),(Q(37,5),Q(9,5)),(Q(5),Q(5))]
G2=[(5,0),(9,3),(9,0)]
E2=(Q(2),Q(7))
verify('Solution 1',A1,B1,C1,D1,None,F1,G1,E1)
verify('Solution 2',A2,B2,C2,D2,None,F2,G2,E2)
