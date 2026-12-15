"""Precompute candidate line lists. Planes.lean checks every value against the arcs."""
from functools import lru_cache

def rect(x,y):
    return [(x,y),(-x,y),(-x,-y),(x,-y),(x,0),(0,y),(-x,0),(0,-y)]

shapes=[rect(250,250),[],[(-225,-150),(375,-150),(-25,150),(-225,150),
    (-225,0),(0,-150),(63,84),(-25,150)],rect(250,100),
    [(-125,-100),(275,-100),(-125,200),(-125,0),(0,-100),(51,68)],rect(100,100)]
for x,y in [(200000000,0),(193846153,49230769),(176470588,94117647),
    (150684931,131506849),(120000000,160000000),(87640449,179775280),
    (56000000,192000000),(26548672,198230088)]:
    shapes[1].extend([(x,y),(-y,x),(-x,-y),(y,-x)])

@lru_cache(None)
def cloud(a,k):
    q,f,i,d=a
    u,v=[(3,-4),(4,3),(-3,4),(-4,-3)][q]
    scale=1 if k==1 else 1000000
    def end(j,x,y):
        if f:y=-y
        r=d*d-j*j;s=2*j*d
        b=u*r-v*s;c=v*r+u*s;z=5*(d*d+j*j)
        return (b*x-c*y)*scale//z,(b*y+c*x)*scale//z
    return [(end(i,x,y),end(i if d==2 else i+1,x,y)) for x,y in shapes[k]]

def lower(n,p):
    x,y=n
    return min(x*a+y*b for a,b in p)-abs(x)-abs(y)

def pick(ps,n,m,w):
    if w>=len(ps):return 0,0
    x,y=lower(n,ps[w]),lower(m,ps[w])
    return (x,y) if min(x,y)>=0 else (0,0)

def lines(k,l,a,b,rc):
    h,up,dn=rc
    A=cloud(a,k);B=cloud(b,l)
    out=[]
    def cons(x,y,z):
        out.append(f'(.cons {str(x>=0).lower()} {str(y>=0).lower()} {abs(x)} {abs(y)} {max(0,z+900000000*(abs(x)+abs(y)))} ')
    for side,words,iv,iw in [(1,up,h>>24&63,h>>30&63),(-1,dn,h>>44&63,h>>50&63)]:
        x,y=10000000*side,0
        z=20000000000000000
        for w in words+[None]:
            if w is None:r,s,i,j=-10000000*side,0,iv,iw
            else:r,s,i,j=(w&67108863)-33554432,(w>>26&67108863)-33554432,w>>52&63,w>>58&63
            if x*s-y*r<=0:
                cons(0,0,0);break
            z0,z1=pick(A,(x,y),(r,s),i)
            z2,z3=pick(B,(-x,-y),(-r,-s),j)
            cons(x,y,min(z0+z2,z))
            x,y,z=r,s,z1+z3
            if w is None:cons(x,y,z)
    return ''.join(out)+'.nil'+')'*len(out)
