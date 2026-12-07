"""Exact rational interval certificate; only Python standard library required."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json

class I:
    def __init__(self,a,b=None): self.a=F(a);self.b=F(a if b is None else b)
    def __add__(self,o):
        o=o if isinstance(o,I) else I(o)
        return I(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self): return I(-self.b,-self.a)
    def __sub__(self,o): return self+-o if isinstance(o,I) else self+I(-o)
    def __rsub__(self,o): return I(o)+-self
    def __mul__(self,o):
        o=o if isinstance(o,I) else I(o)
        v=[self.a*o.a,self.a*o.b,self.b*o.a,self.b*o.b]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,o): return self*F(1,o)

def atan(q,N):
    terms=[F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(N+1)]
    a=sum(terms[:-1]);b=a+terms[-1]
    return I(min(a,b),max(a,b))

# Machin identity pi=16 atan(1/5)-4 atan(1/239), alternating remainders.
pi=16*atan(5,32)-4*atan(239,10)
def trig(deg,cos=False):
    if deg==0:return I(1 if cos else 0)
    if deg==90:return I(0 if cos else 1)
    x=pi*F(str(deg))/180
    # Taylor through degree 40/41. Lagrange remainder <= x^42/42!.
    result=I(0);power=I(1);x2=x*x
    if not cos:power=x
    for k in range(21):
        result+=power*F((-1)**k,factorial(2*k+(0 if cos else 1)))
        power=power*x2
    err=max(abs(x.a),abs(x.b))**42/F(factorial(42))
    return result+I(-err,err)

def certify():
    angles=[0,27,41.5,53.5,90]
    sn={a:trig(a) for a in angles};cs={a:trig(a,True) for a in angles}
    rows=[]
    for n in [34,43]:
        q=(n-2)//2;m=n-q
        checks={'first_bottom':q-(n-1)*sn[27]-cs[27],
                'first_pair_spacing':2*cs[27]-1,
                'left_wall':n*(1-cs[27])-1,
                'first_bottom_monotonic_increment':1-2*sn[27]}
        for a,b in zip(angles[1:-1],angles[2:]):
            A=(n-2-(n-m+1)*cs[a])/(m-1)
            B=(n-1)*(1-sn[b])/(m-1)
            checks[f'{a}-{b}:A']=A
            for t in [a,b]:checks[f'{a}-{b}:spacing@{t}']=A*sn[t]+B*cs[t]-1
        row={'n':n,'checks':{}}
        for name,v in checks.items():
            assert v.a>0,(n,name,float(v.a))
            # Round down to a compact exact rational bound.
            lower=F((v.a*10**12).__floor__(),10**12)
            assert lower>0
            row['checks'][name]={'lower_numerator':lower.numerator,'lower_denominator':lower.denominator,'decimal':float(lower)}
        rows.append(row)
    return {'angles':angles,'method':'Machin rational pi interval; rational Taylor intervals and Lagrange remainder; downward rounding','bases':rows}

if __name__=='__main__':
    result=certify()
    (Path(__file__).resolve().parent.parent/'certificate.json').write_text(json.dumps(result,indent=2),encoding='utf8')
    print(json.dumps(result,indent=2))
