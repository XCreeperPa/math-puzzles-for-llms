from decode import *
import time
lev=int(sys.argv[1]);t0=time.time()
s=(P/f'L{lev}_Dom.lean').read_text(encoding='utf8')
masks={k:int(x,16) for k,x in re.findall(r'def ((?:all|keep|dead)[AEDCTB]) : Nat := (0x\w+)',s)}
raw=[dom(lev,k)[1] for k in range(6)]
shape=[0,1,2,3,4,4,5]
base=[[c[-1] for a,c in cs] for cs in raw]
length=[[c[-2] for a,c in cs] for cs in raw]
M={};need={}
for f in P.glob(f'L{lev}_M*'):
 i,j=map(int,f.stem.split('_')[2:4])
 M[i,j]=matrix(lev,i,j);need[i,j]=[0]*len(base[i])
print('matrix',lev,round(time.time()-t0,2),flush=True)
def branch(u,S):
 c=0;acc=0;k=shape[u]
 while True:
  w=next(it,0);op=w&7
  if not op:return acc
  if op==3:c=w>>3;continue
  if op==7:c=next(it);continue
  t=w>>3&31;ix=base[k][c]+t
  assert t<length[k][c]
  if op==6:
   Q=S.copy()
   for v in range(7):
    if u==v or not (w>>(8+v)&1):continue
    m=S[v];j=shape[v]
    if sym and u+v==9 and k==j==4:
     if u==4:m=m>>ix<<ix
     else:m&=(1<<(ix+1))-1
    r=M.get((k,j),{}).get(c,0)
    if r:
     gone=r&(m>>t)
     need[k,j][c]|=gone
     m^=gone<<t
    Q[v]=m
   h=next(it);v=h>>3&7
   if h&7==1:assert Q[v]==0
   else:
    assert h&7==2
    r=branch(v,Q)
    assert Q[v]&r==Q[v]
   acc|=1<<ix
  elif op in (4,5):
   v=w>>(8 if op==4 else 13)&7
   j=shape[v];m=S[v]
   assert u!=v
   if op==4 and sym and k==j==4:
    if u==4:m=m>>ix<<ix
    else:m&=(1<<(ix+1))-1
   hi=t if op==4 else w>>8&31
   assert t<=hi<length[k][c]
   if m:
    assert m>>(hi)<<hi==m
    need[k,j][c]|=(m>>t) if op==4 else ((m>>t)|(m>>hi))
   acc|=((1<<(hi-t+1))-1)<<ix
  else:raise ValueError(w)
for f in sorted(P.glob(f'L{lev}_U*')):
 txt=f.read_text(encoding='utf8')
 covs={k:int(x,16) for k,x in re.findall(r'def (u\w+) : Nat := (0x\w+|0)',txt)}
 for part in txt.split('private def uSubBC_')[1:]:
  x,y=part.split('checkBranchChunk lm ',1)
  sym=y.startswith('true')
  S=[masks[n] for n in y.split('⟨')[1].split('⟩')[0].split(',')]
  it=iter(memoryview(b''.join(int(n,16).to_bytes(64,'little') for n in re.findall(r'0x[0-9a-f]+|(?<=[\[,])0(?=[,\]])',x))).cast('H'))
  result=branch(int(y.split()[1]),S)
  assert result==covs[y.split(' = true')[0].split()[-1]]
  assert not any(it)
 print(f.stem,round(time.time()-t0,2),flush=True)
from generate import binary
for (i,j),rs in need.items():
    assert all(a&M[i,j].get(k,0)==a for k,a in enumerate(rs))
    with open(f"L{lev}Need{i}{j}.dat","wb") as out:
        for r in rs:out.write(binary(r))
