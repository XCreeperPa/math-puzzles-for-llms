import itertools,json,math,pathlib
import numpy as np
from numba import njit
keys='CDBFG'
shapes=[[(0,0),(5,0),(5,2),(0,2)],[(0,0),(6,0),(2,3),(0,3)],[(0,0),(2,0),(2,2),(0,2)],[(0,0),(3,0),(0,4)],[(0,0),(4,0),(0,3)]]
N=np.array([len(p) for p in shapes])
@njit
def collide(a,n,b,m):
 for h in range(2):
  q,k=(a,n) if h==0 else (b,m)
  for i in range(k):
   dx,dy=q[(i+1)%k]-q[i]
   alo=ahi=a[0,0]*dy-a[0,1]*dx
   blo=bhi=b[0,0]*dy-b[0,1]*dx
   for j in range(1,n):
    x=a[j,0]*dy-a[j,1]*dx;alo=min(alo,x);ahi=max(ahi,x)
   for j in range(1,m):
    x=b[j,0]*dy-b[j,1]*dx;blo=min(blo,x);bhi=max(bhi,x)
   if ahi<=blo or bhi<=alo:return False
 return True
@njit
def circles(a,n,cx,cy):
 lo=0.;hi=0.
 for j in range(n):
  u,v=a[j];dx,dy=a[(j+1)%n]-a[j]
  cr=dx*(cy-v)-dy*(cx-u);lo=min(lo,cr);hi=max(hi,cr)
  t=max(0.,min(1.,((cx-u)*dx+(cy-v)*dy)/(dx*dx+dy*dy)))
  if (cx-u-t*dx)**2+(cy-v-t*dy)**2<100-1e-8:return True
 return lo==0 or hi==0
@njit
def masks(ps,ns,nlist):
 out=np.zeros((5,ps.shape[1],4),np.uint64)
 for i in range(5):
  for j in range(nlist[i]):
   p=ps[i,j]
   for x in range(15):
    for y in range(15):
     lo=0.;hi=0.
     for k in range(ns[i]):
      u,v=p[k];dx,dy=p[(k+1)%ns[i]]-p[k]
      cr=dx*(1.5+3*y-v)-dy*(1.5+3*x-u)
      lo=min(lo,cr);hi=max(hi,cr)
      if lo<0 and hi>0:break
     if lo*hi==0 and all_strict(p,ns[i],1.5+3*x,1.5+3*y):
      h=x+15*y;out[i,j,h//64]|=np.uint64(1)<<np.uint64(h%64)
 return out
@njit
def all_strict(p,n,x,y):
 for k in range(n):
  u,v=p[k];dx,dy=p[(k+1)%n]-p[k]
  if dx*(y-v)==dy*(x-u):return False
 return True
@njit
def dfs(ps,ms,ids,cnt,ans,bs,depth):
 if depth==5:return True
 ix=-1
 for i in range(5):
  if ans[i]<0 and (ix<0 or cnt[i]<cnt[ix]):ix=i
 for seq in range(cnt[ix]):
  j=ids[ix,seq]
  a=ps[ix,j];am=ms[ix,j];ab=bs[ix,j]
  nxt=np.empty_like(ids);nct=np.empty_like(cnt)
  empty=False
  for k in range(5):
   if k==ix or ans[k]>=0:continue
   nc=0
   for u in range(cnt[k]):
    l=ids[k,u];bm=ms[k,l]
    dis=False
    for h in range(4):
     if am[h]&bm[h]:dis=True;break
    if dis:continue
    bb=bs[k,l]
    if ab[1]>bb[0] and bb[1]>ab[0] and ab[3]>bb[2] and bb[3]>ab[2] and collide(a,N[ix],ps[k,l],N[k]):continue
    nxt[k,nc]=l;nc+=1
   if nc==0:empty=True;break
   nct[k]=nc
  if empty:continue
  ans[ix]=j
  if dfs(ps,ms,nxt,nct,ans,bs,depth+1):return True
  ans[ix]=-1
 return False
@njit
def solve(ps,ms,ns,nlist,bs,cx,cy):
 ids=np.empty(ps.shape[:2],np.int32); nc=np.zeros(5,np.int32)
 for i in range(5):
  for j in range(nlist[i]):
   if not circles(ps[i,j],ns[i],cx,cy):
    ids[i,nc[i]]=j;nc[i]+=1
 ans=np.full(5,-1,np.int32)
 ok=dfs(ps,ms,ids,nc,ans,bs,0)
 return ok,ans,nc
def placements(shape):
 seen=set()
 for c,s in [(5,0),(4,3),(3,4),(4,-3),(3,-4)]:
  for _ in range(4):
   for flip in [-1,1]:
    p=[(flip*x*c-y*s,flip*x*s+y*c) for x,y in shape]
    mx,my=map(min,zip(*p));p=tuple(sorted((x-mx,y-my) for x,y in p))
    if p in seen:continue
    seen.add(p)
    cx,cy=np.mean(p,axis=0);p=sorted(p,key=lambda q:math.atan2(q[1]-cy,q[0]-cx))
    w,h=map(max,zip(*p))
    for i in range(46-w):
     for j in range(46-h):
      if i+w<=25 and j+h<=25:continue
      if i<25 and j<25:
       q=np.array([(x+i,y+j) for x,y in p])
       if collide(q,len(q),np.array([[0,0],[25,0],[25,25],[0,25]]),4):continue
      yield [(x+i,y+j) for x,y in p],(i,i+w,j,j+h)
   c,s=-s,c
pools=[]
for shape in shapes:pools.append(list(placements(shape)))
nlist=np.array(list(map(len,pools)))
print('pools',nlist,flush=True)
ps=np.zeros((5,max(nlist),4,2),np.int32);bs=np.zeros((5,max(nlist),4),np.int32)
for i in range(5):
 for j,(p,b) in enumerate(pools[i]):ps[i,j,:N[i]]=p;bs[i,j]=b
ms=masks(ps,N,nlist)
centers=[(35,y) for y in range(10,36)]+[(x,y) for x in range(32,35) for y in range(25,x+1) if (x-25)**2+(y-25)**2>=100]
for x,y in centers:
 ok,ans,nc=solve(ps,ms,N,nlist,bs,x,y)
 print((x/5,y/5),ok,nc,flush=True)
 if ok:
  print({k:(ps[i,j,:N[i]]/5).tolist() for i,(k,j) in enumerate(zip(keys,ans))});break
