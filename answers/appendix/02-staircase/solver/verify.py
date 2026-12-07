import math,json,numpy as np
from pathlib import Path
from core import make

def verify(d):
 n=d['n'];state=json.loads(json.dumps(d['initial']));checks=0
 for idx,o in enumerate(d['operations']):
  p=state[o['id']].copy();others=[q for k,q in state.items() if k!=o['id']]
  z=np.array([[q['x'],q['y'],q['w']/2,q['a']] for q in others]) if others else np.empty((0,4))
  ou=np.c_[np.cos(z[:,3]),np.sin(z[:,3])];ov=np.c_[-ou[:,1],ou[:,0]]
  samples=256 if o['type']=='rotate' and abs(o['angle'])>.7 else 64 if o['type']=='rotate' else 32
  for j in range(samples+1):
   t=j/samples;q=p.copy()
   if o['type']=='translate':q['x']+=t*o['dx'];q['y']+=t*o['dy']
   else:
    a=t*o['angle'];c,s=math.cos(a),math.sin(a);x,y=p['x']-o['cx'],p['y']-o['cy'];q.update(x=o['cx']+c*x-s*y,y=o['cy']+s*x+c*y,a=p['a']+a)
   a=q['a'];u=np.array([math.cos(a),math.sin(a)]);v=np.array([-u[1],u[0]]);h=q['w']/2
   hx=h*abs(u[0])+.5*abs(v[0]);hy=h*abs(u[1])+.5*abs(v[1]);xmin=q['x']-hx;xmax=q['x']+hx;ymin=q['y']-hy;ymax=q['y']+hy
   assert min(xmin,n-xmax,n-ymax)>=-1e-7,(n,idx,'wall',t)
   if ymin<-1e-7:assert o.get('remove') and xmin>=n-2-1e-7 and xmax<=n-1+1e-7,(n,idx,'exit',t)
   if len(z):
    dv=np.array([q['x'],q['y']])-z[:,:2];sep=np.zeros(len(z),bool)
    for axes in [np.broadcast_to(u,ou.shape),np.broadcast_to(v,ou.shape),ou,ov]:
     radii=h*np.abs(axes@u)+.5*np.abs(axes@v)+z[:,2]*np.abs(np.sum(axes*ou,axis=1))+.5*np.abs(np.sum(axes*ov,axis=1))
     sep|=np.abs(np.sum(dv*axes,axis=1))>=radii-1e-8
    assert sep.all(),(n,idx,o,'collision',t,np.flatnonzero(~sep).tolist())
   checks+=1
  state[o['id']]=q
  if o.get('remove'):
   assert ymax<=1e-7;del state[o['id']]
 assert not state
 return checks
