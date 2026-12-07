import math,json
from pathlib import Path
import cache as baseline
import small as geometry

def construct(n):
 if n<12:return baseline.construct(n)
 d=baseline.construct(n);m=n//4;state=json.loads(json.dumps(d['initial']));ops=[]
 def add(o):
  p=state[o['id']]
  if o['type']=='translate':p['x']+=o['dx'];p['y']+=o['dy']
  else:
   a=o['angle'];c,s=math.cos(a),math.sin(a);x,y=p['x']-o['cx'],p['y']-o['cy'];p.update(x=o['cx']+c*x-s*y,y=o['cy']+s*x+c*y,a=p['a']+a)
  if o.get('remove'):del state[o['id']]
  ops.append(o)
 for o in d['operations']:
  add(o)
  if set(state)=={f'R{i}' for i in range(m)}:break
 prefix=len(ops);H=n-m;alpha=math.asin(.75);cot=math.sqrt(7)/3
 def move(i,dx,dy,phase,remove=False):
  o=dict(type='translate',id=f'R{i}',dx=dx,dy=dy,phase=phase)
  if remove:o['remove']=True
  if abs(dx)+abs(dy)>1e-12:add(o)
 def rotate(i,pivot,a,phase,exact):add(dict(type='rotate',id=f'R{i}',cx=pivot[0],cy=pivot[1],angle=a,degreesExact=exact,phase=phase))
 P=[];Q=[]
 for i in range(m):
  L=state[f'R{i}']['w'];top=H if i==0 else H+i+1
  P.append((L,top));Q.append((n-1 if i==0 else n-i-(i+1)*cot,n))
  p=state[f'R{i}'];move(i,L/2-p['x'],top-.5-p['y'],'两轮大转角：水平准备')
 for i in range(m):rotate(i,P[i],alpha,'第一轮：逐根旋转约48.59°','asin(3/4) × 180/π')
 for i in range(m-1,-1,-1):move(i,Q[i][0]-P[i][0],Q[i][1]-P[i][1],'沿法向依次让位，顶端对齐')
 for i in range(m):
  rotate(i,Q[i],math.pi/2-alpha,'第二轮：转为竖直后直接退出','90 − asin(3/4) × 180/π')
  move(i,n-2-Q[i][0],0,'第二轮：转为竖直后直接退出')
  move(i,0,-n,'第二轮：转为竖直后直接退出',True)
 assert not state
 for j,o in enumerate(ops):o['step']=j+1
 d.update(operations=ops,tail_m=m,tail_steps=len(ops)-prefix,alpha=alpha,prefix_steps=prefix,strategy='two_large_rotations')
 assert d['tail_steps']==6*m,(n,d['tail_steps'],m)
 return d
