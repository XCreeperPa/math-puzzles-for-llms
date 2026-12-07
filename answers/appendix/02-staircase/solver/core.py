import math,json
from pathlib import Path

PI=math.pi

def make(n,require=True):
 q=(n-2)//2;m=n-q
 poses={f'R{i}':dict(x=(n-1)/2 if i==0 else (n+i)/2,y=i+.5,w=n-1 if i==0 else n-i,h=1,a=0.) for i in range(n)}
 initial=json.loads(json.dumps(poses));ops=[]
 def move(i,dx,dy,phase,remove=False):
  if abs(dx)+abs(dy)<1e-11 and not remove:return
  key=f'R{i}';o=dict(type='translate',id=key,dx=dx,dy=dy,phase=phase);p=poses[key];p['x']+=dx;p['y']+=dy
  if remove:o['remove']=True;del poses[key]
  ops.append(o)
 def rotate(i,P,angle,phase,exact):
  key=f'R{i}';p=poses[key];x,y=p['x']-P[0],p['y']-P[1];c,s=math.cos(angle),math.sin(angle);p.update(x=P[0]+c*x-s*y,y=P[1]+s*x+c*y,a=p['a']+angle)
  ops.append(dict(type='rotate',id=key,cx=P[0],cy=P[1],angle=angle,degreesExact=exact,phase=phase))
 phase=f'第一批：反序缓存长度 1 至 {q}'
 move(n-1,q-n,0,phase)
 for k in range(2,q+1):
  i=n-k;j=q-k;h=n-k+1
  move(i,q-k/2-poses[f'R{i}']['x'],0,phase)
  rotate(i,(q,h),PI/4,phase,'45')
  d=k*(1-1/math.sqrt(2));move(i,-d,-d,phase)
  rotate(i,(j,n-2*k+1),PI/4,phase,'45');move(i,0,k-1,phase)
 phase='一次抬升，清空缓存；保持剩余条的高度'
 for i in range(m-1,-1,-1):move(i,1 if i==0 else 0,q,phase)
 for j,k in enumerate(range(q,0,-1)):
  i=n-k;move(i,-j,0,phase);move(i,0,-(n-k),phase);move(i,n-2,0,phase);move(i,0,-k,phase,True)
 prefix=len(ops);assert prefix==n+8*q-5
 P=[]
 for i in range(m):
  L=poses[f'R{i}']['w'];top=q if i==0 else q+i+1;P.append((L,top))
  p=poses[f'R{i}'];move(i,L/2-p['x'],top-.5-p['y'],'第一轮准备：靠左，最长两根留出额外一行')
 for i in range(m):rotate(i,P[i],math.radians(27),'第一轮：逐根旋转 0° → 27°','27')
 stages=[]
 for stage,(deg,end) in enumerate([(27,41.5),(41.5,53.5),(53.5,90)],2):
  a=math.radians(deg);b=math.radians(end);c=math.cos(a);s=math.sin(b)
  X0=n-1;Y0=(n-1)*s+1;Xlast=(n-m+1)*c+1
  targets=[(X0+(Xlast-X0)*i/(m-1),Y0+(n-Y0)*i/(m-1)) for i in range(m)]
  checks=[]
  for i,(x,y) in enumerate(targets):
   L=poses[f'R{i}']['w'];peak=min(b,max(a,math.atan(L)))
   checks.extend([x-L*math.cos(a),n-x-math.sin(b),y-L*math.sin(peak)-math.cos(peak),n-y])
  for i in range(m-1):
   dx=targets[i+1][0]-targets[i][0];dy=targets[i+1][1]-targets[i][1]
   for theta in [a,b]:checks.append(-math.sin(theta)*dx+math.cos(theta)*dy-1)
  if min(checks)<-1e-8:
   if require:raise ValueError((n,deg,min(checks)))
   return None
  phase=f'第 {stage} 轮准备：平行层逐根平移'
  shifts=[]
  for i in range(m):
   p=poses[f'R{i}'];L=p['w'];old=(p['x']+L/2*math.cos(a)-.5*math.sin(a),p['y']+L/2*math.sin(a)+.5*math.cos(a))
   dx,dy=targets[i][0]-old[0],targets[i][1]-old[1];shifts.append((dx,dy,-math.sin(a)*dx+math.cos(a)*dy))
  order=[i for i in range(m) if shifts[i][2]<=0]+[i for i in range(m-1,-1,-1) if shifts[i][2]>0]
  for i in order:move(i,shifts[i][0],shifts[i][1],phase)
  for i in range(m):rotate(i,targets[i],b-a,f'第 {stage} 轮：逐根旋转 {deg}° → {end}°',str(end-deg))
  stages.append(dict(start=deg,minimum_constraint=min(checks)))
 for col,i in enumerate(range(m-1,0,-1)):move(i,col+.5-poses[f'R{i}']['x'],0,'全部竖直，左侧排齐')
 for i in range(m):
  move(i,n-1.5-poses[f'R{i}']['x'],0,'依次通过出口')
  top=poses[f'R{i}']['y']+poses[f'R{i}']['w']/2;move(i,0,-top,'依次通过出口',True)
 assert not poses
 for j,o in enumerate(ops):o['step']=j+1
 return dict(n=n,q=q,m=m,initial=initial,operations=ops,stages=stages,prefix_steps=prefix,bound=12*n-3*q-6,epsilon=0,M=4)
