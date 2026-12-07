import math, json, csv
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / 'outputs'
EPS = .01

def _construct(n, lower_cache):
    poses = {f'R{i}': {'x': (n-1)/2 if i == 0 else (n+i)/2, 'y': i+.5, 'w': n-1 if i == 0 else n-i, 'h': 1, 'a': 0} for i in range(n)}
    initial = json.loads(json.dumps(poses))
    ops = []
    def move(i, dx, dy, phase, remove=False):
        dx,dy=round(dx,12),round(dy,12)
        key=f'R{i}'; p=poses[key]
        if abs(dx)+abs(dy)<1e-12 and not remove: return
        op={'type':'translate','id':key,'dx':dx,'dy':dy,'phase':phase}
        if remove: op['remove']=True
        ops.append(op); p['x']+=dx; p['y']+=dy
        if remove: del poses[key]
    def rotate(i, x, y, a, phase, exact):
        key=f'R{i}'; p=poses[key]
        ops.append({'type':'rotate','id':key,'cx':x,'cy':y,'angle':a,'degreesExact':exact,'phase':phase})
        c,s=math.cos(a),math.sin(a); px,py=p['x']-x,p['y']-y
        p['x']=x+c*px-s*py; p['y']=y+s*px+c*py; p['a']+=a
    phase='移出长度 1 的正方形'
    move(n-1,-(n-1),0,phase)
    for i in range(n-2,0,-1): move(i,0,1,phase)
    move(0,1,1,phase)
    move(n-1,0,-(n-1),phase)
    move(n-1,n-2,0,phase)
    move(n-1,0,-1,phase,True)
    if n>4:
        for i in range(n-2): move(i,0,-1,phase)
    batches=[]
    p=2
    while p<=n-3:
        count=((n-2)//2-p+1) if lower_cache and p==2 else (0 if lower_cache else (n-2*p+2)//3)
        if count>=2:
            q=p+count-1
            phase=f'批量转向：长度 {p} 至 {q}'
            if lower_cache:
                phase=f'下方转向、反序缓存：长度 {p} 至 {q}'
                for k in range(p,q+1):
                    j=q-k; i=n-k
                    px=q; h=n-k+1
                    move(i,px-k/2-poses[f'R{i}']['x'],n-k+.5-poses[f'R{i}']['y'],phase)
                    rotate(i,px,h,math.pi/4,phase,'45')
                    travel=k*(1-1/math.sqrt(2))
                    move(i,-travel,-travel,phase)
                    rotate(i,j,n-2*k+1,math.pi/4,phase,'45')
                    move(i,0,k-1,phase)
            else:
                for j,k in enumerate(range(p,q+1)):
                    i=n-k
                    move(i,j+1+k/2-poses[f'R{i}']['x'],n-.5-poses[f'R{i}']['y'],phase)
                    rotate(i,j+1,n,-math.pi/2,phase,'-90')
            phase=f'一次抬升，移出长度 {p} 至 {q}'
            for i in range(n-q-1,-1,-1): move(i,0,q,phase)
            for j,k in enumerate(range(q,p-1,-1) if lower_cache else range(p,q+1)):
                i=n-k
                move(i,-j,0,phase)
                move(i,0,-(n-k),phase)
                move(i,n-2,0,phase)
                move(i,0,-k,phase,True)
            for i in range(n-q-1): move(i,0,-q,phase)
            batches.append([p,q])
            p=q+1
        else:
            k=p; i=n-k; phase=f'移出长度 {k} 的矩形'
            move(i,1+k/2-poses[f'R{i}']['x'],n-.5-poses[f'R{i}']['y'],phase)
            rotate(i,1,n,-math.pi/2,phase,'-90')
            for j in range(i-1,-1,-1): move(j,0,k,phase)
            move(i,0,-(n-k),phase)
            move(i,n-2,0,phase)
            move(i,0,-k,phase,True)
            if k<n-3:
                for j in range(i-1): move(j,0,-k,phase)
            p+=1
    m=2 if n==3 else 3
    if n == 3:
        gap=math.sqrt(5)-2
        ys=[-(1+gap)/2,(1+gap)/2]
    else:
        A=math.sqrt(2*n-1)/2
        B=math.sqrt(n-1)
        gap=(A+B-3)/2
        ys=[.5-A,(B-A)/2,B-.5]
    phase='扩大间隙并居中摆放'
    for i in range(m):
        move(i,n/2-poses[f'R{i}']['x'],n/2+ys[i]-poses[f'R{i}']['y'],phase)
    M=math.floor(math.pi/(4*math.asin(gap/n)))+1
    a=(n-1)/2
    t=gap/2 if n==3 else A-1
    while M>1:
        angle=math.pi/(2*(M-1))
        if a*math.sin(angle)+t*(1-math.cos(angle)) >= gap-1e-12:
            break
        M-=1
    phase='逐根转向，总计逆时针 90°' 
    for batch in range(M):
        for i in range(m): rotate(i,n/2,n/2,math.pi/(2*M),phase,f'90/{M}')
    for i in range(m):
        poses[f'R{i}']['x']=n/2-ys[i]
        poses[f'R{i}']['y']=n/2
        poses[f'R{i}']['a']=math.pi/2
    phase='将左侧竖直矩形靠左排齐'
    for col,i in enumerate(range(m-1,0,-1)):
        move(i,col+.5-poses[f'R{i}']['x'],0,phase)
    phase='依次通过出口移出'
    for i in range(m):
        move(i,n-1.5-poses[f'R{i}']['x'],0,phase)
        move(i,0,-(n/2+poses[f'R{i}']['w']/2),phase,True)
    for j,op in enumerate(ops,1): op['step']=j
    return {'n':n,'epsilon':gap,'M':M,'initial':initial,'operations':ops,'batches':batches,'strategy':'reverse' if lower_cache else 'original'}

def construct(n):
    forward=_construct(n,False)
    reverse=_construct(n,True)
    chosen=min([reverse,forward],key=lambda x:len(x['operations']))
    chosen['candidateCounts']={'original':len(forward['operations']),'reverse':len(reverse['operations'])}
    return chosen

def vertices(p):
    c,s=math.cos(p['a']),math.sin(p['a'])
    return [(p['x']+c*x-s*y,p['y']+s*x+c*y) for x,y in [(-p['w']/2,-.5),(p['w']/2,-.5),(p['w']/2,.5),(-p['w']/2,.5)]]

def overlap(a,b):
    for poly in (a,b):
        for j in range(2):
            dx=poly[j+1][0]-poly[j][0]; dy=poly[j+1][1]-poly[j][1]
            length=math.hypot(dx,dy); nx,ny=-dy/length,dx/length
            aa=[x*nx+y*ny for x,y in a]; bb=[x*nx+y*ny for x,y in b]
            if min(max(aa),max(bb))-max(min(aa),min(bb))<=1e-8: return False
    return True

def verify(data):
    n=data['n']; state=json.loads(json.dumps(data['initial'])); checks=0
    for op in data['operations']:
        key=op['id']; before=state[key].copy()
        samples=1000 if op['type']=='rotate' and abs(op['angle'])>.7 else 32
        for j in range(samples+1):
            t=j/samples; p=before.copy()
            if op['type']=='translate': p['x']+=t*op['dx']; p['y']+=t*op['dy']
            else:
                a=t*op['angle']; c,s=math.cos(a),math.sin(a)
                x,y=before['x']-op['cx'],before['y']-op['cy']
                p['x']=op['cx']+c*x-s*y; p['y']=op['cy']+s*x+c*y; p['a']+=a
            poly=vertices(p)
            assert all(-1e-8<=x<=n+1e-8 and y<=n+1e-8 for x,y in poly),(n,op,'wall',poly)
            if min(y for x,y in poly)<-1e-8:
                assert op.get('remove') and all(n-2-1e-8<=x<=n-1+1e-8 for x,y in poly),(n,op,'exit')
            for other,q in state.items():
                if other != key: assert not overlap(poly,vertices(q)),(n,op,other,t)
            checks+=1
        state[key]=p
        if op.get('remove'):
            assert max(y for x,y in vertices(p))<=1e-8
            del state[key]
    assert not state
    return checks

