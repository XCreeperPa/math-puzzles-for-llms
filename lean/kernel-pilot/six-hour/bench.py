"""Extract a small deterministic set of complete subtrees, preserving original indices."""
from stream import P, chunks, walk
from decode import dom, matrix
from pathlib import Path
import re, sys, collections

SHAPE=[0,1,2,3,4,4,5]
PAIRS=[(i,j) for i in range(6) for j in range(6) if i!=j or i==4]
HEADER="""set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open Seven
"""

def sample(lev,name,count,low,high):
    head,words=next(chunks(P/f'L{lev}_U_{name}.lean'))
    sym,u,masks,*_=head.split()
    u=int(u)
    tree=list(walk(iter(words),u))
    hits=[]
    def measure(b,path):
        n,steps=len(b),0
        for i,(*_,s) in enumerate(b):
            if s is not None:
                size,ns=measure(s,path+(i,))
                n+=size
                steps+=ns+1
        if low<=n<=high and path: hits.append((path,n,steps/n))
        return n,steps
    measure(tree,())
    assert len(hits)>=count
    chosen=[hits[(2*j+1)*len(hits)//(2*count)] for j in range(count)]
    chosen.append(max((t for t in hits if not any(t[0][:len(q)]==q or q[:len(t[0])]==t[0] for q,_,_ in chosen)),key=lambda t:t[2]))
    for path,n,_ in chosen:
        a,b=u,tree; trace=[]
        for i in path:
            c,t,_,m,v,sub=b[i]
            trace.append((a,c,t,m));a,b=v,sub
        yield name,path,n,sym,masks[1:-1].split(','),trace,a,b

def pack(b,cnt):
    prev=-1
    for c,t,h,m,v,sub in b:
        if c!=prev:
            if c<8192:yield c*8+3
            else:yield 7;yield c
            prev=c
        if sub is not None:
            cnt['step']+=1
            cnt['cuts']+=m.bit_count()
            yield m*256+t*8+6
            yield v*8+(2 if sub else 1)
            if sub:yield from pack(sub,cnt)
        elif t==h:
            cnt['single']+=1
            yield v*256+t*8+4
        else:
            cnt['range']+=1
            yield v*8192+h*256+t*8+5
    yield 0

def trie(rows,depth):
    if not rows:return bytes(4)
    if depth==0:
        assert list(rows)==[0]
        n=(rows[0].bit_length()+7)//8
        return n.to_bytes(4,'little')+rows[0].to_bytes(n,'little')
    bins=[{} for _ in range(16)]
    for i,r in rows.items(): bins[i%16][i//16]=r
    return b'\xff'*4+b''.join(trie(b,depth-1) for b in bins)

def emit(lev,count=2,low=1300,high=2100):
    names=[['T_3','C_4'],['A_4','E_17']][lev]
    tests=[t for name in names for t in sample(lev,name,count,low,high)]
    raw=(P/f'L{lev}_Dom.lean').read_text(encoding='utf8')
    masks={k:int(x,16) for k,x in re.findall(r'def ((?:all|keep|dead)[AEDCTB]) : Nat := (0x\w+)',raw)}
    cols=[[c[-2:] for a,c in dom(lev,k)[1]] for k in range(6)]
    need=collections.defaultdict(set)
    def touch(u,c,m):
        for v,k in enumerate(SHAPE):
            if m>>v&1 and u!=v: need[SHAPE[u],k].add(c)
    def mark(u,b):
        for c,t,h,m,v,sub in b:
            touch(u,c,m)
            if sub: mark(v,sub)
    for *_,trace,u,b in tests:
        for a,c,t,m in trace: touch(a,c,m)
        mark(u,b)
    table={}
    for k,ids in need.items():
        if (P/f'L{lev}_M_{k[0]}_{k[1]}.lean').exists():
            rows=matrix(lev,*k)
            table[k]={i:rows[i] for i in ids if i in rows}
    # Simulate just the requested paths and subtrees. Keep every bit they consume.
    reduced=collections.defaultdict(dict)
    def narrow(state,a,c,t,h,m,sym,leaf):
        ix=cols[SHAPE[a]][c][1]+t
        out=state.copy()
        for v,k in enumerate(SHAPE):
            if v==a or not m>>v&1:continue
            key=SHAPE[a],k
            cur=state[v]
            if sym=='true' and {v,a}=={4,5} and t==h:
                cur=cur>>ix<<ix if a==4 else cur&((1<<(ix+1))-1)
            row=table.get(key,{}).get(c,0)
            bits=((cur>>t)|(cur>>h))&row
            if leaf:assert (bits<<t)&(bits<<h)&cur==cur
            if bits: reduced[key][c]=reduced[key].get(c,0)|bits
            out[v]=cur&~(bits<<t)
        return out
    def replay(state,u,b,sym):
        for c,t,h,m,v,sub in b:
            q=narrow(state,u,c,t,h,m,sym,sub is None)
            if sub:replay(q,v,sub,sym)
    inputs=[]
    for _,_,_,sym,keys,trace,u,b in tests:
        state=[masks[k] for k in keys]
        for a,c,t,m in trace:
            parent=state
            state=narrow(state,a,c,t,t,m,sym,False)
        inputs.append((parent,state))
        replay(state,u,b,sym)
    print('bits',sum(x.bit_count() for r in table.values() for x in r.values()),'used',sum(x.bit_count() for r in reduced.values() for x in r.values()))
    table=reduced
    prefix=f'CutTrial{lev}'
    with open(prefix+'.lean','w',encoding='utf8') as out:
        print('import RowInput\n'+HEADER+'namespace '+prefix,file=out)
        fields=[]
        def field(n,k,d):
            fields.append(n)
            depth=4 if n.startswith("bl") else max(1,((len(cols[k])-1).bit_length()+3)//4)
            path=Path(prefix+n+'.bin')
            path.write_bytes(trie(d,depth))
            print(f'def {n} : T16 Nat := readRows% "{path}"',file=out)
        for k,cs in enumerate(cols):field(f'bl{k}',k,{i:b*64+l for i,(l,b) in enumerate(cs)})
        for i,j in PAIRS:field(f'm{i}{j}',i,table.get((i,j),{}))
        print('def lm : LevelMats := ⟨'+','.join(fields)+'⟩\nend '+prefix+'\nend',file=out)
    print(prefix,sum(p.stat().st_size for p in Path('.').glob(prefix+'*.bin')),'bytes',sum(map(len,table.values())),'rows',flush=True)
    for z,(name,path,n,sym,keys,trace,u,b) in enumerate(tests):
        parent,state=inputs[z]
        a,c,t,m=trace[-1]
        bit=1<<(cols[SHAPE[a]][c][1]+t)
        cov=0
        for ci,lo,hi,*_ in b:cov|=((1<<(hi-lo+1))-1)<<(cols[SHAPE[u]][ci][1]+lo)
        assert state[u]&cov==state[u] and state[u]
        cnt=collections.Counter()
        code=list(pack(b,cnt))
        data=[hex(sum(w<<(16*i) for i,w in enumerate(code[j:j+32]))) for j in range(0,len(code),32)]
        mod=prefix+'X'+str(z)
        print(mod,name,path,n,len(code),dict(cnt),flush=True)
        with open(mod+'.lean','w',encoding='utf8') as out:
            print(f'import {prefix}\n'+HEADER+f'namespace {mod}\nopen {prefix}',file=out)
            print('def parent : State7 := ⟨'+','.join(map(hex,parent))+'⟩',file=out)
            print('def s : State7 := ⟨'+','.join(map(hex,state))+'⟩',file=out)
            print('def bc : List Nat := ['+','.join(data)+']',file=out)
            print('def cov : Nat := '+hex(cov),file=out)
            print(f'theorem pass : checkBranchChunk lm {sym} {u} s {len(code)+1} bc cov = true := by decide +kernel',file=out)
            print(f'theorem closed : BranchChunksOk lm {sym} {u} s cov ∧ Nat.land (s.get {u}) cov = s.get {u} :=\n  ⟨.single _ bc cov pass, by decide +kernel⟩\n',file=out)
            print(f'def bit : Nat := {hex(bit)}\ntheorem linked : BranchChunksOk lm {sym} {a} parent bit :=\n  .step {c} {t} {m} {u} s cov bit (by decide +kernel) closed.1\n#print axioms linked\nend '+mod+'\nend',file=out)
if __name__=='__main__':emit(int(sys.argv[1]))
