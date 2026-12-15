from pathlib import Path
from decode import dom, matrix, decode, P
from stream import chunks, walk
import re, collections, json, sys
D='AEDCTB'
SH=[0,1,2,3,4,4,5]
HEADER="""set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable section
open Seven Seven.Pilot
"""
def read(name):return (P/(name+'.lean')).read_text(encoding='utf8')
def save(name,src):
    Path(name+'.lean').write_text(src,encoding='utf8')
def write(name,imports,ns,code):
    save(name,''.join(f'import {i}\n' for i in dict.fromkeys(imports))+HEADER+f'namespace {ns}\n'+code+f'\nend {ns}\nend\n')
def binary(x):
    n=(x.bit_length()+7)//8
    return n.to_bytes(4,'little')+x.to_bytes(n,'little')
def trie(rows,depth=4):
    if not rows:return bytes(4)
    if depth==0:
        assert list(rows)==[0]
        return binary(rows[0])
    bins=[{} for _ in range(16)]
    for i,r in rows.items():bins[i%16][i//16]=r
    return b'\xff'*4+b''.join(trie(b,depth-1) for b in bins)
def tree(name,rows):
    Path(name+'.bin').write_bytes(trie(rows))
    return f'readRows% "{name}.bin"'
def lit(name,x):
    if x.bit_length()<=2048:return hex(x)
    Path(name+'.bin').write_bytes(binary(x))
    return f'((readRows% "{name}.bin" : T16 Nat).get 0)'
def proof(goal):return goal+' = true := by decide +kernel\n'
def level(l):
    name=f'L{l}'
    data=read(name+'_Dom')
    step,pad=map(int,re.findall(r'def (?:step|pad) : \w+ := (\d+)',data))
    masks={k:int(x,16) for k,x in re.findall(r'def ((?:all|keep|dead)[AEDCTBFG]) : Nat := (0x\w+|0)',data)}
    raw=[dom(l,k) for k in range(6)]
    for k,(groups,cs) in enumerate(raw):
        prev=0
        for a,c in cs:
            assert prev+pad<=c[-1] and c[-2]<=pad+1
            prev=c[-1]+c[-2]
        assert masks['all'+D[k]]==sum(((1<<c[-2])-1)<<c[-1] for a,c in cs)
    return name,data,step,pad,masks,raw

def domains(l):
    L,data,step,pad,masks,raw=level(l)
    write(L+'Base',['Rows','RowInput'],L,f'def step : Nat := {step}\ndef pad : Nat := {pad}\n')
    for k,x in enumerate(D):
        groups,cs=raw[k]
        code=data[data.index('def gs'+x+' '):data.index('def blTree'+x+' ')]
        code=re.sub(r'^(  ⟨⟨\d+,(?:true|false),\d+,\d+⟩,\d+,\d+,\d+,)\[',r'\1[],[',code,flags=re.M)
        code+=f'def blTree{x} : T16 Nat := '+tree(L+'bl'+x,{i:c[-1]*64+c[-2] for i,(_,c) in enumerate(cs)})+'\n'
        for m in [x]+(['F','G'] if l==10 and x=='T' else []):
            for pref in (['all'] if m==x else [])+['keep','dead']:
                n=pref+m
                code+=f'def {n} : Nat := '+lit(L+n,masks[n])+'\n'
            code+=proof(f'theorem part{m} : Nat.beq (Nat.lor keep{m} dead{m}) '+('all'+x if m==x else 'keepT'))
        code+=proof(f'theorem wf{x} : gaps pad cols{x} 0')
        code+=proof(f'theorem colTreeOk{x} : checkColTree colTree{x} cols{x} 0')
        code+=proof(f'theorem blTreeOk{x} : checkBLTree blTree{x} cols{x} 0')
        code+=proof(f'theorem blZero{x} : checkTreeZeroOutside 65536 ((1 <<< cols{x}.length) - 1) blTree{x} 0 1')
        code+=proof(f'theorem allEq{x} : Nat.beq (allBitsCols cols{x} 0) all{x}')
        code+=f'theorem len{x} : cols{x}.length = {len(cs)} := by decide +kernel\n'
        if not l:code+=proof(f'theorem init{x} : firstCover .{x.lower()} step gs{x}')
        write(L+'Dom'+x,[L+'Base'],L,code)
def arc(x):
 q,f,i,d=x
 return f'⟨{q},{str(bool(f)).lower()},{i},{d}⟩'
def ray(r):
 h,u,d=r
 def steps(ws):
  return '['+','.join('('+f'⟨{(w&67108863)-33554432},{(w>>26&67108863)-33554432}⟩,{w>>52&63},{w>>58&63})' for w in ws)+']'
 return '⟨'+f'{steps(u)},{h>>24&63},{h>>30&63},{steps(d)},{h>>44&63},{h>>50&63}⟩'
def pairs(l):
    return sorted(tuple(map(int,f.stem.split('_')[2:4])) for f in P.glob(f'L{l}_M_*'))
def matrix_module(L,k,r,rows):
    mod=L+f'M{k}{r}'
    write(mod,[L+'Base'],L,f'def m{k}{r} : T16 Nat := '+tree(mod,{i:v for i,v in rows.items() if v}))
def lm(l):
    L=f'L{l}'
    body=read(L+'_LM').split('def lm')[1].split('end Seven')[0]
    write(L+'LM',[L+'Dom'+x for x in D]+[L+f'M{i}{j}' for i,j in pairs(l)],L,'def lm'+body)

def leanlist(es):
    def chunk(xs):return '['+','.join(xs)+']'
    if len(es)<=60:return chunk(es)
    return 'List.flatten '+chunk([chunk(es[i:i+60]) for i in range(0,len(es),60)])

def geometry(l,k,r,raw,pad,needs,limit=2200,cache=None):
    L=f'L{l}'; K=D[k]; R=D[r]
    A,cs=raw[k];B,ds=raw[r]
    masks={i:v for i,v in needs.items() if v}
    rows=[[] for _ in cs]; planes=[]
    for f in sorted(P.glob(f'{L}_G_{k}_{r}_*.lean')):
        for _,g,j,rc,edges,_ in decode(f):
            pi=len(planes)
            planes.append((g,j,rc))
            for i,t,lo,hi in edges:
                if i not in masks:continue
                di=B[j][1][t]; base=ds[di][1][-1]
                if not ((masks[i]>>(base+lo))&((1<<(hi-lo+1))-1)):continue
                assert -pad<=lo<=hi<ds[di][1][-2],(f,i,di,lo,hi)
                rows[i].append((di,lo,hi,pi))
    for i,row in enumerate(rows):
        row.sort()
        acc=0; prev=-1
        for di,lo,hi,_ in row:
            assert di>prev
            prev=di
            acc|=((1<<(hi-lo+1))-1)<<(ds[di][1][-1]+lo)
        assert masks.get(i,0)&~acc==0,(l,k,r,i)
    prefix=L+f'G{k}{r}N'
    if cache is None:cache=l<2
    locations={}
    if cache:
        from fast import lines as precalc
        ids=sorted({e[-1] for row in rows for e in row})
        for start in range(0,len(ids),50):
            name=L+f'P{k}{r}N{start}'
            decl=[]
            for pi in ids[start:start+50]:
                g,j,rc=planes[pi]
                a,b=A[g][0],B[j][0]
                v=f'plane{k}{r}x{pi}'
                locations[pi]=(name,v)
                decl.append(f'def {v} : Plane := cachedPlane .{K.lower()} .{R.lower()} {arc(a)} {arc(b)} {ray(rc)} {precalc(k,r,a,b,rc)} (by decide +kernel)')
            write(name,['Planes'],L,'\n'.join(decl))
    parts=[]; start=0
    while start<len(rows):
        stop=start; n=0; used=set()
        while stop<len(rows):
            extra={e[-1] for e in rows[stop]}
            if stop>start and (n+len(rows[stop])>limit or len(used|extra)>(320 if cache else 48) or stop-start>=800):break
            used.update(extra)
            n+=len(rows[stop]);stop+=1
        name=prefix+str(start)
        lines=[f'namespace {name}']
        for pi in ([] if cache else sorted(used)):
            g,j,rc=planes[pi]
            lines.append(f'def p{pi} : Plane := makePlane {arc(A[g][0])} {arc(B[j][0])} {ray(rc)}')
        def key(pi):return locations[pi][1] if cache else f'p{pi}'
        out=[]
        for i in range(start,stop):
            es=leanlist([f'⟨{di},{lo+32},{hi+32},{key(pi)}⟩' for di,lo,hi,pi in rows[i]])
            lines.append(f'def row{i} : List Entry := {es}')
            out.append(f'row{i}')
        lines.append('def records : List (List Entry) := '+leanlist(out))
        check=f'checkRows .{K.lower()} .{R.lower()} step pad {len(ds)} colTree{K} colTree{R} m{k}{r} {stop}'
        lines.append(f'theorem ok : ∃ rs, {check} rs {start} = true := ⟨records, by decide +kernel⟩')
        lines.append(f'end {name}')
        write(name,[L+'Dom'+K,L+'Dom'+R,L+f'M{k}{r}']+sorted({locations[pi][0] for pi in used if cache}),L,'\n'.join(lines))
        parts.append((name,start,stop,n))
        start=stop
    return parts

def join(terms,op):
    if len(terms)==1:return terms[0]
    a=len(terms)//2
    return f'({op} {join(terms[:a],op)} {join(terms[a:],op)})'

def bind(l,k,r,parts):
    L=f'L{l}'; K=D[k]; R=D[r]
    typ=f'Span .{K.lower()} .{R.lower()} step cols{K} cols{R} m{k}{r}'
    lines=[]
    for name,a,b,n in parts:
        lines.append(f"""private theorem s{k}{r}x{a} : {typ} {a} {b} := by
  obtain ⟨rs,ok⟩ := {name}.ok
  apply spanSound (rs := rs) wf{K} wf{R} colTreeOk{K} colTreeOk{R}
  rw [len{R}]
  exact ok""")
    merged=join([f's{k}{r}x{a}' for _,a,_,_ in parts],'joinSpan')
    lines.append(f"""theorem killOk_{k}_{r} : ∀ i (hi : i < cols{K}.length),
    ColKillConvex .{K.lower()} .{R.lower()} step cols{K}[i] cols{R} (m{k}{r}.get i) :=
  fullSpan {merged} len{K}""")
    return '\n'.join(lines)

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

def branch_modules(l,raw,limit=3100):
    """Split an oversized STEP at a subtree boundary. Only the kernel justifies joins."""
    L=f'L{l}'
    base=[[c[-1] for _,c in cs] for gs,cs in raw]
    roots=[];files=[]
    def count(b):
        return len(b)+sum(count(s) for *_,s in b if s)
    for var in ('EADCTB'+('FG' if l==10 else '')):
        pieces=[];uid=0;roots=[];start_file=len(files);signature=None
        for f in sorted(P.glob(f'{L}_U_{var}_*.lean')):
            if f.stem.endswith('Union'):continue
            for header,words in chunks(f):
                sym,pivot,keys,*_=header.split()
                state=keys
                if signature is None:signature=(sym,pivot,keys)
                assert signature==(sym,pivot,keys)
                it=iter(words)
                root=list(walk(it,int(pivot)))
                assert not any(it)
                def emit(u,st,b):
                    nonlocal uid
                    terms=[];part=[];weight=0
                    def flush():
                        nonlocal uid,part,weight
                        if not part:return
                        name=L+f'U{var}N{uid}';uid+=1
                        cov=0
                        for c,t,h,*_ in part:cov|=((1<<(h-t+1))-1)<<(base[SH[u]][c]+t)
                        code=list(pack(part,collections.Counter()))
                        data=leanlist([hex(sum(w<<(16*i) for i,w in enumerate(code[j:j+32]))) for j in range(0,len(code),32)])
                        n=len(code)+1
                        body=f"""namespace {name}
def s : State7 := {st}
def cov : Nat := {lit(name+'Cov',cov)}
private def bc : List Nat := {data}
private theorem pass : checkBranchChunk lm {sym} {u} s {n} bc cov = true := by decide +kernel
theorem ok : BranchChunksOk lm {sym} {u} s cov := .single _ bc cov pass
end {name}"""
                        write(name,[L+'LM'],L,body)
                        files.append(name)
                        terms.append((name+'.ok',name+'.cov'))
                        part=[];weight=0
                    for item in b:
                        c,t,h,m,v,sub=item
                        w=1+(count(sub) if sub else 0)
                        if weight+w>limit:flush()
                        if w<=limit:
                            part.append(item);weight+=w
                        else:
                            ix=base[SH[u]][c]+t
                            child=f'(narrowStateKill lm {sym} {u} {c} {ix} {t} {m} {st})'
                            arg,cv=emit(v,child,sub)
                            n=L+f'Join{var}N{uid}';uid+=1
                            bit=f'(Nat.shiftLeft 1 {ix})'
                            roots.append(f"""theorem {n} : BranchChunksOk lm {sym} {u} {st} {bit} :=
  .step {c} {t} {m} {v} {child} {cv} {bit} (by decide +kernel) {arg}""")
                            terms.append((n,bit))
                    flush()
                    return join([x for x,_ in terms],'combineBC'),join([x for _,x in terms],'Nat.lor')
                pieces.append(emit(int(pivot),state,root))
        assert pieces
        cv=join([x for _,x in pieces],'Nat.lor')
        val=join([x for x,_ in pieces],'combineBC')
        roots.append(f'def uCovAll_{var} : Nat := '+cv)
        roots.append(proof(f'theorem uCovFull_{var} : Nat.beq (Nat.land (({state} : State7).get {pivot}) uCovAll_{var}) (({state} : State7).get {pivot})'))
        roots.append(f'theorem unsat_{var} : BranchChunksOk lm {sym} {pivot} {state} uCovAll_{var} := {val}')
        write(L+'Root'+var,files[start_file:],L,'\n'.join(roots))
    write(L+'Roots',[L+'Root'+v for v in 'EADCTB'+('FG' if l==10 else '')],L,'')
    return files

def prove_level(l):
    L=f'L{l}'
    template=read(L+'_Proof')
    src=template[template.index('def colsVec'):template.index('theorem killOk_')]+template[template.index('theorem lmValid'):].split('end Seven')[0]
    src=src.replace('colsDisjoint_of_groupsWf','disjoint')
    src=re.sub(r'lenLt64_of_groupsWf \(by decide\) (wf\w)',r'short \1 (by decide)',src)
    src=src.replace('exfalso; rcases hne with h | h <;> exact absurd rfl h','exfalso; omega')
    src=re.sub(r'simpa \[LevelMats.getBL, lm, varShape, colsVec\] using checkBLTree_eq (blTreeOk.) i hi',r'exact blRead \1 i hi',src)
    src=re.sub(r'  exact \(.*branchChunksOk_sound.*',lambda m:'  exact branchChunksOk_sound lmValid unsat_'+re.search('unsatOk_(.)',m[0])[1]+' hq',src)
    src=src.replace('  apply refute_by_chunks','  refine refute_by_chunks').replace('_ hvc\n  intro Q','?_ hvc\n  intro Q')
    imports=[L+'Stage',L+'Geo',L+'Roots']
    if l==10:
        final=read(L+'_Final')
        write(L+'Near',[L+'LM'],L,final[final.index('theorem finalNearOk'):].split('end Seven')[0])
        imports.append(L+'Near')
        src=src.split("theorem level10_final")[0]
        src+="""
theorem conclude {P : Config} (h : stage.leave P) :
    (∃ two, Near P two) ∨ (∃ two, Near (P ∘ swapFG) two) := by
  obtain ⟨x,hk⟩ := h
  exact terminal (P := P) (x := x) partF partG refute_F refute_G
    finalNearOk killOk_0_3 killOk_0_4 hk
"""
    src+="""
theorem retained : ∀ P, Good P → stage.enter P → stage.leave P := by
  rintro P _ ⟨x,h⟩
  exact ⟨x,level_keep h⟩
#print axioms retained
"""
    write(L+'Proof',imports,L,src)
def stage(l):
    L=f'L{l}'
    code="""def stage : Layer :=
  ⟨step,colVec colsA colsE colsD colsC colsT colsB,
   ⟨allA,allE,allD,allC,allT,allT,allB⟩,
   ⟨keepA,keepE,keepD,keepC,keepT,keepT,keepB⟩⟩
"""
    if not l:
        code+="""
theorem seed : Reached stage := by
  intro P h
  exact initialStage (step := step) h (by decide) initA initE initD initC initT initB
    allEqA allEqE allEqD allEqC allEqT allEqB
#print axioms seed
"""
    write(L+'Stage',['Ends']+[L+'Dom'+x for x in D],L,code)

def ref_modules(l,size=110):
    L=f'L{l}'; prev=f'L{l-1}'
    _,_,_,_,ms,raw=level(l-1)
    ref=read(L+'_Ref')
    imports=[L+'Stage',prev+'Stage']
    lines=[]
    for k,x in enumerate(D):
        body=ref[ref.index('def refCerts'+x+' '):].split('theorem refine')[0]
        certs=re.findall(r'⟨-?\d+,-?\d+,\[[^\]]*\]⟩',body)
        cols=raw[k][1];n=len(cols)
        keep=ms['keep'+x]
        assert len(certs)==keep.bit_count(),(l,x,len(certs),keep.bit_count())
        start=0;pos=0;pieces=[]
        while start<n:
            stop=start;end=pos
            while stop<n and end-pos<size and stop-start<450:
                length,base=cols[stop][1][-2:]
                end+=((keep>>base)&((1<<length)-1)).bit_count()
                stop+=1
            name=L+f'Ref{x}N{start}'
            imports.append(name)
            test=f'checkRefineCover .{x.lower()} true {prev}.step step {prev}.keep{x} (colSlice {prev}.colTree{x} ({stop}-{start}) {start}) cols{x}.length colTree{x}'
            write(name,[prev+'Dom'+x,L+'Dom'+x],L,
                f'namespace {name}\nprivate def cs : List CellRefineCert := {leanlist(certs[pos:end])}\n'
                f'theorem ok : ∃ rs, {test} rs = true := ⟨cs, by decide +kernel⟩\nend {name}')
            typ=f'.{x.lower()} {prev}.step step {prev}.keep{x} {prev}.cols{x} cols{x}'
            part=f'piece{x}N{start}'
            pieces.append(part)
            lines.append(f"""private theorem {part} : TransferPart {typ} {start} {stop} := by
  obtain ⟨cs,ok⟩ := {name}.ok
  exact transferPart (cs := cs) {prev}.colTreeOk{x} colTreeOk{x} ok""")
            start=stop;pos=end
        assert pos==len(certs)
        lines.append(f'theorem link{x} : Transfer {typ} := finishTransfer {join(pieces,"joinTransfer")} {prev}.len{x}')
    lines.append(f"""
theorem forward : ∀ P, Good P → {prev}.stage.leave P → stage.enter P := by
  rintro P h ⟨x,hx⟩
  exact refine_step (prevCV := {prev}.stage.cv) (nextCV := stage.cv) (x := x)
    h ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    linkA linkE linkD linkC linkT linkB allEqA allEqE allEqD allEqC allEqT allEqB hx
#print axioms forward
""")
    write(L+'Link',imports,L,'\n'.join(lines))
    return imports[2:]

def global_file():
    src=''.join(f'import L{i}Proof\n' for i in range(11))+''.join(f'import L{i}Link\n' for i in range(1,11))
    src+="""
namespace Seven
theorem global_cover {P : Config} (h : Good P) :
    (∃ two, Near P two) ∨ (∃ two, Near (P ∘ swapFG) two) := by
  have r0 := L0.seed
"""
    for i in range(1,11):
        src+=f'  have r{i} := advance r{i-1} L{i-1}.retained L{i}.forward\n'
    src+='  exact L10.conclude (L10.retained P h (r10 P h))\n#print axioms global_cover\nend Seven\n'
    save('Seven/Global',src)
def read_needed(l,k,r,n):
    with open(f'L{l}Need{k}{r}.dat','rb') as inp:
        out={}
        for i in range(n):
            size=inp.read(4)
            assert len(size)==4
            size=int.from_bytes(size,'little')
            if size:
                val=inp.read(size)
                assert len(val)==size
                out[i]=int.from_bytes(val,'little')
        assert not inp.read(1)
    return out

def generate(l,test=False):
    L,_,s,pad,masks,raw=level(l)
    domains(l);stage(l)
    if l:ref_modules(l)
    if test:
        domains(l-1);stage(l-1)
    imports=['Binding'];proofs=[]
    for k,r in pairs(l):
        m=read_needed(l,k,r,len(raw[k][1])) if l<2 else matrix(l,k,r)
        matrix_module(L,k,r,m)
        parts=geometry(l,k,r,raw,pad,m,cache=(l<2 or test))
        print(L,'pair',k,r,len(parts),'parts',sum(x[-1] for x in parts),'intervals',flush=True)
        deps=[x[0] for x in parts]
        # Limit the number of declarations elaborated in a single Mathlib process.
        if l<2:
            name=L+f'Bind{k}{r}'
            write(name,['Binding']+deps,L,bind(l,k,r,parts))
            imports.append(name)
        else:
            imports.extend(deps)
            proofs.append(bind(l,k,r,parts))
    write(L+'Geo',imports,L,'\n'.join(proofs))
    lm(l)
    branch_modules(l,raw,limit=1900 if test else 3100)
    prove_level(l)
    if test:
        save('Smoke',"""import L3Proof
import L3Link
open Seven
theorem tested : ∀ P, Good P → L2.stage.leave P → L3.stage.leave P :=
  fun P h h2 => L3.retained P h (L3.forward P h h2)
#print axioms tested
#print axioms Seven.terminal
#print axioms Seven.initialStage
""")
