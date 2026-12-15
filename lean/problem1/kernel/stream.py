import re,sys,os,pathlib,collections,time
P=pathlib.Path(os.environ['CERTROOT'])
def chunks(f):
    for part in f.read_text(encoding='utf8').split('private def uSubBC_')[1:]:
        x,y=part.split('checkBranchChunk lm ',1)
        a=memoryview(b''.join(int(n,16).to_bytes(64,'little') for n in re.findall(r'0x[0-9a-f]+|(?<=[\[,])0(?=[,\]])',x))).cast('H')
        yield y.split(' = true')[0],a
def walk(it,u):
    col=None
    while True:
        w=next(it,0)
        op=w&7
        if not op: return
        if op==3: col=w>>3; continue
        if op==7: col=next(it); continue
        t=w>>3&31
        assert col!=None and op>=4
        if op==6:
            h=next(it); v=h>>3&7
            assert h&7 in (1,2)
            yield col,t,t,w>>8&127,v,list(walk(it,v)) if h&7==2 else []
        else:
            v=w>>(8 if op==4 else 13)&7
            yield col,t,(w>>8&31 if op==5 else t),1<<v,v,None
