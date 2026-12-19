"""Turn ordered reference streams into independently checked shard theorems."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from inventory import HEAD, END, WORK
from pathlib import Path
import threading


def links(stem):
    raw = (WORK/(stem+".links")).read_bytes()
    off=0
    out=[]
    while off<len(raw):
        size=raw[off]
        if not 1<=size<=20 or off+1+3*size>len(raw):
            raise ValueError("invalid link data")
        out.append(int.from_bytes(raw[off+1:off+1+3*size],"little"))
        off+=1+3*size
    if len(out)*128!=(WORK/(stem+".bin")).stat().st_size:
        raise ValueError("index/link count mismatch")
    return out


def glue(lemmas):
    if len(lemmas)==1:
        return lemmas[0]
    middle=len(lemmas)//2
    return f"(Ledger.join {glue(lemmas[:middle])} {glue(lemmas[middle:])})"


def checker(stem):
    if stem=="East":
        return "(Ledger.eastCheck data EastBook EastCount)"
    return "(Ledger.exactCheck data EastBook EastCount ExactBook ExactCount)"


def shard(stem,start,rows,chunk):
    test = checker(stem)
    imports = "import Ledger\nimport Labels\nimport EastIndex\n"
    if stem=="Exact":
        imports += "import ExactIndex\nimport ExactCheck\n"
    label = f"valid{stem}{start}"
    lines=[imports, HEAD, f"namespace Checks{stem}{start}\n"]
    parts=[]
    for off in range(0,len(rows),chunk):
        items=rows[off:off+chunk]
        ident = start+off
        data = ",".join(map(hex,items))
        lines.append(f"def w{off} : List Nat := [{data}]\n")
        lines.append(f"theorem h{off} : Ledger.chunk {test} {ident} w{off} = true := by decide +kernel\n")
        parts.append(f"(Ledger.unpack h{off})")
    lines.append(f"theorem valid : Ledger.Covers {test} {start} {start+len(rows)} :=\n  {glue(parts)}\n")
    lines.append(f"end Checks{stem}{start}\n")
    lines.append(f"theorem {label} : Ledger.Covers {test} {start} {start+len(rows)} := Checks{stem}{start}.valid\n")
    lines.append(f"#print axioms {label}\n")
    return "".join(lines)+END


def merge(stem,step,n,lo,hi,span):
    imports,parts=[],[]
    for i in range(lo,hi,span):
        if span==1:
            imports.append(f"import {stem}Check{i*step}\n")
            parts.append(f"valid{stem}{i*step}")
        else:
            imports.append(f"import {stem}Range{i}\n")
            parts.append(f"range{stem}{i}")
    target = f"range{stem}{lo}" if span==1 else f"all{stem}"
    lines=imports+[HEAD, f"theorem {target} : Ledger.Covers {checker(stem)} {lo*step} {min(n,hi*step)} :=\n  ",
                   glue(parts),f"\n#print axioms {target}\n",END]
    return "".join(lines)


def prove(b,stem,jobs,step,chunk,stop=None):
    rows=links(stem)
    n=len(rows)
    count=(n+step-1)//step
    span=64
    def check(i):
        if b.stopped.is_set():
            return
        start=i*step
        name=f"{stem}Check{start}"
        src=shard(stem,start,rows[start:start+step],chunk)
        b.build(name,src,[f"GridWalk.Distance.valid{stem}{start}"])
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        todo=[pool.submit(check,i) for i in range(min(count,stop or count))]
        for f in as_completed(todo):
            f.result()
    if stop and stop<count:
        return
    for i in range(0,count,span):
        b.build(f"{stem}Range{i}",merge(stem,step,n,i,min(i+span,count),1),
                [f"GridWalk.Distance.range{stem}{i}"])
    b.build(f"{stem}Verified",merge(stem,step,n,0,count,span),
            [f"GridWalk.Distance.all{stem}"])
