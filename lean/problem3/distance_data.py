"""Generate the untrusted distance labels. Lean checks all rows and all edges."""
from pathlib import Path
import numpy as np

SITES = [2, 3, 4, 5, 44, 52, 54] + [
    10*x+y for x in range(6,12) for y in range(8) if 10*x+y not in (82,83,85)]
SPECIAL = {2:[52,3,2], 3:[2,4,3,44], 4:[3,5,4], 5:[5,4,44],
           44:[54,3,5,44], 52:[62,2,52]}


def routes(v):
    return SPECIAL.get(v, [w for w in (v+10,v-1,v+1,v-10,v) if w in SITES])


def gate(v):
    return {52:1,44:2}.get(v,0)


def near(w):
    return abs(w//10-10) + min(abs(w%10-y) for y in (1,4,6))


def stride(v,w):
    if (v,w) == (52,62):
        return 64
    if (v,w) == (44,54):
        return 4
    if w>=60 and w not in (62,64):
        return {62:16,64:1}.get(v,0)
    return 0


def distances():
    d = np.full((128,64*256), 34, dtype=np.uint8)
    d[:,0] = 0
    keys = np.arange(64*256)
    rules = []
    for v in SITES:
        for w in routes(v):
            opened = gate(w) if v<10 else gate(v) if w<10 else 0
            clear = {101:1,104:2,106:4,5:32}.get(w,0) + 8*opened
            s = stride(v,w)
            pay = (keys & (3*s)) != 0
            idx = (keys & ~(256*clear))-pay*s
            deadline = (pay*near(w)).astype(np.uint8)
            rules.append((v,w,idx,deadline))
    for _ in range(34):
        for v,w,idx,deadline in rules:
            np.minimum(d[v], 1+np.maximum(d[w,idx],deadline), out=d[v])
    return d.reshape((128,64,256))


HEADER = "set_option maxHeartbeats 0\nset_option maxRecDepth 65536\nnamespace GridWalk.Distance\n"
END = "end GridWalk.Distance\n"


def table_source(data):
    lines = ["import Distance\n", HEADER]
    def tree(k,step):
        if step == 8192:
            if k%128 not in SITES:
                return ".empty"
            return "(.leaf 0x" + data[k%128,k//128,::-1].tobytes().hex() + ")"
        lo,hi = tree(k,2*step),tree(k+step,2*step)
        if lo == hi == ".empty":
            return ".empty"
        term = f"(.fork {lo} {hi})"
        if step == 128:
            lines.append(f"def site{k} : Table := {term}\n")
            return f"site{k}"
        return term
    result = tree(0,1)
    lines.append(f"def data : Table := {result}\n")
    lines.append("theorem base_ok : base data = true := by decide +kernel\n#print axioms base_ok\n")
    return "".join(lines)+END


def site_source(v, batch=4):
    lines = ["import Labels\n", HEADER]
    for lo in range(0,64,batch):
        lines.append(f"theorem part{v}_{lo} : group data {v} {lo} {batch} = true := by decide +kernel\n")
    lines.append(f"theorem bound{v} (m : Nat) (h : m < 64) : block data {v} m = true := by\n")
    for lo in range(0,64,batch):
        if lo+batch < 64:
            lines.append(f"  by_cases h{lo} : m < {lo+batch}\n  · ")
        else:
            lines.append("  ")
        lines.append(f"exact group_bound part{v}_{lo} m (by omega) (by omega)\n")
    lines.append(f"#print axioms bound{v}\n")
    return "".join(lines)+END


def summary_source():
    lines = [f"import Bounds{v}\n" for v in SITES]
    lines.append(HEADER + """theorem certified : Valid data := by
  refine ⟨base_ok, ?_⟩
  intro v h
  simp only [Gates.sites, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with """ + " | ".join(["rfl"]*len(SITES))+"\n")
    for v in SITES:
        lines.append(f"  · exact bound{v}\n")
    return "".join(lines)+"#print axioms certified\n"+END
