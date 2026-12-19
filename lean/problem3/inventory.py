"""Build a read-only, kernel-reducible table of search states."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
WORK = HERE/".lake"/"work"
BLOCK = 16
ROW = 128
HEAD = """set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace GridWalk.Distance
"""
END = "end GridWalk.Distance\n"


def combine(leaves):
    if len(leaves)==1:
        return leaves[0]
    if not leaves:
        return ".empty"
    return f"(.fork {combine(leaves[::2])} {combine(leaves[1::2])})"


def generate(b,stem,jobs):
    states=(WORK/(stem+".bin")).read_bytes()
    n=len(states)//ROW
    if n==0 or len(states)!=n*ROW:
        raise ValueError(stem)
    group=64 if stem=="East" else 8
    width=BLOCK*ROW
    step=width*group

    def gen(i):
        leaves = [f"(.leaf 0x{states[k:k+width][::-1].hex()})"
                  for k in range(i*width,len(states),step)]
        chunks=[]
        defs=["import Distance\n",HEAD]
        # Each low-bit subtree contains at most 32 large literals.
        count=1
        while count*32 < len(leaves):
            count*=2
        for j in range(count):
            label=f"{stem}Part{i}x{j}"
            defs.append(f"def {label} : Table := {combine(leaves[j::count])}\n")
            chunks.append(label)
        defs.append(f"def {stem}Part{i} : Table := {combine(chunks)}\n")
        b.build(f"{stem}Page{i}","".join(defs)+END)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(gen, range(group)):
            pass
    source = "".join(f"import {stem}Page{i}\n" for i in range(group)) + HEAD
    source += f"def {stem}Book : Table := {combine([f'{stem}Part{i}' for i in range(group)])}\n"
    source += f"def {stem}Count : Nat := {n}\n"
    b.build(stem+"Index",source+END)
    return n
