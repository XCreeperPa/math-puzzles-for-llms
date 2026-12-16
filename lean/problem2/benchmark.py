"""Serial full kernel replay. Run in this directory on Windows with psutil."""
import csv
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter
import psutil
from generate import build

root = Path(__file__).resolve().parent
os.chdir(root)
lake = root / ".lake"
lake.mkdir(exist_ok=True)
lean = subprocess.check_output(["elan", "which", "lean"], text=True).strip()
env = dict(os.environ, LEAN_PATH=str(lake))
def measure(*args):
    start = perf_counter()
    with subprocess.Popen([lean, *args], env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as p:
        proc = psutil.Process(p.pid)
        peak = 0
        while True:
            try:
                info = proc.memory_info()
                peak = max(peak, info.peak_wset)
            except psutil.NoSuchProcess:
                pass
            try:
                out = p.communicate(timeout=0.05)[0].decode("utf8")
                break
            except subprocess.TimeoutExpired:
                continue
        elapsed = perf_counter()-start
        if p.returncode:
            raise RuntimeError(f"{args} failed ({p.returncode}): {out[:2000]}")
        return round(elapsed,3), round(peak/2**20,1), out

if __name__ == "__main__":
    print(subprocess.check_output([lean,"--version"],text=True).strip())
    print("Cert build",measure("-o",".lake/Cert.olean","Cert.lean")[:2])
    subprocess.run([sys.executable,"generate.py"],check=True)
    with open("timings.csv","w",newline="",encoding="utf8") as f:
        w = csv.writer(f)
        w.writerow(["case","moves","instructions","seconds","peak_working_set_MiB","result"])
        for i in range(3):
            sec,mem,out = measure("--run","Run.lean")
            assert "40 cases, 29056 moves" in out
            w.writerow([f"run{i+1}",29056,sum(len(build(n)[0]) for n in range(3,43)),sec,mem,"OK"])
            f.flush()
        for n in range(3,43):
            ops,cost = build(n)
            subprocess.run([sys.executable,"samples.py",str(n)], check=True)
            sec,mem,out = measure("-s","65536",f".lake/Test{n}.lean")
            (lake / f"Test{n}.log").write_text(out,encoding="utf8")
            if out.strip() != f"'checked{n}' depends on axioms: [propext, Classical.choice, Quot.sound]":
                raise RuntimeError(out[:2000])
            w.writerow([n,cost,len(ops),sec,mem,"OK"])
            f.flush()
            print(n,sec,mem,flush=True)
