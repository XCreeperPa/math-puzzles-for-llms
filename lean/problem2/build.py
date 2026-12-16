"""Build both branches and the final theorems with Lean 4.36."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
OUT = HERE / ".lake"
EXPECTED = "[propext, Classical.choice, Quot.sound]"
os.chdir(HERE)
OUT.mkdir(exist_ok=True)
LEAN = subprocess.check_output(["elan", "which", "lean"], text=True).strip()


def compile_module(name, src, imports, audit=None):
    dest = OUT / (name + ".olean")
    start = perf_counter()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [OUT, *imports])))
    args = [LEAN, "-s", "65536", "-R", str(src.parent), "-o", str(dest), str(src)]
    result = subprocess.run(args, env=env, encoding="utf8", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(f"{name}: {perf_counter()-start:.2f}s", result.stdout.strip(), flush=True)
    audits = [audit] if isinstance(audit, str) else (audit or [])
    if result.returncode or any(f"'{thm}' depends on axioms: {EXPECTED}" not in result.stdout
                                for thm in audits):
        raise SystemExit(f"Failed validation: {name}")


def certificates():
    for n in range(3,43):
        subprocess.run([sys.executable, "samples.py", str(n)], check=True)
        compile_module(f"Test{n}", OUT/f"Test{n}.lean", [], f"checked{n}")


def proof(mathlib, large_only=False):
    paths = [mathlib/".lake/build/lib/lean"]
    paths.extend((mathlib/".lake/packages").glob("*/.lake/build/lib/lean"))
    if not large_only:
        compile_module("Problem2", HERE.parents[1]/"problems/lean/Problem2.lean", paths)
        for name in "Spin Bridge Single Slide Turn RoundGeom Sweep Batch Start Sound".split():
            compile_module(name, HERE/(name+".lean"), paths,
                           "Cert.check_sound" if name=="Sound" else None)
        compile_module("Small", HERE/"Small.lean", paths, "Staircase.small")
    for name in "Route Block Tilt Cache Lift Axis Angles Prepare Large".split():
        compile_module(name, HERE/(name+".lean"), paths,
                       "Staircase.large" if name == "Large" else None)
    compile_module("Complete", HERE/"Complete.lean", paths,
                   ["Staircase.problem2_basic", "Staircase.problem2_advanced"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mathlib", type=Path, default=Path.home()/".elan/mathlib4-stable")
    parser.add_argument("--stage", choices=["all","cases","proof","large"], default="all")
    opts = parser.parse_args()
    if opts.stage in ("all","cases"):
        compile_module("Cert", HERE/"Cert.lean", [])
        certificates()
    if opts.stage != "cases":
        proof(opts.mathlib.resolve(), opts.stage == "large")
