from generate import build
import sys
from pathlib import Path

def literal(op):
    tag,*args = op.split()
    return "."+tag+" "+" ".join("("+v+")" if v.startswith("-") else v for v in args)

def sample(n):
    ops,steps = build(n)
    return f"""
def ops{n} : List Op := [
  """+",\n  ".join(map(literal,ops))+f"""]

theorem checked{n} : check {n} {steps} ops{n} = true := by decide +kernel
#print axioms checked{n}
"""

if __name__ == "__main__":
    if len(sys.argv) == 2:
        n = int(sys.argv[1])
        if not 3 <= n <= 42:
            raise ValueError("expected 3..42")
        Path(".lake").mkdir(exist_ok=True)
        Path(f".lake/Test{n}.lean").write_text(
            "import Cert\nopen Cert\nset_option maxHeartbeats 8000000\n"
            "set_option maxRecDepth 32000\n" + sample(n).replace(",\n  ", ", "),
            encoding="utf8")
        sys.exit()
    Path("Samples.lean").write_text("""import Cert
open Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
"""+"".join(map(sample,[3,4,5]))+"""
-- Same final pose and adjusted cost, but just one round instead of seven.
example : check 3 15 (ops3.set 8 (.s 1)) = false := by decide +kernel
example : check 3 27 (ops3.set 0 (.g 2 (-1) 2000000)) = false := by decide +kernel
""", encoding="utf8")
