"""Check the completed proof and its cached audit without launching a build."""
import json
import re
import subprocess
from functools import cache
from pathlib import Path

from verify import HERE, OUT, LEDGER, audit, sha


def read(path):
    return path.read_text(encoding="utf8")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    progress = json.loads(read(LEDGER))
    require(not progress["children"], "Check the active verification processes first")
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True).strip()
    require("version 4.36.0," in version, version)
    print(version)
    official = read(HERE.parent.parent/"problems"/"lean"/"Problem3.lean")
    base = read(HERE/"Problem3.lean")
    require(base.split("-- 参考答案")[0] == official.split("-- 按自己的")[0],
            "Official definitions differ")
    proofs = {"problem3_basic": base, "problem3_advanced": read(HERE/"Advanced.lean")}
    for name, source in proofs.items():
        def statement(text):
            return text.split("theorem "+name)[1].split(":=")[0]
        require(statement(source) == statement(official), f"Statement differs: {name}")

    checked = set()

    @cache
    def visit(name):
        source = read(OUT/(name+".lean"))
        original = HERE/(name+".lean")
        if original.exists():
            require(read(original) == source, f"Source changed: {name}")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source),
                f"Inspect proof source: {name}")
        deps = re.findall(r"^import (\w+)", source, re.M)
        inputs = " ".join(visit(dep) for dep in deps)
        digest = sha((version+"\n"+source+"\n"+inputs).encode())
        record = json.loads(read(OUT/(name+".json")))
        require(digest == record["digest"], f"Dependency mismatch: {name}")
        require(sha((OUT/(name+".olean")).read_bytes()) == record["object"],
                f"Object mismatch: {name}")
        log = (OUT/(name+".log")).read_bytes()
        require(sha(log) == record["log"], f"Log mismatch: {name}")
        for theorem, result in record["audit"].items():
            require(audit(log.decode("utf8"), theorem) == result, f"Audit mismatch: {name}")
        checked.add(name)
        return digest

    root = visit("Advanced")
    require(all(p.stem in checked for p in HERE.glob("*.lean")),
            "Check the set of handwritten proof modules")
    print(f"{len(checked)} modules checked, Advanced digest {root}")
    for prefix in ["Bounds", "EastCheck", "ExactCheck"]:
        count = sum(bool(re.fullmatch(prefix+r"\d+", name)) for name in checked)
        print(f"{prefix}: {count}")
    log = read(OUT/"Advanced.log")
    for name in proofs:
        print(name, audit(log,"GridWalk."+name))
    print("Verification seconds used", progress["elapsed"], "remaining",
          round(progress["limit"]-progress["elapsed"], 3))


if __name__ == "__main__":
    main()
