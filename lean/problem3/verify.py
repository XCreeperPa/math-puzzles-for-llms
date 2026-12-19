"""Resumable Lean 4 verification. Run from lean/problem3 with Python 3.12."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import threading
import time

import psutil
import distance_data as dd
import inventory
import sweep

HERE = Path(__file__).resolve().parent
OUT = HERE/".lake"/"formal"
LEDGER = OUT/"progress.json"
LIMIT = 5*3600
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PROOFS = ["Trap","Schedules","Credits","Cuts","Winning","Capacity","Arrival","ExactSound"]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def dump(path, value):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value, indent=2)+"\n",encoding="utf8")
    tmp.replace(path)


def now():
    return datetime.now().astimezone().isoformat(timespec="seconds")


def audit(result, name):
    match = re.search(re.escape(f"'{name}' ") +
                      r"(?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",result)
    if not match or (match[1] and not set(match[1].split(", ")) <= ALLOWED):
        raise RuntimeError(f"unverified axiom list: {name}")
    return match[1] or "none"


class Build:
    def __init__(self):
        self.lean = subprocess.check_output(["elan","which","lean"],text=True).strip()
        self.version = subprocess.check_output([self.lean,"--version"],text=True).strip()
        if "version 4.36.0," not in self.version:
            raise RuntimeError(self.version)
        self.env = dict(os.environ,LEAN_PATH=str(OUT))
        self.fingerprints = {}
        self.lock = threading.Lock()
        self.timer = None
        self.active = {}
        self.stopped = threading.Event()
        self.used = 0
        if LEDGER.exists():
            old = json.loads(LEDGER.read_text(encoding="utf8"))
            self.used = old["elapsed"]
            for pid,stamp in old.get("children",{}).items():
                try:
                    if psutil.Process(int(pid)).create_time() == stamp:
                        raise RuntimeError(f"Prior Lean task still running: {pid}")
                except psutil.NoSuchProcess:
                    pass
        self.start = now()
        self.save()

    def elapsed(self):
        return self.used + (time.monotonic()-self.timer if self.timer is not None else 0)

    def save(self):
        dump(LEDGER,dict(started=self.start,updated=now(),driver=os.getpid(),
                         elapsed=round(self.elapsed(),3),limit=LIMIT,children=self.active,
                         remaining=round(LIMIT-self.elapsed(),3)))

    def enter(self, p):
        with self.lock:
            if self.timer is None:
                self.timer = time.monotonic()
            self.active[p.pid] = psutil.Process(p.pid).create_time()
            self.save()

    def leave(self,p):
        with self.lock:
            self.active.pop(p.pid,None)
            if not self.active:
                self.used = self.elapsed()
                self.timer = None
            self.save()

    def build(self,name,source=None,tests=()):
        if self.stopped.is_set():
            raise RuntimeError("build stopped")
        text = (HERE/(name+".lean")).read_text(encoding="utf8") if source is None else source
        imports = re.findall(r"^import (\w+)",text,re.M)
        digest = sha((self.version+"\n"+text+"\n"+" ".join(self.fingerprints[x] for x in imports)).encode())
        src,obj,log,record = [OUT/(name+ext) for ext in [".lean",".olean",".log",".json"]]
        if record.exists() and obj.exists() and log.exists():
            prev = json.loads(record.read_text(encoding="utf8"))
            if (prev["digest"]==digest and prev["object"]==sha(obj.read_bytes()) and
                    prev["log"]==sha(log.read_bytes()) and set(tests)<=set(prev["audit"])):
                self.fingerprints[name] = digest
                return
        if self.elapsed() >= LIMIT-5:
            raise TimeoutError("five-hour verification limit")
        src.write_text(text,encoding="utf8",newline="\n")
        cmd = [self.lean,"-j1","-s65536","-o",obj.name,src.name]
        stamp,start,peak = now(),time.monotonic(),0
        with log.open("wb") as f:
            with subprocess.Popen(cmd,cwd=OUT,env=self.env,stdout=f,stderr=subprocess.STDOUT) as p:
                self.enter(p)
                try:
                    task = psutil.Process(p.pid)
                    last = start
                    while p.poll() is None:
                        if self.elapsed() >= LIMIT-5:
                            self.stopped.set()
                            raise TimeoutError("five-hour verification limit")
                        if time.monotonic()-last >= 5:
                            with self.lock:
                                self.save()
                            last = time.monotonic()
                        try:
                            mem = task.memory_info()
                            peak = max(peak,getattr(mem,"peak_wset",mem.rss))
                        except psutil.NoSuchProcess:
                            break
                        try:
                            p.wait(timeout=.15)
                        except subprocess.TimeoutExpired:
                            pass
                finally:
                    if p.poll() is None:
                        p.kill()
                    code = p.wait()
                    self.leave(p)
                    with self.lock, (OUT/"runs.jsonl").open("a",encoding="utf8") as history:
                        history.write(json.dumps(dict(module=name,digest=digest,start=stamp,
                            end=now(),driver=os.getpid(),pid=p.pid,exit=code,
                            elapsed=round(self.elapsed(),3),remaining=round(LIMIT-self.elapsed(),3)))+"\n")
        result = log.read_text(encoding="utf8",errors="replace")
        if code or "declaration uses 'sorry'" in result:
            self.stopped.set()
            raise RuntimeError(f"{name} failed ({code}): {result[:1000]}")
        checked = {t:audit(result,t) for t in tests}
        info = dict(digest=digest,object=sha(obj.read_bytes()),log=sha(log.read_bytes()),
                    audit=checked,start=stamp,end=now(),seconds=round(time.monotonic()-start,3),
                    peak_mib=round(peak/2**20,1))
        dump(record,info)
        self.fingerprints[name] = digest
        print(now(),name,info["seconds"],"s",info["peak_mib"],"MiB",checked,flush=True)

    def common(self):
        for name,theorem in [
            ("Problem3","problem3_basic"),("Ticks","short_to_win"),("Bytes",None),
            ("Compact","Compact.short_to_compact"),("Gates","Gates.routes_cover"),
            ("Distance","Distance.Valid.step"),("Particles","Compact.read_perm"),
            ("Regular","Regular.next"),("Shadow",None),("Projection","Shadow.read_project"),
            ("East","Shadow.Represents.next"),("Room",None),("Ledger","Ledger.east_sound"),
            ("ProjectStart","Shadow.represents_project"),("ExactCheck",None)]:
            self.build(name,tests=["GridWalk."+theorem] if theorem else [])

    def distances(self,jobs):
        self.build("Labels",dd.table_source(dd.distances()),["GridWalk.Distance.base_ok"])
        def verify(v):
            self.build(f"Bounds{v}",dd.site_source(v),[f"GridWalk.Distance.bound{v}"])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futures=[pool.submit(verify,v) for v in dd.SITES]
            for task in as_completed(futures):
                task.result()
        self.build("Certified",dd.summary_source(),["GridWalk.Distance.certified"])


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--jobs",type=int,default=3)
    ap.add_argument("--books",action="store_true")
    ap.add_argument("--east",action="store_true")
    ap.add_argument("--exact",action="store_true")
    ap.add_argument("--stop",type=int)
    ap.add_argument("--step",type=int,default=512)
    ap.add_argument("--chunk",type=int,default=16)
    ap.add_argument("--proof",choices=PROOFS)
    ap.add_argument("--final",action="store_true")
    args=ap.parse_args()
    if args.final:
        if args.stop or args.proof:
            ap.error("--final needs the complete proof")
        args.east=args.exact=True
    os.chdir(HERE)
    OUT.mkdir(exist_ok=True,parents=True)
    with (OUT/"driver.lock").open("a+b") as lock:
        if os.name=="nt":
            import msvcrt
            lock.seek(0)
            msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
        else:
            import fcntl
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        b=Build()
        try:
            b.common()
            if args.proof or args.final:
                for name in PROOFS:
                    b.build(name)
                    if name==args.proof:
                        return
            b.distances(args.jobs)
            if args.books or args.east or args.exact:
                for stem in ("East","Exact"):
                    inventory.generate(b,stem,args.jobs)
            if args.east:
                sweep.prove(b,"East",args.jobs,args.step,args.chunk,args.stop)
            if args.exact:
                sweep.prove(b,"Exact",args.jobs,args.step,args.chunk,args.stop)
            if args.final:
                b.build("Advanced",tests=["GridWalk.problem3_basic","GridWalk.problem3_advanced"])
        finally:
            b.save()
            print(f"verification wall time {b.elapsed():.2f} s of {LIMIT} s",flush=True)


if __name__=="__main__":
    main()
