"""Windows Lean 4.36 kernel build. Default action is a small, isolated verification."""
from __future__ import annotations
import argparse, concurrent.futures as futures, ctypes, hashlib, json, os, re
from pathlib import Path
import shutil, subprocess, sys, tarfile, threading, time

HERE=Path(__file__).resolve().parent
PROJECT=HERE.parent
CERT=PROJECT/'Seven'/'Cert'
UPSTREAM='Engine KernelCore Basic Search Vector Arc Grid Fan'.split()
TAIL='Bridge Normalize Motion Stress Data Rigidity Residual Tangent'.split()
STATIC='Rows RowInput Planes Checked Binding Glue Ends'.split()
ABORT=threading.Event()
BEFORE=time.monotonic()
def say(*a):
    print(f'[{time.monotonic()-BEFORE:7.1f}s]',*a,flush=True)

def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()

def fingerprint(*data):
    return hashlib.sha256(json.dumps(data,sort_keys=True).encode()).hexdigest()

def atomic(path,obj):
    tmp=path.with_suffix('.new')
    tmp.write_text(json.dumps(obj,indent=1,sort_keys=True),encoding='utf8')
    tmp.replace(path)

def read_json(path):
    if path.exists():return json.loads(path.read_text(encoding='utf8'))
    return {}

def unpack(test=False):
    """Restore checked Lean sources and binary literals. Never load prebuilt oleans."""
    folder=HERE/'certificates'
    manifest=json.loads((folder/'manifest.json').read_text(encoding='utf8'))
    restored=set()
    for name,meta in manifest.items():
        if test and name!='L2-L10.tar.xz':continue
        path=folder/name
        if path.stat().st_size!=meta['size'] or digest(path)!=meta['sha256']:
            raise RuntimeError(f'Archive verification failed: {name}')
        say('Reading',name)
        count=0
        with tarfile.open(path,'r|xz') as data:
            for entry in data:
                check_stop()
                if not entry.isfile() or not re.fullmatch(r'L(?:10|[0-9])[A-Za-z][A-Za-z0-9]*\.(lean|bin)',entry.name):
                    raise RuntimeError(f'Invalid archive entry: {entry.name}')
                count+=1
                if test and not entry.name.startswith(('L2','L3')):continue
                if entry.name in restored:raise RuntimeError(f'Duplicate input: {entry.name}')
                restored.add(entry.name)
                f=Path(entry.name)
                buf=data.extractfile(entry).read()
                if not f.exists() or f.read_bytes()!=buf:
                    tmp=f.with_suffix(f.suffix+'.new')
                    tmp.write_bytes(buf)
                    tmp.replace(f)
        if count!=meta['files']:raise RuntimeError(f'Incomplete archive: {name}')
    if not restored:raise RuntimeError('No certificate inputs found')
    if test:shutil.copyfile(HERE/'Smoke.lean','Smoke.lean')
    else:shutil.copyfile(HERE/'Global.lean','Seven/Global.lean')
    say('Restored',len(restored),'files')

def check_stop():
    if ABORT.is_set() or Path('PAUSE').exists():
        raise InterruptedError('Paused. Remove PAUSE before resuming.')

def run_child(cmd,log):
    with log.open('wb') as out:
        proc=subprocess.Popen(cmd,stdout=out,stderr=subprocess.STDOUT)
        try:
            while proc.poll() is None:
                if ABORT.wait(0.15):raise InterruptedError()
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
    if proc.returncode:
        raise RuntimeError(f'{log.resolve()}\n'+log.read_text(encoding='utf8',errors='replace')[:1400])

class Memory(ctypes.Structure):
    _fields_=[('length',ctypes.c_uint32),('load',ctypes.c_uint32)]+[(s,ctypes.c_uint64) for s in ['ram','free','page','room','a','b','c']]
def available():
    m=Memory();m.length=ctypes.sizeof(m)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m)):raise OSError()
    return m.free>>20,m.room>>20

def configure(args):
    toolchain=(PROJECT/'lean-toolchain').read_text().strip().replace('/', '--').replace(':','---')
    lean=Path.home()/'.elan'/'toolchains'/toolchain/'bin'/'lean.exe'
    if not lean.is_file():raise FileNotFoundError(lean)
    ml=args.mathlib
    if not ml:
        ml=next((p for p in [Path.home()/'.elan/mathlib4-stable',PROJECT/'.lake/packages/mathlib'] if (p/'.lake/build/lib/lean/Mathlib').is_dir()),None)
    if not ml:raise RuntimeError('Use --mathlib PATH for Mathlib 4.36.0')
    ml=ml.resolve()
    libs=[ml]+sorted((ml/'.lake/packages').glob('*'))
    if ml.parent==PROJECT/'.lake/packages':
        libs+=sorted(p for p in ml.parent.iterdir() if p!=ml)
    paths=[str(d/'.lake/build/lib/lean') for d in libs if (d/'.lake/build/lib/lean').is_dir()]
    os.environ.update(LEAN_PATH=os.pathsep.join([str(Path.cwd())]+paths),PYTHONUTF8='1',CERTROOT=str(CERT))
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    if '4.36.0' not in version:raise RuntimeError(version)
    say(version,ml)
    # The stages share no project oleans with the native proof.
    Path('Seven').mkdir(exist_ok=True)
    Path('done').mkdir(exist_ok=True)
    for name in STATIC:shutil.copyfile(HERE/(name+'.lean'),name+'.lean')
    for name in UPSTREAM+(TAIL if args.action=='full' else []):
        shutil.copyfile(PROJECT/'Seven'/(name+'.lean'),'Seven/'+name+'.lean')
    if args.action=='full':shutil.copyfile(PROJECT/'Problem1.lean','Problem1.lean')
    lock=[digest(d/'lake-manifest.json') for d in libs if (d/'lake-manifest.json').is_file()]
    return lean,fingerprint(version,paths,lock,digest(lean))

def generate_stage(l,test):
    import generate
    key=fingerprint(test,l,[(p.name,digest(p)) for p in sorted(HERE.glob('*.py')) if p.name!='run.py'],
        [(p.name,digest(p)) for p in sorted(CERT.glob(f'L{l}_*.lean'))],
        digest(CERT/f'L{l-1}_Dom.lean') if l else None)
    marker=Path(f'gen{l}.json')
    old=read_json(marker)
    if old.get('key')==key and all(Path(f).is_file() and digest(Path(f))==v for f,v in old['files'].items()):
        say('Reusing generated level',l)
        return
    check_stop()
    say('Generating level',l)
    if l<2:
        run_child([sys.executable,'-B',str(HERE/'demand.py'),str(l)],Path(f'L{l}demand.log'))
    generate.generate(l,test)
    files={p.name:digest(p) for i in ([l-1,l] if test else [l])
        for p in Path('.').glob(f'L{i}[a-zA-Z]*') if p.suffix in ('.bin','.lean')}
    if test:files['Smoke.lean']=digest(Path('Smoke.lean'))
    atomic(marker,{'key':key,'files':files})

def source(name):return Path(name.replace('.','/')+'.lean')

def audit(log,target):
    data=log.read_text(encoding='utf8',errors='replace')
    lines=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",data)
    for n,a in lines:
        if set(a.replace(' ','').split(','))-{'Classical.choice','propext','Quot.sound'}:
            raise RuntimeError(f'{n} has unsupported axioms: {a}')
    if 'declaration uses `sorry`' in data or 'sorryAx' in data:raise RuntimeError(str(log))
    if target and not any(n==target for n,_ in lines):
        raise RuntimeError(f'Missing audit of {target} in {log}')

class Build:
    def __init__(self,lean,key,args):
        self.lean,self.key,self.args=lean,key,args
        self.finished={};self.reused=0;self.built=0
        self.audit={'Smoke':'tested','Problem1':'problem1_advanced','Seven.Global':'Seven.global_cover'}
        self.cache={}
    def graph(self,targets):
        deps={}
        def visit(n):
            if n in deps or n in self.finished:return
            src=source(n)
            s=src.read_text(encoding='utf-8-sig')
            if re.search(r'^import Seven\.Certificate\b|\b(?:native_decide|sorry|admit|axiom)\b',s,re.M):
                raise RuntimeError('Disallowed declaration or tactic in '+str(src))
            imports=[u for u in re.findall(r'^import\s+([\w.]+)',s,re.M) if not u.startswith(('Mathlib.','Std','Lean.'))]
            deps[n]=imports
            bins=re.findall(r'readRows% "([a-zA-Z0-9]+\.bin)"',s)
            self.cache[n]=fingerprint(self.key,digest(src),[(f,digest(Path(f))) for f in sorted(set(bins))])
            for u in imports:visit(u)
        for n in targets:visit(n)
        return deps
    def job(self,n,depkeys):
        f=source(n);out=f.with_suffix('.olean');log=f.with_suffix('.log')
        mark=Path('done')/(n+'.json')
        key=fingerprint(self.cache[n],depkeys)
        prev=read_json(mark)
        if prev.get('key')==key and out.is_file() and log.is_file() and digest(out)==prev.get('object') and digest(log)==prev.get('log'):
            audit(log,self.audit.get(n))
            return fingerprint(key,prev['object']),False
        start=time.monotonic()
        run_child([str(self.lean),'-j1','-s65536','-o',str(out),str(f)],log)
        audit(log,self.audit.get(n))
        obj=digest(out)
        atomic(mark,{'key':key,'object':obj,'log':digest(log),'seconds':round(time.monotonic()-start,2)})
        return fingerprint(key,obj),True
    def build(self,*targets):
        deps=self.graph(targets)
        total=len(deps)
        if not total:return
        say('Plan',','.join(targets),total,'modules')
        pending=set(deps);running={}
        def heavy(n):
            return n.startswith('Seven.') or n in ('Checked','Binding','Glue','Ends','Problem1','Smoke') or bool(
                re.fullmatch(r'L\d+(?:Bind\d\d|Geo|Link|Proof|Stage|Roots?|Root[A-Z])',n) or
                re.fullmatch(r'L[01](?:Dom[TB]|M44|M54|M45|M34)',n))
        with futures.ThreadPoolExecutor(self.args.jobs) as pool:
            try:
                while pending or running:
                    check_stop()
                    ready=sorted((n for n in pending if all(x in self.finished for x in deps[n])),key=lambda n:(heavy(n),n))
                    for n in ready:
                        if running:
                            if heavy(n) or any(heavy(k) for k in running.values()) or len(running)>=self.args.jobs:break
                            free,room=available()
                            if free<1400 or room<2400:break
                        pending.remove(n)
                        running[pool.submit(self.job,n,[(x,self.finished[x]) for x in deps[n]])]=n
                    if not running:raise RuntimeError(f'Cyclic dependencies: {pending}')
                    for task in futures.wait(running,timeout=0.4,return_when=futures.FIRST_COMPLETED).done:
                        n=running.pop(task)
                        self.finished[n],changed=task.result()
                        self.built+=int(changed);self.reused+=int(not changed)
                        if changed and (heavy(n) or self.built%20==0):
                            say(n,'ok',total-len(pending)-len(running),'/',total)
                        if changed and self.built==self.args.stop_after:
                            raise InterruptedError('Intentional checkpoint test.')
            except BaseException:
                ABORT.set()
                raise
        say('Finished',*targets,'new',self.built,'reused',self.reused)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action',nargs='?',default='test',choices=['test','full','status'])
    ap.add_argument('--jobs',type=int,choices=range(1,7),default=6)
    ap.add_argument('--mathlib',type=Path)
    ap.add_argument('--stop-after',type=int,default=0)
    ap.add_argument('--regenerate',action='store_true',help='Use local legacy Seven/Cert inputs instead of the release archives')
    args=ap.parse_args()
    if sys.flags.optimize:raise RuntimeError('Run without -O')
    if args.mathlib:args.mathlib=args.mathlib.resolve()
    base=HERE/'.build'
    if args.action=='status':
        for n in ['test','full']:
            path=base/n
            say(n,len(list((path/'done').glob('*.json'))),'checkpoints',path)
        return
    if os.name!='nt':raise RuntimeError('Windows build driver required')
    import msvcrt
    work=base/args.action
    work.mkdir(parents=True,exist_ok=True)
    os.chdir(work)
    lock=open('active.lock','a+b')
    lock.seek(0)
    msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
    check_stop()
    lean,key=configure(args)
    build=Build(lean,key,args)
    if args.regenerate:
        if not (CERT/'L0_Dom.lean').is_file():raise FileNotFoundError(CERT)
        import generate
    else:
        unpack(args.action=='test')
    if args.action=='test':
        if args.regenerate:generate_stage(3,True)
        build.build('Smoke')
        print(Path('Smoke.log').read_text(encoding='utf8'))
    else:
        if args.regenerate:generate.global_file()
        for l in range(11):
            if args.regenerate:generate_stage(l,False)
            build.build(f'L{l}Proof',*([f'L{l}Link'] if l else []))
        build.build('Problem1')
        print(Path('Problem1.log').read_text(encoding='utf8'))
    say('Verified',args.action)
if __name__=='__main__':
    try:main()
    except (KeyboardInterrupt,InterruptedError) as e:
        say('Stopped. Completed modules retained.',e)
        sys.exit(130)


