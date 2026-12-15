from pathlib import Path
import time,ctypes,concurrent.futures,re,sys
from measure import run
class Memory(ctypes.Structure):
    _fields_=[('size',ctypes.c_uint32),('load',ctypes.c_uint32)]+[(s,ctypes.c_uint64) for s in ['ram','free','page','room','a','b','c']]
def free():
    m=Memory();m.size=ctypes.sizeof(m)
    ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m))
    return m.free>>20,m.room>>20

def combine(i,j):
    name=f'CutPair{i}X{j}'
    def binary(m):
        n=int(m[0],16)
        if n.bit_length()<2048:return m[0]
        path=Path(f'{name}Mask{len(files)}.bin')
        files.append(path)
        nb=(n.bit_length()+7)//8
        path.write_bytes(nb.to_bytes(4,'little')+n.to_bytes(nb,'little'))
        return f'((readRows% "{path}" : T16 Nat).get 0)'
    files=[]
    a,b=[Path(f'CutTrial{i}X{k}.lean').read_text(encoding='utf8') for k in (j*2,j*2+1)]
    src=a+b.split('\n',1)[1]
    Path(name+'.lean').write_text(re.sub(r'0x[0-9a-f]+',binary,src),encoding='utf8')
    return name

def batch(modules,workers):
    t=time.monotonic();a,b=free()
    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        fs=[pool.submit(run,m,True,75,2550) for m in modules]
        while not all(f.done() for f in fs):
            x,y=free();a=min(a,x);b=min(b,y)
            if x<450 or y<1600:
                for f in fs:f.cancel()
            time.sleep(.12)
        print('WALL',workers,round(time.monotonic()-t,2),'min free MiB',a,b,flush=True)
        assert all(not f.cancelled() and f.result()==0 for f in fs)
    for m in modules:
        report=Path(m+'.log').read_text(encoding='utf8')
        assert report.count(".linked' depends on axioms: [propext]")==2 and 'sorryAx' not in report
if __name__=='__main__':
    workers=int(sys.argv[1]) if len(sys.argv)>1 else 6
    assert 1<=workers<=6
    batch([combine(i,j) for j in range(3) for i in (1,0)],workers)
