import pathlib,os,re,sys,collections,json
P=pathlib.Path(os.environ['CERTROOT'])
def dom(lev,k):
 s=(P/f'L{lev}_Dom.lean').read_text(encoding='utf8')
 d='AEDCTB'[k]
 groups=[];cols=[]
 for l in s.split('def gs'+d+' ')[1].split('def cols'+d+' ')[0].splitlines():
  g=re.search(r'⟨⟨(\d+),(true|false),(\d+),(\d+)⟩,(\d+),(\d+),(\d+),\[',l)
  if not g:continue
  arc=tuple(map(int,[g[1],int(g[2]=='true'),g[3],g[4]]))
  gr=[]
  for raw in re.findall('⟨⟨'+','.join(g.groups()[:4])+'⟩,((?:[0-9]+,){7}[0-9]+)⟩',l):
   c=tuple(map(int,raw.split(',')))
   gr.append(len(cols));cols.append((arc,c))
  groups.append((arc,gr))
 return groups,cols
def matrix(lev,k,l):
 s=(P/f'L{lev}_M_{k}_{l}.lean').read_text(encoding='utf8').split('def geoCov')[0]
 z=iter(re.findall(r'\.(node|leaf (?:0x\w+|0))',s));a={}
 def rec(i,d):
  v=next(z)
  if v=='node':
   for j in range(16):rec(i+j*d,16*d)
  elif v!='leaf 0':a[i]=int(v[5:],16)
 rec(0,1);return a
def decode(f):
 for part in f.read_text(encoding='utf8').split('private def gStream_')[1:]:
  count=int(re.search(r'm\d\d (\d+) gStream_',part)[1])
  chunks=re.findall(r'0x[0-9a-f]+|(?<=[\[,])0(?=[,\]])',part.split('List.flatten')[1].split('\n]')[0])
  a=memoryview(b''.join(int(x,16).to_bytes(64,'little') for x in chunks)+bytes(64)).cast('Q')
  p=0;g=-1
  for _ in range(count):
   h=a[p];g+=1+(h&65535);ns=h>>16&65535;nt=h>>32&65535;p+=1
   src=list(a[p:p+ns]);p+=ns;j=-1
   for _ in range(nt):
    h,k=a[p:p+2];p+=2;j+=1+(h&65535)
    u=h>>16&255;d=h>>36&255;n=k&65535;m=k>>16&65535;r=k>>32&65535
    ray=(h,list(a[p:p+u]),list(a[p+u:p+u+d]));p+=u+d+n+2*m
    edges=[]
    for _ in range(r):
     w=a[p];p+=1;ci=src[w&65535];t=-1
     for _ in range(w>>16&65535):
      b=a[p];p+=1;t+=1+(b&65535)
      edges.append((ci,t,(b>>16&63)-32,(b>>22&63)-32))
    yield int(part.split()[0]),g,j,ray,edges,n+m
  assert 0<=len(a)-p<=15
