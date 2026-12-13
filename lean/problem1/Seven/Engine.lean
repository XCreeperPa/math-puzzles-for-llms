import Std

/-!
可执行的区间证书检查器。坐标单位为 10⁻⁸。每个角区间用两个有理单位向量
表示。法向只用来划分扇区，取整不影响覆盖性。所有舍入都在整数域中进行。
-/
namespace Seven

inductive K where | a | e | d | c | t | b
  deriving DecidableEq, Repr, Inhabited

structure V where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

def U : Int := 100000000
def V.neg (p : V) : V := ⟨-p.x, -p.y⟩
def V.turn (p : V) : V := ⟨-p.y, p.x⟩
def V.flip (p : V) (f : Bool) : V := ⟨p.x, if f then -p.y else p.y⟩
def V.dot (v w : V) := v.x*w.x + v.y*w.y
def V.det (v w : V) := v.x*w.y - v.y*w.x
def V.mul (v w : V) : V := ⟨v.x*w.x - v.y*w.y, v.y*w.x + v.x*w.y⟩
def V.div (v : V) (d : Int) : V := ⟨v.x/d, v.y/d⟩
def V.smul (v : V) (d : Int) : V := ⟨v.x*d, v.y*d⟩

def X : V := ⟨1,0⟩
def Y : V := ⟨0,1⟩
def cardinals : List V := [X,Y,X.neg,Y.neg]

def center : K → V
  | .a => ⟨250,250⟩
  | .d => ⟨225,150⟩
  | .c => ⟨250,100⟩
  | .t => ⟨125,100⟩
  | .b => ⟨100,100⟩
  | .e => ⟨0,0⟩

def rectPts (x y : Int) : List V :=
  [⟨x,y⟩,⟨-x,y⟩,⟨-x,-y⟩,⟨x,-y⟩,⟨x,0⟩,⟨0,y⟩,⟨-x,0⟩,⟨0,-y⟩]

def diskPts : List V :=
  let os : List V := [⟨200000000,0⟩,⟨193846153,49230769⟩,⟨176470588,94117647⟩,
    ⟨150684931,131506849⟩,⟨120000000,160000000⟩,⟨87640449,179775280⟩,
    ⟨56000000,192000000⟩,⟨26548672,198230088⟩]
  os.flatMap fun p => [p,p.turn,p.neg,p.turn.neg]

def samples (k : K) : List V :=
  if k = .e then diskPts else
    let vs : List V := match k with
    | .a => rectPts 250 250
    | .c => rectPts 250 100
    | .b => rectPts 100 100
    | .d => [⟨-225,-150⟩,⟨375,-150⟩,⟨-25,150⟩,⟨-225,150⟩,
             ⟨-225,0⟩,⟨0,-150⟩,⟨63,84⟩,⟨-25,150⟩]
    | .t => [⟨-125,-100⟩,⟨275,-100⟩,⟨-125,200⟩,⟨-125,0⟩,⟨0,-100⟩,⟨51,68⟩]
    | .e => []
    vs.map (·.smul 1000000)

def dirs : K → List V
  | .e => [⟨80,10⟩,⟨78,30⟩,⟨70,48⟩,⟨58,63⟩,⟨44,72⟩,⟨30,78⟩,⟨17,80⟩,⟨5,80⟩].flatMap
      fun (p : V) => [p,p.turn,p.neg,p.turn.neg]
  | .d => [⟨-5,0⟩,⟨0,-5⟩,⟨3,4⟩,⟨0,5⟩]
  | .t => [⟨-5,0⟩,⟨0,-5⟩,⟨3,4⟩]
  | _ => cardinals

structure Arc where
  q : Nat
  f : Bool
  i : Nat
  d : Nat
  deriving Repr, Inhabited

def base : Nat → V
  | 0 => ⟨3,-4⟩
  | 1 => ⟨4,3⟩
  | 2 => ⟨-3,4⟩
  | _ => ⟨-4,-3⟩

def Arc.num (a : Arc) (j : Int) : V :=
  let d : Int := a.d
  (base a.q).mul ⟨d*d-j*j, 2*j*d⟩

def Arc.den (a : Arc) (j : Int) : Int :=
  let d : Int := a.d
  5*(d*d+j*j)

def Arc.atEnd (a : Arc) (j : Int) (p : V) : V :=
  ((a.num j).mul (p.flip a.f)).div (a.den j)

def Arc.last (a : Arc) : Int := if a.d = 2 then a.i else (a.i : Int)+1

def Arc.ends (a : Arc) (p : V) : V × V :=
  (a.atEnd a.i p, a.atEnd a.last p)

def Arc.cloud (a : Arc) (k : K) := (samples k).map a.ends

def Arc.rays (a : Arc) (k : K) : List V :=
  (dirs k).flatMap fun v =>
    let scale := match k with
      | .t | .d => 2000000
      | .e => 125000
      | _ => 10000000
    let (x,y) := a.ends (v.smul scale)
    [x,y]

def lower (n : V) (p : V × V) : Int :=
  min (n.dot p.1) (n.dot p.2) - (n.x.natAbs : Int) - (n.y.natAbs : Int)

def wall (ps : List (V × V)) (n : V) : Int :=
  ps.foldl (fun z p => max z (lower n p)) 0

structure R where
  xl : Int
  xh : Int
  yl : Int
  yh : Int
  deriving Inhabited, Repr

def frame (k : K) (a : Arc) : R :=
  if k = .e then ⟨2*U,7*U,2*U,7*U⟩ else
  let ps := a.cloud k
  ⟨wall ps X.neg, 9*U - wall ps X, wall ps Y.neg, 9*U - wall ps Y⟩

def R.meet (p r : R) : R :=
  ⟨max p.xl r.xl, min p.xh r.xh, max p.yl r.yl, min p.yh r.yh⟩

def R.good (p : R) : Bool := p.xl ≤ p.xh && p.yl ≤ p.yh

-- 把两个扇区端点都能用的同一个采样点作为支撑值下界的见证。
def choose (n m : V) (ps : List (V × V)) : Int × Int :=
  ps.foldl (fun (w : Int × Int) p =>
    let x := lower n p
    let y := lower m p
    if x ≥ 0 && y ≥ 0 && x+y > w.1+w.2 then (x,y) else w) (0,0)

structure Line where
  n : V
  h : Int
  deriving Repr, Inhabited

def path (ps qs : List (V × V)) (n : V) (z : Int) : List V → List Line
  | [] => [⟨n,z⟩]
  | m::ms =>
    let x := choose n m ps
    let y := choose n.neg m.neg qs
    if n.det m > 0 then
      ⟨n,min z (x.1+y.1)⟩ :: path ps qs m (x.2+y.2) ms
    else [⟨⟨0,0⟩,0⟩]

def halfRays (rs : List V) :=
  (Y.smul 10000000 :: rs.filter (fun v => v.y > 0)).mergeSort (fun p q => p.det q ≥ 0)
    |>.eraseDupsBy (fun p q => p.det q == 0)

def tests (k l : K) (a b : Arc) : List Line :=
  let ps := a.cloud k
  let qs := b.cloud l
  let rs := a.rays k ++ (b.rays l).map V.neg
  let x := X.smul 10000000
  path ps qs x (200000000*U) (halfRays rs ++ [x.neg]) ++
  path ps qs x.neg (200000000*U) (((halfRays (rs.map V.neg)).map V.neg) ++ [x])

@[inline] def Line.ok (p q : R) (s : Line) : Bool :=
  let x := s.n.x
  let y := s.n.y
  x*(if x ≥ 0 then q.xh-p.xl else q.xl-p.xh) +
  y*(if y ≥ 0 then q.yh-p.yl else q.yl-p.yh) ≥ s.h

structure Fast where
  xp : Bool
  yp : Bool
  x : Nat
  y : Nat
  h : Nat

def fast (s : Line) : Fast :=
  ⟨decide (s.n.x ≥ 0), decide (s.n.y ≥ 0), s.n.x.natAbs, s.n.y.natAbs,
   (s.h + 900000000 * ((s.n.x.natAbs : Int) + s.n.y.natAbs)).toNat⟩

@[inline] def Fast.ok (xp xm yp ym : Nat) (s : Fast) : Bool :=
  (if s.xp then xp else xm)*s.x + (if s.yp then yp else ym)*s.y ≥ s.h

def compat (p q : R) (ls : List Fast) : Bool :=
  ls.any (Fast.ok (q.xh-p.xl+900000000).toNat (p.xh-q.xl+900000000).toNat
    (q.yh-p.yl+900000000).toNat (p.yh-q.yl+900000000).toNat)


structure Group where
  arc : Arc
  rs : List R
  deriving Repr, Inhabited

abbrev Domain := List Group

def split1 (l h : Int) (n : Nat) : List (Int × Int) :=
  (List.range n).map fun (i : Nat) =>
    (l + (h-l)*i/n, l + (h-l)*((i : Int)+1)/n)

def grid (p : R) (nx ny : Nat) : List R :=
  (split1 p.xl p.xh nx).flatMap fun x =>
    (split1 p.yl p.yh ny).map fun y => ⟨x.1,x.2,y.1,y.2⟩

def initial (k : K) (a : Arc) (step : Int) : Group :=
  let p := frame k a
  let count (l h : Int) := max 1 ((h-l+step-1)/step).toNat
  ⟨a,grid p (count p.xl p.xh) (count p.yl p.yh)⟩

def charts : K → List (Nat × Bool)
  | .t => [(0,false),(1,false),(2,false),(3,false),(0,true),(1,true),(2,true),(3,true)]
  | .c => [(0,false),(1,false)]
  | _ => [(0,false)]

def diskArc : Arc := ⟨0,false,1,2⟩

def start (k : K) : Domain :=
  let step := if k = .b then 34000000 else 31000000
  let d := if k = .b then 10 else 14
  if k = .e then [initial k diskArc step] else
    (charts k).flatMap fun q =>
      (List.range d).map fun i => initial k ⟨q.1,q.2,i,d⟩ step

def children (k : K) (a : Arc) : List Arc :=
  if k = .e then [a] else
    [⟨a.q,a.f,2*a.i,2*a.d⟩,⟨a.q,a.f,2*a.i+1,2*a.d⟩]

def refineGroup (k : K) (g : Group) : Domain :=
  let rs := g.rs.flatMap (fun r => grid r 2 2)
  (children k g.arc).map fun a =>
    let w := frame k a
    ⟨a,(rs.map (·.meet w)).filter R.good⟩

def refineAll (k : K) (d : Domain) : Domain :=
  (d.flatMap (refineGroup k)).filter fun g => !g.rs.isEmpty

def flatten (d : Domain) := d.flatMap fun g => g.rs.map (g.arc, ·)

def keepFrom (mask : Nat) : Domain → Nat → Domain
  | [], _ => []
  | g::gs, off =>
    let rs := (g.rs.zipIdx off).filterMap fun (r,i) => if mask.testBit i then some r else none
    let rest := keepFrom mask gs (off+g.rs.length)
    if rs.isEmpty then rest else ⟨g.arc,rs⟩ :: rest

def keep (d : Domain) (mask : Nat) := keepFrom mask d 0

-- 用 60 位表示连续 60 个候选。稠密兼容矩阵在搜索时按非零字求交。
abbrev Row := Array Nat
abbrev Mat := Array Row
abbrev Sparse := List (Nat × Nat)

def pack (p : R) (ls : List Fast) : List R → Row → Nat → Nat → Row × Nat × Nat
  | [], out, w, i => (out,w,i)
  | q::qs, out, w, i =>
    let w' := if compat p q ls then w ||| (1 <<< i) else w
    if i = 59 then pack p ls qs (out.push w') 0 0
    else pack p ls qs out w' (i+1)

def packAll (p : R) : List (List Fast × List R) → Row → Nat → Nat → Row
  | [], out, w, _ => out.push w
  | (ls,rs)::parts, out, w, i =>
    let (o,v,j) := pack p ls rs out w i
    packAll p parts o v j

def mkPart (k l : K) (a : Arc) (d : Domain) :=
  d.map fun g => ((tests k l a g.arc).map fast,g.rs)

def mkRows (k l : K) (d : Domain) (g : Group) : List Row :=
  let parts := mkPart k l g.arc d
  g.rs.map (fun r => packAll r parts #[] 0 0)

def parallel {α β : Type} (f : α → β) (xs : List α) : List β :=
  (xs.map fun x => Task.spawn fun _ => f x).map Task.get

def matrix (k l : K) (d e : Domain) : Mat :=
  (parallel (mkRows k l e) d).flatten.toArray

@[inline] def getRow (m : Mat) (i : Nat) : Row := m[i]?.getD #[]

def sparse (r : Row) : Sparse :=
  (r.toList.zipIdx).filterMap fun (w,i) => if w = 0 then none else some (i,w)

def inter (s : Sparse) (r : Row) : Sparse :=
  s.filterMap fun (i,w) =>
    let v := w &&& r[i]?.getD 0
    if v = 0 then none else some (i,v)

def hits (s : Sparse) (r : Row) : Bool :=
  s.any fun (i,w) => w &&& r[i]?.getD 0 != 0

structure Masks where
  a : Nat := 0
  e : Nat := 0
  d : Nat := 0
  c : Nat := 0
  f : Nat := 0
  g : Nat := 0
  b : Nat := 0
  deriving Inhabited

def union (p q : Masks) : Masks :=
  if p.a = 0 then q else if q.a = 0 then p else
  ⟨p.a ||| q.a, p.e ||| q.e, p.d ||| q.d, p.c ||| q.c,
    p.f ||| q.f, p.g ||| q.g, p.b ||| q.b⟩

def scanWord (f : Nat → Masks) (off : Nat) : Nat → Nat → Masks → Masks
  | 0, _, acc => acc
  | n+1, w, acc =>
    if w = 0 then acc else
    let j := w.log2
    scanWord f off n (w ^^^ (1 <<< j)) (union acc (f (off+j)))

def scan (s : Sparse) (f : Nat → Masks) : Masks :=
  s.foldl (fun acc (i,w) => scanWord f (60*i) (w.log2+1) w acc) {}

def dense (s : Sparse) : Nat :=
  s.foldl (fun acc (i,w) => acc ||| (w <<< (60*i))) 0

structure Round where
  a : Domain
  e : Domain
  d : Domain
  c : Domain
  t : Domain
  b : Domain
  deriving Inhabited

def first : Round := ⟨start .a,start .e,start .d,start .c,start .t,start .b⟩

structure Graph where
  ae : Mat
  ad : Mat
  ac : Mat
  at' : Mat
  ab : Mat
  ed : Mat
  ec : Mat
  et : Mat
  eb : Mat
  dc : Mat
  dt : Mat
  db : Mat
  ct : Mat
  cb : Mat
  tt : Mat
  tb : Mat

def graph (r : Round) : Graph :=
  ⟨matrix .a .e r.a r.e, matrix .a .d r.a r.d,
   matrix .a .c r.a r.c, matrix .a .t r.a r.t, matrix .a .b r.a r.b,
   matrix .e .d r.e r.d, matrix .e .c r.e r.c, matrix .e .t r.e r.t, matrix .e .b r.e r.b,
   matrix .d .c r.d r.c, matrix .d .t r.d r.t, matrix .d .b r.d r.b,
   matrix .c .t r.c r.t, matrix .c .b r.c r.b, matrix .t .t r.t r.t, matrix .t .b r.t r.b⟩

def leaf (a e d c f g : Nat) (bs : Sparse) : Masks :=
  if g < f || bs.isEmpty then {} else
  ⟨1 <<< a,1 <<< e,1 <<< d,1 <<< c,1 <<< f,1 <<< g,dense bs⟩

def searchT (h : Graph) (a e d c : Nat) (ts bs : Sparse) : Masks :=
  scan ts fun f =>
    let gs := getRow h.tt f
    if !hits ts gs then {} else
    let bx := inter bs (getRow h.tb f)
    if bx.isEmpty then {} else
    scan (inter ts gs) fun g =>
      if g < f then {} else leaf a e d c f g (inter bx (getRow h.tb g))

def searchC (h : Graph) (a e d : Nat) (cs ts bs : Sparse) : Masks :=
  if ts.isEmpty || bs.isEmpty then {} else
  scan cs fun c =>
    if !hits bs (getRow h.cb c) then {} else
    searchT h a e d c (inter ts (getRow h.ct c)) (inter bs (getRow h.cb c))

def searchD (h : Graph) (a e : Nat) (ds cs ts bs : Sparse) : Masks :=
  scan ds fun d =>
    searchC h a e d (inter cs (getRow h.dc d)) (inter ts (getRow h.dt d))
      (inter bs (getRow h.db d))

def searchA (h : Graph) (a : Nat) : Masks :=
  let ds := sparse (getRow h.ad a)
  let cs := sparse (getRow h.ac a)
  let ts := sparse (getRow h.at' a)
  let bs := sparse (getRow h.ab a)
  scan (sparse (getRow h.ae a)) fun e =>
    searchD h a e (inter ds (getRow h.ed e)) (inter cs (getRow h.ec e))
      (inter ts (getRow h.et e)) (inter bs (getRow h.eb e))

def collect (r : Round) : Masks :=
  let h := graph r
  (parallel (searchA h) (List.range (flatten r.a).length)).foldl union {}

def retain (r : Round) (m : Masks) : Round :=
  ⟨keep r.a m.a,keep r.e m.e,keep r.d m.d,keep r.c m.c,
    keep r.t (m.f ||| m.g),keep r.b m.b⟩

def refineRound (r : Round) : Round :=
  ⟨refineAll .a r.a,refineAll .e r.e,refineAll .d r.d,
    refineAll .c r.c,refineAll .t r.t,refineAll .b r.b⟩

def rounds : Nat → Round
  | 0 => first
  | i+1 =>
    let r := rounds i
    refineRound (retain r (collect r))

end Seven

namespace Seven
-- 末轮证书。中心坐标分母为 100，单位方向分母为 5。
structure Target where
  x : Int
  y : Int
  c : Int
  s : Int
  f : Bool := false
  deriving Repr, Inhabited

def goalA (two : Bool) : Target :=
  if two then ⟨550,350,4,-3,false⟩ else ⟨650,650,5,0,false⟩
def goalC (two : Bool) : Target :=
  if two then ⟨650,800,5,0,false⟩ else ⟨460,230,4,-3,false⟩
def goalG (two : Bool) : Target :=
  if two then ⟨775,600,-5,0,false⟩ else ⟨680,315,-4,3,true⟩
def goalF : Target := ⟨800,125,0,5,false⟩
def goalD : Target := ⟨225,150,5,0,false⟩
def goalB : Target := ⟨100,400,5,0,false⟩
def goalE : Target := ⟨200,700,5,0,false⟩

def Target.closeDir (t : Target) (a : Arc) (m j : Int) : Bool :=
  let u := a.num j
  2*m*(t.c*u.x + t.s*u.y) ≥ (2*m-1)*5*a.den j

def near (t : Target) (e m : Int) (p : Arc × R) : Bool :=
  let (a,r) := p
  a.f == t.f &&
  t.x*1000000-e ≤ r.xl && r.xh ≤ t.x*1000000+e &&
  t.y*1000000-e ≤ r.yl && r.yh ≤ t.y*1000000+e &&
  t.closeDir a m a.i && t.closeDir a m a.last

def tight (t : Target) := near t 300000 1000000

def relCheck (k : K) (p q : Arc × R) (t : Target) : Bool :=
  !compat p.2 q.2 ((tests .a k p.1 q.1).map fast) || tight t q

def branch (c g : Domain) (p : Arc × R) (two : Bool) : Bool :=
  tight (goalA two) p &&
  (flatten c).all (fun q => relCheck .c p q (goalC two)) &&
  (flatten g).all (fun q => relCheck .t p q (goalG two))

def checks (r : Round) (m : Masks) : List Bool :=
  let c := keep r.c m.c
  let g := keep r.t m.g
  [(flatten (keep r.e m.e)).all (near goalE 500000 1000000),
   (flatten (keep r.b m.b)).all (near goalB 3000000 625),
   (flatten (keep r.d m.d)).all (tight goalD),
   (flatten (keep r.t m.f)).all (tight goalF),
   (flatten (keep r.a m.a)).all (fun p => branch c g p false || branch c g p true)]

def verify (n : Nat) : Bool :=
  let r := rounds n
  (checks r (collect r)).all id
end Seven
