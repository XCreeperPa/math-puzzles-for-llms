import Seven.KernelCore
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace Seven.Pilot

structure Hit where
  src : Col
  dst : Col
  lo : Nat
  hi : Nat

def same (a b : Arc) : Bool :=
  Nat.beq a.q b.q && (a.f == b.f) && Nat.beq a.i b.i && Nat.beq a.d b.d

def px (c d : Col) := Nat.sub (Nat.add 900000000 d.xh) c.xl
def mx (c d : Col) := Nat.sub (Nat.add 900000000 d.xl) c.xh
def py (s : Nat) (c d : Col) (i : Nat) :=
  Nat.sub (Nat.add (Nat.add 900000000 d.yh) (Nat.mul i s)) (Nat.add c.yl (Nat.mul 32 s))
def my (s : Nat) (c d : Col) (i : Nat) :=
  Nat.sub (Nat.add (Nat.add 900000000 d.yl) (Nat.mul i s)) (Nat.add c.yh (Nat.mul 32 s))

def one (a b : Arc) (s : Nat) (ls : FList) (e : Hit) : Bool :=
  same e.src.arc a && same e.dst.arc b && Nat.ble e.lo e.hi &&
  Nat.ble e.src.xh (Nat.add 900000000 e.dst.xl) &&
  Nat.ble (Nat.add e.src.yh (Nat.mul 32 s)) (Nat.add (Nat.add 900000000 e.dst.yl) (Nat.mul e.lo s)) &&
  ls.allFail (px e.src e.dst) (Nat.sub 1800000000 (mx e.src e.dst)) (py s e.src e.dst e.hi) (Nat.sub 1800000000 (my s e.src e.dst e.lo))


structure Plane where
  a : Arc
  b : Arc
  lines : K → K → FList
  spec : ∀ k l, ∃ r, lines k l = fastCertFList (a.cloud k) (b.cloud l) r

def makePlane (a b : Arc) (r : RayCert) : Plane :=
  ⟨a,b,fun k l => fastCertFList (a.cloud k) (b.cloud l) r,fun _ _ => ⟨r,rfl⟩⟩

structure Entry where
  j : Nat
  lo : Nat
  hi : Nat
  plane : Plane

def gaps (pad : Nat) (xs : List Col) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun c _ ih prev => Nat.ble (Nat.add prev pad) c.base &&
      Nat.ble c.len (Nat.add pad 1) && ih (Nat.add c.base c.len)) xs

def Entry.hit (c : Col) (ct : T16 Col) (e : Entry) : Hit :=
  ⟨c, ct.get e.j, e.lo, e.hi⟩

def Entry.check (k l : K) (s pad n : Nat) (c : Col) (ct : T16 Col) (e : Entry) : Bool :=
  let p := e.plane
  Nat.ble (Nat.add e.j 1) n && Nat.ble 32 (Nat.add e.lo pad) &&
    Nat.ble (Nat.add e.hi 1) (Nat.add 32 (ct.get e.j).len) &&
    one p.a p.b s (p.lines k l) (e.hit c ct)

def interval (d : Col) (lo hi : Nat) : Nat :=
  Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.add hi 1) lo)) 1)
    (Nat.sub (Nat.add d.base lo) 32)

def checkEntries (k l : K) (s pad n : Nat) (c : Col) (ct : T16 Col)
    (es : List Entry) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun e _ ih first => Nat.ble first e.j && e.check k l s pad n c ct &&
      ih (Nat.add e.j 1)) es

def mask (ct : T16 Col) (es : List Entry) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun e _ ih => Nat.lor (interval (ct.get e.j) e.lo e.hi) ih) es

def checkRows (k l : K) (s pad n : Nat) (src dst : T16 Col) (mat : T16 Nat)
    (stop : Nat) (rows : List (List Entry)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun i => Nat.beq i stop)
    (fun es _ ih i =>
      checkEntries k l s pad n (src.get i) dst es 0 &&
      Nat.beq (Nat.land (mat.get i) (mask dst es)) (mat.get i) &&
      ih (Nat.add i 1)) rows

def firstArcs (k : K) : List Arc :=
  let d := if k = .b then 10 else 14
  if k = .e then [diskArc] else
    (charts k).flatMap fun q =>
      (List.range d).map fun i => ⟨q.1, q.2, i, d⟩

def firstCover (k : K) (stepY : Nat) (gs : List ArcGroup) : Bool :=
  let arcs := firstArcs k
  arcs.length == gs.length &&
  (arcs.zip gs).all (fun (a, g) => checkArcGroupCover k stepY g a)

end Seven.Pilot
end
namespace Seven.Pilot
theorem combineBC {lm : LevelMats} {sy : Bool} {u : Nat} {s : State7} {a b : Nat}
    (ha : BranchChunksOk lm sy u s a) (hb : BranchChunksOk lm sy u s b) :
    BranchChunksOk lm sy u s (Nat.lor a b) :=
  .union ha hb (by simp)
end Seven.Pilot
namespace Seven.Pilot
noncomputable def colSlice (ct : T16 Col) (n : Nat) : Nat → List Col :=
  Nat.rec (motive := fun _ => Nat → List Col) (fun _ => [])
    (fun _ ih i => ct.get i :: ih (i+1)) n
end Seven.Pilot

