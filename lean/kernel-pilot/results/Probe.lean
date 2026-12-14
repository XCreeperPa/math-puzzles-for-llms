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

structure Block where
  a : Arc
  b : Arc
  ray : RayCert
  hits : List Hit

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

def every {α : Type} (f : α → Bool) (es : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih =>
    match f x with
    | true => ih
    | false => false) es

def go (k l : K) (s : Nat) (b : Block) : Bool :=
  every (one b.a b.b s (fastCertFList (b.a.cloud k) (b.b.cloud l) b.ray)) b.hits
end Seven.Pilot
end
