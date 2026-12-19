import East
namespace GridWalk
open Compact Gates Shadow Distance

-- Counts of guide writes in the four directed classes.
structure Four where
  u : Nat
  a : Nat
  l : Nat
  b : Nat
  deriving Repr, DecidableEq

def Four.add (x y : Four) : Four := ⟨x.u+y.u,x.a+y.a,x.l+y.l,x.b+y.b⟩
def Four.sub (x y : Four) : Four := ⟨x.u-y.u,x.a-y.a,x.l-y.l,x.b-y.b⟩
def Four.zero : Four := ⟨0,0,0,0⟩
def Four.code (x : Four) := 64*x.u + 16*x.a + 4*x.l + x.b
def Four.small (x : Four) := x.u < 4 ∧ x.a < 4 ∧ x.l < 4 ∧ x.b < 4
def Four.within (x y : Four) := x.u ≤ y.u ∧ x.a ≤ y.a ∧ x.l ≤ y.l ∧ x.b ≤ y.b

-- The arithmetically smallest debts for a given split of all unfinished
-- crossings. Particles already in the right channel need no entry write.
def requirements (n top bot x : Nat) : Four :=
  ⟨x-top,x,n-x-bot,n-x⟩

def needed (m up lo : Nat) (d : Four) : Nat :=
  m &&& (39 + (if d.u > up then 8 else 0) + (if d.l > lo then 16 else 0))

def saved (a : Nat) : Four :=
  ⟨(Packed.get a 52 == 62).toNat, (far (Packed.get a 62)).toNat,
   (Packed.get a 44 == 54).toNat, (far (Packed.get a 64)).toNat⟩

def tally (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (p x).toNat + tally p xs

def botLane (i : Nat) := i == 54 || i == 64
def nLeft (r : East) := r.pos.goals.length - tally far r.pos.ps
def topCount (ps : List Nat) := tally (· == 62) ps
def botCount (ps : List Nat) := tally botLane ps
def atU (ps : List Nat) := tally (· == 52) ps
def atL (ps : List Nat) := tally (· == 44) ps

def fits (t : Table) (r : East) (b x : Nat) : Bool :=
  let ps := r.pos.ps
  let d := requirements (nLeft r) (topCount ps) (botCount ps) x
  let mask := needed r.task (atU ps) (atL ps) d
  decide (dist t r.pos.v mask (d.sub (saved r.pos.m)).code ≤ b-1)

def possible (t : Table) (r : East) (b : Nat) :=
  !(upto (nLeft r + 1) fun x => !fits t r b x)

theorem possible_intro {t : Table} {r : East} {b x : Nat}
    (hx : x ≤ nLeft r) (ok : fits t r b x = true) : possible t r b = true := by
  unfold possible
  cases e : upto _ _ with
  | false => rfl
  | true =>
    have h := upto_elim e (i := x) (by omega)
    simp [ok] at h

end GridWalk
