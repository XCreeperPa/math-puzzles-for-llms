import Gates
namespace GridWalk.Distance
open Gates

-- The six bits ask for first visits to the three targets, opening the two
-- gates, and visiting the fourth western site, respectively.
def cleared (v w : Nat) := goal w + 8 * opens v w + (if w == 5 then 32 else 0)
def after (mask v w : Nat) := mask &&& (63 ^^^ cleared v w)

-- Two bits per type of compulsory write, in order U, A, L, B from high to low.
def weight (v w : Nat) :=
  if v == 52 && w == 62 then 64 else
  if v == 62 && far w then 16 else
  if v == 44 && w == 54 then 4 else
  if v == 64 && far w then 1 else 0

def pays (d stride : Nat) := stride != 0 && d &&& (3*stride) != 0

inductive Table where
  | empty
  | leaf (data : Nat)
  | fork (left right : Table)

def Table.row : Table → Nat → Nat
  | .empty, _ => 0
  | .leaf data, _ => data
  | .fork l r, k => if k &&& 1 == 0 then l.row (k >>> 1) else r.row (k >>> 1)

def lookup (t : Table) (v mask : Nat) := t.row (128*mask+v)
def dist (t : Table) (v mask d : Nat) := Packed.get (lookup t v mask) d

def lane (a b stride deadline d : Nat) : Bool :=
  if pays d stride then
    decide (Packed.get a d ≤ 1 + max deadline (Packed.get b (d-stride)))
  else
    decide (Packed.get a d ≤ 1 + Packed.get b d)

def edge (t : Table) (v w mask : Nat) :=
  upto 256 (lane (lookup t v mask) (lookup t w (after mask v w)) (weight v w) (near w))

def block (t : Table) (v mask : Nat) :=
  (routes v).all (fun w => edge t v w mask)
def base (t : Table) := sites.all fun v => dist t v 0 0 == 0

structure Valid (t : Table) : Prop where
  zero : base t = true
  bounds : ∀ v ∈ sites, ∀ m, m < 64 → block t v m = true

theorem Valid.finish {t : Table} (h : Valid t) {v : Nat} (hv : v ∈ sites) :
    dist t v 0 0 = 0 :=
  eq_of_beq (List.all_eq_true.mp h.zero v hv)

theorem Valid.step {t : Table} (h : Valid t) {v w m d : Nat} (hv : v ∈ sites)
    (hw : w ∈ routes v) (hm : m < 64) (hd : d < 256) :
    dist t v m d ≤ 1 + if pays d (weight v w) then
        max (near w) (dist t w (after m v w) (d-weight v w))
      else dist t w (after m v w) d := by
  have chk := upto_elim (List.all_eq_true.mp (h.bounds v hv m hm) w hw) hd
  unfold lane at chk
  split at chk <;> simp_all only [dist, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]

-- A group of masks is checked in an independent kernel theorem.
def group (t : Table) (v lo len : Nat) := upto len (fun i => block t v (lo+i))

theorem group_bound {t : Table} {v lo len : Nat} (h : group t v lo len = true)
    (m : Nat) (hl : lo ≤ m) (hu : m < lo + len) : block t v m = true := by
  have a := upto_elim h (i := m-lo) (by omega)
  rwa [Nat.add_sub_of_le hl] at a

#print axioms Valid.step
end GridWalk.Distance
