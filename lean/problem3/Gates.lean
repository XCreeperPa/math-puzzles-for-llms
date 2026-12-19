import Compact

namespace GridWalk.Gates
open Compact

-- The guide retains its position in the east. Four western states represent
-- its distance from 52 capped at four. Only crossing a gate updates access.
def gate (v : Nat) := if v == 52 then 1 else if v == 44 then 2 else 0
def board (v : Nat) : Bool := v >= 60 || v == 54 || v == 52 || v == 44
def far (v : Nat) : Bool := v >= 60 && v != 62 && v != 64
def side (v : Nat) : Bool := v < 10
def goal (v : Nat) := if v == 101 then 1 else if v == 104 then 2 else if v == 106 then 4 else 0
def gap (a b : Nat) := (a-b)+(b-a)
def taxi (p q : Nat) := gap (p/10) (q/10) + gap (p%10) (q%10)
def near (p : Nat) := min (taxi p 101) (min (taxi p 104) (taxi p 106))
def zone (v : Nat) := if board v then v else 1 + min 4 (taxi v 52)
def opens (v w : Nat) :=
  if side v then gate w else if side w then gate v else 0

def sites : List Nat :=
  [2,3,4,5,44,52,54,60,61,62,63,64,65,66,67,70,71,72,73,74,75,76,77,
   80,81,84,86,87,90,91,92,93,94,95,96,97,100,101,102,103,104,105,106,107,
   110,111,112,113,114,115,116,117]

def routes (v : Nat) : List Nat :=
  if v == 2 then [52,3,2] else if v == 3 then [2,4,3,44] else
  if v == 4 then [3,5,4] else if v == 5 then [5,4,44] else
  if v == 44 then [54,3,5,44] else if v == 52 then [62,2,52] else
  adjacent v

def upto (n : Nat) (test : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | i+1 => test i && upto i test

theorem upto_elim {n : Nat} {test : Nat → Bool} (h : upto n test = true)
    {i : Nat} (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e := Bool.and_eq_true_iff.mp h
    by_cases eq : i = n
    · exact eq.symm ▸ e.1
    · exact ih e.2 (by omega)

theorem legal_lt {v : Nat} (h : legal v = true) : v < 128 := by
  have hi := (legal_index (p := point v) h).2.2
  rwa [index_point] at hi

set_option maxHeartbeats 4000000 in
theorem mapCheck : upto 128 (fun v =>
    !legal v || (sites.contains (zone v) &&
      (adjacent v).all fun w =>
        (routes (zone v)).contains (zone w) &&
        (board v || !board w || gate w != 0) &&
        (!board v || board w || gate v != 0) &&
        (near v <= near w + 1))) = true := by
  decide +kernel

theorem zone_mem {v : Nat} (h : legal v = true) : zone v ∈ sites := by
  have e := upto_elim mapCheck (legal_lt h)
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true] at e
  exact List.contains_iff_mem.mp e.1

theorem routes_cover {v w : Nat} (h : legal v = true) (hw : w ∈ adjacent v) :
    zone w ∈ routes (zone v) ∧
    (board v = true ∨ board w = false ∨ gate w ≠ 0) ∧
    (board v = false ∨ board w = true ∨ gate v ≠ 0) ∧ near v ≤ near w + 1 := by
  have e := upto_elim mapCheck (legal_lt h)
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true] at e
  have a := List.all_eq_true.mp e.2 w hw
  simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq] at a
  exact ⟨a.1.1.1, or_assoc.mp a.1.1.2, or_assoc.mp a.1.2, a.2⟩

theorem routes_closed (v : Nat) (h : v ∈ sites) (w : Nat) (hw : w ∈ routes v) : w ∈ sites := by
  have hc : sites.all (fun p => (routes p).all sites.contains) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hc v h) w hw)

#print axioms routes_cover
end GridWalk.Gates
