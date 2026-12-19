import Gates

namespace GridWalk.Compact

-- Read a single starting slot. Neither the survivor nor newly written marks
-- can start a second read in this tick.
def dest (m p : Nat) := let q := Packed.get m p; if q == 0 then p else q
def consume (m p : Nat) :=
  if isErasable (point p) then Packed.put m p 0 else m

def consumed (s : Position) (p : Nat) : Position :=
  {s with m := consume s.m p, goals := s.goals.erase (dest s.m p)}

def liveSlot (gs : List Nat) (q : Nat) := if gs.contains q then [] else [q]

def prepend (ps : List Nat) (s : Position) := {s with ps := ps ++ s.ps}

theorem read_cons (s : Position) (p : Nat) (xs : List Nat) :
    readAll s (p :: xs) = prepend (liveSlot s.goals (dest s.m p))
      (readAll (consumed s p) xs) := by
  rw [readAll]
  change (if s.goals.contains (dest s.m p) then _ else _) = _
  by_cases hit : dest s.m p ∈ s.goals
  · rw [show s.goals.contains (dest s.m p) = true from List.contains_iff_mem.mpr hit]
    simp only [liveSlot, List.contains_iff_mem.mpr hit, ↓reduceIte]
    rfl
  · have hn : s.goals.contains (dest s.m p) = false := by simp [hit]
    rw [hn]
    simp only [liveSlot, hn, Bool.false_eq_true, ↓reduceIte, consumed, List.erase_of_not_mem hit]
    rfl

theorem consume_get (m p j : Nat) :
    Packed.get (consume m p) j =
      if j = p ∧ isErasable (point p) = true then 0 else Packed.get m j := by
  unfold consume
  split <;> simp_all [Packed.get_put]

theorem dest_other (m : Nat) {p q : Nat} (hne : p ≠ q) :
    dest (consume m p) q = dest m q := by simp [dest, consume_get, Ne.symm hne]

theorem consume_comm (m p q : Nat) :
    consume (consume m p) q = consume (consume m q) p := by
  by_cases h : p = q
  · subst q; rfl
  unfold consume
  split <;> split <;> try rfl
  rw [Packed.put.eq_def (Packed.put m p 0), Packed.put.eq_def (Packed.put m q 0),
      Packed.get_put _ _ _ _ (by decide), Packed.get_put _ _ _ _ (by decide)]
  simp only [Packed.put, h, Ne.symm h, ↓reduceIte]
  rw [Nat.xor_assoc, Nat.xor_assoc m, Nat.xor_comm ((Packed.get m p ^^^ 0) <<< (8*p))]

theorem consumed_comm (s : Position) {p q : Nat} (h : p ≠ q) :
    consumed (consumed s p) q = consumed (consumed s q) p := by
  simp only [consumed, dest_other s.m h, dest_other s.m (Ne.symm h)]
  rw [consume_comm, List.erase_comm]

theorem survivors_comm (gs : List Nat) (p q : Nat) :
    (liveSlot gs p ++ liveSlot (gs.erase p) q).Perm
      (liveSlot gs q ++ liveSlot (gs.erase q) p) := by
  by_cases h : p = q
  · subst q; exact .refl _
  by_cases hp : p ∈ gs <;> by_cases hq : q ∈ gs <;>
    simp [liveSlot, List.mem_erase_of_ne h, List.mem_erase_of_ne (Ne.symm h), hp, hq]
  exact .swap _ _ _

structure Similar (x y : Position) : Prop where
  v : x.v = y.v
  m : x.m = y.m
  ps : x.ps.Perm y.ps
  rem : x.rem = y.rem
  goals : x.goals = y.goals

theorem Similar.refl (x : Position) : Similar x x := ⟨rfl,rfl,.refl _,rfl,rfl⟩

theorem Similar.trans {x y z : Position} (h : Similar x y) (k : Similar y z) :
    Similar x z :=
  ⟨h.v.trans k.v,h.m.trans k.m,h.ps.trans k.ps,h.rem.trans k.rem,h.goals.trans k.goals⟩

theorem Similar.pre {x y : Position} {l r : List Nat} (h : Similar x y) (p : l.Perm r) :
    Similar (prepend l x) (prepend r y) :=
  ⟨h.v,h.m,p.append h.ps,h.rem,h.goals⟩

theorem prepend_prepend (xs ys : List Nat) (s : Position) :
    prepend xs (prepend ys s) = prepend (xs ++ ys) s := by simp [prepend]

theorem read_perm (s : Position) {xs ys : List Nat} (h : xs.Perm ys) :
    Similar (readAll s xs) (readAll s ys) := by
  induction h generalizing s with
  | nil => exact .refl _
  | cons p h ih =>
    rw [read_cons,read_cons]
    exact (ih _).pre (.refl _)
  | swap p q xs =>
    by_cases e : q = p
    · subst q; exact .refl _
    simp only [read_cons, prepend_prepend, consumed_comm s e]
    apply Similar.pre (.refl _)
    simp only [consumed, dest_other s.m e, dest_other s.m (Ne.symm e)]
    exact survivors_comm _ _ _
  | trans _ _ ih jk => exact (ih s).trans (jk s)

#print axioms read_perm
end GridWalk.Compact
