import Rows
namespace Seven.Pilot
noncomputable section
def equalLines (a : FList) : FList → Bool :=
  FList.rec (motive := fun _ => FList → Bool)
    (fun b => match b with | .nil => true | _ => false)
    (fun u v x y h _ ih b => match b with
      | .nil => false
      | .cons i j r s m tail =>
        (u == i) && (v == j) && Nat.beq x r && Nat.beq y s && Nat.beq h m && ih tail) a

theorem equalLines_sound {a b : FList} (e : equalLines a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases e
  | cons u v x y h t ih =>
    cases b with
    | nil => cases e
    | cons i j r s m tl =>
      change ((u == i) && (v == j) && Nat.beq x r && Nat.beq y s && Nat.beq h m &&
        equalLines t tl) = true at e
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at e
      obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,he⟩ := e
      rw [ih he]

def cachedPlane (k l : K) (a b : Arc) (r : RayCert) (f : FList)
    (ok : equalLines (fastCertFList (a.cloud k) (b.cloud l) r) f = true) : Plane where
  a := a
  b := b
  lines := fun i j => if i = k ∧ j = l then f else fastCertFList (a.cloud i) (b.cloud j) r
  spec := by
    intro i j
    refine ⟨r,?_⟩
    split
    · next eq => obtain ⟨rfl,rfl⟩ := eq; exact (equalLines_sound ok).symm
    · rfl
end
end Seven.Pilot
