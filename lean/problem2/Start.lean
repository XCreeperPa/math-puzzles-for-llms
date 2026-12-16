import RoundGeom
open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {P Q : Placement n} {bs : List Bar} {a : Bar}

def start (n i : ℕ) : Bar :=
  ⟨i,i*d,i*d,(n-max i 1 : ℕ)*d,d⟩

theorem startMem {i : ℕ} (hi : i < n) : start n i ∈ initial n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem startGood (n : ℕ) : Good n (initial n) := by
  constructor
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mp hi
  · simpa [initial,List.map_map,Function.comp_def] using (List.nodup_range (n:=n))

theorem startTop (n : ℕ) : Top n (initial n) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have := List.mem_range.mp hi
  change (i:ℤ)*d+d ≤ (n:ℤ)*d
  unfold d; omega

theorem startFits (hn : 3 ≤ n) : Fits (initialPlacement n) (initial n) := by
  intro i p hp
  refine ⟨start n i.val,startMem i.isLt,rfl,?_⟩
  have hle : max i.val 1 ≤ n := by omega
  simp only [initialPlacement,standardShape,Rect] at hp
  simp only [InBar,start,Nat.cast_sub hle,X,Y]
  split at hp
  · rename_i he
    norm_num [he,d,Nat.cast_sub (show 1 ≤ n by omega)] at hp ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rename_i he
    have hi : 1 ≤ i.val := by omega
    norm_num [max_eq_left hi,d] at hp ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem startValid (hn : 3 ≤ n) : IsValid n (initialPlacement n) := by
  have H {i : Fin n} {p} (hp : p ∈ interior (initialPlacement n i)) :
      0 < X p ∧ X p < B n ∧ (i.val:ℝ)*1000000 < Y p ∧
      Y p < (i.val:ℝ)*1000000+1000000 := by
    have h := tight (startGood n) (startFits hn) (startMem i.isLt) rfl hp
    have le : max i.val 1 ≤ n := by omega
    simp only [Inside,start,Nat.cast_sub le] at h
    norm_num [d] at h
    unfold B
    have hh : (i.val:ℝ) ≤ (↑(max i.val 1):ℝ) := by exact_mod_cast le_max_left i.val 1
    push_cast at hh
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith,h.2.2⟩
  constructor
  · intro i
    apply Set.disjoint_left.mpr
    intro p hp
    obtain ⟨hx,hx',hy,hy'⟩ := H hp
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    apply wallFree hn
    unfold B at *
    exact ⟨hx,hx',by linarith,Or.inl (by linarith [Nat.cast_nonneg (α:=ℝ) i.val])⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hi := H hp
    have hj := H hq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with e|e
    · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast e
      linarith
    · have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast e
      linarith

end
end Cert
