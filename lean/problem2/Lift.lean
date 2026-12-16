import Cache
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

variable {m q i : ℕ}

def high (n q : ℕ) : Layout := fun i => block (len n i) 1 (max 1 (i:ℝ)) ((q:ℝ)+i)
def lifted (n m q : ℕ) : Layout := fun i => if i < m then high n q i else store n m i
def longs (n m q : ℕ) : Layout := fun i => if i < m then high n q i else void

theorem liftAll (sz : Sizes n m q) :
    Route n (1*n) (stocked n m) (lifted n m q) := by
  apply descend
  intro i hi
  by_cases he : i < m
  · rw [show stocked n m i = base n i by simp [stocked,he],
        show lifted n m q i = high n q i by simp [lifted,he]]
    unfold high base
    apply rectMove sz.hn
    intro x y hx hx' hy hy'
    have e := sz.bounds
    have g := castStep he
    have f : (i:ℝ) ≤ max 1 (i:ℝ) := le_max_right _ _
    have hp : (i:ℝ) ≤ (q:ℝ)+i := by linarith [Nat.cast_nonneg (α:=ℝ) q]
    simp only [min_eq_left f,max_eq_right f,min_eq_left hp,max_eq_right hp,len] at hx hx' hy hy'
    refine ⟨⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],by linarith,by linarith,
      .inl (by linarith [Nat.cast_nonneg (α:=ℝ) i])⟩,?_⟩
    intro j _
    constructor
    · intro hji h
      simp [stocked,show j < m by omega,base,block,lim] at h
      linarith [castStep hji]
    · intro hij h
      by_cases hj : j < m
      · simp [lifted,hj,high,block,lim] at h
        linarith [castStep hij]
      · simp [lifted,hj,store,block,lim] at h
        linarith
  · rw [show stocked n m i = store n m i by simp [stocked,he],
        show lifted n m q i = store n m i by simp [lifted,he]]
    exact idle

theorem drainOne (sz : Sizes n m q) (hi : m ≤ i) (hin : i < n) :
    Job n (Free n (longs n m q) (lifted n m q) i) 4 (store n m i) void := by
  let W := Free n (longs n m q) (lifted n m q) i
  let j : ℝ := (i:ℝ)-m
  let L : ℝ := (n:ℝ)-i
  have hh := sz.bounds
  have hh' := sz.short hi hin
  have hj : 0 ≤ j := by unfold j; linarith
  have hj' : j+(m:ℝ) = i := by unfold j; ring
  have hl : L+(i:ℝ) = n := by unfold L; ring
  have hL : L ≤ q := by linarith
  have hn : (0:ℝ) ≤ n-2 := by linarith
  have hi' : (0:ℝ) ≤ i := by linarith
  have low (x y : ℝ) (hy : y < L) : W x y := by
    intro z _
    constructor
    · intro _ h
      by_cases hz : z < m
      · simp [longs,hz,high,block,lim] at h
        linarith [Nat.cast_nonneg (α:=ℝ) z]
      · simp [longs,hz,void] at h
    · intro hz h
      simp [lifted,show ¬z < m by omega,store,block,lim] at h
      linarith [castStep hz]
  have left (x y : ℝ) (hx : x < j+1) (hy : (i:ℝ) < y ∨ x < 1) : W x y := by
    intro z _
    constructor
    · intro _ h
      by_cases hz : z < m
      · simp [longs,hz,high,block,lim] at h
        rcases hy with hy|hy <;> linarith [le_max_right (1:ℝ) (z:ℝ),le_max_left (1:ℝ) (z:ℝ)]
      · simp [longs,hz,void] at h
    · intro hz h
      simp [lifted,show ¬z < m by omega,store,block,lim] at h
      linarith [castStep hz]
  have h1 : Job n W 1 (block 1 L j i) (block 1 L 0 i) := by
    apply rectMove sz.hn
    intro x y hx hx' hy hy'
    simp only [min_eq_right hj,max_eq_left hj,min_self,max_self] at hx hx' hy hy'
    exact ⟨⟨hx,by linarith,by linarith,.inl (by linarith)⟩,left x y hx' (.inl hy)⟩
  have h2 : Job n W 1 (block 1 L 0 i) (block 1 L 0 0) := by
    apply rectMove sz.hn
    intro x y hx hx' hy hy'
    simp only [min_eq_right hi',max_eq_left hi',min_self,max_self] at hx hx' hy hy'
    exact ⟨⟨hx,by linarith,by linarith,.inl hy⟩,left x y (by linarith) (.inr (by linarith))⟩
  have h3 : Job n W 1 (block 1 L 0 0) (block 1 L (n-2) 0) := by
    apply rectMove sz.hn
    intro x y hx hx' hy hy'
    simp only [min_eq_left hn,max_eq_right hn,min_self,max_self] at hx hx' hy hy'
    exact ⟨⟨hx,by linarith,by linarith,.inl hy⟩,low x y (by linarith)⟩
  have h4 : Job n W 1 (block 1 L (n-2) 0) void := by
    apply exitMove sz.hn (by linarith) (by linarith)
    intro x y _ _ hy
    exact low x y (by linarith)
  exact ((h1.join h2).join h3).join h4

theorem drain (sz : Sizes n m q) : Route n (4*n) (lifted n m q) (longs n m q) := by
  apply ascend
  intro i hi
  by_cases h : i < m
  · rw [show lifted n m q i = high n q i by simp [lifted,h],
        show longs n m q i = high n q i by simp [longs,h]]
    exact idle
  · rw [show lifted n m q i = store n m i by simp [lifted,h],
        show longs n m q i = void by simp [longs,h]]
    exact drainOne sz (by omega) hi

theorem shortPhase (sz : Sizes n m q) : Route n (10*n) (base n) (longs n m q) := by
  rw [show 10*n = 5*n+1*n+4*n by omega]
  exact ((cache sz).join (liftAll sz)).join (drain sz)

end
end Large
