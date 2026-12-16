import Angles
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

variable {m q i : ℕ} {θ : ℝ}

def raised (n q : ℕ) : Plan := fun i => (n,(q:ℝ)+i+1)
def ready (n q : ℕ) : Plan := fun i =>
  (len n i, if i = 0 then (q:ℝ) else (q:ℝ)+i+1)

theorem raisedEq : longs n m q = line n m (raised n q) 0 := by
  funext i
  simp only [longs,high,line,raised,horiz,len]
  rw [show (n:ℝ)-((n:ℝ)-max 1 (i:ℝ)) = max 1 (i:ℝ) by ring,add_sub_cancel_right]

theorem raisedFrame (sz : Sizes n m q) : Frame n m (raised n q) 0 := by
  have hh := sz.bounds
  constructor
  · exact ⟨le_rfl,by positivity⟩
  · intro i hi
    have h1 := Nat.cast_nonneg (α:=ℝ) i
    have h2 := Nat.cast_nonneg (α:=ℝ) q
    have h3 := castStep hi
    simp only [Bound,raised,len,cos_zero,sin_zero,mul_zero,mul_one]
    exact ⟨by linarith [le_max_left (1:ℝ) (i:ℝ)],by linarith,by linarith,by linarith⟩
  · intro i j he _
    simp only [proj,ax,raised,cos_zero,sin_zero,mul_zero,mul_one]
    linarith [castStep he]

theorem readyFrame (sz : Sizes n m q) (ha : θ ∈ Icc (0:ℝ) (π/2))
    (hs : sin θ ≤ 0.45) :
    Frame n m (ready n q) θ := by
  have hh := sz.bounds
  obtain ⟨hs0,hs1,hc0,hc1,he⟩ := trig ha
  refine ⟨ha,?_,?_⟩
  · intro i hi
    have h1 := Nat.cast_nonneg (α:=ℝ) i
    have h2 := castStep hi
    have hl : 0 ≤ len n i := by
      unfold len
      exact sub_nonneg.mpr (max_le (by linarith) (by linarith))
    have hL : len n i ≤ (n:ℝ)-1 := by
      unfold len; linarith [le_max_left (1:ℝ) (i:ℝ)]
    have h3 := mul_le_mul hL hs hs0 (show (0:ℝ) ≤ n-1 by linarith)
    simp only [Bound,ready]
    refine ⟨mul_le_of_le_one_right hl hc1,by linarith,?_,?_⟩ <;> split <;> linarith
  · intro i j hij _
    have hj : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hj' : j ≠ 0 := by omega
    simp only [proj,ax,ready,len,hj',↓reduceIte,max_eq_right hj]
    by_cases hi : i = 0
    · subst i
      simp only [Nat.cast_zero,max_eq_left zero_le_one,↓reduceIte]
      linarith [mul_le_mul_of_nonneg_right hj hs0,mul_le_mul_of_nonneg_right hj hc0]
    · have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
      simp only [hi,↓reduceIte,max_eq_right hi']
      linarith [mul_le_mul_of_nonneg_right (castStep hij) hs0,
        mul_le_mul_of_nonneg_right (castStep hij) hc0]

theorem longPhase (sz : Sizes n m q) :
    Route n (12*n) (longs n m q) (line n m (grid₄ n) (π/2)) := by
  have f := readyFrame sz (θ:=0) ⟨le_rfl,by positivity⟩ (by norm_num)
  obtain ⟨ha,sa,la,ua⟩ := data₁
  have g := readyFrame sz ha sa.le
  have f2 : Frame n m (grid₂ n) a₁ := by
    apply gridFrame sz ha ua <;> linarith
  rw [raisedEq,show 12*n = 2*n+1*n+2*n+7*n by omega]
  exact (((reorder sz (raisedFrame sz) f).join (spinAll sz f g ha.1)).join
    (reorder sz g f2)).join (middle sz)

end
end Large
