import Axis
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

variable {m q i : ℕ} {θ A D C S : ℝ}

-- The three intermediate angles have rational sine.
def a₁ := arcsin (45/100)
def a₂ := arcsin (67/100)
def a₃ := arcsin (83/100)

structure AngleData (a s l h : ℝ) : Prop where
  ang : a ∈ Icc (0:ℝ) (π/2)
  sine : sin a = s
  lo : l ≤ cos a
  hi : cos a ≤ h

theorem angleData {s l h : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hh : 0 ≤ h)
    (hl : l^2 ≤ 1-s^2) (hr : 1-s^2 ≤ h^2) : AngleData (arcsin s) s l h := by
  have ha : arcsin s ∈ Icc (0:ℝ) (π/2) :=
    ⟨arcsin_nonneg.mpr hs,arcsin_le_pi_div_two _⟩
  have h := sin_arcsin (show -1 ≤ s by linarith) hu
  have hc := (trig ha).2.2.1
  have e := sin_sq_add_cos_sq (arcsin s)
  rw [h] at e
  exact ⟨ha,h,by nlinarith,by nlinarith⟩

theorem data₁ : AngleData a₁ 0.45 0.893 0.894 := by
  unfold a₁
  rw [show (45/100:ℝ) = 0.45 by norm_num]
  apply angleData <;> norm_num

theorem data₂ : AngleData a₂ 0.67 0.742 0.743 := by
  unfold a₂
  rw [show (67/100:ℝ) = 0.67 by norm_num]
  apply angleData <;> norm_num

theorem data₃ : AngleData a₃ 0.83 0.557 0.558 := by
  unfold a₃
  rw [show (83/100:ℝ) = 0.83 by norm_num]
  apply angleData <;> norm_num

def grid (n : ℕ) (A D S : ℝ) : Plan := fun i =>
  ((n:ℝ)-1-A*i,1+((n:ℝ)-1)*S+D*i)

theorem gridFrame (sz : Sizes n m q) (hθ : θ ∈ Icc (0:ℝ) (π/2))
    (hc : cos θ ≤ C) (hs : sin θ ≤ S)
    (gap : 1 ≤ A*sin θ+D*cos θ)
    (hA : 1 ≤ A) (hD : 0 ≤ D)
    (left : 22*(A-C) ≤ 43*(1-C)-1)
    (left' : A+C ≤ 2) (top : 22*D ≤ 42*(1-S)) (top' : D ≤ 2*(1-S)) :
    Frame n m (grid n A D S) θ := by
  have hq := sz.bounds
  obtain ⟨hs0,hs1,hc0,hc1,_⟩ := trig hθ
  constructor
  · exact hθ
  · intro i hi
    have h := castStep hi
    have h0 := Nat.cast_nonneg (α:=ℝ) i
    have hi' : 2*(i:ℝ) ≤ n+1 := by linarith
    have hn : 43 ≤ (n:ℝ) := hq.1
    have hp : 0 ≤ (n:ℝ)-i := by linarith
    have hL : len n i ≤ (n:ℝ)-i := by unfold len; linarith [le_max_right (1:ℝ) (i:ℝ)]
    have hL' : len n i ≤ (n:ℝ)-1 := by unfold len; linarith [le_max_left (1:ℝ) (i:ℝ)]
    have h1 : len n i*cos θ ≤ ((n:ℝ)-i)*C :=
      mul_le_mul hL hc hc0 hp
    have h2 : len n i*sin θ ≤ ((n:ℝ)-1)*S :=
      mul_le_mul hL' hs hs0 (by linarith)
    have h3 : (A-C)*2*i ≤ (A-C)*(n+1) := by
      linarith [mul_le_mul_of_nonneg_left hi' (show 0 ≤ A-C by linarith)]
    have h4 := mul_nonneg (show 0 ≤ (n:ℝ)-43 by linarith) (sub_nonneg.mpr left')
    have h5 := mul_nonneg (show 0 ≤ (n:ℝ)-43 by linarith) (sub_nonneg.mpr top')
    simp only [Bound,grid]
    exact ⟨by linarith only [h1,h3,h4,left],
      by linarith [mul_nonneg (show 0 ≤ A by linarith) h0],
      by linarith [mul_nonneg hD h0],
      by linarith only [top,h5,mul_le_mul_of_nonneg_left hi' hD]⟩
  · intro i j hij _
    simp only [proj,ax,grid]
    have h := mul_le_mul gap (show 1 ≤ (j:ℝ)-i by linarith [castStep hij])
      zero_le_one (by linarith)
    linarith only [h]

def grid₂ (n : ℕ) := grid n 1 0.62 0.67
def grid₃ (n : ℕ) := grid n 1.15 0.32 0.83
def grid₄ (n : ℕ) := grid n 1.21 0 1

theorem middle (sz : Sizes n m q) :
    Route n (7*n) (line n m (grid₂ n) a₁) (line n m (grid₄ n) (π/2)) := by
  obtain ⟨ha,sa,la,ua⟩ := data₁
  obtain ⟨hb,sb,lb,ub⟩ := data₂
  obtain ⟨hc,sc,lc,uc⟩ := data₃
  have hab : a₁ ≤ a₂ := by unfold a₁ a₂; apply arcsin_le_arcsin; norm_num
  have hbc : a₂ ≤ a₃ := by unfold a₂ a₃; apply arcsin_le_arcsin; norm_num
  have f1 : Frame n m (grid₂ n) a₁ := by
    apply gridFrame sz ha ua <;> linarith
  have f2 : Frame n m (grid₂ n) a₂ := by
    apply gridFrame sz hb ub <;> linarith
  have f3 : Frame n m (grid₃ n) a₂ := by
    apply gridFrame sz hb ub <;> linarith
  have f4 : Frame n m (grid₃ n) a₃ := by
    apply gridFrame sz hc uc <;> linarith
  have f5 : Frame n m (grid₄ n) a₃ := by
    apply gridFrame sz hc uc <;> linarith
  have f6 : Frame n m (grid₄ n) (π/2) := by
    apply gridFrame sz ⟨by positivity,le_rfl⟩ (le_of_eq cos_pi_div_two)
    all_goals norm_num
  have route := (((spinAll sz f1 f2 hab).join (reorder sz f2 f3)).join
    (spinAll sz f3 f4 hbc)).join ((reorder sz f4 f5).join (spinAll sz f5 f6 hc.2))
  rw [show 7*n = 1*n+2*n+1*n+(2*n+1*n) by omega]
  exact route

end
end Large
