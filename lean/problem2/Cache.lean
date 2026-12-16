import Tilt
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

variable {q m i : ℕ}

theorem between {a b c t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ a+t*(b-a) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
    mul_nonneg ht.1 (sub_nonneg.mpr hb)]

theorem below {a b c t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ c) :
    a+t*(b-a) ≤ c := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
    mul_nonneg ht.1 (sub_nonneg.mpr hb)]

-- 两次 45° 转动之间沿对角线平移，把转心从右上角切换到左上角。
theorem put (sz : Sizes n m q) (hi : m ≤ i) (hin : i < n) :
    Job n (Free n (base n) (stocked n m) i) 5 (base n i) (store n m i) := by
  let L : ℝ := n-(i:ℝ)
  let j : ℝ := i-(m:ℝ)
  let H : ℝ := i+1
  let D : ℝ := H-L
  let W := Free n (base n) (stocked n m) i
  have hh := sz.bounds
  have hh' := sz.short hi hin
  have hi' : 1 ≤ (i:ℝ) := by linarith
  have hl : 1 ≤ L := by unfold L; linarith
  have hq : j+L = q := by unfold j L; linarith
  have hj : 0 ≤ j := by unfold j; linarith
  have hji : j ≤ i := by unfold j; linarith
  have hH : H ≤ n := hh'.2
  have hd : D-j = (i:ℝ)+1-q := by unfold D H; linarith
  have hD : D ≤ i := by unfold D H; linarith
  have hL : L+(i:ℝ) = n := by unfold L; ring
  have p4 : 0 ≤ π/4 := by positivity
  have p42 : π/4 ≤ π/2 := by linarith [pi_pos]
  have sc : sin (π/4) = cos (π/4) := by rw [sin_pi_div_four,cos_pi_div_four]
  have first : Job n W 1 (base n i) (bar L q H 0) := by
    rw [horiz,show (q:ℝ)-L = j by linarith,show H-1=i by unfold H; ring]
    unfold base len
    rw [max_eq_right hi']
    apply rectMove sz.hn
    intro x y hx hx' hy hy'
    rw [min_eq_right hji] at hx
    rw [max_eq_left hji] at hx'
    simp only [min_self,max_self] at hy hy'
    refine ⟨⟨by linarith,by linarith,by linarith,.inl (by linarith)⟩,?_⟩
    intro z _
    constructor
    · intro hz h
      simp [base,block,lim] at h
      linarith [castStep hz]
    · intro hz h
      simp [stocked,show ¬z < m by omega,store,block,lim] at h
      linarith [castStep hz]
  have second : Job n W 1 (bar L q H 0) (bar L q H (π/4)) := by
    apply turn sz.hn p4
    intro α ha r t hp
    have e := sinMono ha.1 ha.2 p42
    have f := cosMono ha.1 ha.2 p42
    refine tilt sz hi hin ⟨ha.1,ha.2.trans p42⟩ ?_ le_rfl
      (.inl ⟨by linarith,le_rfl⟩) hp
    change L*cos α ≤ _
    linarith [mul_le_of_le_one_right (show 0 ≤ L by linarith) (cos_le_one α)]
  have third : Job n W 1 (bar L q H (π/4))
      (bar L (j+L*cos (π/4)) (D+L*sin (π/4)) (π/4)) := by
    apply shift sz.hn
    intro u hu r t hp
    have e := mul_le_of_le_one_right (show 0 ≤ L by linarith) (cos_le_one (π/4))
    have f := mul_le_of_le_one_right (show 0 ≤ L by linarith) (sin_le_one (π/4))
    refine tilt sz hi hin ⟨p4,p42⟩ ?_ ?_ (.inl ⟨sc.le,?_⟩) hp
    · change L*cos (π/4) ≤ _
      exact between hu (by linarith) (by linarith)
    · change _ ≤ H
      exact below hu le_rfl (by unfold D; linarith)
    · rw [sc]
      have he : D+L*cos (π/4)-H = j+L*cos (π/4)-q := by unfold D; linarith
      rw [he]; unfold H; linarith
  have fourth : Job n W 1 (bar L (j+L*cos (π/4)) (D+L*sin (π/4)) (π/4))
      (bar L (j+L*cos (π/2)) (D+L*sin (π/2)) (π/2)) := by
    apply pivot sz.hn p42
    intro α ha r t hp
    have e := sinMono p4 ha.1 ha.2
    have f := cosMono p4 ha.1 ha.2
    refine tilt sz hi hin ⟨p4.trans ha.1,ha.2⟩ ?_ ?_ (.inr ⟨?_,by linarith⟩) hp
    · change L*cos α ≤ _; linarith
    · change _ ≤ H
      unfold D
      linarith [mul_le_of_le_one_right (show 0 ≤ L by linarith) (sin_le_one α)]
    · change _ = _ + L * _
      linarith
  have last : Job n W 1 (bar L (j+L*cos (π/2)) (D+L*sin (π/2)) (π/2)) (store n m i) := by
    rw [vert,cos_pi_div_two,sin_pi_div_two,mul_zero,add_zero,mul_one,add_sub_cancel_right]
    change Job n W 1 (block 1 L j D) (block 1 L j i)
    apply rectMove sz.hn
    intro x y hx hx' hy hy'
    simp only [min_self,max_self,min_eq_left hD,max_eq_right hD] at hx hx' hy hy'
    refine ⟨⟨by linarith,by linarith,by linarith,.inl (by linarith)⟩,?_⟩
    intro z _
    constructor
    · intro _ h
      simp [base,block,lim] at h
      linarith
    · intro hz h
      simp [stocked,show ¬z < m by omega,store,block,lim] at h
      unfold j at hx'
      linarith [castStep hz]
  exact (((first.join second).join third).join fourth).join last

theorem cache (sz : Sizes n m q) : Route n (5*n) (base n) (stocked n m) := by
  apply descend
  intro i hi
  by_cases h : i < m
  · rw [show stocked n m i = base n i by simp [stocked,h]]
    exact idle
  · rw [show stocked n m i = store n m i by simp [stocked,h]]
    exact put sz (by omega) hi

end
end Large
