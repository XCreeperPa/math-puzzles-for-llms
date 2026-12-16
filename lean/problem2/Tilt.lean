import Block
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

variable {q m i : ℕ}
structure Sizes (n m q : ℕ) : Prop where
  big : 43 ≤ n
  sum : n = m+q
  lo : q+2 ≤ m
  hi : m ≤ q+3

theorem Sizes.hn (s : Sizes n m q) : 3 ≤ n := by have := s.big; omega
theorem Sizes.bounds (s : Sizes n m q) :
    (43:ℝ) ≤ n ∧ (n:ℝ) = m+(q:ℝ) ∧ (q:ℝ)+2 ≤ m ∧ (m:ℝ) ≤ q+3 := by
  exact ⟨by exact_mod_cast s.big,by exact_mod_cast s.sum,
    by exact_mod_cast s.lo,by exact_mod_cast s.hi⟩

theorem castStep {i j : ℕ} (h : i < j) : (i:ℝ)+1 ≤ j := by exact_mod_cast h

theorem Sizes.short (_s : Sizes n m q) (hi : m ≤ i) (hin : i < n) :
    (m:ℝ) ≤ i ∧ (i:ℝ)+1 ≤ n := ⟨by exact_mod_cast hi, castStep hin⟩

def len (n i : ℕ) : ℝ := (n:ℝ)-max 1 (i:ℝ)
def base (n : ℕ) : Layout := fun i => block (len n i) 1 i i
def store (n m : ℕ) : Layout := fun i => block 1 ((n:ℝ)-i) ((i:ℝ)-m) i
def stocked (n m : ℕ) : Layout := fun i => if i < m then base n i else store n m i

theorem startConfig (s : Sizes n m q) : Config (initialPlacement n) (base n) := by
  intro i b p hp
  have hle : max i.val 1 ≤ n := by have := s.big; omega
  have h := Cert.startMem i.isLt
  have hf := Cert.startFits s.hn
  have hg := Cert.startGood n
  cases b
  · have he := Cert.bound hg hf h rfl (show p ∈ initialPlacement n i from hp)
    simp only [Cert.InBar,Cert.start,Nat.cast_sub hle] at he
    norm_num [Cert.d,Cert.X,Cert.Y] at he
    simp [base,block,len,lim,max_comm]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · have he := Cert.tight hg hf h rfl (show p ∈ interior (initialPlacement n i) from hp)
    simp only [Cert.Inside,Cert.start,Nat.cast_sub hle] at he
    norm_num [Cert.d,Cert.X,Cert.Y] at he
    simp [base,block,len,lim,max_comm]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem trig {α : ℝ} (h : α ∈ Icc (0:ℝ) (π/2)) :
    0 ≤ sin α ∧ sin α ≤ 1 ∧ 0 ≤ cos α ∧ cos α ≤ 1 ∧ 1 ≤ sin α+cos α := by
  have hs := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show α ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [h.1,pi_pos],h.2⟩)
  exact ⟨hs,sin_le_one _,hc,cos_le_one _,by nlinarith [sin_sq_add_cos_sq α,sin_le_one α,cos_le_one α]⟩

theorem strictDot {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ a+b)
    (hu : 0 < u) (hv : 0 < v) : 0 < u*a+v*b := by
  rcases ha.eq_or_lt with h|h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le ha) (mul_pos hv (by linarith))
  exact add_pos_of_pos_of_nonneg (mul_pos hu h) (mul_nonneg hv.le hb)

theorem sinMono {α β : ℝ} (h : 0 ≤ α) (he : α ≤ β) (hb : β ≤ π/2) :
    sin α ≤ sin β := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hb he

theorem cosMono {α β : ℝ} (h : 0 ≤ α) (he : α ≤ β) (hb : β ≤ π/2) :
    cos β ≤ cos α := cos_le_cos_of_nonneg_of_le_pi h (by linarith [pi_pos]) he

def chute (i : ℕ) : Zone := fun r t =>
  t < (i:ℝ)+1 ∧ 1 < t-r

theorem chuteSafe (hi : m ≤ i)
    {r t : ℝ} (h : chute i r t) :
    Free n (base n) (stocked n m) i r t := by
  intro j _
  constructor
  · intro _ hz
    simp [base,block,lim] at hz
    linarith [h.2]
  · intro hj hz
    simp [stocked,show ¬j < m by omega,store,block,lim] at hz
    linarith [h.1,castStep hj]

theorem tilt (sz : Sizes n m q) (hi : m ≤ i) (hin : i < n)
    {α x y r t : ℝ} (ang : α ∈ Icc (0:ℝ) (π/2))
    (hx : ((n:ℝ)-i)*cos α ≤ x)
    (hy : y ≤ (i:ℝ)+1)
    (side : (cos α ≥ sin α ∧ (i:ℝ)+1-q ≤ y-x) ∨ (y-x = (i:ℝ)+1-q+((n:ℝ)-i)*(sin α-cos α) ∧ sin α ≥ cos α))
    (hp : bar ((n:ℝ)-i) x y α true r t) :
    Room n r t ∧ Free n (base n) (stocked n m) i r t := by
  obtain ⟨u,v,hu,hv,rfl,rfl⟩ := hp
  simp [lim] at hu hv
  obtain ⟨hs,_,hc,_,hcirc⟩ := trig ang
  have left := strictDot hc hs (by linarith) (sub_pos.mpr hu.2) hv.1
  have top := strictDot hs hc hcirc hu.1 hv.1
  have hh := sz.bounds
  have hh' := sz.short hi hin
  have hd : 1 < y-u*sin α-v*cos α-(x-u*cos α+v*sin α) := by
    have hv' := mul_lt_of_lt_one_left (show 0 < sin α+cos α by linarith) hv.2
    rcases side with ⟨he,hd⟩|⟨he,le⟩
    · nlinarith [mul_nonneg hu.1.le (sub_nonneg.mpr he)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr le)]
  have hleft : 0 < x-u*cos α+v*sin α := by linarith
  refine ⟨⟨hleft,?_,by linarith,.inl (by linarith)⟩,
    chuteSafe hi ⟨by linarith,hd⟩⟩
  -- The diagonal clearance and the ceiling also imply right-wall clearance.
  linarith only [hd,top,hy,hh'.2]

end
end Large
