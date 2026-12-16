import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Cert
open Real

-- Angular displacement of a leading bar relative to a trailing bar.
theorem step_bound {M : ℝ} (hM : 0 < M) :
    π / (2*M) ≤ 3927 / (2500*M) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_d4 hM]

-- In the upper bar's frame, the entire lower bar stays below height b.
-- t is its initial top, w its width, and u a bound for the relative angle.
theorem spin_below {x y t w b θ u : ℝ}
    (hx : x ≤ w/2) (hw : 0 ≤ w) (hy : y ≤ t)
    (hθ : 0 ≤ θ) (hquarter : θ ≤ π/2) (hu : θ ≤ u)
    (hgap : w*u + max 0 (-t)*u^2 ≤ 2*(b-t)) :
    x*sin θ + y*cos θ ≤ b := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [Real.pi_pos], hquarter⟩)
  have hcos : 1 - cos θ ≤ u^2/2 := by
    have hh := Real.cos_two_mul_eq_one_sub (θ/2)
    rw [show 2*(θ/2) = θ by ring] at hh
    nlinarith [Real.sin_sq_le_sq (x := θ/2), sq_le_sq' (by linarith : -u ≤ θ) hu]
  have h1 := mul_le_mul hx ((sin_le hθ).trans hu) hs (by linarith : 0 ≤ w/2)
  have h2 := mul_le_mul_of_nonneg_right hy hc
  have h3 := mul_le_mul (le_max_right 0 (-t)) hcos
    (sub_nonneg.mpr (cos_le_one θ)) (le_max_left 0 (-t))
  linarith

end Cert
