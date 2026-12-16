import Single
open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {P Q : Placement n} {bs : List Bar} {a : Bar}

theorem rotAction (c : Plane) (θ t : ℝ) (p : Plane) :
    rotatePoint p c θ t = rot c (t*θ) p := by simp [rot,rotatePoint]

theorem turnResult (hn : 3 ≤ n) (hg : Good n bs) (hf : Fits P bs)
    (top : ∀ z ∈ bs, z.y+z.h ≤ (n:ℤ)*d)
    (hv : IsValid n P) (ha : a ∈ bs)
    (h : turn (n*d) a (rest bs a.i) = true) :
    Result P ({a with x := 0, y := n*d-a.w, w := d, h := a.w} :: rest bs a.i) 1
      [.rotate ⟨a.i,hg.1 a ha⟩ (pt 1000000 (B n)) (-(π/2))] := by
  simp only [turn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hax,hay⟩,hah⟩,hw⟩,hr⟩,hz⟩
  have ax : (a.x:ℝ) = 1000000 := by rw [hax]; norm_num [d]
  have ay : (a.y:ℝ) = B n-1000000 := by rw [hay]; norm_num [d,B]
  have ah : (a.h:ℝ) = 1000000 := by rw [hah]; norm_num [d]
  have width : 1000000+(a.w:ℝ) ≤ B n := by unfold d at hw; unfold B; exact_mod_cast hw
  have radius : (a.w:ℝ)*a.w+1000000*1000000 ≤ B n * B n := by
    unfold d at hr; unfold B; exact_mod_cast hr
  let c := pt 1000000 (B n)
  let i : Fin n := ⟨a.i,hg.1 a ha⟩
  let b := {a with x := 0, y := n*d-a.w, w := d, h := a.w}
  suffices Result P (update bs b False) 1 [.rotate i c (-(π/2))] by simpa [update,b] using this
  refine oneMove hn hg hf hv ha b rfl False i rfl (.rotate i c (-(π/2)))
    (fun t => rot c (t * (-(π/2)))) ?_ (fun _ => rotCont _ _) (fun _ => rotInj _ _) ?_ ?_
  · intro t j
    simp only [applyMove,rotAction,image]
  · intro t ht p hp
    simp only [Inside,ax,ay,ah] at hp
    let θ := t*(π/2)
    have hθ : 0 ≤ θ := mul_nonneg ht.1 (by positivity)
    have hθ' : θ ≤ π/2 := mul_le_of_le_one_left (by positivity) ht.2
    have hs := sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos])
    have hc := cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [Real.pi_pos],hθ'⟩)
    rw [mul_neg]
    let q := rot c (-θ) p
    have hx : X q = 1000000+(X p-1000000)*cos θ-(B n-Y p)*sin θ := by
      simp only [q,rx,c,xp,yp,cos_neg,sin_neg]; ring
    have hy : Y q = B n-(X p-1000000)*sin θ-(B n-Y p)*cos θ := by
      simp only [q,ry,c,xp,yp,cos_neg,sin_neg]; ring
    have sq := rotSq c p (-θ)
    change (X q-X c)^2+(Y q-Y c)^2 = _ at sq
    simp only [c,xp,yp] at sq
    have hsq : (X q-1000000)^2+(Y q-B n)^2 < (a.w:ℝ)*a.w+1000000*1000000 := by
      rw [sq]
      have hx' : (X p-1000000)^2 < (a.w:ℝ)^2 := sq_lt_sq' (by linarith) (by linarith)
      have hy' : (Y p-B n)^2 < (1000000:ℝ)^2 := sq_lt_sq' (by linarith) (by linarith)
      linarith
    constructor
    · change Safe n q
      have h1 : 0 < X p-1000000 := by linarith
      have h2 : 0 < B n-Y p := by linarith
      have hh : 0 < (X p-1000000)*sin θ+(B n-Y p)*cos θ := by
        rcases hs.eq_or_lt with h|h
        · have hc' : 0 < cos θ := by nlinarith [sin_sq_add_cos_sq θ]
          exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le hs) (mul_pos h2 hc')
        exact add_pos_of_pos_of_nonneg (mul_pos h1 h) (mul_nonneg h2.le hc)
      refine ⟨?_,?_,by linarith,Or.inl ?_⟩
      · nlinarith [sin_le_one θ,mul_nonneg h1.le hc]
      · nlinarith [cos_le_one θ,mul_nonneg h2.le hs]
      · have hN : 0 ≤ B n := by unfold B; positivity
        by_contra! he
        nlinarith [sq_nonneg (X q-1000000)]
    · intro z hz' hzq
      change InBar z q at hzq
      unfold InBar at hzq
      have hzsq := hz z hz'
      apply_fun (fun j : ℤ => (j:ℝ)) at hzsq using (Int.cast_mono (R := ℝ))
      norm_num [d] at hzsq
      have hx' : (max 0 (max ((z.x:ℝ)-1000000) (1000000-z.x-z.w)))^2 ≤ (X q-1000000)^2 := by
        apply sq_le_sq.mpr
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (abs_nonneg _) (max_le
          (by linarith [le_abs_self (X q-1000000)]) (by linarith [neg_le_abs (X q-1000000)]))
      have hy' : (B n-z.y-z.h)^2 ≤ (Y q-B n)^2 := by
        apply sq_le_sq.mpr
        have : (z.y:ℝ)+z.h ≤ B n := by
          have hh := top z (List.mem_filter.mp hz').1
          unfold d at hh; unfold B; exact_mod_cast hh
        rw [abs_of_nonneg (by linarith : 0 ≤ B n-z.y-z.h)]
        linarith [neg_le_abs (Y q-B n)]
      unfold B at *
      linarith only [hsq,hx',hy',hzsq]
  · intro p hp
    simp only [InBar,ax,ay,ah] at hp
    simp [InBar,b,c,rx,ry,d,B,sin_neg,cos_neg] at *
    constructor
    all_goals first | linarith | exact ⟨by linarith,by linarith,by linarith⟩

end
end Cert
