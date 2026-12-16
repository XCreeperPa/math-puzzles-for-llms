import Single
open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {P Q : Placement n} {bs : List Bar} {a : Bar}

theorem lerp {x a b w t : ℝ} (h : a < x) (h' : x < a+w)
    (ht : t ∈ Icc (0:ℝ) 1) :
    min a b < x+t*(b-a) ∧ x+t*(b-a) < max a b+w := by
  rcases ht with ⟨ht,hu⟩
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab,max_eq_right hab]
    constructor <;> nlinarith
  · rw [min_eq_right hab,max_eq_left hab]
    constructor <;> nlinarith

theorem slideResult (hn : 3 ≤ n) (hg : Good n bs) (hf : Fits P bs)
    (hv : IsValid n P) (ha : a ∈ bs) (x y : ℤ)
    (h : slide (n*d) a {a with x,y} (rest bs a.i) = true) :
    Result P (update bs {a with x,y} (y+a.h ≤ 0)) 1
      [.translate ⟨a.i,hg.1 a ha⟩ (pt ((x:ℝ)-a.x) ((y:ℝ)-a.y))] := by
  simp only [slide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  let v := pt ((x:ℝ)-a.x) ((y:ℝ)-a.y)
  refine oneMove hn hg hf hv ha {a with x,y} rfl (y+a.h ≤ 0) ⟨_,hg.1 a ha⟩ rfl (.translate ⟨_,hg.1 a ha⟩ v)
    (fun t p => translatePoint p v t) (fun _ _ => rfl)
    (by intro t; unfold translatePoint; fun_prop)
    (fun _ _ _ h => add_right_cancel h) ?_ ?_
  · intro t ht p hp
    rcases hp with ⟨hx,hx',hy,hy'⟩
    have tx : X (translatePoint p v t) = X p+t*((x:ℝ)-a.x) := by
      change (p 0 + t*(((x:ℝ)-a.x)/1000000))*1000000 = _
      unfold X; ring
    have ty : Y (translatePoint p v t) = Y p+t*((y:ℝ)-a.y) := by
      change (p 1 + t*(((y:ℝ)-a.y)/1000000))*1000000 = _
      unfold Y; ring
    have xx := lerp (b:=(x:ℝ)) hx hx' ht
    have yy := lerp (b:=(y:ℝ)) hy hy' ht
    rw [← tx] at xx
    rw [← ty] at yy
    rcases h with ⟨⟨⟨⟨hl,hr⟩,hu⟩,hg'⟩,hz⟩
    constructor
    · refine ⟨lt_of_le_of_lt ?_ xx.1,lt_of_lt_of_le xx.2 ?_,lt_of_lt_of_le yy.2 ?_,?_⟩
      · exact_mod_cast hl
      · unfold B; unfold d at hr; exact_mod_cast hr
      · unfold B; unfold d at hu; exact_mod_cast hu
      rcases hg' with hb|⟨h1,h2⟩
      · left; exact lt_of_le_of_lt (by exact_mod_cast hb) yy.1
      right
      unfold B
      unfold d at h1 h2
      apply_fun (fun z : ℤ => (z:ℝ)) at h1 h2 using (Int.cast_mono (R := ℝ))
      norm_num at h1 h2
      constructor <;> linarith
    · intro z hz' hbar
      rcases hbar with ⟨zl,zr,zb,zu⟩
      have sep : max (a.x:ℝ) x + a.w ≤ z.x ∨ (z.x:ℝ)+z.w ≤ min (a.x:ℝ) x ∨
          max (a.y:ℝ) y + a.h ≤ z.y ∨ (z.y:ℝ)+z.h ≤ min (a.y:ℝ) y := by
        rcases hz z hz' with ((h|h)|h)|h
        · left; exact_mod_cast h
        · right; left; exact_mod_cast h
        · right; right; left; exact_mod_cast h
        · right; right; right; exact_mod_cast h
      rcases sep with h|h|h|h <;> linarith
  · intro p hp
    have tx : X (translatePoint p v 1) = X p+((x:ℝ)-a.x) := by
      change (p 0 + 1*(((x:ℝ)-a.x)/1000000))*1000000 = _
      unfold X; ring
    have ty : Y (translatePoint p v 1) = Y p+((y:ℝ)-a.y) := by
      change (p 1 + 1*(((y:ℝ)-a.y)/1000000))*1000000 = _
      unfold Y; ring
    simp only [InBar,tx,ty] at hp ⊢
    refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,fun h => ?_⟩
    have hh : (y:ℝ)+a.h ≤ 0 := by exact_mod_cast h
    linarith

end
end Cert
