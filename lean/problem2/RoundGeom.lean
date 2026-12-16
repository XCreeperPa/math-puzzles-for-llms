import Single
open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {P Q : Placement n} {bs : List Bar} {a : Bar}

variable {M : ℕ}

def mid (n : ℕ) := pt (B n/2) (B n/2)

def delta (M : ℕ) : ℝ := π/(2*M)

def spiral (n : ℕ) (a : Bar) : Bar :=
  {a with x := n*d-a.y-d, y := a.x, w := d, h := a.w}

def Top (n : ℕ) (bs : List Bar) := ∀ a ∈ bs, a.y+a.h ≤ (n:ℤ)*d

structure Spec (n : ℕ) (bs : List Bar) (M : ℕ) : Prop where
  pos : 0 < M
  shape : ∀ a ∈ bs, (a.h:ℝ) = 1000000 ∧ 2*(a.x:ℝ)+a.w = B n
  disk : ∀ a ∈ bs, ∀ p, Inside a p →
    (X p-B n/2)^2+(Y p-B n/2)^2 < (B n/2)^2
  gap : ∀ a ∈ bs, ∀ b ∈ bs, a.i < b.i → ∀ p, Inside a p →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ delta M → Y (rot (mid n) θ p) ≤ b.y
  top : Top n (bs.map (spiral n))

theorem spinSpec (h : spin (n*d) bs M = true) : Spec n bs M := by
  simp only [spin,Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hm,_⟩,h⟩
  have H (a) (ha : a ∈ bs) := (h a ha).1
  have center : ((↑n*d/2 : ℤ):ℝ) = B n/2 := by
    have hh : (↑n*d/2:ℤ) = ↑n*500000 := by unfold d; omega
    rw [hh]; unfold B; push_cast; ring
  have shape (a) (ha : a ∈ bs) : (a.h:ℝ) = 1000000 ∧ 2*(a.x:ℝ)+a.w = B n := by
    obtain ⟨⟨hh,hx⟩,_⟩ := H a ha
    unfold d at hh hx
    unfold B
    exact ⟨by exact_mod_cast hh,by exact_mod_cast hx⟩
  have rad (a) (ha : a ∈ bs) :
      (a.w:ℝ)*a.w+4*max |(a.y:ℝ)+1000000-B n/2| |(a.y:ℝ)-B n/2| *
      max |(a.y:ℝ)+1000000-B n/2| |(a.y:ℝ)-B n/2| ≤ B n*B n := by
    have hr := (H a ha).2
    apply_fun (fun j : ℤ => (j:ℝ)) at hr using (Int.cast_mono (R := ℝ))
    unfold d B at center
    norm_num [d,B,add_sub_right_comm] at hr ⊢
    rw [center] at hr
    simpa [show (a.y:ℝ) - (n:ℝ)*1000000/2 + 1000000 - 1000000 =
       a.y - (n:ℝ)*1000000/2 by ring] using hr
  refine ⟨hm,shape,?_,?_,?_⟩
  · intro a ha p hp
    have hh := shape a ha
    unfold Inside at hp
    have hx : (X p-B n/2)^2 < ((a.w:ℝ)/2)^2 := sq_lt_sq' (by linarith) (by linarith)
    have hy : (Y p-B n/2)^2 ≤
        (max |(a.y:ℝ)+1000000-B n/2| |(a.y:ℝ)-B n/2|)^2 := by
      apply sq_le_sq.mpr
      apply le_trans _ (le_abs_self _)
      apply abs_le.mpr
      constructor
      · have h1 := le_max_right |(a.y:ℝ)+1000000-B n/2| |(a.y:ℝ)-B n/2|
        linarith [neg_le_abs ((a.y:ℝ)-B n/2)]
      · have h1 := le_max_left |(a.y:ℝ)+1000000-B n/2| |(a.y:ℝ)-B n/2|
        linarith [le_abs_self ((a.y:ℝ)+1000000-B n/2)]
    linarith only [hx,hy,rad a ha]
  · intro a ha b hb hab p hp θ ht he
    have hgap := ((h a ha).2 b hb).resolve_left (by omega)
    apply_fun (fun j : ℤ => (j:ℝ)) at hgap using (Int.cast_mono (R := ℝ))
    unfold d at center
    norm_num [d] at hgap
    rw [center] at hgap
    have hh := shape a ha
    unfold Inside at hp
    have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
    have mp : 0 < (M:ℝ) := by linarith
    have ht' : θ ≤ π/2 := he.trans (div_le_div_of_nonneg_left pi_pos.le
      (by norm_num) (by linarith))
    have hu := he.trans (step_bound mp)
    have hg : (a.w:ℝ)*(3927/(2500*M:ℝ)) +
        max 0 (-((a.y:ℝ)+1000000-B n/2))*(3927/(2500*M:ℝ))^2 ≤
        2*((b.y:ℝ)-B n/2-((a.y:ℝ)+1000000-B n/2)) := by
      field_simp
      rw [show -((((a.y:ℝ)+1000000)*2-B n)/2) = B n/2-(a.y+1000000) by ring]
      linarith only [hgap]
    have hs := spin_below (x:=X p-B n/2) (y:=Y p-B n/2)
      (by linarith) (by linarith) (by linarith) ht ht' hu hg
    simp only [mid,ry,xp,yp]
    linarith only [hs]
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    change a.x+a.w ≤ (n:ℤ)*d
    have hh := shape a ha
    have hr := rad a ha
    have hN : 0 ≤ B n := by unfold B; positivity
    have hw : (a.w:ℝ) ≤ B n := by
      by_contra! he
      nlinarith [sq_nonneg (max |(a.y:ℝ)+1000000-B n/2| |(a.y:ℝ)-B n/2|)]
    have he : (a.x:ℝ)+a.w ≤ B n := by linarith
    unfold B at he; unfold d; exact_mod_cast he

end
end Cert
