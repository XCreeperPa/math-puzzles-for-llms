import Bridge
open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {P Q : Placement n} {bs : List Bar} {a : Bar}

def rest (bs : List Bar) (i : ℕ) := bs.filter (fun z => z.i != i)

def update (bs : List Bar) (b : Bar) (gone : Prop) [Decidable gone] :=
  if gone then rest bs b.i else b :: rest bs b.i

theorem updGood (hg : Good n bs) (b : Bar) (hi : b.i < n)
    (gone : Prop) [Decidable gone] : Good n (update bs b gone) := by
  have nd : ((rest bs b.i).map Bar.i).Nodup :=
    hg.2.sublist ((List.filter_sublist).map _)
  have hr : ∀ z ∈ rest bs b.i, z.i < n :=
    fun z hz => hg.1 z (List.mem_filter.mp hz).1
  unfold update
  split
  · exact ⟨hr,nd⟩
  · refine ⟨?_,List.nodup_cons.mpr ⟨?_,nd⟩⟩
    · simpa using And.intro hi hr
    · simp [rest]

def Safe (n : ℕ) (p : Plane) :=
  0 < X p ∧ X p < B n ∧ Y p < B n ∧
    (0 < Y p ∨ (B n-2000000 < X p ∧ X p < B n-1000000))

def Result (P : Placement n) (bs : List Bar) (k : ℕ) (ms : List (Move n)) :=
  Good n bs ∧ ∃ Q, Path P Q k ms ∧ IsValid n Q ∧ Fits Q bs

theorem oneMove (hn : 3 ≤ n) (hg : Good n bs) (hf : Fits P bs)
    (hv : IsValid n P) (ha : a ∈ bs)
    (b : Bar) (hb : b.i = a.i) (gone : Prop) [Decidable gone]
    (i : Fin n) (hi : a.i = i.val) (m : Move n) (f : ℝ → Plane → Plane)
    (hm : ∀ t j, applyMove P m t j = if j = i then f t '' P i else P j)
    (hc : ∀ t, Continuous (f t)) (hinj : ∀ t, Function.Injective (f t))
    (safe : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, Inside a p → Safe n (f t p) ∧
      ∀ z ∈ rest bs a.i, ¬ InBar z (f t p))
    (final : ∀ p, InBar a p → InBar b (f 1 p) ∧ (gone → Y (f 1 p) ≤ 0)) :
    Result P (update bs b gone) 1 [m] := by
  have legal : IsLegalMove P m := by
    intro t ht
    have main {p} (hp : p ∈ interior (applyMove P m t i)) :
        Safe n p ∧ ∀ z ∈ rest bs a.i, ¬ InBar z p := by
      rw [hm,ite_eq_left rfl] at hp
      obtain ⟨q,hq,rfl⟩ := imageInt (hc t) (hinj t) hp
      exact safe t ht q (tight hg hf ha hi hq)
    have sep (j : Fin n) (hj : j ≠ i) :
        Disjoint (interior (applyMove P m t i)) (interior (applyMove P m t j)) := by
      apply Set.disjoint_left.mpr
      intro p hp hpj
      rw [hm, ite_eq_right hj] at hpj
      obtain ⟨z,hz,eq,hz'⟩ := hf j p (interior_subset hpj)
      exact (main hp).2 z (List.mem_filter.mpr ⟨hz,by simp [eq,hi,Fin.val_ne_of_ne hj]⟩) hz'
    constructor
    · intro j
      by_cases h : j = i
      · subst j
        exact Set.disjoint_left.mpr fun _ hp => wallFree hn (main hp).1
      rw [hm, ite_eq_right h]
      exact hv.wall j
    · intro j k hjk
      by_cases h : j = i
      · subst j; exact sep k hjk.symm
      by_cases h' : k = i
      · subst k; exact (sep j h).symm
      rw [hm,hm,ite_eq_right h,ite_eq_right h']
      exact hv.pairwise j k hjk
  refine ⟨updGood hg b (hb ▸ hg.1 a ha) gone, _, Path.single legal, nextValid legal, ?_⟩
  intro j p hp
  have hp' := nextSub P m j hp
  rw [hm] at hp'
  split at hp'
  · subst j
    obtain ⟨q,hq,rfl⟩ := hp'
    have hng : ¬gone := by
      intro h
      have hout : IsOutside n (applyMove P m 1 i) := by
        apply Set.disjoint_left.mpr
        intro r hr hr'
        rw [hm,ite_eq_left rfl] at hr
        obtain ⟨s,hs,rfl⟩ := hr
        exact (boxHigh hr').not_ge ((final s (bound hg hf ha hi hs)).2 h)
      simp [nextPlacement,removeOutside,hout] at hp
    exact ⟨b, by simp [update,hng],hb.trans hi,(final q (bound hg hf ha hi hq)).1⟩
  · rename_i hj
    obtain ⟨z,hz,eq,hz'⟩ := hf j p hp'
    have hr : z ∈ rest bs b.i := List.mem_filter.mpr
      ⟨hz,by simp [eq,hb,hi,Fin.val_ne_of_ne hj]⟩
    exact ⟨z,by unfold update; split <;> simp [hr],eq,hz'⟩

def rot (c : Plane) (θ : ℝ) (p : Plane) := rotatePoint p c θ 1
theorem rx (c p : Plane) (θ : ℝ) :
    X (rot c θ p) = X c + (X p - X c)*cos θ - (Y p - Y c)*sin θ := by
  change (c 0 + (p 0 - c 0)*cos (1*θ) - (p 1-c 1)*sin (1*θ))*1000000 = _
  unfold X Y
  rw [one_mul]; ring
theorem ry (c p : Plane) (θ : ℝ) :
    Y (rot c θ p) = Y c + (X p - X c)*sin θ + (Y p - Y c)*cos θ := by
  change (c 1 + (p 0 - c 0)*sin (1*θ) + (p 1-c 1)*cos (1*θ))*1000000 = _
  unfold X Y
  rw [one_mul]; ring

theorem pext {p q : Plane} (hx : X p = X q) (hy : Y p = Y q) : p = q := by
  unfold X at hx
  unfold Y at hy
  ext i
  fin_cases i
  · exact mul_right_cancel₀ (by norm_num : (1000000:ℝ) ≠ 0) hx
  · exact mul_right_cancel₀ (by norm_num : (1000000:ℝ) ≠ 0) hy

@[simp] theorem rotZero (c p : Plane) : rot c 0 p = p := by
  apply pext <;> simp [rx,ry]

theorem rotAdd (c p : Plane) (u v : ℝ) : rot c u (rot c v p) = rot c (u+v) p := by
  apply pext <;> simp only [rx,ry,sin_add,cos_add] <;> ring

theorem rotInj (c : Plane) (θ : ℝ) : Function.Injective (rot c θ) := by
  intro p q h
  simpa [rotAdd] using congrArg (rot c (-θ)) h

theorem rotCont (c : Plane) (θ : ℝ) : Continuous (rot c θ) := by
  unfold rot rotatePoint
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem rotSq (c p : Plane) (θ : ℝ) :
    (X (rot c θ p)-X c)^2+(Y (rot c θ p)-Y c)^2 = (X p-X c)^2+(Y p-Y c)^2 := by
  rw [rx,ry]
  linear_combination ((X p-X c)^2+(Y p-Y c)^2) * Real.sin_sq_add_cos_sq θ

end
end Cert
