import RoundGeom
import Turn
open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {P Q : Placement n} {bs : List Bar} {a : Bar}

variable {M : ℕ} {A : ℕ → ℝ}

def Located (P : Placement n) (bs : List Bar) (A : ℕ → ℝ) :=
  ∀ i : Fin n, ∀ p ∈ P i, ∃ a ∈ bs, a.i = i.val ∧
    ∃ q, InBar a q ∧ rot (mid n) (A i.val) q = p

theorem locatedInt (hg : Good n bs) (hf : Located P bs A)
    {i : Fin n} {p : Plane} (hp : p ∈ interior (P i)) :
    ∃ a ∈ bs, a.i = i.val ∧ ∃ q, Inside a q ∧ rot (mid n) (A i.val) q = p := by
  obtain ⟨a,ha,ea,_⟩ := hf i p (interior_subset hp)
  let S := {q | InBar a q}
  have sub : P i ⊆ rot (mid n) (A i.val) '' S := by
    intro r hr
    obtain ⟨b,hb,eb,h⟩ := hf i r hr
    rwa [uniqueBar hg hb ha (eb.trans ea.symm)] at h
  obtain ⟨q,hq,eq⟩ := imageInt (rotCont _ _) (rotInj _ _) (interior_mono sub hp)
  exact ⟨a,ha,ea,q,strict hq (fun _ h => h),eq⟩

theorem sweepValid (hn : 3 ≤ n) (hg : Good n bs) (spec : Spec n bs M)
    (hf : Located P bs A)
    (order : ∀ i j, i < j → A j ≤ A i ∧ A i - A j ≤ delta M) :
    IsValid n P := by
  have sep (i j : Fin n) (hij : i.val < j.val) :
      Disjoint (interior (P i)) (interior (P j)) := by
    apply Set.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨a,ha,ea,q,hq,eq⟩ := locatedInt hg hf hp
    obtain ⟨b,hb,eb,r,hr,er⟩ := locatedInt hg hf hp'
    have hh := order _ _ hij
    have h := spec.gap a ha b hb (by omega) q hq (A i.val-A j.val)
      (sub_nonneg.mpr hh.1) hh.2
    have he : rot (mid n) (A i.val-A j.val) q = r := by
      apply rotInj (mid n) (A j.val)
      rw [rotAdd,add_sub_cancel,eq,er]
    rw [he] at h
    exact hr.2.2.1.not_ge h
  constructor
  · intro i
    apply Set.disjoint_left.mpr
    intro p hp
    obtain ⟨a,ha,_,q,hq,rfl⟩ := locatedInt hg hf hp
    apply wallFree hn
    have hd := spec.disk a ha q hq
    have hs := rotSq (mid n) q (A i.val)
    simp only [mid,xp,yp] at hs ⊢
    have hN : 0 ≤ B n := by unfold B; positivity
    have hh {x y : ℝ} (h : (x-B n/2)^2+(y-B n/2)^2 < (B n/2)^2) :
        0 < x ∧ x < B n := by
      constructor <;> by_contra! he <;> nlinarith [sq_nonneg (y-B n/2)]
    have hx := hh (hs.trans_lt hd)
    rw [add_comm] at hs
    have hy := hh (hs.trans_lt hd)
    exact ⟨hx.1,hx.2,hy.2,.inl hy.1⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with lt | gt
    · exact sep _ _ lt
    · exact (sep _ _ gt).symm

def progress (u δ : ℝ) (k : ℕ) (t : ℝ) (i : ℕ) :=
  if i < k then u+δ else if i = k then u+t*δ else u

def angle (u δ : ℝ) (k i : ℕ) := if i < k then u+δ else u

theorem advance (u : ℝ) (k : Fin n) (t : ℝ)
    (hf : Located P bs (angle u (delta M) k.val)) :
    Located (applyMove P (.rotate k (mid n) (delta M)) t) bs
      (progress u (delta M) k.val t) := by
  intro i p hp
  simp only [applyMove] at hp
  split at hp
  · subst i
    obtain ⟨q,hq,rfl⟩ := hp
    obtain ⟨b,hb,eq,r,hr,rfl⟩ := hf k q hq
    refine ⟨b,hb,eq,r,hr,?_⟩
    simp [progress,angle,rotAction,rotAdd,add_comm]
  · rename_i hne
    simpa [progress,angle,Fin.val_ne_of_ne hne] using hf i p hp

def before (bs : List Bar) (k : ℕ) := (bs.filter (fun a => decide (a.i < k))).length

theorem beforeStep (k : ℕ) (hg : Good n bs) :
    before bs (k+1) = before bs k + (if k ∈ bs.map Bar.i then 1 else 0) := by
  induction bs with
  | nil => simp [before]
  | cons a l ih =>
    have nd := List.nodup_cons.mp hg.2
    have hh := ih ⟨fun b hb => hg.1 b (by simp [hb]),nd.2⟩
    unfold before at *
    by_cases he : a.i = k
    · subst k
      simp [nd.1] at hh ⊢
      omega
    · simp only [List.filter_cons, List.map_cons,List.mem_cons,Ne.symm he, false_or,
        decide_eq_true_eq]
      have eq : a.i < k+1 ↔ a.i < k := by omega
      simp only [eq]
      by_cases hh1 : a.i < k <;> simp only [hh1, ↓reduceIte,List.length_cons] <;> omega

def sweepMoves (n : ℕ) (bs : List Bar) (M : ℕ) : ℕ → List (Move n)
  | 0 => []
  | k+1 =>
    let ms := sweepMoves n bs M k
    if hk : k < n then
      if k ∈ bs.map Bar.i then ms ++ [.rotate ⟨k,hk⟩ (mid n) (delta M)] else ms
    else ms

theorem oneRound (hn : 3 ≤ n) (hg : Good n bs) (spec : Spec n bs M)
    (u : ℝ) (hf : Located P bs (fun _ => u)) (k : ℕ) (hk : k ≤ n) :
    ∃ Q, Path P Q (before bs k) (sweepMoves n bs M k) ∧ Located Q bs (angle u (delta M) k) := by
  induction k with
  | zero => exact ⟨P,by simpa [before,sweepMoves] using (Path.nil P),by simpa [Located,angle] using hf⟩
  | succ k ih =>
    obtain ⟨Q,hQ,hf'⟩ := ih (by omega)
    simp only [beforeStep k hg,sweepMoves,dite_eq_left (show k < n by omega)]
    by_cases hmem : k ∈ bs.map Bar.i <;> simp only [hmem,↓reduceIte]
    · let i : Fin n := ⟨k,by omega⟩
      let m := Move.rotate i (mid n) (delta M)
      have legal : IsLegalMove Q m := by
        intro t ht
        refine sweepValid hn hg spec (advance u i t hf') ?_
        intro a b hab
        have hd : 0 ≤ delta M := by unfold delta; positivity
        have h1 := mul_nonneg ht.1 hd
        have h2 := mul_le_of_le_one_left hd ht.2
        unfold progress
        split_ifs <;> first | omega | constructor <;> linarith
      refine ⟨_,hQ.join (Path.single legal),?_⟩
      intro j p hp
      have h := advance u i 1 hf' j p (nextSub Q m j hp)
      have e : progress u (delta M) i.val 1 j.val = angle u (delta M) (k+1) j.val := by
        simp only [progress,angle,i,one_mul]
        split_ifs <;> first | rfl | omega
      rwa [e] at h
    · rw [Nat.add_zero]
      refine ⟨Q,hQ,?_⟩
      intro j p hp
      obtain ⟨a,ha,ea,h⟩ := hf' j p hp
      have hne : j.val ≠ k := fun e => hmem (List.mem_map.mpr ⟨a,ha,ea.trans e⟩)
      have e : angle u (delta M) k j.val = angle u (delta M) (k+1) j.val := by
        unfold angle
        split_ifs <;> first | rfl | omega
      exact ⟨a,ha,ea,e ▸ h⟩

end
end Cert
