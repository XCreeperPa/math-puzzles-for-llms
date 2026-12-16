import Cert
import Problem2
import Spin
import Mathlib.Tactic.FinCases

open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {P Q R : Placement n}
def X (p : Plane) := p 0 * 1000000
def Y (p : Plane) := p 1 * 1000000
def pt (x y : ℝ) : Plane := !₂[x/1000000, y/1000000]
@[simp] theorem xp (x y : ℝ) : X (pt x y) = x := by
  change x / 1000000 * 1000000 = x
  ring
@[simp] theorem yp (x y : ℝ) : Y (pt x y) = y := by
  change y / 1000000 * 1000000 = y
  ring

def B (n : ℕ) : ℝ := n * 1000000
def InBar (a : Bar) (p : Plane) : Prop :=
  a.x ≤ X p ∧ X p ≤ (a.x:ℝ)+a.w ∧ a.y ≤ Y p ∧ Y p ≤ (a.y:ℝ)+a.h
def Inside (a : Bar) (p : Plane) : Prop :=
  a.x < X p ∧ X p < (a.x:ℝ)+a.w ∧ a.y < Y p ∧ Y p < (a.y:ℝ)+a.h

theorem strict {p : Plane} {S : Set Plane} (hp : p ∈ interior S)
    {a b c e : ℝ} (h : ∀ q ∈ S, a ≤ X q ∧ X q ≤ b ∧ c ≤ Y q ∧ Y q ≤ e) :
    a < X p ∧ X p < b ∧ c < Y p ∧ Y p < e := by
  let v : Plane := !₂[1,1]
  have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  have hm : (0:ℝ) ∈ (fun t : ℝ => p + t • v) ⁻¹' interior S := by simpa using hp
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hc) _ hm
  have H (t : ℝ) (ht : |t| < ε) := h (p + t • v) (interior_subset
    (he (show t ∈ Metric.ball (0:ℝ) ε by simpa [Metric.mem_ball, Real.dist_eq] using ht)))
  have h1 := H (ε/2) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h2 := H (-ε/2) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  change a ≤ (p 0 + ε/2 * 1) * 1000000 ∧ (p 0 + ε/2 * 1) * 1000000 ≤ b ∧
    c ≤ (p 1 + ε/2 * 1) * 1000000 ∧ (p 1 + ε/2 * 1) * 1000000 ≤ e at h1
  change a ≤ (p 0 + -ε/2 * 1) * 1000000 ∧ (p 0 + -ε/2 * 1) * 1000000 ≤ b ∧
    c ≤ (p 1 + -ε/2 * 1) * 1000000 ∧ (p 1 + -ε/2 * 1) * 1000000 ≤ e at h2
  unfold X Y
  constructor <;> [skip; refine ⟨?_,?_,?_⟩] <;> linarith

theorem wallFree (hn : 3 ≤ n) {p : Plane}
    (h : 0 < X p ∧ X p < B n ∧ Y p < B n ∧
      (0 < Y p ∨ (B n-2000000 < X p ∧ X p < B n-1000000))) :
    p ∉ Wall n := by
  simp only [Wall, mem_union, Rect, mem_ofPred_eq, Nat.cast_zero,
    Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_ofNat, Nat.cast_one]
  unfold X Y B at h
  intro H
  rcases h with ⟨h1,h2,h3,h4|h4⟩ <;> rcases H with (((H|H)|H)|H)|H <;> linarith

theorem boxHigh {p : Plane} (h : p ∈ interior (Box n)) : 0 < Y p := by
  have H := strict (a:=0) (b:=B n) (c:=0) (e:=B n) h (by
    intro q hq
    simp only [Box, Rect, mem_ofPred_eq, Nat.cast_zero] at hq
    unfold X Y B
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  exact H.2.2.1

theorem imageInt {f : Plane → Plane} (hc : Continuous f) (hi : Function.Injective f)
    {S : Set Plane} {p : Plane} (hp : p ∈ interior (f '' S)) :
    ∃ q ∈ interior S, f q = p := by
  obtain ⟨q,hq,rfl⟩ := interior_subset hp
  have sub : f ⁻¹' interior (f '' S) ⊆ S := by
    intro r hr
    obtain ⟨s,hs,he⟩ := interior_subset (show f r ∈ interior (f '' S) from hr)
    rwa [← hi he]
  exact ⟨q, interior_maximal sub (isOpen_interior.preimage hc) hp, rfl⟩

def Fits (P : Placement n) (bs : List Bar) :=
  ∀ i : Fin n, ∀ p ∈ P i, ∃ a ∈ bs, a.i = i.val ∧ InBar a p

def Good (n : ℕ) (bs : List Bar) :=
  (∀ a ∈ bs, a.i < n) ∧ (bs.map Bar.i).Nodup

theorem uniqueBar {bs : List Bar} (hg : Good n bs) {a b : Bar}
    (ha : a ∈ bs) (hb : b ∈ bs) (hi : a.i = b.i) : a = b := by
  exact List.inj_on_of_nodup_map hg.2 ha hb hi

theorem bound {bs : List Bar} (hg : Good n bs) (hf : Fits P bs)
    {a : Bar} (ha : a ∈ bs) {i : Fin n} (hi : a.i = i.val)
    {p : Plane} (hp : p ∈ P i) : InBar a p := by
  obtain ⟨b,hb,eq,h⟩ := hf i p hp
  rwa [uniqueBar hg ha hb (hi.trans eq.symm)]

theorem tight {bs : List Bar} (hg : Good n bs) (hf : Fits P bs)
    {a : Bar} (ha : a ∈ bs) {i : Fin n} (hi : a.i = i.val)
    {p : Plane} (hp : p ∈ interior (P i)) : Inside a p :=
  strict hp fun _ => bound hg hf ha hi

theorem nextSub (P : Placement n) (m : Move n) (i : Fin n) :
    nextPlacement P m i ⊆ applyMove P m 1 i := by
  unfold nextPlacement removeOutside
  split <;> simp

theorem nextValid {m : Move n} (h : IsLegalMove P m) : IsValid n (nextPlacement P m) := by
  have v := h 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨fun i => (v.wall i).mono_left (interior_mono (nextSub P m i)),
    fun i j hij => (v.pairwise i j hij).mono (interior_mono (nextSub P m i))
      (interior_mono (nextSub P m j))⟩

inductive Path : Placement n → Placement n → ℕ → List (Move n) → Prop
  | nil (P : Placement n) : Path P P 0 []
  | single {P : Placement n} {m : Move n} : IsLegalMove P m → Path P (nextPlacement P m) 1 [m]
  | join {P Q R : Placement n} {a b : ℕ} {u v : List (Move n)} :
      Path P Q a u → Path Q R b v → Path P R (a+b) (u++v)

theorem Path.finish {k u} (h : Path P Q k u) {s} (hs : SolvesFrom Q s) :
    SolvesFrom P (u++s) ∧ u.length = k := by
  induction h generalizing s with
  | nil => exact ⟨hs,rfl⟩
  | @single P m hm => exact ⟨⟨hm,hs⟩,rfl⟩
  | join _ _ ih jh =>
    obtain ⟨hu,eu⟩ := jh hs
    obtain ⟨ht,et⟩ := ih hu
    rw [List.append_assoc,List.length_append,eu,et]
    exact ⟨ht,rfl⟩

end
end Cert
