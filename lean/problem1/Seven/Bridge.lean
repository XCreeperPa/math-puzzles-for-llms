import Seven.Global
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! 从原题的闭点集到坐标约束。分离泛函作用在闭图形上，因此边界点也可用。 -/
noncomputable section
namespace Seven
open ShapeId

theorem standard_iff (i : ShapeId) (p : W) : vec p ∈ standardShape i ↔ shape (kind i) p := by
  cases i
  case E =>
    change dist (vec p) 0 ≤ 2 ↔ p.1^2+p.2^2 ≤ 4
    rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2),Packing.dist_sq]
    norm_num [vec]
  all_goals rfl

theorem standard_convex (i : ShapeId) : Convex ℝ (standardShape i) := by
  have hx : IsLinearMap ℝ (fun p : Plane => p 0) := ⟨by intros; rfl,by intros; rfl⟩
  have hy : IsLinearMap ℝ (fun p : Plane => p 1) := ⟨by intros; rfl,by intros; rfl⟩
  have hd : IsLinearMap ℝ (fun p : Plane => 3*p 0 + 4*p 1) := by
    constructor <;> intros <;> simp <;> ring
  have hr (x y : ℝ) := (convex_halfSpace_ge hx 0).inter
    ((convex_halfSpace_le hx x).inter ((convex_halfSpace_ge hy 0).inter (convex_halfSpace_le hy y)))
  have ht := (convex_halfSpace_ge hx 0).inter
    ((convex_halfSpace_ge hy 0).inter (convex_halfSpace_le hd 12))
  cases i
  · exact hr 5 5
  · exact hr 2 2
  · exact hr 5 2
  · exact (convex_halfSpace_ge hx 0).inter ((convex_halfSpace_ge hy 0).inter
      ((convex_halfSpace_le hy 3).inter (convex_halfSpace_le hd 18)))
  · exact convex_closedBall (0:Plane) 2
  · exact ht
  · exact ht

theorem placed_convex (P : Placement) (i : ShapeId) : Convex ℝ (placedShape P i) :=
  (standard_convex i).affine_image (P i).toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap

theorem standard_int (i : ShapeId) :
    vec (origin (kind i)) ∈ interior (standardShape i) := by
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  refine ⟨1/10,by norm_num,?_⟩
  intro p hp
  have he := pow_le_pow_left₀ dist_nonneg (Metric.mem_ball.mp hp).le 2
  rw [Packing.dist_sq] at he
  have aux (x y : ℝ) (h : x^2+y^2 ≤ (1/10:ℝ)^2) :
      -1/10 ≤ x ∧ x ≤ 1/10 ∧ -1/10 ≤ y ∧ y ≤ 1/10 := by
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg x,sq_nonneg y]
  have h := aux _ _ he
  cases i
  case E =>
    change dist p 0 ≤ 2
    have eq : vec (origin (kind E)) = 0 := by
      ext j; fin_cases j <;> norm_num [kind,vec,origin,center]
    rw [Metric.mem_ball,eq] at hp
    linarith
  all_goals
    norm_num [kind,origin,center,vec] at h
    simp only [standardShape,Set.mem_ofPred_eq]
    repeat' apply And.intro
    all_goals linarith only [h]

theorem placed_int (P : Placement) (i : ShapeId) : (interior (placedShape P i)).Nonempty := by
  change (interior ((P i).toHomeomorph '' standardShape i)).Nonempty
  rw [← Homeomorph.image_interior]
  exact ⟨_,_,standard_int i,rfl⟩

theorem no_penetration {P : Placement} (h : IsValid P) {i j : ShapeId} (ne : i ≠ j) :
    Disjoint (interior (placedShape P i)) (placedShape P j) := by
  have hd := (h.no_overlap i j ne).closure_right isOpen_interior
  rw [(placed_convex P j).closure_interior_eq_closure_of_nonempty_interior (placed_int P j)] at hd
  exact hd.mono_right subset_closure

def Represents (P : Placement) (i : ShapeId) (p : Pose) :=
  ∀ z : W, vec z ∈ placedShape P i ↔ ∃ v, body (kind i) v ∧ p.place v = z

theorem Represents.mem {P : Placement} {i : ShapeId} {p : Pose} (h : Represents P i p)
    {v : W} (hv : body (kind i) v) : vec (p.place v) ∈ placedShape P i :=
  (h _).mpr ⟨v,hv,rfl⟩

theorem Represents.inside {P : Placement} {i : ShapeId} {p : Pose} (h : Represents P i p)
    (val : IsValid P) : Inside (kind i) p := fun _ hv => val.in_box i (h.mem hv)

theorem Represents.apart {P : Placement} {i j : ShapeId} {p q : Pose} (hi : Represents P i p)
    (hj : Represents P j q) (val : IsValid P) (ne : i ≠ j) : Apart (kind i) (kind j) p q := by
  obtain ⟨f,_,hf,hl,hr⟩ := geometric_hahn_banach_of_nonempty_interior (placed_convex P i)
    (placed_convex P j) (no_penetration val ne) (placed_int P i)
    ((placed_int P j).mono interior_subset)
  let n : W := (f (vec ex),f (vec ey))
  have ev (v : W) : f (vec v) = dot n v := by
    have he : vec v = v.1 • vec ex + v.2 • vec ey := by
      ext j; fin_cases j <;> simp [vec,ex,ey]
    rw [he,map_add,map_smul,map_smul]
    simp [dot,n,mul_comm]
  refine ⟨n,?_,fun v w hv hw => ?_⟩
  · intro hn
    apply hf
    ext v
    have h := ev (ofPt v)
    simpa [hn,dot] using h
  · rw [← ev,← ev]
    exact (hl _ (hi.mem hv)).trans (hr _ (hj.mem hw))

def PlacedBy (P : Placement) (i : ShapeId) (p : Pose) :=
  ∀ v, P i (vec (origin (kind i) + v)) = vec (p.place v)

theorem PlacedBy.rep {P : Placement} {i : ShapeId} {p : Pose} (h : PlacedBy P i p) :
    Represents P i p := by
  intro z
  constructor
  · rintro ⟨v,hv,he⟩
    let w := ofPt v - origin (kind i)
    have hw : origin (kind i) + w = ofPt v := by simp [w]
    refine ⟨w,?_,?_⟩
    · rw [body,hw,← standard_iff,vec_of]
      exact hv
    · have hh := h w
      rw [hw,vec_of,he] at hh
      exact congrArg ofPt hh.symm
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,(standard_iff _ _).mpr hv,h v⟩


theorem resolve_axes {u : W} (h : UnitV u) (v : W) :
    rot u (dot u v,cross u v) = v := by
  ext
  · simp [rot,dot,cross]
    linear_combination v.1 * h.sq
  · simp [rot,dot,cross]
    linear_combination v.2 * h.sq

theorem raw_pose (P : Placement) (i : ShapeId) : ∃ p, PlacedBy P i p := by
  let g := fun v => ofPt (P i (vec (origin (kind i) + v)))
  let f := fun v => g v - g 0
  have dis (v w : W) : dot (f v - f w) (f v - f w) = dot (v-w) (v-w) := by
    have e := congrArg (· ^ 2) ((P i).dist_eq
      (vec (origin (kind i) + v)) (vec (origin (kind i) + w)))
    simp only [Packing.dist_sq] at e
    change ((g v).1-(g w).1)^2+((g v).2-(g w).2)^2 =
      ((origin (kind i) + v).1-(origin (kind i) + w).1)^2+
      ((origin (kind i) + v).2-(origin (kind i) + w).2)^2 at e
    simp only [dot,f,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at e ⊢
    linear_combination e
  have norm (v : W) : dot (f v) (f v) = dot v v := by
    simpa [f] using dis v 0
  have iso (v w : W) : dot (f v) (f w) = dot v w := by
    have hv := norm v
    have hw := norm w
    have h := dis v w
    simp only [dot,Prod.fst_sub,Prod.snd_sub] at hv hw h ⊢
    linear_combination (hv+hw-h)/2
  have hu : UnitV (f ex) := by rw [UnitV,norm]; simp [ex,dot]
  have hy : UnitV (f ey) := by rw [UnitV,norm]; simp [ey,dot]
  have hxy : dot (f ex) (f ey) = 0 := by rw [iso]; simp [ey]
  have ort := cross_dot_sq (f ex) (f ey)
  rw [hxy,show dot (f ex) (f ex) = 1 from hu,show dot (f ey) (f ey) = 1 from hy] at ort
  have he : f ey = turn (f ex) ∨ f ey = -turn (f ex) := by
    have h := resolve_axes hu (f ey)
    rw [hxy] at h
    have ht : cross (f ex) (f ey) = 1 ∨ cross (f ex) (f ey) = -1 := by
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    rcases ht with e|e
    · left
      rw [e] at h
      simpa [rot,turn] using h.symm
    · right
      rw [e] at h
      rw [← h]
      ext <;> simp [rot,turn]
  let m := fun b => (⟨g 0,f ex,b,hu⟩ : Pose)
  suffices aux : ∀ b, f ey = (if b = true then -turn (f ex) else turn (f ex)) →
      PlacedBy P i (m b) by
    rcases he with h|h
    · exact ⟨_,aux false h⟩
    · exact ⟨_,aux true h⟩
  intro b hb v
  have hx : dot (f ex) (f v) = v.1 := by rw [iso,dot_ex]
  have ht : dot (f ey) (f v) = v.2 := by rw [iso,dot_ey]
  rw [hb] at ht
  have h : (dot (f ex) (f v),cross (f ex) (f v)) = mir b v := by
    ext
    · cases b <;> exact hx
    · cases b <;> simp [dot,turn,mir,conj,cross] at ht ⊢ <;> linarith
  have hv := resolve_axes hu (f v)
  rw [h] at hv
  have hg : (m b).place v = g v := by
    change g 0 + rot (f ex) (mir b v) = g v
    rw [hv]; simp [f]
  rw [hg]
  exact (vec_of _).symm
end Seven
end
