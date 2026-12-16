import Lift
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

variable {m q i j : ℕ} {x y r t a b u v θ φ : ℝ}

abbrev Plan := ℕ → ℝ × ℝ
def line (n m : ℕ) (F : Plan) (θ : ℝ) : Layout :=
  fun i => if i < m then bar (len n i) (F i).1 (F i).2 θ else void

def ax (θ x y : ℝ) := y*cos θ-x*sin θ
def proj (θ : ℝ) (F : Plan) (i : ℕ) := ax θ (F i).1 (F i).2

def Bound (n : ℕ) (l x y θ : ℝ) :=
  l*cos θ ≤ x ∧ x+sin θ ≤ n ∧ l*sin θ+1 ≤ y ∧ y ≤ n

structure Frame (n m : ℕ) (F : Plan) (θ : ℝ) : Prop where
  ang : θ ∈ Icc (0:ℝ) (π/2)
  wall : ∀ i, i < m → Bound n (len n i) (F i).1 (F i).2 θ
  sep : ∀ i j, i < j → j < m → proj θ F i + 1 ≤ proj θ F j

theorem room {L : ℝ} (hθ : θ ∈ Icc (0:ℝ) (π/2))
    (h : Bound n L x y θ) (hp : bar L x y θ true r t) : Room n r t := by
  obtain ⟨u,v,hu,hv,rfl,rfl⟩ := hp
  simp [lim] at hu hv
  obtain ⟨hs,_,hc,hc',he⟩ := trig hθ
  have h1 := strictDot hc hs (by linarith) (sub_pos.mpr hu.2) hv.1
  have h2 := strictDot hc hs (by linarith) hu.1 (sub_pos.mpr hv.2)
  have h3 := strictDot hs hc he hu.1 hv.1
  have h4 := strictDot hs hc he (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)
  unfold Bound at h
  exact ⟨by linarith,by linarith,by linarith,.inl (by linarith)⟩

-- 在起始和终止法向上分别取界，覆盖整个转角区间。
theorem slabs {L : ℝ} (hθ : θ ∈ Icc (0:ℝ) (π/2)) (hφ : φ ∈ Icc (0:ℝ) (π/2))
    (_he : θ ≤ φ) (ha : a ∈ Icc θ φ) (hp : bar L x y a true r t) :
    ax θ r t < ax θ x y ∧ ax φ x y - 1 < ax φ r t := by
  obtain ⟨u,v,hu,hv,rfl,rfl⟩ := hp
  simp [lim] at hu hv
  have eq (β : ℝ) : ax β (x-u*cos a+v*sin a) (y-u*sin a-v*cos a) =
      ax β x y - u*sin (a-β) - v*cos (a-β) := by
    unfold ax; rw [sin_sub,cos_sub]; ring
  rw [eq,eq]
  have h1 := trig (show a-θ ∈ Icc (0:ℝ) (π/2) from
    ⟨by linarith [ha.1],by linarith [ha.2,hθ.1,hφ.2]⟩)
  have h2 := trig (show φ-a ∈ Icc (0:ℝ) (π/2) from
    ⟨by linarith [ha.2],by linarith [ha.1,hθ.1,hφ.2]⟩)
  rw [show a-φ = -(φ-a) by ring,sin_neg,cos_neg]
  constructor
  · linarith [strictDot h1.1 h1.2.2.1 h1.2.2.2.2 hu.1 hv.1]
  · linarith [mul_nonneg hu.1.le h2.1,mul_le_of_le_one_right hv.1.le h2.2.2.2.1]

variable {F G U V : Plan}
theorem normal (hθ : θ ∈ Icc (0:ℝ) (π/2)) (hp : line n m F θ i true r t) :
    i < m ∧ ax θ r t < proj θ F i ∧ proj θ F i - 1 < ax θ r t := by
  unfold line at hp
  split at hp
  · rename_i hi
    exact ⟨hi,slabs hθ hθ le_rfl ⟨le_rfl,le_rfl⟩ hp⟩
  · exact False.elim hp

theorem spinAll (sz : Sizes n m q) (f : Frame n m F θ) (g : Frame n m F φ)
    (he : θ ≤ φ) : Route n (1*n) (line n m F θ) (line n m F φ) := by
  apply ascend
  intro i _
  by_cases hi : i < m
  · rw [show line n m F θ i = _ from ite_eq_left hi,show line n m F φ i = _ from ite_eq_left hi]
    apply turn sz.hn he
    intro α ha r t hp
    have hα : α ∈ Icc (0:ℝ) (π/2) := ⟨f.ang.1.trans ha.1,ha.2.trans g.ang.2⟩
    have e := slabs f.ang g.ang he ha hp
    constructor
    · have hd := sz.bounds
      have hl : 0 ≤ len n i := by
        unfold len
        exact sub_nonneg.mpr (max_le (by linarith) (by linarith [castStep hi]))
      have ff := f.wall i hi
      have gg := g.wall i hi
      have hc := cosMono f.ang.1 ha.1 hα.2
      have hs := sinMono hα.1 ha.2 g.ang.2
      apply room hα _ hp
      unfold Bound at *
      exact ⟨le_trans (mul_le_mul_of_nonneg_left hc hl) ff.1,by linarith,
        by linarith [mul_le_mul_of_nonneg_left hs hl],gg.2.2.2⟩
    · intro j _
      constructor
      · intro hji h
        have hh := normal g.ang h
        have hgap := g.sep j i hji hi
        unfold proj at *
        linarith
      · intro hij h
        have hh := normal f.ang h
        have hgap := f.sep i j hij hh.1
        unfold proj at *
        linarith
  · rw [show line n m F θ i = void by simp [line,hi],show line n m F φ i = void by simp [line,hi]]
    exact idle

theorem lerpJob (sz : Sizes n m q) (f : Frame n m F θ) (g : Frame n m G θ)
    (lo : ∀ j, j < i → proj θ U j + 1 ≤ proj θ F i ∧ proj θ U j + 1 ≤ proj θ G i)
    (hi : ∀ j, i < j → j < m → proj θ F i + 1 ≤ proj θ V j ∧ proj θ G i + 1 ≤ proj θ V j)
    (him : i < m) :
    Job n (Free n (line n m U θ) (line n m V θ) i) 1 (line n m F θ i) (line n m G θ i) := by
  simp only [line,him,↓reduceIte]
  apply shift sz.hn
  intro s hs r t hp
  have e := slabs f.ang f.ang le_rfl ⟨le_rfl,le_rfl⟩ hp
  constructor
  · obtain ⟨f1,f2,f3,f4⟩ := f.wall i him
    obtain ⟨g1,g2,g3,g4⟩ := g.wall i him
    refine room f.ang ⟨between hs f1 g1,?_,between hs f3 g3,below hs f4 g4⟩ hp
    linarith [below (a:=(F i).1) (b:=(G i).1) (c:=(n:ℝ)-sin θ) hs (by linarith) (by linarith)]
  · have hax : ax θ ((F i).1+s*((G i).1-(F i).1)) ((F i).2+s*((G i).2-(F i).2)) =
        proj θ F i+s*(proj θ G i-proj θ F i) := by unfold proj ax; ring
    rw [hax] at e
    intro j _
    constructor
    · intro hji h
      have hh := normal (n:=n) (m:=m) (F:=U) (i:=j) f.ang h
      linarith [between hs (lo j hji).1 (lo j hji).2]
    · intro hij h
      have hh := normal (n:=n) (m:=m) (F:=V) (i:=j) f.ang h
      obtain ⟨h1,h2⟩ := hi j hij hh.1
      linarith [below (a:=proj θ F i) (b:=proj θ G i) (c:=proj θ V j-1) hs
        (by linarith) (by linarith)]

-- 中间布局对每块选取法向投影较小的端点，再按相反顺序完成重排。
theorem reorder (sz : Sizes n m q) (f : Frame n m F θ) (g : Frame n m G θ) :
    Route n (2*n) (line n m F θ) (line n m G θ) := by
  let D : Plan := fun i => if proj θ F i ≤ proj θ G i then F i else G i
  have e (i : ℕ) : proj θ D i = min (proj θ F i) (proj θ G i) := by
    unfold proj D
    split
    · rename_i h; exact (min_eq_left h).symm
    · rename_i h; exact (min_eq_right (le_of_not_ge h)).symm
  have df i : proj θ D i ≤ proj θ F i := (e i).trans_le (min_le_left _ _)
  have dg i : proj θ D i ≤ proj θ G i := (e i).trans_le (min_le_right _ _)
  have d : Frame n m D θ := by
    refine ⟨f.ang,?_,?_⟩
    · intro i hi; unfold D; split
      · exact f.wall i hi
      · exact g.wall i hi
    · intro i j hij hj
      rw [e j]
      exact le_min (by linarith [df i,f.sep i j hij hj]) (by linarith [dg i,g.sep i j hij hj])
  have down : Route n (1*n) (line n m F θ) (line n m D θ) := by
    apply ascend
    intro i _
    by_cases hi : i < m
    · refine lerpJob sz f d ?_ ?_ hi
      · intro j h
        exact ⟨by linarith [df i,d.sep j i h hi],d.sep j i h hi⟩
      · intro j h hj
        exact ⟨f.sep i j h hj,by linarith [df i,f.sep i j h hj]⟩
    · simp only [line,hi,↓reduceIte]; exact idle
  have up : Route n (1*n) (line n m D θ) (line n m G θ) := by
    apply descend
    intro i _
    by_cases hi : i < m
    · refine lerpJob sz d g ?_ ?_ hi
      · intro j h
        exact ⟨d.sep j i h hi,by linarith [dg i,d.sep j i h hi]⟩
      · intro j h hj
        exact ⟨by linarith [dg i,g.sep i j h hj],g.sep i j h hj⟩
    · simp only [line,hi,↓reduceIte]; exact idle
  rw [show 2*n = 1*n+1*n by omega]
  exact down.join up

end
end Large
