import Seven.Rigidity

/-! 局部证明余下的三块。B 的内点不能落在 D 或相邻斜矩形的闭集上，
取极限后才把线性界用于 B 的顶点。 -/
noncomputable section
namespace Seven
open ShapeId

def Own (P : Config) (i : ShapeId) (x : W) :=
  ∃ v, body (kind i) v ∧ (P i).place v = x

theorem Near.own {P : Config} {two : Bool} (h : Near P two)
    {i : ShapeId} {x : W} (hx : Site two i x) : Own P i ((motions P two i).move x) :=
  ⟨_,hx,(move_eq h i x).symm⟩

theorem Good.own_box {P : Config} (g : Good P) {i : ShapeId} {x : W} (hx : Own P i x) :
    InSquare x := by
  obtain ⟨v,hv,rfl⟩ := hx
  exact g.inside _ _ hv

theorem solid_own {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {i : ShapeId} (hi : Solid i) {x : W} (hx : Site two i x) : Own P i x := by
  simpa only [Motion.fixed_move (fixed g h hi)] using h.own hx

theorem slide_own {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {x : W} (hx : Site two C x) : Own P C (x + (motions P two C).d) := by
  have he := h.own hx
  simpa [Motion.move,Motion.delta,Motion.lin,(fixed_C g h).1,ex] using he

theorem rot_back {u : W} (h : UnitV u) (v : W) : rot u (rot (conj u) v) = v := by
  have e : UnitV (conj u) := by simp [UnitV,dot,conj]; nlinarith [h.sq]
  simpa [conj] using rot_inv e v

theorem Good.no_open {P : Config} (g : Good P) {i j : ShapeId} (ne : i ≠ j)
    {v : W} (hf : (P i).f = false) {s : Set W} (ho : IsOpen s) (hv : v ∈ s)
    (hs : ∀ z ∈ s, body (kind i) z) : ¬ Own P j ((P i).place v) := by
  rintro ⟨w,hw,he⟩
  obtain ⟨f,hn,hsep⟩ := g.apart i j ne
  let d := rot (conj (P i).u) f
  have hc : Continuous (fun t : ℝ => v + t • d) := continuous_const.add (continuous_id.smul continuous_const)
  have hh : (0:ℝ) ∈ (fun t : ℝ => v + t • d) ⁻¹' s := by simpa using hv
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hc).mem_nhds hh)
  let t := r/2
  have ht : 0 < t := by unfold t; positivity
  have hm := hb (show t ∈ Metric.ball (0:ℝ) r by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; unfold t; linarith)
  have hp := hsep _ w (hs _ hm) hw
  have eq : (P i).place (v + t • d) = (P i).place v + t • f := by
    have hr : rot (P i).u d = f := rot_back (P i).unit _
    simp only [Pose.place,Pose.act,hf,mir,Bool.false_eq_true,↓reduceIte]
    rw [show rot (P i).u (v+t • d) = rot (P i).u v + t • rot (P i).u d by
      ext <;> simp [rot] <;> ring,hr,add_assoc]
  rw [he,eq,dot_add,dot_scaled] at hp
  have hx : 0 < dot f f := by
    by_contra! h
    apply hn
    ext <;> simp [dot] at h ⊢ <;> nlinarith [sq_nonneg f.1,sq_nonneg f.2]
  linarith [mul_pos ht hx]

theorem disk_clear {P : Config} (g : Good P) {i : ShapeId} (ne : E ≠ i)
    {x : W} (hx : Own P i x) :
    4 ≤ (x.1 - (P E).o.1)^2 + (x.2 - (P E).o.2)^2 := by
  obtain ⟨hu,hf⟩ := (g.normal E).disk rfl
  by_contra! he
  let s := {v : W | v.1^2+v.2^2 < 4}
  have ho : IsOpen s := isOpen_lt
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  apply g.no_open ne (v:=x-(P E).o) hf ho he
  · intro v h
    change v.1^2+v.2^2 < 4 at h
    simpa [body,kind,shape,origin,center] using h.le
  · simpa [Pose.place,Pose.act,hu,hf,mir,rot_one] using hx

theorem square_clear {P : Config} (g : Good P) {i : ShapeId} (ne : B ≠ i)
    {v : W} (hv : |v.1| < 1) (hw : |v.2| < 1) (hf : (P B).f = false) :
    ¬ Own P i ((P B).place v) := by
  let s := {v : W | |v.1| < 1} ∩ {v : W | |v.2| < 1}
  have ho : IsOpen s := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  apply g.no_open ne hf ho ⟨hv,hw⟩
  intro u hu
  obtain ⟨h1,h2⟩ := hu
  change |u.1| < 1 at h1
  change |u.2| < 1 at h2
  norm_num [kind,body,shape,origin,center]
  have h3 := abs_lt.mp h1
  have h4 := abs_lt.mp h2
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


def drag (two : Bool) (t : ℝ) : W := if two then (-t,0) else (-4*t/5,3*t/5)

theorem sliding {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    ∃ t, 0 ≤ t ∧ t ≤ 1/100 ∧ (motions P two C).d = drag two t := by
  have hc := (fixed_C g h).2
  have hs := h.small (i:=C) (by simp [Main])
  have hx := abs_le.mp hs.dx
  cases two
  · have hw := g.own_box (slide_own g h (x:=(6,0)) (by
      norm_num [Site,body,shape,localPt,mir,conj,rot,kind,origin,center,target,goalC,
        Target.axis,Target.pos]))
    simp only [InSquare,Prod.fst_add,Prod.snd_add] at hw
    simp only [Bool.false_eq_true,↓reduceIte] at hc
    refine ⟨-5*(motions P false C).d.1/4,by linarith,by linarith,?_⟩
    ext <;> simp [drag] <;> linarith
  · have hw := g.own_box (slide_own g h (x:=(9,7)) (by
      norm_num [Site,body,shape,localPt,mir,conj,rot,kind,origin,center,target,goalC,
        Target.axis,Target.pos]))
    simp only [InSquare,Prod.fst_add,Prod.snd_add] at hw
    simp only [↓reduceIte] at hc
    refine ⟨-(motions P true C).d.1,by linarith,by linarith,?_⟩
    ext <;> simp [drag,hc]

theorem left_strip {P : Config} {two : Bool} {t a b : ℝ} (g : Good P) (h : Near P two)
    (ht : 0 ≤ t) (ht' : t ≤ 1/100) (hd : (motions P two C).d = drag two t)
    (ha : |a| ≤ 1/5) (hb : |b| ≤ 1/5) (h1 : 0 ≤ 3*a+4*b) (h2 : 0 ≤ 4*a-3*b) :
    Own P (if two then A else C) (2+a,3+b) := by
  rw [abs_le] at ha hb
  cases two
  · have hx : Site false C ((2+a,3+b) - drag false t) := by
      norm_num [Site,body,shape,localPt,mir,conj,rot,kind,origin,center,target,goalC,
        Target.axis,Target.pos,drag]
      repeat' apply And.intro
      all_goals linarith
    simpa [hd] using slide_own g h hx
  · apply solid_own g h (i:=A) (.inl rfl)
    norm_num [Site,body,shape,localPt,mir,conj,rot,kind,origin,center,target,goalA,
      Target.axis,Target.pos]
    repeat' apply And.intro
    all_goals linarith

theorem d_corner {P : Config} {two : Bool} {a b : ℝ} (g : Good P) (h : Near P two)
    (ha : |a| ≤ 1/5) (hb : |b| ≤ 1/5) (h1 : 3*a+4*b ≤ 0) (h2 : b ≤ 0) :
    Own P D (2+a,3+b) := by
  rw [abs_le] at ha hb
  apply solid_own g h (.inr (.inl rfl))
  norm_num [Site,body,shape,localPt,mir,conj,rot,kind,origin,center,target,goalD,
    Target.axis,Target.pos]
  repeat' apply And.intro
  all_goals linarith

theorem b_internal {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {w : W} (hx : |w.1| < 1) (hy : |w.2| < 1)
    {a b : ℝ} (eq : (P B).place w = (2+a,3+b)) (ha : |a| ≤ 1/5) (hb : |b| ≤ 1/5) :
    0 ≤ b ∧ 4*a ≤ 3*b := by
  obtain ⟨t,ht,ht',hd⟩ := sliding g h
  have hf : (P B).f = false := (h B).flip
  have hD := square_clear g (i:=D) (by decide) hx hy hf
  have hR := square_clear g (i:=if two then A else C) (by cases two <;> decide) hx hy hf
  rw [eq] at hD hR
  rcases le_total 0 (3*a+4*b) with h1|h1
  · have h2 : 4*a-3*b < 0 := lt_of_not_ge (fun e => hR (left_strip g h ht ht' hd ha hb h1 e))
    exact ⟨by linarith,by linarith⟩
  · have h2 : 0 < b := lt_of_not_ge (fun e => hD (d_corner g h ha hb h1 e))
    exact ⟨h2.le,by linarith⟩


def offsetX (p : Pose) := p.o.1 + p.u.1 + p.u.2 - 2
def offsetY (p : Pose) := p.o.2 + p.u.2 - p.u.1 - 3

structure BBounds (p : Pose) : Prop where
  hand : p.f = false
  cos : 999/1000 ≤ p.u.1
  sin : |p.u.2| ≤ 1/25
  left : |offsetX p| ≤ 8/100
  low : |offsetY p| ≤ 8/100

theorem Near.b_bounds {P : Config} {two : Bool} (h : Near P two) : BBounds (P B) := by
  have hc := (h B).cos
  have hx := abs_le.mp (h B).dx
  have hy := abs_le.mp (h B).dy
  norm_num [target,goalB,Target.pos,Target.axis,dot] at hc hx hy
  have hu := (P B).unit.sq
  have ht := abs_le.mp (P B).unit.bdd.1
  have hs : |(P B).u.2| ≤ 1/25 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((P B).u.1-1)]
  have h1 := abs_le.mp hs
  refine ⟨(h B).flip,by linarith,hs,?_,?_⟩
  · rw [abs_le]; unfold offsetX; constructor <;> linarith
  · rw [abs_le]; unfold offsetY; constructor <;> linarith

theorem corner_bounds {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    0 ≤ offsetY (P B) ∧ 4*offsetX (P B) ≤ 3*offsetY (P B) := by
  let p := P B
  let a := fun t : ℝ => offsetX p - t*(p.u.1+p.u.2)
  let b := fun t : ℝ => offsetY p + t*(p.u.1-p.u.2)
  have ha : Continuous a := continuous_const.sub (continuous_id.mul continuous_const)
  have hb : Continuous b := continuous_const.add (continuous_id.mul continuous_const)
  let S := {t : ℝ | 0 ≤ b t} ∩ {t : ℝ | 4*a t ≤ 3*b t}
  have hs : IsClosed S := (isClosed_le continuous_const hb).inter
    (isClosed_le (continuous_const.mul ha) (continuous_const.mul hb))
  have hsub : Set.Ioo 0 (1/100:ℝ) ⊆ S := by
    rintro t ⟨ht,ht'⟩
    have bb : BBounds p := h.b_bounds
    have h1 := abs_le.mp bb.left
    have h2 := abs_le.mp bb.low
    have h5 : |t*p.u.1| ≤ 1/100 := by
      rw [abs_mul,abs_of_pos ht]
      nlinarith [p.unit.bdd.1]
    have h6 : |t*p.u.2| ≤ 1/100 := by
      rw [abs_mul,abs_of_pos ht]
      nlinarith [p.unit.bdd.2]
    rw [abs_le] at h5 h6
    apply b_internal g h (w:=(1-t,-1+t)) (a:=a t) (b:=b t)
    · simp only [abs_lt]; constructor <;> linarith
    · simp only [abs_lt]; constructor <;> linarith
    · change p.place _ = _
      ext <;> simp [Pose.place,Pose.act,bb.hand,mir,rot,a,b,offsetX,offsetY] <;> ring
    · rw [abs_le]; unfold a; constructor <;> linarith
    · rw [abs_le]; unfold b; constructor <;> linarith
  have he := closure_minimal hsub hs
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/100)] at he
  have hz : (0:ℝ) ∈ S := he ⟨le_rfl,by norm_num⟩
  simpa [S,a,b,p] using hz


def diskX (P : Config) := (P E).o.1 - 2
def diskY (P : Config) := 7 - (P E).o.2

theorem disk_bounds {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    0 ≤ diskX P ∧ diskX P ≤ 5/1000 ∧ 0 ≤ diskY P ∧ diskY P ≤ 5/1000 := by
  obtain ⟨hu,hf⟩ := (g.normal E).disk rfl
  have he := disk_bound (g.inside E) hu hf
  have hx := abs_le.mp (h E).dx
  have hy := abs_le.mp (h E).dy
  norm_num [target,goalE,Target.pos] at hx hy
  unfold diskX diskY
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem disk_slide {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/100) (hd : (motions P two C).d = drag two t) :
    3*(diskX P + if two then t else 0) ≤ (diskY P)^2 := by
  obtain ⟨hx,hx',_,_⟩ := disk_bounds g h
  let w := if two then t else 0
  have hw : 0 ≤ w ∧ w ≤ 1/100 := by unfold w; split <;> constructor <;> linarith
  have he : 4 ≤ (4-w-(P E).o.1)^2 + (7-(P E).o.2)^2 := by
    cases two
    · have ha : Own P A (4,7) := by
        apply solid_own g h (.inl rfl)
        norm_num [Site,body,shape,localPt,mir,conj,rot,kind,origin,center,
          target,goalA,Target.axis,Target.pos]
      simpa [w] using disk_clear g (by decide) ha
    · have ha : Site true C (4,7) := by
        norm_num [Site,body,shape,localPt,mir,conj,rot,kind,origin,center,
          target,goalC,Target.axis,Target.pos]
      have e := slide_own g h ha
      rw [hd] at e
      simpa [w,drag,sub_eq_add_neg] using disk_clear g (by decide) e
  have hv : 0 ≤ diskX P + w := by linarith
  have hw' : 0 ≤ 1-(diskX P + w) := by linarith
  have step := mul_nonneg hv hw'
  change 3*(diskX P+w) ≤ _
  unfold diskX diskY at *
  nlinarith

theorem B_walls {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    -2*(1-(P B).u.1) ≤ offsetX (P B) ∧
    2*(P B).u.2-2*(1-(P B).u.1) ≤ offsetX (P B) := by
  have h1 := (g.inside B (-1,-1) (by norm_num [body,kind,shape,origin,center])).1
  have h2 := (g.inside B (-1,1) (by norm_num [body,kind,shape,origin,center])).1
  simp [Pose.place,Pose.act,h.b_bounds.hand,mir,rot] at h1 h2
  unfold offsetX
  constructor <;> linarith

theorem B_top {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    (k : ℝ) (hk : -2 ≤ k*(P B).u.2) (hk' : k*(P B).u.2 ≤ 0) :
    4 ≤ (offsetX (P B) - diskX P + (k*(P B).u.1-2)*(P B).u.2)^2 +
      (2-(offsetY (P B) + diskY P - 2*(1-(P B).u.1) + k*(P B).u.2^2))^2 := by
  have h1 : Own P B ((P B).place (1+k*(P B).u.2,1)) := by
    refine ⟨_,?_,rfl⟩
    norm_num [body,kind,shape,origin,center]
    constructor <;> linarith
  have e := disk_clear g (by decide) h1
  simp [Pose.place,Pose.act,h.b_bounds.hand,mir,rot] at e
  unfold offsetX offsetY diskX diskY
  convert e using 1
  ring
end Seven
end
