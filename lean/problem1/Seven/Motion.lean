import Seven.Global

/-! 参考位置上的运动。转角用相对余弦和正弦表示，误差直接由单位圆方程控制。 -/
noncomputable section
namespace Seven
open ShapeId

theorem axis_unit (two : Bool) (i : ShapeId) : UnitV (target two i).axis := by
  cases two <;> cases i <;>
    norm_num [UnitV,dot,target,goalA,goalB,goalC,goalD,goalE,goalF,goalG,Target.axis]

structure Motion where
  o : W
  d : W
  u : W

def motion (p : Pose) (t : Target) : Motion :=
  ⟨t.pos,p.o-t.pos,(dot t.axis p.u,cross t.axis p.u)⟩

def Motion.lin (m : Motion) (x : W) := m.d + m.u.2 • turn (x-m.o)
def Motion.delta (m : Motion) (x : W) := m.lin x + (m.u.1-1) • (x-m.o)
def Motion.move (m : Motion) (x : W) := x + m.delta x
def Motion.fixed (m : Motion) := m.u = ex ∧ m.d = 0

theorem Motion.fixed_move {m : Motion} (h : m.fixed) (x : W) : m.move x = x := by
  simp [move,delta,lin,h.1,h.2,ex]

theorem Motion.form (m : Motion) (x : W) :
    m.move x = m.o + m.d + rot m.u (x-m.o) := by
  ext <;> simp [move,delta,lin,rot,turn] <;> ring

theorem Motion.add (m : Motion) (x v : W) :
    m.move (x+v) = m.move x + rot m.u v := by
  rw [form,form]
  ext <;> simp [rot] <;> ring

def localPt (t : Target) (x : W) := mir t.f (rot (conj t.axis) (x-t.pos))
def Site (two : Bool) (i : ShapeId) (x : W) :=
  body (kind i) (localPt (target two i) x)

def motions (P : Config) (two : Bool) (i : ShapeId) := motion (P i) (target two i)

theorem move_eq {P : Config} {two : Bool} (h : Near P two) (i : ShapeId) (x : W) :
    (motions P two i).move x = (P i).place (localPt (target two i) x) := by
  rw [Motion.form]
  simp only [motions,motion,Pose.place,Pose.act,localPt,(h i).flip]
  have hf (f : Bool) (v : W) : mir f (mir f v) = v := by cases f <;> simp [mir,conj]
  rw [hf]
  ext <;> simp [dot,cross,rot,conj] <;> ring

theorem Near.move_inside {P : Config} {two : Bool} (h : Near P two) (g : Good P)
    {i : ShapeId} {x : W} (hx : Site two i x) : InSquare ((motions P two i).move x) := by
  rw [move_eq h]
  exact g.inside _ _ hx

theorem Near.move_apart {P : Config} {two : Bool} (h : Near P two) (g : Good P)
    {i j : ShapeId} (ne : i ≠ j) :
    ∃ f, f ≠ (0:W) ∧ ∀ x y, Site two i x → Site two j y →
      dot f ((motions P two i).move x) ≤ dot f ((motions P two j).move y) := by
  obtain ⟨f,hf,he⟩ := g.apart _ _ ne
  refine ⟨f,hf,fun x y hx hy => ?_⟩
  rw [move_eq h,move_eq h]
  exact he _ _ hx hy

def Main (i : ShapeId) := i ≠ B ∧ i ≠ E

structure Small (m : Motion) : Prop where
  unit : UnitV m.u
  cos : 0 ≤ m.u.1
  sin : |m.u.2| ≤ 1/1000
  dx : |m.d.1| ≤ 3/1000
  dy : |m.d.2| ≤ 3/1000

theorem motion_unit {p : Pose} {t : Target} (ht : UnitV t.axis) :
    UnitV (motion p t).u := by
  have h := cross_dot_sq t.axis p.u
  rw [show dot t.axis t.axis = 1 from ht,show dot p.u p.u = 1 from p.unit,mul_one] at h
  simpa only [UnitV,motion,dot,pow_two] using h

theorem Near.small {P : Config} {two : Bool} (h : Near P two)
    {i : ShapeId} (hi : Main i) : Small (motions P two i) := by
  have ht : Close (P i) (target two i) (3/1000) 1000000 := by
    cases i <;> first | exact h _ | simp [Main] at hi
  have hu : UnitV (motions P two i).u := motion_unit (axis_unit _ _)
  have hc : 1 - 1/(2*1000000) ≤ (motions P two i).u.1 := ht.cos
  refine ⟨hu,by linarith,?_,ht.dx,ht.dy⟩
  have he := hu.sq
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((motions P two i).u.1-1)]

def Bdd (v : W) (c : ℝ) := |v.1| ≤ c ∧ |v.2| ≤ c

theorem Bdd.add {v w : W} {c d : ℝ} (hv : Bdd v c) (hw : Bdd w d) :
    Bdd (v+w) (c+d) :=
  ⟨(abs_add_le _ _).trans (add_le_add hv.1 hw.1),
    (abs_add_le _ _).trans (add_le_add hv.2 hw.2)⟩

theorem Bdd.sub {v w : W} {c d : ℝ} (hv : Bdd v c) (hw : Bdd w d) :
    Bdd (v-w) (c+d) :=
  ⟨(abs_sub _ _).trans (add_le_add hv.1 hw.1),
    (abs_sub _ _).trans (add_le_add hv.2 hw.2)⟩

theorem Bdd.scale {v : W} {c s d : ℝ} (hv : Bdd v c) (hs : |s| ≤ d) :
    Bdd (s • v) (d*c) := by
  simp only [Bdd,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul]
  exact ⟨mul_le_mul hs hv.1 (abs_nonneg _) ((abs_nonneg _).trans hs),
    mul_le_mul hs hv.2 (abs_nonneg _) ((abs_nonneg _).trans hs)⟩

theorem Bdd.turn {v : W} {c : ℝ} (h : Bdd v c) : Bdd (Seven.turn v) c :=
  ⟨by simpa [Seven.turn] using h.2,h.1⟩

theorem Bdd.mono {v : W} {c d : ℝ} (h : Bdd v c) (he : c ≤ d) : Bdd v d :=
  ⟨h.1.trans he,h.2.trans he⟩

theorem Bdd.proj {v w : W} {c d : ℝ} (hv : Bdd v c) (hw : Bdd w d) :
    |dot v w| ≤ 2*c*d := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,show 2*c*d = c*d+c*d by ring]
  have hc := (abs_nonneg _).trans hv.1
  exact add_le_add (mul_le_mul hv.1 hw.1 (abs_nonneg _) hc)
    (mul_le_mul hv.2 hw.2 (abs_nonneg _) hc)

theorem UnitV.bdd {v : W} (h : UnitV v) : Bdd v 1 := by
  simp only [Bdd,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith [h.sq,sq_nonneg v.1,sq_nonneg v.2]

theorem Small.cos_err {m : Motion} (h : Small m) :
    |m.u.1-1| ≤ 1/1000 * |m.u.2| := by
  have hc := h.cos
  have h1 := (abs_le.mp h.unit.bdd.1).2
  rw [abs_of_nonpos (by linarith : m.u.1-1 ≤ 0)]
  nlinarith [mul_le_mul_of_nonneg_right h.sin (abs_nonneg m.u.2),
    h.unit.sq,sq_abs m.u.2,mul_nonneg hc (sub_nonneg.mpr h1)]

theorem Small.disp {m : Motion} (h : Small m) {x : W} (hx : Bdd (x-m.o) 4) :
    Bdd (m.delta x) (8/1000) := by
  have hd : Bdd m.d (3/1000) := ⟨h.dx,h.dy⟩
  have hc := h.cos_err.trans (mul_le_mul_of_nonneg_left h.sin (by norm_num))
  exact ((hd.add (hx.turn.scale h.sin)).add (hx.scale hc)).mono (by norm_num)

theorem Small.err {m : Motion} (h : Small m) {x : W} (hx : Bdd (x-m.o) 4)
    {n : W} (hn : UnitV n) {r : ℝ} (hr : |m.u.2| ≤ r) :
    |dot n (m.delta x) - dot n (m.lin x)| ≤ 8/1000*r := by
  rw [Motion.delta,dot_add,add_sub_cancel_left]
  have hh := h.cos_err.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  exact (hn.bdd.proj (hx.scale hh)).trans (by linarith)

theorem Small.norm_err {m : Motion} (h : Small m) {n : W} (hn : UnitV n)
    {r : ℝ} (hr : |m.u.2| ≤ r) :
    Bdd (rot m.u n - n) (1001/1000*r) := by
  rw [show rot m.u n - n = (m.u.1-1) • n + m.u.2 • turn n by
    ext <;> simp [rot,turn] <;> ring]
  have hh := h.cos_err.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  exact ((hn.bdd.scale hh).add (hn.bdd.turn.scale hr)).mono (by linarith)


theorem basis_dot {u : W} (hu : UnitV u) (v w : W) :
    dot v w = dot u w * dot v u + dot (turn u) w * dot v (turn u) := by
  simp only [dot,turn]
  linear_combination -(v.1*w.1+v.2*w.2)*hu.sq

theorem wedge {u f d : W} (hu : UnitV u) (hf : f ≠ 0)
    (hd : Bdd d (16/1000))
    (h1 :  8/100*dot f (turn u) ≤ dot f d)
    (h2 : -8/100*dot f (turn u) ≤ dot f d)
    (h3 : -8/100*dot f u ≤ dot f d) : 0 ≤ dot u d := by
  have ha := abs_le.mp (hu.bdd.proj hd)
  have hb := abs_le.mp (hu.turn.bdd.proj hd)
  by_contra! hx
  have he := basis_dot hu f d
  have hz : dot f d = 0 := by
    have hl : 0 ≤ dot f d := by linarith
    have e1 : dot u d * dot f u ≤ 4/10 * dot f d := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (neg_nonneg.mpr hx.le),
        mul_le_mul_of_nonneg_right ha.1 hl]
    have e2 : dot (turn u) d * dot f (turn u) ≤ 4/10 * dot f d := by
      rcases le_total 0 (dot f (turn u)) with h|h
      · nlinarith [mul_le_mul_of_nonneg_right hb.2 h]
      · nlinarith [mul_le_mul_of_nonpos_right hb.1 h]
    linarith
  have ht : dot f (turn u) = 0 := by linarith
  rw [hz,ht,mul_zero,add_zero] at he
  have hn := (mul_eq_zero.mp he.symm).resolve_left hx.ne
  have h := basis_dot hu f f
  rw [hn,ht] at h
  apply hf
  ext <;> simp [dot] at h ⊢ <;> nlinarith [sq_nonneg f.1,sq_nonneg f.2]

def Witness (two : Bool) (i : ShapeId) (x n : W) :=
  Site two i (x + (8/100:ℝ) • turn n) ∧
  Site two i (x + (-8/100:ℝ) • turn n) ∧ Site two i (x + (-8/100:ℝ) • n)

theorem dot_scaled (f v : W) (s : ℝ) : dot f (s • v) = s*dot f v := by
  simp [dot]; ring

theorem rotate_scaled (u v : W) (s : ℝ) : rot u (s • v) = s • rot u v := by
  ext <;> simp [rot] <;> ring

theorem rotate_turn (u v : W) : rot u (turn v) = turn (rot u v) := by
  ext <;> simp [rot,turn] <;> ring

theorem contact {P : Config} {two : Bool} (h : Near P two) (g : Good P)
    {i j : ShapeId} (hi : Main i) (hj : Main j) (ne : i ≠ j)
    {x n : W} (hn : UnitV n) (h1 : Witness two i x n) (h2 : Site two j x)
    (xi : Bdd (x - (motions P two i).o) 4) (xj : Bdd (x - (motions P two j).o) 4)
    {r : ℝ} (ri : |(motions P two i).u.2| ≤ r) (rj : |(motions P two j).u.2| ≤ r) :
    -r/20 ≤ dot n ((motions P two j).lin x) - dot n ((motions P two i).lin x) := by
  obtain ⟨f,hf,hsep⟩ := h.move_apart g ne
  let a := motions P two i
  let b := motions P two j
  have sa := h.small hi
  have sb := h.small hj
  have hd : Bdd (b.delta x - a.delta x) (16/1000) :=
    ((sb.disp xj).sub (sa.disp xi)).mono (by norm_num)
  have aux (s : ℝ) (v : W) (hv : Site two i (x+s • v)) :
      s * dot f (rot a.u v) ≤ dot f (b.delta x - a.delta x) := by
    have he := hsep _ _ hv h2
    change dot f (a.move _) ≤ dot f (b.move _) at he
    rw [Motion.add,rotate_scaled,dot_add,dot_scaled,Motion.move,Motion.move,dot_add,dot_add] at he
    rw [dot_sub]
    linarith
  have ha := aux _ _ h1.1
  have hb := aux _ _ h1.2.1
  rw [rotate_turn] at ha hb
  have he := wedge (sa.unit.rot hn) hf hd ha hb (aux _ _ h1.2.2)
  have he' := abs_le.mp ((sa.norm_err hn ri).proj hd)
  have e1 := abs_le.mp (sa.err xi hn ri)
  have e2 := abs_le.mp (sb.err xj hn rj)
  have hr := (abs_nonneg _).trans ri
  have ds (x y z : W) : dot (x-y) z = dot x z - dot y z := by simp [dot]; ring
  simp only [ds,dot_sub] at he'
  rw [dot_sub] at he
  unfold a b at *
  linarith
end Seven
end
