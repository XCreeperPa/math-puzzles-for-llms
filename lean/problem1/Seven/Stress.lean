import Seven.Motion

/-! 局部刚性证书。输入只有测试点、方向和非负有理权重。
每个测试点的归属、接触边内侧三点、线性式的全部系数均重新检查。 -/
namespace Seven
open ShapeId

abbrev QV := ℚ × ℚ
noncomputable def liftQ (v : QV) : W := (v.1,v.2)
def qpos (t : Target) : QV := ((t.x:ℚ)/100,(t.y:ℚ)/100)

def qlocal (t : Target) (x : QV) : QV :=
  let v := x - qpos t
  let c := (t.c : ℚ)/5
  let s := (t.s : ℚ)/5
  let y := c*v.2 - s*v.1
  (c*v.1+s*v.2, if t.f then -y else y)

def qshape (k : K) (p : QV) : Bool := match k with
  | .a => decide (0 ≤ p.1 ∧ p.1 ≤ 5 ∧ 0 ≤ p.2 ∧ p.2 ≤ 5)
  | .b => decide (0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2)
  | .c => decide (0 ≤ p.1 ∧ p.1 ≤ 5 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2)
  | .d => decide (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 ∧ 3*p.1+4*p.2 ≤ 18)
  | .t => decide (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 3*p.1+4*p.2 ≤ 12)
  | .e => decide (p.1^2+p.2^2 ≤ 4)

def qsite (two : Bool) (i : ShapeId) (x : QV) :=
  let o := center (kind i)
  qshape (kind i) (((o.x:ℚ)/100,(o.y:ℚ)/100) + qlocal (target two i) x)

theorem qshape_sound {k : K} {x : QV} (h : qshape k x) : shape k (liftQ x) := by
  cases k <;> simp only [qshape,decide_eq_true_eq] at h <;>
    simp only [shape,liftQ] <;> exact_mod_cast h

theorem qlocal_eq (t : Target) (x : QV) : liftQ (qlocal t x) = localPt t (liftQ x) := by
  cases e : t.f <;> ext <;>
    simp [qlocal,liftQ,qpos,localPt,Target.pos,Target.axis,mir,e,rot,conj] <;> ring

theorem qsite_sound {two : Bool} {i : ShapeId} {x : QV} (h : qsite two i x) :
    Site two i (liftQ x) := by
  unfold Site body
  rw [← qlocal_eq]
  unfold qsite at h
  have u := qshape_sound h
  simpa [liftQ,origin] using u

def within4 (two : Bool) (i : ShapeId) (x : QV) : Bool :=
  let v := x - qpos (target two i)
  decide (|v.1| ≤ 4 ∧ |v.2| ≤ 4)

theorem within4_sound {two : Bool} {i : ShapeId} {x : QV} (h : within4 two i x)
    (P : Config) : Bdd (liftQ x - (motions P two i).o) 4 := by
  simp only [within4,qpos,Prod.fst_sub,Prod.snd_sub] at h
  simp only [Bdd,motions,motion,Target.pos,liftQ,Prod.fst_sub,Prod.snd_sub]
  exact_mod_cast (of_decide_eq_true h)

structure Test where
  i : ShapeId
  j : ShapeId
  x : QV
  n : QV

def wallOK (x n : QV) := decide (
    (n = (1,0) ∧ x.1 = 0) ∨ (n = (-1,0) ∧ x.1 = 9) ∨
    (n = (0,1) ∧ x.2 = 0) ∨ (n = (0,-1) ∧ x.2 = 9))

def wedgeOK (two : Bool) (i : ShapeId) (x n : QV) :=
  let t := (-n.2,n.1)
  qsite two i (x + (8/100:ℚ) • t) &&
  qsite two i (x + (-8/100:ℚ) • t) && qsite two i (x + (-8/100:ℚ) • n)

def Test.ok (two : Bool) (t : Test) :=
  decide (t.i ≠ B ∧ t.i ≠ E ∧ t.j ≠ B ∧ t.j ≠ E) &&
  decide (t.n.1^2+t.n.2^2 = 1) && within4 two t.i t.x && within4 two t.j t.x &&
  qsite two t.j t.x &&
  (if t.i = t.j then wallOK t.x t.n else wedgeOK two t.i t.x t.n)

theorem wedgeOK_sound {two : Bool} {i : ShapeId} {x n : QV} (h : wedgeOK two i x n) :
    Witness two i (liftQ x) (liftQ n) := by
  simp only [wedgeOK,Bool.and_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  exact ⟨by simpa [liftQ,turn] using qsite_sound a,by simpa [liftQ,turn] using qsite_sound b,
    by simpa [liftQ] using qsite_sound c⟩

theorem wallOK_sound {x n : QV} {m : Motion} (h : wallOK x n)
    (hb : InSquare (m.move (liftQ x))) : 0 ≤ dot (liftQ n) (m.delta (liftQ x)) := by
  simp only [wallOK,decide_eq_true_eq] at h
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;>
    norm_num [InSquare,Motion.move,dot,liftQ,e] at hb ⊢ <;> linarith

abbrev Coeff := ℚ × ℚ × ℚ
abbrev Form := ShapeId → Coeff
def atom (i : ShapeId) (v : Coeff) : Form := fun j => if j = i then v else 0

def pointForm (two : Bool) (i : ShapeId) (x n : QV) : Form :=
  let v := x - qpos (target two i)
  atom i (n.1,n.2,n.2*v.1-n.1*v.2)

def Test.form (two : Bool) (t : Test) : Form :=
  let b := pointForm two t.j t.x t.n
  if t.i = t.j then b else b - pointForm two t.i t.x t.n

def ids := [A,D,C,F,G,B,E]

noncomputable section
def evalC (m : Motion) (v : Coeff) : ℝ :=
  v.1*m.d.1 + v.2.1*m.d.2 + v.2.2*m.u.2


def evalF (M : ShapeId → Motion) (f : Form) :=
  (ids.map fun i => evalC (M i) (f i)).sum

theorem eval_atom (M : ShapeId → Motion) (i : ShapeId) (c : Coeff) :
    evalF M (atom i c) = evalC (M i) c := by
  have hz (m : Motion) : evalC m 0 = 0 := by simp [evalC]
  cases i <;> simp [evalF,ids,atom,hz]

theorem eval_add (M : ShapeId → Motion) (f g : Form) :
    evalF M (f+g) = evalF M f + evalF M g := by
  unfold evalF
  induction ids with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp [evalC]; ring

theorem eval_scale (M : ShapeId → Motion) (k : ℚ) (f : Form) :
    evalF M (k • f) = (k:ℝ)*evalF M f := by
  unfold evalF
  induction ids with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp [evalC]; ring

theorem eval_sub (M : ShapeId → Motion) (f g : Form) :
    evalF M (f-g) = evalF M f - evalF M g := by
  rw [sub_eq_add_neg,eval_add,← neg_one_smul ℚ g,eval_scale]
  simp [sub_eq_add_neg]

theorem eval_point (P : Config) (two : Bool) (i : ShapeId) (x n : QV) :
    evalF (motions P two) (pointForm two i x n) =
    dot (liftQ n) ((motions P two i).lin (liftQ x)) := by
  rw [pointForm,eval_atom]
  simp [evalC,qpos,dot,liftQ,Motion.lin,turn,motions,motion,Target.pos]
  ring

def Radius (M : ShapeId → Motion) (r : ℝ) :=
  ∀ i, Main i → |(M i).u.2| ≤ r

theorem test_bound {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {r : ℝ} (hr : Radius (motions P two) r) {t : Test} (ht : t.ok two) :
    -r/20 ≤ evalF (motions P two) (t.form two) := by
  rcases t with ⟨i,j,x,n⟩
  simp only [Test.ok,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨ib,ie,jb,je⟩,hn⟩,hx⟩,hy⟩,hs⟩,hw⟩ := ht
  have hi : Main i := ⟨ib,ie⟩
  have hj : Main j := ⟨jb,je⟩
  have hu : UnitV (liftQ n) := by
    simp only [UnitV,liftQ,dot]
    rw [← pow_two,← pow_two]
    exact_mod_cast hn
  simp only [Test.form]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,eval_point]
    rw [ite_eq_left rfl] at hw
    have h1 := wallOK_sound hw (h.move_inside g (qsite_sound hs))
    have h2 := abs_le.mp ((h.small hi).err (within4_sound hx P) hu (hr i hi))
    have h3 := (abs_nonneg _).trans (hr i hi)
    linarith
  · rw [ite_eq_right e,eval_sub,eval_point,eval_point]
    rw [ite_eq_right e] at hw
    exact contact h g hi hj e hu (wedgeOK_sound hw) (qsite_sound hs)
      (within4_sound hx P) (within4_sound hy P) (hr i hi) (hr j hj)
end


abbrev Weights := List (Nat × ℚ)

def combination (fs : List Form) : Weights → Form
  | [] => 0
  | (i,k)::xs => k • (fs[i]?.getD 0) + combination fs xs

def weight (w : Weights) := (w.map Prod.snd).sum

def dualOK (fs : List Form) (f : Form) (w : Weights) : Bool :=
  w.all (fun z => decide (0 ≤ z.2)) && decide (weight w ≤ 18) &&
    ids.all (fun i => decide (combination fs w i = f i))

def bothOK (fs : List Form) : List Form → List (Weights × Weights) → Bool
  | [], [] => true
  | f::gs, (p,q)::ws => dualOK fs f p && dualOK fs (-f) q && bothOK fs gs ws
  | _, _ => false

def keyX (i : ShapeId) := atom i (1,0,0)
def keyY (i : ShapeId) := atom i (0,1,0)
def keyS (i : ShapeId) := atom i (0,0,1)
def keyN (two : Bool) := atom C (if two then (0,1,0) else (3/5,4/5,0))

def keys (two : Bool) : List Form :=
  [keyX A,keyY A,keyS A,keyX D,keyY D,keyS D,keyN two,keyS C,
   keyX F,keyY F,keyS F,keyX G,keyY G,keyS G]

def stress (two : Bool) (ts : List Test) (ws : List (Weights × Weights)) : Bool :=
  ts.all (Test.ok two) && bothOK (ts.map (Test.form two)) (keys two) ws

noncomputable section

theorem eval_zero (M : ShapeId → Motion) : evalF M 0 = 0 := by simp [evalF,evalC]

theorem combo_bound {M : ShapeId → Motion} {r : ℝ} (hr : 0 ≤ r) {fs : List Form}
    (hs : ∀ f ∈ fs, -r/20 ≤ evalF M f) {w : Weights} (hw : w.all (fun z => decide (0 ≤ z.2))) :
    (-r/20)*(weight w:ℝ) ≤ evalF M (combination fs w) := by
  induction w with
  | nil => simp [combination,weight,eval_zero]
  | cons x xs ih =>
    rcases x with ⟨i,k⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    have hi : -r/20 ≤ evalF M (fs[i]?.getD 0) := by
      cases h : fs[i]? with
      | some f => exact hs f (List.mem_of_getElem? h)
      | none => simp only [Option.getD_none,eval_zero]; linarith
    have hk : (0:ℝ) ≤ k := by exact_mod_cast hw.1
    rw [combination,eval_add,eval_scale,show weight ((i,k)::xs) = k+weight xs by simp [weight]]
    push_cast
    nlinarith [ih hw.2,mul_le_mul_of_nonneg_left hi hk]

theorem dual_bound {M : ShapeId → Motion} {r : ℝ} (hr : 0 ≤ r) {fs : List Form}
    (hs : ∀ f ∈ fs, -r/20 ≤ evalF M f) {w : Weights} {f : Form}
    (hw : dualOK fs f w) : -(9/10)*r ≤ evalF M f := by
  simp only [dualOK,Bool.and_eq_true] at hw
  obtain ⟨⟨h1,h2⟩,h3⟩ := hw
  have h4 : (weight w:ℝ) ≤ 18 := by exact_mod_cast of_decide_eq_true h2
  have he : combination fs w = f := by
    funext i
    exact of_decide_eq_true (List.all_eq_true.mp h3 i (by cases i <;> simp [ids]))
  have hh := combo_bound hr hs h1
  rw [he] at hh
  nlinarith

theorem both_bound {M : ShapeId → Motion} {r : ℝ} (hr : 0 ≤ r) {fs : List Form}
    (hs : ∀ f ∈ fs, -r/20 ≤ evalF M f) {gs : List Form} {ws : List (Weights × Weights)}
    (h : bothOK fs gs ws) {f : Form} (hf : f ∈ gs) :
    |evalF M f| ≤ 9/10*r := by
  induction gs generalizing ws with
  | nil => simp at hf
  | cons u us ih =>
    cases ws with
    | nil => simp [bothOK] at h
    | cons x xs =>
      rcases x with ⟨p,q⟩
      simp only [bothOK,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hf with e|e
      · subst u
        have h1 := dual_bound hr hs h.1.1
        have h2 := dual_bound hr hs h.1.2
        rw [← neg_one_smul ℚ f,eval_scale] at h2
        norm_num at h2
        rw [abs_le]
        constructor <;> linarith
      · exact ih h.2 e

theorem bounds {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {ts : List Test} {ws : List (Weights × Weights)} (ok : stress two ts ws)
    {r : ℝ} (hr : Radius (motions P two) r) {f : Form} (hf : f ∈ keys two) :
    |evalF (motions P two) f| ≤ 9/10*r := by
  simp only [stress,Bool.and_eq_true] at ok
  have hr' := (abs_nonneg _).trans (hr A (by simp [Main]))
  apply both_bound hr' _ ok.2 hf
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  exact test_bound g h hr (List.all_eq_true.mp ok.1 _ ht)

end
end Seven
