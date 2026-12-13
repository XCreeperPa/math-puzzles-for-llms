import Seven.Basic
import Seven.Search

/-! 几何层。用有序对写平面坐标，保留原题的欧氏空间及等距同构定义。 -/
noncomputable section
namespace Seven

abbrev W := ℝ × ℝ
def dot (p q : W) := p.1*q.1+p.2*q.2
def cross (p q : W) := p.1*q.2-p.2*q.1
def turn (p : W) : W := (-p.2,p.1)
def conj (p : W) : W := (p.1,-p.2)
def rot (p q : W) : W := (p.1*q.1-p.2*q.2,p.2*q.1+p.1*q.2)
def mir (f : Bool) (p : W) := if f then conj p else p
def ex : W := (1,0)
def ey : W := (0,1)
def UnitV (v : W) := dot v v = 1
def V.real (v : V) : W := (v.x,v.y)
def ofPt (p : Plane) : W := (p 0,p 1)
def vec (p : W) : Plane := Packing.pt p.1 p.2

@[simp] theorem of_vec (p : W) : ofPt (vec p) = p := rfl
@[simp] theorem vec_of (p : Plane) : vec (ofPt p) = p := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem V.real_neg (v : V) : v.neg.real = -v.real := by
  ext <;> simp [real,V.neg]

@[simp] theorem V.real_turn (v : V) : v.turn.real = Seven.turn v.real := by
  simp [real,V.turn,Seven.turn]

@[simp] theorem V.real_mul (p q : V) : (p.mul q).real = rot p.real q.real := by
  simp [real,V.mul,rot]

@[simp] theorem V.real_det (p q : V) : ((p.det q : Int) : ℝ) = cross p.real q.real := by
  simp [real,V.det,cross]

@[simp] theorem V.real_dot (p q : V) : ((p.dot q : Int) : ℝ) = Seven.dot p.real q.real := by
  simp [real,V.dot,Seven.dot]

@[simp] theorem V.real_flip (v : V) (f : Bool) : (v.flip f).real = mir f v.real := by
  cases f <;> simp [V.flip,mir,real,conj]

theorem dot_comm (p q : W) : dot p q = dot q p := by unfold dot; ring
@[simp] theorem dot_zero (p : W) : dot p 0 = 0 := by simp [dot]
@[simp] theorem dot_ex (p : W) : dot ex p = p.1 := by simp [dot,ex]
@[simp] theorem dot_ey (p : W) : dot ey p = p.2 := by simp [dot,ey]
theorem dot_add (p q r : W) : dot p (q+r) = dot p q + dot p r := by simp [dot]; ring
theorem dot_sub (p q r : W) : dot p (q-r) = dot p q - dot p r := by simp [dot]; ring
theorem dot_neg (p q : W) : dot (-p) q = -dot p q := by simp [dot]; ring
theorem cross_neg (p q : W) : cross (-p) q = -cross p q := by simp [cross]; ring
theorem cross_turn (p q : W) : cross p (turn q) = dot p q := by simp [cross,turn,dot]
theorem turn_turn (p : W) : turn (turn p) = -p := by ext <;> simp [turn]
theorem rot_one (v : W) : rot ex v = v := by simp [rot,ex]
theorem rot_zero (v : W) : rot v 0 = 0 := by ext <;> simp [rot]
theorem rot_comm (p q : W) : rot p q = rot q p := by ext <;> simp [rot] <;> ring
theorem rot_assoc (p q r : W) : rot (rot p q) r = rot p (rot q r) := by
  ext <;> simp [rot] <;> ring
theorem dot_rot (p q r : W) : dot p (rot q r) = dot (rot p (conj r)) q := by
  simp [dot,rot,conj]; ring
theorem cross_dot_sq (p q : W) :
    (dot p q)^2 + (cross p q)^2 = dot p p * dot q q := by
  unfold cross dot
  ring

theorem UnitV.sq {p : W} (h : UnitV p) : p.1^2+p.2^2 = 1 := by
  simpa [pow_two,UnitV,dot] using h

theorem UnitV.ne {p : W} (h : UnitV p) : p ≠ 0 := by
  rintro rfl
  simp [UnitV] at h

theorem UnitV.turn {p : W} (h : UnitV p) : UnitV (Seven.turn p) := by
  simp [UnitV,dot,Seven.turn]
  nlinarith [h.sq]

theorem UnitV.neg {p : W} (h : UnitV p) : UnitV (-p) := by
  simp [UnitV,dot]
  nlinarith [h.sq]

theorem UnitV.rot {p q : W} (h : UnitV p) (k : UnitV q) : UnitV (Seven.rot p q) := by
  unfold UnitV dot Seven.rot at *
  dsimp
  linear_combination (q.1*q.1+q.2*q.2)*h + k

theorem UnitV.dot_le {p q : W} (hp : UnitV p) (hq : UnitV q) : dot p q ≤ 1 := by
  have h := cross_dot_sq p q
  rw [show dot p p = 1 from hp,show dot q q = 1 from hq] at h
  nlinarith [sq_nonneg (cross p q),sq_nonneg (dot p q - 1)]

theorem rot_inv {p : W} (hp : UnitV p) (q : W) : rot (conj p) (rot p q) = q := by
  rw [← rot_assoc,show rot (conj p) p = ex by
    ext <;> simp [rot,conj,ex] <;> nlinarith [hp.sq],rot_one]

theorem cone_id (a b p z : W) :
    cross a b * dot p z = cross p b * dot a z + cross a p * dot b z := by
  unfold cross dot
  ring

theorem cone_pos {a b p : W} (hc : 0 < cross a b) (hp : p ≠ 0)
    (l : 0 ≤ cross a p) (r : 0 ≤ cross p b) : 0 < cross p b + cross a p := by
  by_contra! h
  have h1 : cross p b = 0 := by linarith
  have h2 : cross a p = 0 := by linarith
  apply hp
  have he (z : W) : dot p z = 0 := by
    have hh := cone_id a b p z
    rw [h1,h2,zero_mul,zero_mul,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc.ne'
  ext
  · simpa [dot,ex] using he ex
  · simpa [dot,ey] using he ey

theorem cone_le {a b p : W} (ha : UnitV a) (hb : UnitV b) (hp : UnitV p)
    (hc : 0 < cross a b) (l : 0 ≤ cross a p) (r : 0 ≤ cross p b)
    {u : ℝ} (hu : 0 ≤ u) {z : W} (h1 : u ≤ dot a z) (h2 : u ≤ dot b z) :
    u ≤ dot p z := by
  have hh := cone_id a b p p
  rw [show dot p p = 1 from hp,mul_one] at hh
  have he : cross a b ≤ cross p b + cross a p := by
    nlinarith [mul_le_mul_of_nonneg_left (ha.dot_le hp) r,
      mul_le_mul_of_nonneg_left (hb.dot_le hp) l]
  apply le_of_mul_le_mul_left _ hc
  rw [cone_id]
  nlinarith [mul_le_mul_of_nonneg_right he hu,
    mul_le_mul_of_nonneg_left h1 r,mul_le_mul_of_nonneg_left h2 l]

def origin (k : K) : W := (((center k).x : ℝ)/100,((center k).y : ℝ)/100)

def shape (k : K) (p : W) : Prop := match k with
  | .a => 0 ≤ p.1 ∧ p.1 ≤ 5 ∧ 0 ≤ p.2 ∧ p.2 ≤ 5
  | .b => 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2
  | .c => 0 ≤ p.1 ∧ p.1 ≤ 5 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2
  | .d => 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 ∧ 3*p.1+4*p.2 ≤ 18
  | .t => 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 3*p.1+4*p.2 ≤ 12
  | .e => p.1^2+p.2^2 ≤ 4

def body (k : K) (p : W) := shape k (origin k+p)

theorem body_zero (k : K) : body k 0 := by
  cases k <;> norm_num [body,shape,origin,center]

def sample (p : V) : W := ((p.x : ℝ)/U,(p.y : ℝ)/U)

set_option maxHeartbeats 2000000 in
theorem sample_body {k : K} {v : V} (hv : v ∈ samples k) : body k (sample v) := by
  cases k <;> simp [samples,diskPts,rectPts] at hv
  all_goals
    repeat' rcases hv with rfl | hv
    all_goals norm_num [body,shape,origin,center,sample,V.smul,V.neg,V.turn,U]

structure Pose where
  o : W
  u : W
  f : Bool
  unit : UnitV u

def Pose.act (p : Pose) (v : W) : W := rot p.u (mir p.f v)
def Pose.place (p : Pose) (v : W) : W := p.o + p.act v
def InSquare (v : W) := 0 ≤ v.1 ∧ v.1 ≤ 9 ∧ 0 ≤ v.2 ∧ v.2 ≤ 9
def Inside (k : K) (p : Pose) := ∀ v, body k v → InSquare (p.place v)
def Apart (k l : K) (p q : Pose) :=
  ∃ n : W, n ≠ 0 ∧ ∀ v w, body k v → body l w → dot n (p.place v) ≤ dot n (q.place w)

theorem Apart.symm {k l : K} {p q : Pose} (h : Apart k l p q) : Apart l k q p := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨-n,neg_ne_zero.mpr hn,fun v w hv hw => by
    rw [dot_neg,dot_neg]; exact neg_le_neg (h w v hw hv)⟩

end Seven
end
