import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# 问题 1：七图形不重叠放置问题（Lean 4 形式化定义）

在欧氏平面上，取边长为 9 的闭正方形区域 `[0, 9] × [0, 9]`，将 A 至 G 七个图形各放入一次：
- A：边长为 5 的正方形
- B：边长为 2 的正方形
- C：边长为 5 和 2 的矩形
- D：两底分别为 2 和 6、直角腰长为 3 的直角梯形
- E：半径为 2 的圆盘
- F：直角边分别为 3 和 4 的直角三角形
- G：直角边分别为 3 和 4 的直角三角形（F 的独立副本）

每个图形包含内部和边界，可独立平移、旋转或镜像且尺寸不变；全部点均须落在容器内（含边界），
任意两个不同图形的内部不得相交（允许边界接触）。仅相差整体旋转、镜像或交换 F 与 G 的放置视为同一种。
-/

-- 1. 欧氏平面（二维实欧氏空间，自带标准欧氏距离与拓扑结构）
abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- 2. 9 × 9 闭正方形容器
def Box : Set Plane :=
  {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 9}

-- 3. 七个图形的编号标签
inductive ShapeId where
  | A
  | B
  | C
  | D
  | E
  | F
  | G
  deriving DecidableEq

-- 4. 七个图形的出厂标准形状（均含边界）
def standardShape (s : ShapeId) : Set Plane :=
  match s with
  | .A => {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 5}
  | .B => {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 2 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2}
  | .C => {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2}
  | .D => {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 3 ∧ 3 * p 0 + 4 * p 1 ≤ 18}
  | .E => {p : Plane | dist p 0 ≤ 2}
  | .F => {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 3 * p 0 + 4 * p 1 ≤ 12}
  | .G => {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 3 * p 0 + 4 * p 1 ≤ 12}

-- 5. 放置方案（为每个图形分配一个二维欧氏等距同构：平移、旋转或镜像）
abbrev Placement := ShapeId → (Plane ≃ᵢ Plane)

-- 按方案 P 放置后，图形 s 占据的平面点集
def placedShape (P : Placement) (s : ShapeId) : Set Plane :=
  {q : Plane | ∃ (p : Plane), p ∈ standardShape s ∧ (P s) p = q}

-- 6. 合法放置条件：全部落入容器内，且任意两个不同图形的内部不相交
structure IsValid (P : Placement) : Prop where
  in_box : ∀ (s : ShapeId), placedShape P s ⊆ Box
  no_overlap : ∀ (i j : ShapeId), i ≠ j →
    Disjoint (interior (placedShape P i)) (interior (placedShape P j))

-- 7. 等价关系：整体旋转/镜像，或交换 F 与 G
def IsBoxSymmetry (g : Plane ≃ᵢ Plane) : Prop :=
  ∀ (p : Plane), p ∈ Box ↔ g p ∈ Box

def swapFG (s : ShapeId) : ShapeId :=
  match s with
  | .F => .G
  | .G => .F
  | other => other

def SamePlacement (P₁ P₂ : Placement) : Prop :=
  ∃ (g : Plane ≃ᵢ Plane),
    IsBoxSymmetry g ∧
    ( (∀ (s : ShapeId), ∀ (p : Plane), p ∈ placedShape P₁ s ↔ g p ∈ placedShape P₂ s)
      ∨
      (∀ (s : ShapeId), ∀ (p : Plane), p ∈ placedShape P₁ (swapFG s) ↔ g p ∈ placedShape P₂ s) )

-- 8. 题目陈述（显式构造方案 + 基础与进阶定理）
noncomputable section
namespace Packing

def pt (x y : ℝ) : Plane := !₂[x, y]

@[simp] theorem x_pt (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem y_pt (x y : ℝ) : pt x y 1 = y := rfl

theorem dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

-- 正交矩阵的逆为转置。六个标量条件均由具体坐标直接验算。
def rigid (x y a b c d : ℝ)
    (h : a^2+c^2 = 1 ∧ b^2+d^2 = 1 ∧ a*b+c*d = 0 ∧
         a^2+b^2 = 1 ∧ c^2+d^2 = 1 ∧ a*c+b*d = 0) : Plane ≃ᵢ Plane where
  toFun p := pt (x + a*p 0 + b*p 1) (y + c*p 0 + d*p 1)
  invFun p := pt (a*(p 0-x) + c*(p 1-y)) (b*(p 0-x) + d*(p 1-y))
  left_inv p := by
    obtain ⟨h₁,h₂,h₃,_,_,_⟩ := h
    ext i
    fin_cases i
    · simp
      linear_combination p 0 * h₁ + p 1 * h₃
    · simp
      linear_combination p 0 * h₃ + p 1 * h₂
  right_inv p := by
    obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
    ext i
    fin_cases i
    · simp
      linear_combination (p 0-x) * h₁ + (p 1-y) * h₃
    · simp
      linear_combination (p 0-x) * h₃ + (p 1-y) * h₂
  isometry_toFun := by
    obtain ⟨h₁,h₂,h₃,_,_,_⟩ := h
    apply Isometry.of_dist_eq
    intro p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [dist_sq, x_pt, y_pt]
    linear_combination (p 0-q 0)^2 * h₁ + (p 1-q 1)^2 * h₂ +
      2 * (p 0-q 0) * (p 1-q 1) * h₃

theorem rigid_apply (x y a b c d : ℝ) (h) (p : Plane) :
    rigid x y a b c d h p = pt (x + a*p 0 + b*p 1) (y + c*p 0 + d*p 1) := rfl

-- 从内部点沿对角线向两侧各走一小步，仍在原图形中。
theorem steps {S : Set Plane} {p : Plane} (hp : p ∈ interior S) :
    ∃ t : ℝ, 0 < t ∧ pt (p 0+t) (p 1+t) ∈ S ∧ pt (p 0-t) (p 1-t) ∈ S := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨r/2, by positivity, h ?_, h ?_⟩ <;>
    rw [Metric.mem_ball] <;>
    apply lt_of_pow_lt_pow_left₀ 2 hr.le <;>
    simp only [dist_sq, x_pt, y_pt] <;> nlinarith [sq_pos_of_pos hr]

theorem liftInterior {P : Placement} {s : ShapeId} {q : Plane}
    (hq : q ∈ interior (placedShape P s)) :
    ∃ p ∈ interior (standardShape s), P s p = q := by
  change q ∈ interior ((P s).toHomeomorph '' standardShape s) at hq
  rw [← Homeomorph.image_interior] at hq
  exact hq

-- 圆盘在原坐标系中的外包半平面。最后两条用于分离倾斜的 A 或 C。
def diskBounds (p : Plane) : Prop :=
  -2 ≤ p 0 ∧ p 0 ≤ 2 ∧ -2 ≤ p 1 ∧ p 1 ≤ 2 ∧
  -10 ≤ -4*p 0 + 3*p 1 ∧ -5 ≤ -p 0 + 2*p 1

theorem disk_bounds {p : Plane} (hp : p ∈ standardShape .E) : diskBounds p := by
  change dist p 0 ≤ 2 at hp
  have h := pow_le_pow_left₀ dist_nonneg hp 2
  simp only [dist_sq, PiLp.zero_apply, sub_zero] at h
  unfold diskBounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 + 2)]
  · nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 - 2)]
  · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + 2)]
  · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 2)]
  · nlinarith [sq_nonneg (3*p 0+4*p 1), sq_nonneg (-4*p 0+3*p 1+10)]
  · nlinarith [sq_nonneg (2*p 0+p 1), sq_nonneg (-p 0+2*p 1+5)]

-- 内部点满足的必要条件。圆盘保留闭界，多边形使用严格界。
def inside (s : ShapeId) (p : Plane) : Prop :=
  match s with
  | .A => 0 < p 0 ∧ p 0 < 5 ∧ 0 < p 1 ∧ p 1 < 5
  | .B => 0 < p 0 ∧ p 0 < 2 ∧ 0 < p 1 ∧ p 1 < 2
  | .C => 0 < p 0 ∧ p 0 < 5 ∧ 0 < p 1 ∧ p 1 < 2
  | .D => 0 < p 0 ∧ 0 < p 1 ∧ p 1 < 3 ∧ 3*p 0 + 4*p 1 < 18
  | .E => diskBounds p
  | .F | .G => 0 < p 0 ∧ 0 < p 1 ∧ 3*p 0 + 4*p 1 < 12

theorem inside_of_mem {s : ShapeId} {p : Plane} (hp : p ∈ interior (standardShape s)) :
    inside s p := by
  obtain ⟨t, ht, h, k⟩ := steps hp
  cases s
  case E => exact disk_bounds (interior_subset hp)
  all_goals
    simp only [standardShape, Set.mem_ofPred_eq, x_pt, y_pt] at h k
    simp only [inside]
    repeat' apply And.intro
    all_goals linarith

end Packing

open Packing

-- 两组坐标沿用 answers/gpt-6.3-astra-high/解答.md §1.1。
def sol₁ : Placement
  | .A => rigid 4 4 1 0 0 1 (by norm_num)
  | .B => rigid 0 3 1 0 0 1 (by norm_num)
  | .C => rigid 2 3 (4/5) (3/5) (-3/5) (4/5) (by norm_num)
  | .D => rigid 0 0 1 0 0 1 (by norm_num)
  | .E => rigid 2 7 1 0 0 1 (by norm_num)
  | .F => rigid 9 0 0 (-1) 1 0 (by norm_num)
  | .G => rigid (36/5) (8/5) (-4/5) (3/5) (3/5) (4/5) (by norm_num)

def sol₂ : Placement
  | .A => rigid 2 3 (4/5) (3/5) (-3/5) (4/5) (by norm_num)
  | .C => rigid 4 7 1 0 0 1 (by norm_num)
  | .G => rigid 9 7 (-1) 0 0 (-1) (by norm_num)
  | s => sol₁ s

namespace Packing

-- 两个内部点若重合，其两坐标相等。逐对用线性算术排除这种可能。
set_option maxHeartbeats 4000000 in
theorem valid (P : Placement) (h : P = sol₁ ∨ P = sol₂) : IsValid P where
  in_box := by
    rintro s _ ⟨p, hp, rfl⟩
    rcases h with rfl | rfl <;> cases s
    all_goals
      try replace hp := disk_bounds hp
      simp only [standardShape, Set.mem_ofPred_eq, diskBounds] at hp
      simp only [Box, Set.mem_ofPred_eq, sol₂, sol₁, rigid_apply, x_pt, y_pt]
      repeat' apply And.intro
      all_goals linarith
  no_overlap := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hi hj
    obtain ⟨p, hp, rfl⟩ := liftInterior hi
    obtain ⟨r, hr, he⟩ := liftInterior hj
    have hx := congrArg (fun v : Plane => v 0) he
    have hy := congrArg (fun v : Plane => v 1) he
    replace hp := inside_of_mem hp
    replace hr := inside_of_mem hr
    clear he
    rcases h with rfl | rfl <;> cases i <;> cases j <;> try exact hij rfl
    all_goals
      simp only [inside, diskBounds] at hp hr
      simp only [sol₂, sol₁, rigid_apply, x_pt, y_pt] at hx hy
      linarith only [hp, hr, hx, hy]

-- A、B 在第二种放置中共用点 (2,3)，在第一种放置中没有公共点。
theorem different : ¬ SamePlacement sol₁ sol₂ := by
  rintro ⟨g, _, h⟩
  have contact : ∃ q, q ∈ placedShape sol₂ .A ∧ q ∈ placedShape sol₂ .B := by
    refine ⟨pt 2 3, ⟨pt 0 0, ?_, ?_⟩, ⟨pt 2 0, ?_, ?_⟩⟩ <;>
      norm_num [standardShape, sol₂, sol₁, rigid_apply]
  obtain ⟨q, ha, hb⟩ := contact
  obtain ⟨p, rfl⟩ := g.surjective q
  have both : p ∈ placedShape sol₁ .A ∧ p ∈ placedShape sol₁ .B := by
    rcases h with h | h <;> exact ⟨(h .A p).mpr ha, (h .B p).mpr hb⟩
  obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, he⟩⟩ := both
  have hx := congrArg (fun w : Plane => w 0) he
  simp only [standardShape, Set.mem_ofPred_eq] at hu hv
  simp only [sol₁, rigid_apply, x_pt] at hx
  linarith

end Packing

-- 基础要求：给出两种合法且本质不同的放置
theorem problem1_basic :
    IsValid sol₁ ∧ IsValid sol₂ ∧ ¬ SamePlacement sol₁ sol₂ := by
  exact ⟨valid _ (.inl rfl), valid _ (.inr rfl), different⟩

end

#print axioms problem1_basic


