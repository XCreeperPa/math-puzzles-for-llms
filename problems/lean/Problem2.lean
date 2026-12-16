import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # 问题 2：阶梯矩形移出问题 -/

namespace Staircase

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- 初始几何
def Rect (a b c d : ℕ) : Set Plane :=
  {p : Plane | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d}

def Box (n : ℕ) : Set Plane :=
  Rect 0 n 0 n

def Wall (n : ℕ) : Set Plane :=
  Rect 0 0 0 n ∪ Rect n n 0 n ∪ Rect 0 n n n ∪
  Rect 0 (n - 2) 0 0 ∪ Rect (n - 1) n 0 0

def standardShape (n : ℕ) (i : Fin n) : Set Plane :=
  if i.val = 0 then
    Rect 0 (n - 1) 0 1
  else
    Rect i.val n i.val (i.val + 1)

-- 布局与碰撞
abbrev Placement (n : ℕ) := Fin n → Set Plane

def initialPlacement (n : ℕ) : Placement n :=
  standardShape n

structure IsValid (n : ℕ) (P : Placement n) : Prop where
  wall : ∀ i : Fin n, Disjoint (interior (P i)) (Wall n)
  pairwise : ∀ i j : Fin n, i ≠ j →
    Disjoint (interior (P i)) (interior (P j))

def IsOutside (n : ℕ) (R : Set Plane) : Prop :=
  Disjoint R (interior (Box n))

def IsFinished {n : ℕ} (P : Placement n) : Prop :=
  ∀ i : Fin n, P i = ∅

-- 单次操作与连续轨迹
inductive Move (n : ℕ) where
  | translate (i : Fin n) (v : Plane)
  | rotate (i : Fin n) (c : Plane) (θ : ℝ)

def translatePoint (p v : Plane) (t : ℝ) : Plane :=
  p + t • v

def rotatePoint (p c : Plane) (θ t : ℝ) : Plane :=
  !₂[c 0 + (p 0 - c 0) * Real.cos (t * θ) - (p 1 - c 1) * Real.sin (t * θ),
     c 1 + (p 0 - c 0) * Real.sin (t * θ) + (p 1 - c 1) * Real.cos (t * θ)]

def applyMove {n : ℕ} (P : Placement n) (m : Move n) (t : ℝ) : Placement n :=
  fun j =>
    match m with
    | .translate i v =>
      if j = i then
        {q : Plane | ∃ p ∈ P i, translatePoint p v t = q}
      else P j
    | .rotate i c θ =>
      if j = i then
        {q : Plane | ∃ p ∈ P i, rotatePoint p c θ t = q}
      else P j

def IsLegalMove {n : ℕ} (P : Placement n) (m : Move n) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, IsValid n (applyMove P m t)

-- 每次操作结束后自动取走完全移出的矩形，不另计操作。
open Classical in
def removeOutside {n : ℕ} (P : Placement n) : Placement n :=
  fun i => if IsOutside n (P i) then ∅ else P i

def nextPlacement {n : ℕ} (P : Placement n) (m : Move n) : Placement n :=
  removeOutside (applyMove P m 1)

-- 有限操作序列
def SolvesFrom {n : ℕ} (P : Placement n) : List (Move n) → Prop
  | [] => IsFinished P
  | m :: ms => IsLegalMove P m ∧ SolvesFrom (nextPlacement P m) ms

def IsSolution (n : ℕ) (S : List (Move n)) : Prop :=
  SolvesFrom (initialPlacement n) S

-- 基础
def Basic : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ S : List (Move n), IsSolution n S

-- 进阶
def Advanced : Prop :=
  ∃ solve : (n : ℕ) → List (Move n),
    ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n →
      IsSolution n (solve n) ∧ (solve n).length ≤ C * n

end

end Staircase
