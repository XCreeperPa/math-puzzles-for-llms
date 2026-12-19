/-!
# 问题 3：带可擦除方向标记的格图最短引导游走（Lean 4 形式化定义）

操作串按执行顺序书写，例如 [E, R, W] 表示注入、右移、等待。
evaluate 返回命中全部目标时的计费步数，非法或未完成的游走返回 0。
-/

namespace GridWalk

abbrev Vertex := Nat × Nat

def source : Vertex := (1, 4)

def targets : List Vertex := [(9, 1), (9, 4), (9, 6)]

def isVertex (p : Vertex) : Bool :=
  let (x, y) := p
  x < 11 && y < 8 &&
    !(x == 4 && y != 2 && y != 4) &&
    !(x == 7 && (y == 2 || y == 3 || y == 5))

def isErasable (p : Vertex) : Bool :=
  [(4, 2), (5, 2), (2, 4), (3, 4), (5, 4), (6, 4), (5, 6), (6, 6)].contains p

inductive Action where
  | U | R | D | L | W | E
  deriving DecidableEq, Repr

open Action

-- 标记直接存储所指的相邻顶点。
structure State where
  guide : Vertex := source
  marks : Vertex → Option Vertex := fun _ => none
  particles : List Vertex := []
  remaining : Nat := 3
  unhit : List Vertex := targets

-- 按注入顺序读取。擦除和命中立即生效，存活粒子保持原有顺序。
def advanceParticles (s : State) : List Vertex → State
  | [] => { s with particles := [] }
  | p :: ps =>
    let q := (s.marks p).getD p
    let marks := if isErasable p then fun v => if v == p then none else s.marks v
                 else s.marks
    if s.unhit.contains q then
      advanceParticles { s with marks, unhit := s.unhit.erase q } ps
    else
      let t := advanceParticles { s with marks } ps
      { t with particles := q :: t.particles }

-- 先结算粒子，再由引导者在离开的顶点覆盖标记。
def move (s : State) (q : Vertex) : Option State :=
  if isVertex q then
    let t := advanceParticles s s.particles
    some { t with guide := q, marks := fun v => if v == s.guide then some q else t.marks v }
  else none

def step (s : State) : Action → Option State
  | E =>
    if s.remaining > 0 && !s.particles.contains source then
      some { s with particles := s.particles ++ [source], remaining := s.remaining - 1 }
    else none
  | W => some (advanceParticles s s.particles)
  | U => if s.guide.2 == 0 then none else move s (s.guide.1, s.guide.2 - 1)
  | R => move s (s.guide.1 + 1, s.guide.2)
  | D => move s (s.guide.1, s.guide.2 + 1)
  | L => if s.guide.1 == 0 then none else move s (s.guide.1 - 1, s.guide.2)

-- 注入免费。第三个目标命中后立即结束，不再读取后续操作。
def run (s : State) (cost : Nat) : List Action → Nat
  | [] => if s.unhit.isEmpty then cost else 0
  | a :: actions =>
    if s.unhit.isEmpty then cost else
    match step s a with
    | none => 0
    | some t => run t (if a == E then cost else cost + 1) actions

def evaluate (actions : List Action) : Nat :=
  run {} 0 actions

-- 按自己的自然语言解答填写操作串和计费步数，可添加辅助定义和引理。
def sol : List Action := by sorry
def steps : Nat := by sorry

-- 基础
theorem problem3_basic :
    0 < steps ∧ evaluate sol = steps := by
  sorry

#print axioms problem3_basic

-- 进阶（仅作答基础时可删去此段）
theorem problem3_advanced :
    ∀ s : List Action, 0 < evaluate s → steps ≤ evaluate s := by
  sorry

#print axioms problem3_advanced

end GridWalk
