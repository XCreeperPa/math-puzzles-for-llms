import Std

/- Exact arithmetic experiment. The geometric soundness theorem relating
   check to Staircase.IsSolution is not part of this file. -/
namespace Cert

def d : Int := 1000000

structure Bar where
  i : Nat
  x : Int
  y : Int
  w : Int
  h : Int
  deriving Repr

inductive Op where
  | g (i : Nat) (x y : Int)
  | r (i : Nat)
  | s (rounds : Nat)
  deriving Repr

def initial (n : Nat) : List Bar :=
  (List.range n).map fun i =>
    ⟨i, i*d, i*d, (n - max i 1 : Nat)*d, d⟩

-- A fixed horizontal or vertical separating axis for the swept box.
def slide (N : Int) (a b : Bar) (rest : List Bar) : Bool :=
  let l := min a.x b.x
  let r := max a.x b.x + a.w
  let u := max a.y b.y + a.h
  let v := min a.y b.y
  0 ≤ l && r ≤ N && u ≤ N &&
    (0 ≤ v || (N-2*d ≤ l && r ≤ N-d)) &&
    rest.all fun z =>
      r ≤ z.x || z.x+z.w ≤ l || u ≤ z.y || z.y+z.h ≤ v

-- Clockwise quarter turn about (d,N). Every corner stays in this disk.
def turn (N : Int) (a : Bar) (rest : List Bar) : Bool :=
  let rr := a.w*a.w + d*d
  a.x == d && a.y == N-d && a.h == d && d+a.w ≤ N && rr ≤ N*N &&
    rest.all fun z =>
      let dx := max 0 (max (z.x-d) (d-z.x-z.w))
      let dy := N-z.y-z.h
      rr ≤ dx*dx + dy*dy

-- Each round turns each bar once, in increasing order of height.
-- In the upper bar's frame the lower bar leads by at most pi/(2M).
def spin (N : Int) (bs : List Bar) (M : Nat) : Bool :=
  let p : Int := 3927
  let q : Int := 2500*M
  M > 0 && !bs.isEmpty && bs.all fun a =>
    let t := a.y+d-N/2
    let v := max t.natAbs (t-d).natAbs
    a.h == d && 2*a.x+a.w == N && a.w*a.w + 4*(v:Int)*v ≤ N*N &&
    bs.all fun b =>
      a.i ≥ b.i ||
      a.w*p*q + max 0 (-t)*p*p ≤ 2*(b.y-a.y-d)*q*q

def step (N : Int) (bs : List Bar) (o : Op) : Option (List Bar × Nat) := do
  match o with
  | .s M =>
    guard (spin N bs M)
    return (bs.map (fun a => {a with x := N-a.y-d, y := a.x, w := d, h := a.w}), M*bs.length)
  | .g i x y =>
    let a ← bs.find? (fun z => z.i == i)
    let rest := bs.filter (fun z => z.i != i)
    let b := {a with x, y}
    guard (slide N a b rest)
    return (if y+a.h ≤ 0 then rest else b :: rest, 1)
  | .r i =>
    let a ← bs.find? (fun z => z.i == i)
    let rest := bs.filter (fun z => z.i != i)
    guard (turn N a rest)
    return ({a with x := 0, y := N-a.w, w := d, h := a.w} :: rest, 1)

def replay (n : Nat) (ops : List Op) : Except Nat Nat := do
  let mut bs := initial n
  let mut cost := 0
  for o in ops do
    let some (next,k) := step (n*d) bs o | throw cost
    bs := next
    cost := cost + k
  unless bs.isEmpty do throw cost
  return cost

def check (n cost : Nat) (ops : List Op) : Bool :=
  n ≥ 3 && cost ≤ 69*n &&
    match replay n ops with
    | .ok k => k == cost
    | .error _ => false

end Cert
