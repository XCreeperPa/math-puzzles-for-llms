import Binding
noncomputable section
namespace Seven
open ShapeId

abbrev Config := ShapeId → Pose

def kind : ShapeId → K
  | A => .a
  | B => .b
  | C => .c
  | D => .d
  | E => .e
  | F | G => .t

structure Good (P : Config) : Prop where
  normal : ∀ i, Normal (kind i) (P i)
  inside : ∀ i, Inside (kind i) (P i)
  apart : ∀ i j, i ≠ j → Apart (kind i) (kind j) (P i) (P j)

theorem swap_swap (i : ShapeId) : swapFG (swapFG i) = i := by cases i <;> rfl
theorem kind_swap (i : ShapeId) : kind (swapFG i) = kind i := by cases i <;> rfl

theorem Good.swap {P : Config} (h : Good P) : Good (P ∘ swapFG) where
  normal i := by rw [← kind_swap i]; exact h.normal _
  inside i := by rw [← kind_swap i]; exact h.inside _
  apart i j hij := by
    rw [← kind_swap i, ← kind_swap j]
    apply h.apart
    intro he
    exact hij (by simpa only [swap_swap] using congrArg swapFG he)

def target (two : Bool) : ShapeId → Target
  | A => goalA two
  | B => goalB
  | C => goalC two
  | D => goalD
  | E => goalE
  | F => goalF
  | G => goalG two

def Near (P : Config) (two : Bool) := ∀ i,
  Close (P i) (target two i)
    (match i with | B => 3/100 | E => 5/1000 | _ => 3/1000)
    (match i with | B => 625 | _ => 1000000)

def idxToShape : Nat → ShapeId
  | 0 => A
  | 1 => E
  | 2 => D
  | 3 => C
  | 4 => F
  | 5 => G
  | _ => B

def cfgToVec (P : Config) (v : Nat) : Pose := P (idxToShape v)

theorem kind_idxToShape (v : Nat) (hv : v < 7) :
    kind (idxToShape v) = kOf (varShape v) := by
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem idxToShape_inj {u v : Nat} (hu : u < 7) (hv : v < 7) (hne : u ≠ v) :
    idxToShape u ≠ idxToShape v := by
  have h1 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
  have h2 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | decide

theorem good_apart_vec {P : Config} (h : Good P) :
    ∀ u < 7, ∀ v < 7, u ≠ v → Apart (kOf (varShape u)) (kOf (varShape v)) (cfgToVec P u) (cfgToVec P v) := by
  intro u hu v hv huv
  rw [← kind_idxToShape u hu, ← kind_idxToShape v hv]
  exact h.apart (idxToShape u) (idxToShape v) (idxToShape_inj hu hv huv)

theorem mk_idxVec {α : Type} (a e d c f g b : α) :
    ∃ x : Nat → α, x 0 = a ∧ x 1 = e ∧ x 2 = d ∧ x 3 = c ∧ x 4 = f ∧ x 5 = g ∧ x 6 = b :=
  ⟨fun | 0 => a | 1 => e | 2 => d | 3 => c | 4 => f | 5 => g | _ => b,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem refine_step {P : Config} (h : Good P)
    {prevStepY nextStepY : Nat}
    {prevColsA prevColsE prevColsD prevColsC prevColsT prevColsB : List Col}
    {nextColsA nextColsE nextColsD nextColsC nextColsT nextColsB : List Col}
    {prevKeepA prevKeepE prevKeepD prevKeepC prevKeepT prevKeepB : Nat}
    {nextAllA nextAllE nextAllD nextAllC nextAllT nextAllB : Nat}
    {prevCV nextCV : Nat → List Col}
    (hpv : prevCV 0 = prevColsA ∧ prevCV 1 = prevColsE ∧ prevCV 2 = prevColsD ∧
           prevCV 3 = prevColsC ∧ prevCV 4 = prevColsT ∧ prevCV 5 = prevColsB)
    (hnv : nextCV 0 = nextColsA ∧ nextCV 1 = nextColsE ∧ nextCV 2 = nextColsD ∧
           nextCV 3 = nextColsC ∧ nextCV 4 = nextColsT ∧ nextCV 5 = nextColsB)
    (hrA : Transfer .a prevStepY nextStepY prevKeepA prevColsA nextColsA)
    (hrE : Transfer .e prevStepY nextStepY prevKeepE prevColsE nextColsE)
    (hrD : Transfer .d prevStepY nextStepY prevKeepD prevColsD nextColsD)
    (hrC : Transfer .c prevStepY nextStepY prevKeepC prevColsC nextColsC)
    (hrT : Transfer .t prevStepY nextStepY prevKeepT prevColsT nextColsT)
    (hrB : Transfer .b prevStepY nextStepY prevKeepB prevColsB nextColsB)
    (haA : Nat.beq (allBitsCols nextColsA 0) nextAllA = true)
    (haE : Nat.beq (allBitsCols nextColsE 0) nextAllE = true)
    (haD : Nat.beq (allBitsCols nextColsD 0) nextAllD = true)
    (haC : Nat.beq (allBitsCols nextColsC 0) nextAllC = true)
    (haT : Nat.beq (allBitsCols nextColsT 0) nextAllT = true)
    (haB : Nat.beq (allBitsCols nextColsB 0) nextAllB = true)
    {x : Nat → Nat}
    (hvc : ValidConfig7 prevStepY prevCV false ⟨prevKeepA, prevKeepE, prevKeepD, prevKeepC, prevKeepT, prevKeepT, prevKeepB⟩ (cfgToVec P) x) :
    ∃ y, ValidConfig7 nextStepY nextCV false ⟨nextAllA, nextAllE, nextAllD, nextAllC, nextAllT, nextAllT, nextAllB⟩ (cfgToVec P) y := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := hpv
  obtain ⟨hn0, hn1, hn2, hn3, hn4, hn5⟩ := hnv
  have eqA : allBitsCols nextColsA 0 = nextAllA := Nat.eq_of_beq_eq_true haA
  have eqE : allBitsCols nextColsE 0 = nextAllE := Nat.eq_of_beq_eq_true haE
  have eqD : allBitsCols nextColsD 0 = nextAllD := Nat.eq_of_beq_eq_true haD
  have eqC : allBitsCols nextColsC 0 = nextAllC := Nat.eq_of_beq_eq_true haC
  have eqT : allBitsCols nextColsT 0 = nextAllT := Nat.eq_of_beq_eq_true haT
  have eqB : allBitsCols nextColsB 0 = nextAllB := Nat.eq_of_beq_eq_true haB
  obtain ⟨y0, hy0p, hy0b⟩ := hrA (h.normal A) (h.inside A) (hp0 ▸ hvc.placed 0 (by decide)) (hvc.inState 0 (by decide))
  obtain ⟨y1, hy1p, hy1b⟩ := hrE (h.normal E) (h.inside E) (hp1 ▸ hvc.placed 1 (by decide)) (hvc.inState 1 (by decide))
  obtain ⟨y2, hy2p, hy2b⟩ := hrD (h.normal D) (h.inside D) (hp2 ▸ hvc.placed 2 (by decide)) (hvc.inState 2 (by decide))
  obtain ⟨y3, hy3p, hy3b⟩ := hrC (h.normal C) (h.inside C) (hp3 ▸ hvc.placed 3 (by decide)) (hvc.inState 3 (by decide))
  obtain ⟨y4, hy4p, hy4b⟩ := hrT (h.normal F) (h.inside F) (hp4 ▸ hvc.placed 4 (by decide)) (hvc.inState 4 (by decide))
  obtain ⟨y5, hy5p, hy5b⟩ := hrT (h.normal G) (h.inside G) (hp4 ▸ hvc.placed 5 (by decide)) (hvc.inState 5 (by decide))
  obtain ⟨y6, hy6p, hy6b⟩ := hrB (h.normal B) (h.inside B) (hp5 ▸ hvc.placed 6 (by decide)) (hvc.inState 6 (by decide))
  obtain ⟨y, e0, e1, e2, e3, e4, e5, e6⟩ := mk_idxVec y0 y1 y2 y3 y4 y5 y6
  refine ⟨y, hvc.apart, ?_, ?_, fun hc => by cases hc⟩
  · intro v hv
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [cfgToVec, idxToShape, varShape, hn0, e0] using hy0p
    · simpa [cfgToVec, idxToShape, varShape, hn1, e1] using hy1p
    · simpa [cfgToVec, idxToShape, varShape, hn2, e2] using hy2p
    · simpa [cfgToVec, idxToShape, varShape, hn3, e3] using hy3p
    · simpa [cfgToVec, idxToShape, varShape, hn4, e4] using hy4p
    · simpa [cfgToVec, idxToShape, varShape, hn4, e5] using hy5p
    · simpa [cfgToVec, idxToShape, varShape, hn5, e6] using hy6p
  · intro v hv
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [State7.get, e0, ← eqA] using hy0b
    · simpa [State7.get, e1, ← eqE] using hy1b
    · simpa [State7.get, e2, ← eqD] using hy2b
    · simpa [State7.get, e3, ← eqC] using hy3b
    · simpa [State7.get, e4, ← eqT] using hy4b
    · simpa [State7.get, e5, ← eqT] using hy5b
    · simpa [State7.get, e6, ← eqB] using hy6b

theorem near_of_witnesses {P : Config} {two : Bool}
    (w : (∃ xA, Cell (P A) xA ∧ tight (goalA two) xA = true) ∧
         (∃ xE, Cell (P E) xE ∧ near goalE 500000 1000000 xE = true) ∧
         (∃ xD, Cell (P D) xD ∧ tight goalD xD = true) ∧
         (∃ xC, Cell (P C) xC ∧ tight (goalC two) xC = true) ∧
         (∃ xF, Cell (P F) xF ∧ tight goalF xF = true) ∧
         (∃ xG, Cell (P G) xG ∧ tight (goalG two) xG = true) ∧
         (∃ xB, Cell (P B) xB ∧ near goalB 3000000 625 xB = true)) :
    Near P two := by
  obtain ⟨⟨xA, pA, hA⟩, ⟨xE, pE, hE⟩, ⟨xD, pD, hD⟩, ⟨xC, pC, hC⟩, ⟨xF, pF, hF⟩, ⟨xG, pG, hG⟩, ⟨xB, pB, hB⟩⟩ := w
  intro i
  cases i
  · convert near_sound pA (by decide) hA using 1 <;> norm_num [target]
  · convert near_sound pB (by decide) hB using 1 <;> norm_num [target]
  · convert near_sound pC (by decide) hC using 1 <;> norm_num [target]
  · convert near_sound pD (by decide) hD using 1 <;> norm_num [target]
  · convert near_sound pE (by decide) hE using 1 <;> norm_num [target]
  · convert near_sound pF (by decide) hF using 1 <;> norm_num [target]
  · convert near_sound pG (by decide) hG using 1 <;> norm_num [target]


end Seven
end

namespace Seven.Pilot
theorem blRead {t : T16 Nat} {xs : List Col} (h : checkBLTree t xs 0 = true)
    (i : Nat) (hi : i < xs.length) : t.get i = xs[i].base * 64 + xs[i].len := by
  simpa using checkBLTree_eq h i hi
end Seven.Pilot
