import Glue
noncomputable section
namespace Seven
open ShapeId

def colVec (a e d c t b : List Col) : Nat → List Col
  | 0 => a
  | 1 => e
  | 2 => d
  | 3 => c
  | 4 => t
  | _ => b

structure Layer where
  step : Nat
  cv : Nat → List Col
  all : State7
  kept : State7

def Layer.enter (l : Layer) (P : Config) : Prop :=
  ∃ x, ValidConfig7 l.step l.cv false l.all (cfgToVec P) x

def Layer.leave (l : Layer) (P : Config) : Prop :=
  ∃ x, ValidConfig7 l.step l.cv false l.kept (cfgToVec P) x

def Reached (l : Layer) : Prop := ∀ P, Good P → l.enter P

theorem advance {l r : Layer} (h : Reached l)
    (keep : ∀ P, Good P → l.enter P → l.leave P)
    (refine : ∀ P, Good P → l.leave P → r.enter P) : Reached r :=
  fun P g => refine P g (keep P g (h P g))

theorem initialStage {P : Config} (h : Good P) {step : Nat} (hpos : 0 < step)
    {gsA gsE gsD gsC gsT gsB : List ArcGroup}
    {allA allE allD allC allT allB : Nat}
    (initA : Pilot.firstCover .a step gsA = true)
    (initE : Pilot.firstCover .e step gsE = true)
    (initD : Pilot.firstCover .d step gsD = true)
    (initC : Pilot.firstCover .c step gsC = true)
    (initT : Pilot.firstCover .t step gsT = true)
    (initB : Pilot.firstCover .b step gsB = true)
    (allEqA : Nat.beq (allBitsCols (allCols gsA) 0) allA = true)
    (allEqE : Nat.beq (allBitsCols (allCols gsE) 0) allE = true)
    (allEqD : Nat.beq (allBitsCols (allCols gsD) 0) allD = true)
    (allEqC : Nat.beq (allBitsCols (allCols gsC) 0) allC = true)
    (allEqT : Nat.beq (allBitsCols (allCols gsT) 0) allT = true)
    (allEqB : Nat.beq (allBitsCols (allCols gsB) 0) allB = true)
    : ∃ x, ValidConfig7 step (colVec (allCols gsA) (allCols gsE) (allCols gsD)
        (allCols gsC) (allCols gsT) (allCols gsB)) false
      ⟨allA, allE, allD, allC, allT, allT, allB⟩ (cfgToVec P) x := by
    have eqA : allBitsCols (allCols gsA) 0 = allA := Nat.eq_of_beq_eq_true allEqA
    have eqE : allBitsCols (allCols gsE) 0 = allE := Nat.eq_of_beq_eq_true allEqE
    have eqD : allBitsCols (allCols gsD) 0 = allD := Nat.eq_of_beq_eq_true allEqD
    have eqC : allBitsCols (allCols gsC) 0 = allC := Nat.eq_of_beq_eq_true allEqC
    have eqT : allBitsCols (allCols gsT) 0 = allT := Nat.eq_of_beq_eq_true allEqT
    have eqB : allBitsCols (allCols gsB) 0 = allB := Nat.eq_of_beq_eq_true allEqB
    obtain ⟨x0, hx0p, hx0b⟩ := Pilot.firstCover_sound hpos initA (h.normal A) (h.inside A)
    obtain ⟨x1, hx1p, hx1b⟩ := Pilot.firstCover_sound hpos initE (h.normal E) (h.inside E)
    obtain ⟨x2, hx2p, hx2b⟩ := Pilot.firstCover_sound hpos initD (h.normal D) (h.inside D)
    obtain ⟨x3, hx3p, hx3b⟩ := Pilot.firstCover_sound hpos initC (h.normal C) (h.inside C)
    obtain ⟨x4, hx4p, hx4b⟩ := Pilot.firstCover_sound hpos initT (h.normal F) (h.inside F)
    obtain ⟨x5, hx5p, hx5b⟩ := Pilot.firstCover_sound hpos initT (h.normal G) (h.inside G)
    obtain ⟨x6, hx6p, hx6b⟩ := Pilot.firstCover_sound hpos initB (h.normal B) (h.inside B)
    obtain ⟨x, e0, e1, e2, e3, e4, e5, e6⟩ := mk_idxVec x0 x1 x2 x3 x4 x5 x6
    refine ⟨x, good_apart_vec h, ?_, ?_, fun hc => by cases hc⟩
    · intro v hv
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [cfgToVec, idxToShape, varShape, colVec, e0] using hx0p
      · simpa [cfgToVec, idxToShape, varShape, colVec, e1] using hx1p
      · simpa [cfgToVec, idxToShape, varShape, colVec, e2] using hx2p
      · simpa [cfgToVec, idxToShape, varShape, colVec, e3] using hx3p
      · simpa [cfgToVec, idxToShape, varShape, colVec, e4] using hx4p
      · simpa [cfgToVec, idxToShape, varShape, colVec, e5] using hx5p
      · simpa [cfgToVec, idxToShape, varShape, colVec, e6] using hx6p
    · intro v hv
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [State7.get, e0, ← eqA] using hx0b
      · simpa [State7.get, e1, ← eqE] using hx1b
      · simpa [State7.get, e2, ← eqD] using hx2b
      · simpa [State7.get, e3, ← eqC] using hx3b
      · simpa [State7.get, e4, ← eqT] using hx4b
      · simpa [State7.get, e5, ← eqT] using hx5b
      · simpa [State7.get, e6, ← eqB] using hx6b

theorem terminal {P : Config} {x : Nat → Nat} {step : Nat}
    {colsA colsE colsD colsC colsT colsB : List Col}
    {keepA keepE keepD keepC keepT keepB keepF keepG deadF deadG : Nat}
    {m03 m04 : T16 Nat}
    (partF : Nat.beq (Nat.lor keepF deadF) keepT = true)
    (partG : Nat.beq (Nat.lor keepG deadG) keepT = true)
    (refute_F : ∀ Q y, ValidConfig7 step (colVec colsA colsE colsD colsC colsT colsB) true
      ⟨keepA, keepE, keepD, keepC, deadF, keepT, keepB⟩ Q y → False)
    (refute_G : ∀ Q y, ValidConfig7 step (colVec colsA colsE colsD colsC colsT colsB) true
      ⟨keepA, keepE, keepD, keepC, keepF, deadG, keepB⟩ Q y → False)
    (finalNearOk : checkFinalNear step colsA colsE colsD colsC colsT colsB
      keepA keepE keepD keepC keepF keepG keepB m03 m04 = true)
    (killOk_0_3 : ∀ i (hi : i < colsA.length), ColKillConvex .a .c step colsA[i] colsC (m03.get i))
    (killOk_0_4 : ∀ i (hi : i < colsA.length), ColKillConvex .a .t step colsA[i] colsT (m04.get i))
    (hk : ValidConfig7 step (colVec colsA colsE colsD colsC colsT colsB) false
      ⟨keepA, keepE, keepD, keepC, keepT, keepT, keepB⟩ (cfgToVec P) x) :
    (∃ two, Near P two) ∨ (∃ two, Near (P ∘ swapFG) two) := by
  rcases cascade_FG_final partF partG refute_F refute_G hk with h1 | h2
  · obtain ⟨two,w⟩ := checkFinalNear_sound (P := (cfgToVec P)) (x := x) finalNearOk killOk_0_3 killOk_0_4
      (h1.placed 0 (by decide)) (h1.inState 0 (by decide))
      (h1.placed 1 (by decide)) (h1.inState 1 (by decide))
      (h1.placed 2 (by decide)) (h1.inState 2 (by decide))
      (h1.placed 3 (by decide)) (h1.inState 3 (by decide))
      (h1.placed 4 (by decide)) (h1.inState 4 (by decide))
      (h1.placed 5 (by decide)) (h1.inState 5 (by decide))
      (h1.placed 6 (by decide)) (h1.inState 6 (by decide))
      (h1.apart 0 (by decide) 3 (by decide) (by decide))
      (h1.apart 0 (by decide) 5 (by decide) (by decide))
    exact .inl ⟨two,near_of_witnesses (P := P) w⟩
  · obtain ⟨two,w⟩ := checkFinalNear_sound (P := (swap45 (cfgToVec P))) (x := (swap45 x)) finalNearOk killOk_0_3 killOk_0_4
      (h2.placed 0 (by decide)) (h2.inState 0 (by decide))
      (h2.placed 1 (by decide)) (h2.inState 1 (by decide))
      (h2.placed 2 (by decide)) (h2.inState 2 (by decide))
      (h2.placed 3 (by decide)) (h2.inState 3 (by decide))
      (h2.placed 4 (by decide)) (h2.inState 4 (by decide))
      (h2.placed 5 (by decide)) (h2.inState 5 (by decide))
      (h2.placed 6 (by decide)) (h2.inState 6 (by decide))
      (h2.apart 0 (by decide) 3 (by decide) (by decide))
      (h2.apart 0 (by decide) 5 (by decide) (by decide))
    exact .inr ⟨two,near_of_witnesses (P := P ∘ swapFG) w⟩

#print axioms initialStage
#print axioms terminal
#print axioms refine_step
#print axioms branchChunksOk_sound
end Seven
end

