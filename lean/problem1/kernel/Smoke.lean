import L3Proof
import L3Link
open Seven
theorem tested : ∀ P, Good P → L2.stage.leave P → L3.stage.leave P :=
  fun P h h2 => L3.retained P h (L3.forward P h h2)
#print axioms tested
#print axioms Seven.terminal
#print axioms Seven.initialStage
