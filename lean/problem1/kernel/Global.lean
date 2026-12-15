import L0Proof
import L1Proof
import L2Proof
import L3Proof
import L4Proof
import L5Proof
import L6Proof
import L7Proof
import L8Proof
import L9Proof
import L10Proof
import L1Link
import L2Link
import L3Link
import L4Link
import L5Link
import L6Link
import L7Link
import L8Link
import L9Link
import L10Link

namespace Seven
theorem global_cover {P : Config} (h : Good P) :
    (∃ two, Near P two) ∨ (∃ two, Near (P ∘ swapFG) two) := by
  have r0 := L0.seed
  have r1 := advance r0 L0.retained L1.forward
  have r2 := advance r1 L1.retained L2.forward
  have r3 := advance r2 L2.retained L3.forward
  have r4 := advance r3 L3.retained L4.forward
  have r5 := advance r4 L4.retained L5.forward
  have r6 := advance r5 L5.retained L6.forward
  have r7 := advance r6 L6.retained L7.forward
  have r8 := advance r7 L7.retained L8.forward
  have r9 := advance r8 L8.retained L9.forward
  have r10 := advance r9 L9.retained L10.forward
  exact L10.conclude (L10.retained P h (r10 P h))
#print axioms global_cover
end Seven
