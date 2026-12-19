import Certified
import EastVerified
import ExactVerified
import ExactSound

namespace GridWalk
open Compact Shadow Distance Ledger

theorem eastClosed : Excludes EastBook EastCount Witness :=
  east_sound allEast Witness Witness.zero Witness.next (Witness.room certified)

-- The root records are checked against complete states, including the
-- particle lists, marks, task masks and remaining budgets.
theorem upper27 : Closed 52 23 27 := by
  have root : matchRow EastBook EastCount 27 0 (blank 52 23) = true := by decide +kernel
  intro b le
  exact reject_ref (W := fun r => Witness r b)
    (fun i hi h => eastClosed i hi b (Nat.le_trans le h)) root

theorem lower26 : Closed 44 15 26 := by
  have root : matchRow EastBook EastCount 26 1 (blank 44 15) = true := by decide +kernel
  intro b le
  exact reject_ref (W := fun r => Witness r b)
    (fun i hi h => eastClosed i hi b (Nat.le_trans le h)) root

theorem initial34 : ¬ Wins start 34 := by
  have root : matchRow ExactBook ExactCount 34 0 ⟨31,start⟩ = true := by decide +kernel
  have safe : Excludes ExactBook ExactCount ExactWin :=
    exact_sound certified upper27 lower26 eastClosed allExact
  intro win
  exact reject_ref (W := fun r => ExactWin r 34)
    (fun i hi h => safe i hi 34 h) root ⟨regular_start,fun h => (h rfl).elim,win⟩

theorem noShortWin : ¬ ShortWin := fun h => initial34 (short_to_compact h)

theorem problem3_advanced :
    ∀ s : List Action, 0 < evaluate s → steps ≤ evaluate s :=
  optimal_of_no_short noShortWin

#print axioms problem3_basic
#print axioms problem3_advanced
end GridWalk
