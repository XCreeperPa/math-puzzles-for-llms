import Sound
import Mathlib.Tactic.IntervalCases
import Test3
import Test4
import Test5
import Test6
import Test7
import Test8
import Test9
import Test10
import Test11
import Test12
import Test13
import Test14
import Test15
import Test16
import Test17
import Test18
import Test19
import Test20
import Test21
import Test22
import Test23
import Test24
import Test25
import Test26
import Test27
import Test28
import Test29
import Test30
import Test31
import Test32
import Test33
import Test34
import Test35
import Test36
import Test37
import Test38
import Test39
import Test40
import Test41
import Test42

/-! Construct the small cases directly from the kernel-checked certificates. -/
namespace Staircase
open Cert

def smallOps : ℕ → List Op
  | 3 => ops3
  | 4 => ops4
  | 5 => ops5
  | 6 => ops6
  | 7 => ops7
  | 8 => ops8
  | 9 => ops9
  | 10 => ops10
  | 11 => ops11
  | 12 => ops12
  | 13 => ops13
  | 14 => ops14
  | 15 => ops15
  | 16 => ops16
  | 17 => ops17
  | 18 => ops18
  | 19 => ops19
  | 20 => ops20
  | 21 => ops21
  | 22 => ops22
  | 23 => ops23
  | 24 => ops24
  | 25 => ops25
  | 26 => ops26
  | 27 => ops27
  | 28 => ops28
  | 29 => ops29
  | 30 => ops30
  | 31 => ops31
  | 32 => ops32
  | 33 => ops33
  | 34 => ops34
  | 35 => ops35
  | 36 => ops36
  | 37 => ops37
  | 38 => ops38
  | 39 => ops39
  | 40 => ops40
  | 41 => ops41
  | 42 => ops42
  | _ => []

noncomputable def solveSmall (n : ℕ) : List (Move n) :=
  decode n (smallOps n)

theorem smallChecked (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 42) :
    ∃ cost, check n cost (smallOps n) = true := by
  interval_cases n
  · exact ⟨_, checked3⟩
  · exact ⟨_, checked4⟩
  · exact ⟨_, checked5⟩
  · exact ⟨_, checked6⟩
  · exact ⟨_, checked7⟩
  · exact ⟨_, checked8⟩
  · exact ⟨_, checked9⟩
  · exact ⟨_, checked10⟩
  · exact ⟨_, checked11⟩
  · exact ⟨_, checked12⟩
  · exact ⟨_, checked13⟩
  · exact ⟨_, checked14⟩
  · exact ⟨_, checked15⟩
  · exact ⟨_, checked16⟩
  · exact ⟨_, checked17⟩
  · exact ⟨_, checked18⟩
  · exact ⟨_, checked19⟩
  · exact ⟨_, checked20⟩
  · exact ⟨_, checked21⟩
  · exact ⟨_, checked22⟩
  · exact ⟨_, checked23⟩
  · exact ⟨_, checked24⟩
  · exact ⟨_, checked25⟩
  · exact ⟨_, checked26⟩
  · exact ⟨_, checked27⟩
  · exact ⟨_, checked28⟩
  · exact ⟨_, checked29⟩
  · exact ⟨_, checked30⟩
  · exact ⟨_, checked31⟩
  · exact ⟨_, checked32⟩
  · exact ⟨_, checked33⟩
  · exact ⟨_, checked34⟩
  · exact ⟨_, checked35⟩
  · exact ⟨_, checked36⟩
  · exact ⟨_, checked37⟩
  · exact ⟨_, checked38⟩
  · exact ⟨_, checked39⟩
  · exact ⟨_, checked40⟩
  · exact ⟨_, checked41⟩
  · exact ⟨_, checked42⟩

theorem small (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 42) :
    IsSolution n (solveSmall n) ∧ (solveSmall n).length ≤ 69*n := by
  obtain ⟨_,h⟩ := smallChecked n lo hi
  obtain ⟨hs,he,hb⟩ := check_sound h
  exact ⟨hs,he.trans_le hb⟩

#print axioms small

end Staircase
