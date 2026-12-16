import Large
import Small

/-! # 阶梯矩形移出问题：基础与进阶 -/
namespace Staircase

noncomputable def solve (n : ℕ) : List (Move n) :=
  if h : 43 ≤ n then Classical.choose (large n h) else solveSmall n

theorem solve_spec (n : ℕ) (hn : 3 ≤ n) :
    IsSolution n (solve n) ∧ (solve n).length ≤ 69*n := by
  unfold solve
  split
  · rename_i h
    obtain ⟨hs,hk⟩ := Classical.choose_spec (large n h)
    exact ⟨hs,hk.trans (by omega)⟩
  · exact small n hn (by omega)

theorem problem2_advanced : Advanced :=
  ⟨solve,69,solve_spec⟩

theorem problem2_basic : Basic :=
  fun n hn => ⟨solve n,(solve_spec n hn).1⟩

#print axioms problem2_advanced
#print axioms problem2_basic

end Staircase
