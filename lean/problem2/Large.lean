import Prepare
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

variable {m q : ℕ}

def parked (n : ℕ) : Plan := fun i => ((n:ℝ)-2-i,n)

theorem parkedFrame (sz : Sizes n m q) : Frame n m (parked n) (π/2) := by
  have hh := sz.bounds
  constructor
  · exact ⟨by positivity,le_rfl⟩
  · intro i hi
    have h := castStep hi
    have hp := Nat.cast_nonneg (α:=ℝ) i
    simp only [Bound,parked,len,cos_pi_div_two,sin_pi_div_two,mul_one,mul_zero]
    exact ⟨by linarith,by linarith,by linarith [le_max_left (1:ℝ) (i:ℝ)],le_rfl⟩
  · intro i j he _
    simp only [proj,ax,parked,cos_pi_div_two,sin_pi_div_two,mul_one,mul_zero]
    linarith [castStep he]

theorem finishAll (sz : Sizes n m q) :
    Route n (4*n) (line n m (grid₄ n) (π/2)) (fun _ => void) := by
  have f : Frame n m (grid₄ n) (π/2) := by
    apply gridFrame sz ⟨by positivity,le_rfl⟩ (le_of_eq cos_pi_div_two)
    all_goals norm_num
  have g := parkedFrame sz
  rw [show 4*n = 2*n+2*n by omega]
  refine (reorder sz f g).join (ascend ?_)
  intro i _
  by_cases hi : i < m
  · have hh := sz.bounds
    have h := castStep hi
    have hp := Nat.cast_nonneg (α:=ℝ) i
    let W := Free n (fun _ => void) (line n m (parked n) (π/2)) i
    have clear (x y : ℝ) (hx : (n:ℝ)-2-i < x) : W x y := by
      intro j _
      refine ⟨fun _ h => h,?_⟩
      intro hij hbar
      by_cases hj : j < m
      · simp [line,hj,parked,vert,block,lim] at hbar
        linarith [castStep hij]
      · simp [line,hj,void] at hbar
    let L := len n i
    let Y := (n:ℝ)-L
    have hY : 0 ≤ Y := by unfold Y L len; linarith [le_max_left (1:ℝ) (i:ℝ)]
    have hy : Y+L = n := by unfold Y; ring
    have first : Job n W 1 (block 1 L (n-2-i) Y) (block 1 L (n-2) Y) := by
      apply rectMove sz.hn
      intro x y hx hx' hy1 hy2
      have he : (n:ℝ)-2-i ≤ n-2 := by linarith
      simp only [min_eq_left he,max_eq_right he,min_self,max_self] at hx hx' hy1 hy2
      exact ⟨⟨by linarith,by linarith,by linarith,.inl (by linarith)⟩,clear x y hx⟩
    have last : Job n W 1 (block 1 L (n-2) Y) void := by
      apply exitMove sz.hn (by linarith) hy.le
      intro x y hx _ _
      exact clear x y (by linarith)
    rw [show line n m (parked n) (π/2) i = block 1 L (n-2-i) Y by
      simp [line,hi,parked,vert,Y,L]]
    exact first.join last
  · rw [show line n m (parked n) (π/2) i = void by simp [line,hi]]
    exact idle

theorem solution (sz : Sizes n m q) :
    ∃ s, IsSolution n s ∧ s.length ≤ 26*n := by
  have route := ((shortPhase sz).join (longPhase sz)).join (finishAll sz)
  obtain ⟨Q,k,ms,hk,path,_,empty⟩ :=
    route (initialPlacement n) (Cert.startValid sz.hn) (startConfig sz)
  have fin : IsFinished Q := by
    intro i
    exact Set.eq_empty_iff_forall_notMem.mpr (fun p hp => empty i false p hp)
  obtain ⟨sol,e⟩ := path.finish (s:=[]) fin
  rw [List.append_nil] at sol
  exact ⟨ms,sol,by omega⟩

end
end Large

namespace Staircase

theorem large (n : ℕ) (hn : 43 ≤ n) :
    ∃ s, IsSolution n s ∧ s.length ≤ 26*n := by
  let q := (n-2)/2
  let m := n-q
  have sizes : Large.Sizes n m q := by
    unfold m q
    constructor <;> omega
  exact Large.solution sizes

#print axioms large
end Staircase
