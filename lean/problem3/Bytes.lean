/-! Fixed-width fields for the search states and certificate tables. -/
namespace GridWalk
namespace Packed

def get (s i : Nat) := (s >>> (8*i)) &&& 255
def put (s i v : Nat) := s ^^^ ((get s i ^^^ v) <<< (8*i))

theorem bit (s i j : Nat) : (get s i).testBit j =
    (s.testBit (8*i+j) && decide (j < 8)) := by
  change ((s >>> (8*i)) &&& (2^8-1)).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]

theorem lt (s i : Nat) : get s i < 256 := by
  change (s >>> (8*i)) &&& (2^8-1) < 2^8
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

@[simp] theorem get_zero (i : Nat) : get 0 i = 0 := by simp [get]

theorem high {x i : Nat} (hx : x < 256) (hi : 8 ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

theorem get_put (s i v j : Nat) (hv : v < 256) :
    get (put s i v) j = if j = i then v else get s j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < 8
  · rw [bit]
    simp only [put, Nat.testBit_xor, Nat.testBit_shiftLeft, bit, decide_eq_true h, Bool.and_true]
    split
    next he =>
      subst j
      simp [h]
    next he =>
      rw [bit]
      by_cases lt : j < i
      · simp [show ¬8*j+k ≥ 8*i by omega, h]
      · have large : 8 ≤ 8*j+k-8*i := by omega
        simp [high hv large, show ¬8*j+k-8*i < 8 by omega, h]
  · rw [bit]
    split
    · simp [h, high hv (by omega : 8 ≤ k)]
    · simp [bit, h]

end Packed
end GridWalk
