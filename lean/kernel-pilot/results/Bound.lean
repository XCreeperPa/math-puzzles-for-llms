import Sound
namespace Seven.Pilot
def intervalMask (e : Hit) : Nat :=
  if e.lo ≤ e.hi ∧ 32 ≤ e.dst.base + e.lo then
    ((1 <<< (e.hi+1-e.lo))-1) <<< (e.dst.base+e.lo-32)
  else 0

theorem get_range (e : Hit) (t u : Nat)
    (h : (intervalMask e <<< t).testBit (e.dst.base + u) = true) :
    e.lo + t ≤ u + 32 ∧ u + 32 ≤ e.hi + t := by
  unfold intervalMask at h
  split at h
  · rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · simp at h

def Valid (s : Nat) (parts : List (List Block)) : Prop :=
  ∀ bs ∈ parts, ∀ b ∈ bs, ∀ e ∈ b.hits,
    ColKillConvex .t .t s e.src [e.dst] (intervalMask e)

theorem lift (s : Nat) (parts : List (List Block))
    (ok : ∀ bs ∈ parts, Safe .t .t s bs) : Valid s parts := by
  intro bs hbs b hb e he lo hi hle hib c hc u hu bits t h1 h2 p q hp hq
  obtain rfl := List.mem_singleton.mp hc
  rw [Nat.testBit_and,Bool.and_eq_true] at bits
  have ha := get_range e lo u bits.1
  have hz := get_range e hi u bits.2
  exact ok bs hbs b hb e he t u (by omega) (by omega) p q hp hq

theorem consSafe {s : Nat} {a : List Block} {as : List (List Block)}
    (ha : every (go .t .t s) a = true) (hs : ∀ b ∈ as, Safe .t .t s b) :
    ∀ b ∈ a :: as, Safe .t .t s b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|h
  · exact sound ha
  · exact hs b h
theorem nilSafe (s : Nat) : ∀ b ∈ ([] : List (List Block)), Safe .t .t s b := by simp
#print axioms lift
end Seven.Pilot
