import Problem3

namespace GridWalk
open Action

def ShortWin : Prop :=
  ∃ s : List Action, 0 < evaluate s ∧ evaluate s ≤ 34

/-- A tick is an optional legal injection followed by one paid action. -/
def Tick (s t : State) : Prop :=
  ∃ u a, (s = u ∨ step s E = some u) ∧ a ≠ E ∧ step u a = some t

inductive WinWithin : State → Nat → Prop where
  | done {s b} (h : s.unhit = []) : WinWithin s b
  | next {s t b} (edge : Tick s t) (rest : WinWithin t b) : WinWithin s (b+1)

theorem inject_facts {s t : State} (h : step s E = some t) :
    s.unhit = t.unhit ∧ step t E = none := by
  rw [step] at h
  split at h
  · cases h
    simp [step]
  · contradiction

theorem WinWithin.inject {s t : State} {n : Nat} (edge : step s E = some t)
    (win : WinWithin t n) : WinWithin s n := by
  obtain ⟨same, occupied⟩ := inject_facts edge
  cases win with
  | done h => exact .done (same.trans h)
  | next tick rest =>
    obtain ⟨u, a, hu, ha, ht⟩ := tick
    rcases hu with rfl | h
    · exact .next ⟨_, a, .inr edge, ha, ht⟩ rest
    · rw [occupied] at h
      contradiction

theorem run_to_win {actions : List Action} {s : State} {cost limit : Nat}
    (win : 0 < run s cost actions) (bound : run s cost actions ≤ limit) :
    cost ≤ limit ∧ WinWithin s (limit - cost) := by
  induction actions generalizing s cost with
  | nil =>
    by_cases h : s.unhit = []
    · exact ⟨by simpa [run, h] using bound, .done h⟩
    · simp [run, h] at win
  | cons a actions ih =>
    by_cases h : s.unhit = []
    · exact ⟨by simpa [run, h] using bound, .done h⟩
    cases e : step s a with
    | none => simp [run, h, e] at win
    | some t =>
      by_cases ha : a = E
      · subst a
        simp [run, h, e] at win bound
        obtain ⟨b,w⟩ := ih win bound
        exact ⟨b, WinWithin.inject e w⟩
      · simp [run, h, e, ha] at win bound
        obtain ⟨b,w⟩ := ih win bound
        refine ⟨by omega, ?_⟩
        rw [show limit - cost = limit - (cost + 1) + 1 by omega]
        exact .next ⟨s, a, .inl rfl, ha, e⟩ w

theorem short_to_win (h : ShortWin) : WinWithin {} 34 := by
  obtain ⟨s,hp,hb⟩ := h
  exact (run_to_win hp hb).2

theorem optimal_of_no_short (no : ¬ShortWin) :
    ∀ s : List Action, 0 < evaluate s → steps ≤ evaluate s := by
  intro s hp
  exact Nat.lt_of_not_ge (fun h => no ⟨s,hp,h⟩)

#print axioms short_to_win
#print axioms optimal_of_no_short
end GridWalk
