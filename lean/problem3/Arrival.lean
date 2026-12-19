import Capacity
namespace GridWalk
open Compact Shadow Ledger Gates Distance

-- On the west side retain the real distances until the very first entry.
-- Neither gate is open yet and the visible board stays empty.
set_option maxHeartbeats 4000000 in
theorem west_test : upto 128 (fun v => !legal v || board v ||
    (adjacent v).all fun w =>
      taxi v 52 ≤ taxi w 52 + 1 && taxi v 44 ≤ taxi w 44 + 1 &&
      let m := after 31 (zone v) (zone w)
      ((!board w && m == 31) || (w == 52 && m == 23) || (w == 44 && m == 15))) = true := by
  decide +kernel

theorem west_edge {v w : Nat} (hv : legal v = true) (off : board v = false)
    (hw : w ∈ adjacent v) :
    taxi v 52 ≤ taxi w 52 + 1 ∧ taxi v 44 ≤ taxi w 44 + 1 ∧
    let m := after 31 (zone v) (zone w)
    (board w = false ∧ m = 31) ∨ (w = 52 ∧ m = 23) ∨ (w = 44 ∧ m = 15) := by
  have check := upto_elim west_test (legal_lt hv)
  simp only [hv,off,Bool.not_true,Bool.false_or] at check
  have h := List.all_eq_true.mp check w hw
  simpa only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
    decide_eq_true_eq,or_assoc,and_assoc] using h

theorem blank_step {s t : Position} {q : East}
    (off : board s.v = false) (h : q ∈ eastSucc (blank (zone s.v) 31))
    (rep : Represents t q) :
    q = blank (zone t.v) (after 31 (zone s.v) (zone t.v)) := by
  obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hm
  have eq : zone t.v = w := rep.guide
  rw [eq]
  have e : options (blank (zone s.v) 31) = [[]] := by
    simp [options,blank,Ticket]
  rw [e] at hz
  rw [List.mem_singleton.mp hz]
  have sidev : side (zone s.v) = true := by rw [side_zone,off];rfl
  simp only [finish,blank,update,sidev,Bool.true_or,↓reduceIte]
  rfl

def Closed (v m c : Nat) := ∀ b, b ≤ c → ¬ Witness (blank v m) b

theorem too_late (upper : Closed 52 23 27) (lower : Closed 44 15 26)
    {s : Position} {b : Nat} (reg : Regular 31 s) (rep : Represents s (blank (zone s.v) 31))
    (off : board s.v = false) (u : b ≤ taxi s.v 52 + 27) (l : b ≤ taxi s.v 44 + 26)
    (win : Wins s b) : False := by
  induction win with
  | @done s _ h =>
    have e : s.goals = [101,104,106] := rep.goals
    simp [e] at h
  | @next s t b edge rest ih =>
    obtain ⟨q,hq,rt,rg⟩ := rep.next reg edge
    have he := blank_step off hq rt
    rw [he] at rt rg
    have ta := west_edge reg.vertex off (reg.next edge).2
    obtain ⟨au,al,choice⟩ := ta
    rcases choice with ⟨f,e⟩|⟨f,e⟩|⟨f,e⟩
    · rw [e] at rt rg
      exact ih rg rt f (by omega) (by omega)
    · rw [e,f] at rt rg
      rw [f,show taxi 52 52 = 0 from rfl] at au
      exact upper b (by omega) ⟨t,rt,rg,fun h => (h rfl).elim,rest⟩
    · rw [e,f] at rt rg
      rw [f,show taxi 44 44 = 0 from rfl] at al
      exact lower b (by omega) ⟨t,rt,rg,fun h => (h rfl).elim,rest⟩

theorem late_sound (upper : Closed 52 23 27) (lower : Closed 44 15 26)
    {s : Position} {b c m : Nat} (reg : Regular m s) (win : Wins s b) (le : b ≤ c)
    (cut : late m c s = true) : False := by
  simp only [late,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at cut
  obtain ⟨⟨⟨⟨rfl,off⟩,u⟩,l⟩,h⟩ := cut
  have rep := represents_project reg
  rw [same_eq h] at rep
  exact too_late upper lower reg rep off (by omega) (by omega) win

#print axioms late_sound
end GridWalk
