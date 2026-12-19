import ExactCheck
namespace GridWalk
open Compact Gates Distance Shadow Ledger

theorem tally_le (p : Nat → Bool) (xs : List Nat) : tally p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [tally,List.length_cons]
    cases p x <;> simp <;> omega

theorem tally_append (p : Nat → Bool) (xs ys : List Nat) :
    tally p (xs++ys) = tally p xs + tally p ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp [tally,ih,Nat.add_assoc]

theorem tally_perm (p : Nat → Bool) {xs ys : List Nat} (h : xs.Perm ys) :
    tally p xs = tally p ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [tally,ih]
  | swap x y zs => simp only [tally]; omega
  | trans _ _ ih jk => exact ih.trans jk

namespace Trap

def credit (a : Nat) := (Packed.get a 34 != 0).toNat
def stuck (a : Nat) := Packed.get a 24 = 0 ∨ Packed.get a 24 = 34
def Active (m : Nat) (s : Position) := m &&& 32 ≠ 0 → trapped s = true

theorem spec (s : Position) : trapped s = true ↔
    nearStart s.v = false ∧ stuck s.m ∧ credit s.m < s.rem + tally nearStart s.ps := by
  simp [trapped,stuck,credit,and_assoc]

theorem pre_trap {s t : Position} (h : trapped s = true) (ht : t ∈ pre s) :
    trapped t = true := by
  rw [spec] at h ⊢
  unfold pre at ht
  split at ht
  next e =>
    simp at ht e
    rcases ht with rfl|rfl
    · exact h
    · refine ⟨h.1,h.2.1,?_⟩
      simp only [tally_append,show tally nearStart [24] = 1 from rfl]
      omega
  · rwa [List.mem_singleton.mp ht]

theorem same_source (a p : Nat) : Packed.get (consume a p) 24 = Packed.get a 24 := by
  rw [consume_get]
  split
  next e => have := e.1; subst p; exact False.elim (Bool.false_ne_true e.2)
  · rfl

theorem flow {a p : Nat} {gs : List Nat} (hs : stuck a) (hg : gs ⊆ [101,104,106]) :
    (nearStart p).toNat + credit (consume a p) ≤
      tally nearStart (liveSlot gs (dest a p)) + credit a := by
  have ns : 24 ∉ gs := fun h => (by decide : 24 ∉ [101,104,106]) (hg h)
  have nf : 34 ∉ gs := fun h => (by decide : 34 ∉ [101,104,106]) (hg h)
  by_cases hp : p = 34
  · subst p
    have e : credit (consume a 34) = 0 := by
      simp [credit,consume_get,show isErasable (point 34) = true from rfl]
    rw [e,show nearStart 34 = true from rfl]
    by_cases h : Packed.get a 34 = 0
    · simp [credit,h,dest,liveSlot,nf,nearStart,tally]
    · simp [credit,show (Packed.get a 34 != 0) = true from bne_iff_ne.mpr h]
  have he : credit (consume a p) = credit a := by simp [credit,consume_get,Ne.symm hp]
  rw [he]
  by_cases h : p = 24
  · subst p
    rcases hs with hs|hs <;> simp [dest,hs,liveSlot,ns,nf,tally,nearStart]
  · simp [nearStart,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr hp]

theorem flow_all {s : Position} (hs : stuck s.m) (hg : s.goals ⊆ [101,104,106])
    (xs : List Nat) :
    stuck (readAll s xs).m ∧ tally nearStart xs + credit (readAll s xs).m ≤
      tally nearStart (readAll s xs).ps + credit s.m := by
  induction xs generalizing s with
  | nil => exact ⟨hs,Nat.le_refl _⟩
  | cons p xs ih =>
    have h : stuck (consumed s p).m := by
      simp only [stuck,consumed,same_source]; exact hs
    obtain ⟨a,b⟩ := ih (s := consumed s p) h (fun _ e => hg (List.mem_of_mem_erase e))
    rw [read_cons]
    refine ⟨a,?_⟩
    simp only [prepend,tally_append,tally]
    have f := flow (p := p) hs hg
    rw [show (consumed s p).m = consume s.m p from rfl] at b
    omega

theorem read_trap {s : Position} (h : trapped s = true) (hg : s.goals ⊆ [101,104,106]) :
    trapped (readAll s s.ps) = true := by
  rw [spec] at h ⊢
  have e := flow_all (s := s) h.2.1 hg s.ps
  rw [read_v,read_rem]
  exact ⟨h.1,e.1,by omega⟩

theorem nonempty {s : Position} {m : Nat} (h : trapped s = true) (hs : Regular m s) :
    s.goals ≠ [] := by
  intro he
  have a := hs.size
  rw [he,List.length_nil] at a
  have b := tally_le nearStart s.ps
  have c := (spec s).mp h
  omega

theorem write_trap {s : Position} {w : Nat} (h : trapped s = true)
    (hw : nearStart w = false) (hl : w < 256) : trapped (write s w) = true := by
  unfold write
  split
  · exact h
  rw [spec] at h ⊢
  have ne := h.1
  simp [nearStart] at ne
  refine ⟨hw,?_,?_⟩
  · simp only [stuck,Packed.get_put _ _ _ _ hl,Ne.symm ne.1,↓reduceIte]
    exact h.2.1
  · simp only [credit,Packed.get_put _ _ _ _ hl,Ne.symm ne.2,↓reduceIte]
    exact h.2.2

theorem active_after {m v w : Nat} (h : after m v (zone w) &&& 32 ≠ 0) :
    m &&& 32 ≠ 0 ∧ nearStart w = false := by
  constructor
  · exact fun e => h ((show avoid m 32 from e).sub _)
  · have aux : zone w ≠ 5 := by
      intro hp
      apply h
      rw [hp,after,Nat.and_assoc]
      suffices (63 ^^^ cleared v 5) &&& 32 = 0 by rw [this,Nat.and_zero]
      have hg : gate v = 0 ∨ gate v = 1 ∨ gate v = 2 := by
        unfold gate; split <;> first | exact .inr (.inl rfl) | split <;> decide
      rcases hg with e|e|e <;> cases ev : side v <;>
        simp only [cleared,opens,ev,e,Bool.false_eq_true,↓reduceIte] <;> rfl
    cases he : nearStart w
    · rfl
    · simp [nearStart] at he
      rcases he with rfl|rfl
      · exact (aux rfl).elim
      · exact (aux rfl).elim

theorem Active.next {s t : Position} {m : Nat} (a : Active m s) (reg : Regular m s)
    (ht : t ∈ succ s) : Active (after m (zone s.v) (zone t.v)) t := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  obtain ⟨r,v⟩ := reg.pre hu
  have ev : (tickTo u w).v = w :=
    (r.read.write (w := w) (by rwa [read_v,v])).2
  intro h
  rw [ev] at h
  obtain ⟨hc,off⟩ := active_after h
  have := legal_lt (List.mem_filter.mp hw).2
  exact write_trap (read_trap (pre_trap (a hc) hu) r.goals.1) off (by omega)

theorem avoid32 {m k : Nat} (a : avoid m k) (b : 32 &&& k = 0) : avoid (m ||| 32) k := by
  unfold avoid at *
  rw [Nat.and_or_distrib_right,a,b];rfl

theorem high_goal (p : Nat) : 32 &&& goal p = 0 := by
  unfold goal; split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem high_gate (p : Nat) : 32 &&& (8*gate p) = 0 := by
  unfold gate; split <;> first | rfl | split <;> rfl

theorem boost {m : Nat} {s : Position} (h : Regular m s) (a : Active m s) :
    Regular (strengthen m s) s ∧ Active (strengthen m s) s := by
  unfold strengthen
  split
  next ht =>
    refine ⟨⟨Nat.or_lt_two_pow (n := 6) h.small (by decide),h.vertex,?_,?_,
      h.slots,h.size,h.distinct⟩,fun _ => ht⟩
    · intro i hi hn
      obtain ⟨e,b,c⟩ := h.marks i hi hn
      refine ⟨e,avoid32 b (high_goal _),avoid32 c ?_⟩
      unfold opens
      split
      · exact high_gate _
      · split
        · exact high_gate _
        · rfl
    · exact ⟨h.goals.1, fun i hi hn => avoid32 (h.goals.2 i hi hn) (high_goal i)⟩
  · exact ⟨h,a⟩

end Trap

def Witness (r : East) (b : Nat) : Prop :=
  ∃ s : Position, Represents s r ∧ Regular r.task s ∧ Trap.Active r.task s ∧ Wins s b

theorem Witness.zero (r : East) (h : Witness r 0) : r.pos.goals = [] := by
  obtain ⟨s,hr,_,_,hw⟩ := h
  cases hw with
  | done h => exact hr.goals.symm.trans h

theorem Witness.next (r : East) (b : Nat) (h : Witness r (b+1)) (live : r.pos.goals ≠ []) :
    ∃ q ∈ eastSucc r, Witness q b := by
  obtain ⟨s,hr,reg,a,hw⟩ := h
  cases hw with
  | done h => exact (live (hr.goals.symm.trans h)).elim
  | @next _ t _ step win =>
    obtain ⟨q,hq,rep,reg'⟩ := hr.next reg step
    have hm : q.task = after r.task (zone s.v) (zone t.v) := by
      obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hq
      obtain ⟨w,_,he⟩ := List.mem_map.mp hz
      have hv := rep.guide
      rw [← he] at hv ⊢
      rw [hr.guide,hv]
      rfl
    exact ⟨q,hq,t,rep,reg',hm.symm ▸ a.next reg step,win⟩

#print axioms Witness.next
end GridWalk
