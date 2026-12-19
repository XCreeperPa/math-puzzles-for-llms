import Shadow

namespace GridWalk.Shadow
open Compact Gates Distance

structure Reads (m : Nat) (s r : Position) : Prop where
  marks : MemView s.m r.m
  goals : s.goals = r.goals
  visible : (s.ps.filter (reserved m)).Perm (r.ps.filter (reserved m))

theorem Reads.perm {m : Nat} {s r r' : Position} (h : Reads m s r) (p : Similar r r') :
    Reads m s r' := by
  refine ⟨?_,h.goals.trans p.goals,h.visible.trans (p.ps.filter _)⟩
  rw [← p.m]
  exact h.marks

theorem Reads.prepend {m : Nat} {s r : Position} (h : Reads m s r) (l : List Nat) :
    Reads m (Compact.prepend l s) (Compact.prepend l r) := by
  refine ⟨h.marks,h.goals,?_⟩
  simp only [Compact.prepend,List.filter_append]
  exact h.visible.append_left _

def Offered (m b : Nat) (l : List Nat) : Prop :=
  l.Nodup ∧ ∀ i ∈ l, Ticket m b i = true

theorem Offered.before {m b p : Nat} {l : List Nat} (h : Offered m (consume b p) l) :
    Offered m b l := ⟨h.1,fun i hi => (ticket_before (h.2 i hi)).1⟩

theorem Offered.add {m b p : Nat} {l : List Nat} (h : Offered m (consume b p) l)
    (hp : Ticket m b p = true) : Offered m b (p :: l) := by
  have hg : p = 52 ∨ p = 44 := by simp [Ticket] at hp; exact hp.1.1
  have erase : isErasable (point p) = true := by rcases hg with rfl|rfl <;> rfl
  refine ⟨List.nodup_cons.mpr ⟨fun mem => (ticket_before (h.2 p mem)).2 erase rfl,h.1⟩,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|he
  · exact hp
  · exact h.before.2 i he

/-- Supply is charged at the start of the tick, before any particles
return to the pool. A release consumes one slot and its one-use gate mark. -/
theorem read_project {m : Nat} {s r : Position} {xs : List Nat}
    (hm : Marks m s.m) (ht : s.goals ⊆ [101,104,106]) (hs : Slots s.goals xs)
    (h : MemView s.m r.m) (hg : s.goals = r.goals) :
    ∃ l, Offered m r.m l ∧ l.length + (xs.filter (reserved m)).length ≤ xs.length ∧
      Reads m (readAll s xs) (readAll r (l ++ xs.filter (reserved m))) := by
  induction xs generalizing s r with
  | nil => exact ⟨[],⟨.nil,fun _ e => (List.not_mem_nil e).elim⟩,Nat.le_refl _,⟨h,hg,.nil⟩⟩
  | cons p xs ih =>
    obtain ⟨hp,_⟩ := hs p List.mem_cons_self
    have sub : (consumed s p).goals ⊆ [101,104,106] := fun _ e => ht (List.mem_of_mem_erase e)
    have tail : Slots (consumed s p).goals xs := by
      intro i hi
      have a := hs i (List.mem_cons_of_mem _ hi)
      exact ⟨a.1,fun e => a.2 (List.mem_of_mem_erase e)⟩
    by_cases on : reserved m p = true ∨ releases m s.m p = true
    · have eq := follow h hm hp on
      obtain ⟨l,offer,size,rel⟩ := ih (s := consumed s p) (r := consumed r p)
        (hm.consume p) sub tail (h.consume p) (by simp [consumed,eq,hg])
      have join : Reads m (readAll s (p::xs))
          (readAll r (p :: (l ++ xs.filter (reserved m)))) := by
        rw [read_cons,read_cons r]
        rw [eq,← hg]
        exact rel.prepend _
      change Offered m (consume r.m p) l at offer
      cases e : reserved m p
      · have ticket := release_ticket h hp (on.resolve_left (by simp [e]))
        refine ⟨p :: l,offer.add ticket,?_,?_⟩
        · simp [e]; omega
        · simpa only [List.filter_cons, e, Bool.false_eq_true, ↓reduceIte,
            List.cons_append] using join
      · refine ⟨l,offer.before,?_,?_⟩
        · simp [e]; omega
        · simp only [List.filter_cons,e,↓reduceIte]
          exact join.perm (read_perm r List.perm_middle.symm)
    · have on : reserved m p = false ∧ releases m s.m p = false := by
        exact ⟨Bool.eq_false_iff.mpr (fun t => on (.inl t)), Bool.eq_false_iff.mpr (fun t => on (.inr t))⟩
      obtain ⟨mem,off⟩ := ignore h hm hp on.1 on.2
      have noHit : dest s.m p ∉ s.goals := by
        intro he
        exact Bool.false_ne_true (off.symm.trans (at_goal (ht he) m))
      have ge : (consumed s p).goals = r.goals := by simp [consumed,noHit,hg.symm]
      obtain ⟨l,offer,size,rel⟩ := ih (s := consumed s p) (r := r)
        (hm.consume p) sub tail mem ge
      refine ⟨l,offer,?_,?_⟩
      · simp [on.1]; omega
      · rw [read_cons]
        simp only [List.filter_cons,on.1,Bool.false_eq_true,↓reduceIte]
        refine ⟨rel.marks,rel.goals,?_⟩
        simpa [Compact.prepend,liveSlot,noHit,off] using rel.visible

#print axioms read_project
end GridWalk.Shadow
