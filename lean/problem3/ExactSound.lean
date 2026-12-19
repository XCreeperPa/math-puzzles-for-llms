import Arrival
namespace GridWalk
open Compact Gates Shadow Distance Ledger

-- Sorting whole ticks preserves the ability to perform the next injection.
-- Within each tick we use the permutation proof for sequential consumption.
theorem read_irrel (s : Position) (ps xs : List Nat) :
    readAll {s with ps := ps} xs = readAll s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [read_cons,read_cons]
    change prepend _ (readAll {consumed s x with ps := ps} xs) = _
    rw [ih]

theorem Compact.Similar.tick {s t : Position} (h : Similar s t) (w : Nat) :
    Similar (tickTo s w) (tickTo t w) := by
  have he : {s with ps := t.ps} = t := by
    simp only [h.v,h.m,h.rem,h.goals]
  have a : Similar (readAll s s.ps) (readAll t t.ps) := by
    have e := read_irrel s t.ps t.ps
    rw [he] at e
    rw [e]
    exact read_perm s h.ps
  unfold tickTo Compact.write
  rw [a.v]
  split
  · exact a
  · exact ⟨rfl,by simp only [a.m],a.ps,a.rem,a.goals⟩

theorem Compact.Similar.inject {s t r : Position} (h : Similar s t) (hr : r ∈ Compact.pre s) :
    ∃ q ∈ Compact.pre t, Similar r q := by
  have hc : s.ps.contains 24 = t.ps.contains 24 := by
    apply Bool.eq_iff_iff.mpr
    simpa using (h.ps.mem_iff (a := 24))
  unfold Compact.pre at hr ⊢
  rw [hc,h.rem] at hr
  split at hr
  next e =>
    simp only [e,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    rcases hr with rfl|rfl
    · exact ⟨t,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h.v,h.m,h.ps.append (.refl _),rfl,h.goals⟩
  next e =>
    simp only [e]
    rw [List.mem_singleton.mp hr]
    exact ⟨t,List.mem_singleton_self _,h⟩

theorem perm_win {s t : Position} {b : Nat} (w : Wins s b) (h : Similar s t) : Wins t b := by
  induction w generalizing t with
  | done e => exact .done (h.goals.symm.trans e)
  | next edge _ ih =>
    obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp edge
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨q,hq,d⟩ := h.inject hr
    rw [h.v] at hv
    exact .next (List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨v,hv,rfl⟩⟩) (ih (d.tick v))

def ExactWin (r : East) (b : Nat) : Prop :=
  Regular r.task r.pos ∧ Trap.Active r.task r.pos ∧ Wins r.pos b

theorem normalize_win {m b : Nat} {s : Position} (reg : Regular m s)
    (a : Trap.Active m s) (win : Wins s b) : ExactWin (normalize m s) b := by
  have p := sort_perm s.ps
  refine ⟨⟨reg.small,reg.vertex,reg.marks,reg.goals,?_,?_,reg.distinct⟩,?_,
    perm_win win ⟨rfl,rfl,p.symm,rfl,rfl⟩⟩
  · exact fun i hi => reg.slots _ (p.subset hi)
  · simp only [normalize,p.length_eq,reg.size]
  · intro e
    simpa only [normalize,trapped,tally_perm nearStart p] using a e

theorem as_witness {m b : Nat} {s : Position} (reg : Regular m s) (a : Trap.Active m s)
    (win : Wins s b) : Witness (project (strengthen m s) s) b := by
  obtain ⟨r,h⟩ := Trap.boost reg a
  exact ⟨s,represents_project r,r,h,win⟩

theorem link_sound {t right left : Table} {nr nl mask v b c ref : Nat} {s : Position}
    (ht : Valid t) (upper : Closed 52 23 27) (lower : Closed 44 15 26)
    (east : Excludes right nr Witness)
    (prev : ∀ i, i < nl → b ≤ budget (raw left i) → ¬ ExactWin (decode (raw left i)) b)
    (test : exactTest t right nr left nl c mask v ref s = true)
    (le : b ≤ c)
    (reg : Regular (after mask (zone v) (zone s.v)) s)
    (a : Trap.Active (after mask (zone v) (zone s.v)) s) (win : Wins s b) : False := by
  have witness := as_witness reg a win
  simp only [exactTest] at test
  split at test
  · simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
      Bool.or_eq_true,beq_iff_eq] at test
    rcases test.2 with (e|e)|e
    · have : b = 0 := by omega
      subst b
      exact test.1 (Witness.zero _ witness)
    · exact late_sound upper lower reg win le e
    · have h := Witness.room ht _ _ _ witness test.1 le
      exact Bool.false_ne_true (e.symm.trans h)
  · split at test
    · exact reject_ref (W := fun q => ExactWin q b)
        (fun i hi h => prev i hi (Nat.le_trans le h)) test (normalize_win reg a win)
    · exact reject_ref (W := fun q => Witness q b)
        (fun i hi h => east i hi b (Nat.le_trans le h)) test witness

theorem exact_sound {t right left : Table} {nr nl : Nat}
    (ht : Valid t) (upper : Closed 52 23 27) (lower : Closed 44 15 26)
    (east : Excludes right nr Witness)
    (all : Covers (exactCheck t right nr left nl) 0 nl) :
    Excludes left nl ExactWin := by
  intro i hi b
  induction b generalizing i with
  | zero =>
    rintro _ ⟨_,_,w⟩
    obtain ⟨_,h⟩ := all i (Nat.zero_le _) hi
    cases w with
    | done e => simp [exactCheck,e] at h
  | succ b ih =>
    rintro le ⟨reg,a,w⟩
    obtain ⟨_,h⟩ := all i (Nat.zero_le _) hi
    have pos : budget (raw left i) ≠ 0 := by omega
    simp only [exactCheck,beq_eq_false_iff_ne.mpr pos,Bool.false_or,Bool.and_eq_true,
      Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
    cases w with
    | done e => exact h.1 e
    | next edge win =>
      obtain ⟨_,test⟩ := link_mem h.2 edge
      exact link_sound ht upper lower east ih test (by omega)
        (reg.next edge).1 (a.next reg edge) win

#print axioms exact_sound
end GridWalk
