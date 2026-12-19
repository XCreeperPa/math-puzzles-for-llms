import Cuts

namespace GridWalk
open Gates Compact Distance Shadow Ledger

def Funding (s : Position) (b z : Nat) (p : Four) :=
  ∀ u l : Cut, Cut.allowed u l z →
    s.goals.length ≤ Cut.total u l b s.ps + Cut.price u l (stock s.m b) + Cut.price u l p

theorem clear_last {s : Position} {m : Nat} (hs : Regular m s)
    (a : Trap.Active m s) (e : s.goals = []) : avoid m 39 := by
  have first := hs.goals.2 101 (by decide) (by simp [e])
  have second := hs.goals.2 104 (by decide) (by simp [e])
  have third := hs.goals.2 106 (by decide) (by simp [e])
  have last : m &&& 32 = 0 :=
    Decidable.byContradiction fun h => Trap.nonempty (a h) hs e
  unfold avoid at *
  rw [show 39 = goal 101 ||| goal 104 ||| goal 106 ||| 32 from rfl,
    Nat.and_or_distrib_left,Nat.and_or_distrib_left,Nat.and_or_distrib_left,first,second,third,last]
  rfl

theorem pre_data {s r : Position} (h : r ∈ pre s) :
    r.goals = s.goals ∧ r.m = s.m ∧ ∀ u l b, Cut.total u l b r.ps = Cut.total u l b s.ps := by
  unfold pre at h
  split at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
    · refine ⟨rfl,rfl,?_⟩
      intro u l b
      simp [Cut.total,Cut.value,Cut.source_value]
  · rw [List.mem_singleton.mp h]
    exact ⟨rfl,rfl,fun _ _ _ => rfl⟩

theorem Funding.read {s r : Position} {m z b : Nat} {p : Four}
    (hp : r ∈ pre s) (hr : Regular m r) (left : Under z m)
    (f : ∀ u l : Cut, Cut.allowed u l z →
      (readAll r r.ps).goals.length ≤ Cut.total u l b (readAll r r.ps).ps +
        Cut.price u l (stock (readAll r r.ps).m (b+1)) + Cut.price u l p) :
    Funding s (b+1) z p := by
  intro u l ok
  obtain ⟨g,a,t⟩ := pre_data hp
  rw [← g,← a,← t]
  have h := Cut.reads (s := r) ok left hr.marks hr.goals.1 hr.slots b
  have := f u l ok
  omega

theorem Funding.write {r : Position} {w b z : Nat} {p : Four}
    (hw : w < 256) (f : Funding (Compact.write r w) b z p) (u l : Cut)
    (ok : Cut.allowed u l z) :
    r.goals.length ≤ Cut.total u l b r.ps + Cut.price u l (stock r.m (b+1)) +
      Cut.price u l (p.add (buy r.v w b)) := by
  have h := f u l ok
  rw [Cut.price_add]
  unfold Compact.write at h
  split at h
  · have := Cut.price_mono u l (stock_mono r.m b)
    omega
  · have st := Cut.price_mono u l (stock_write r.m r.v w b hw)
    rw [Cut.price_add] at st
    dsimp only at h
    omega

theorem winning {t : Table} (ht : Valid t) {s : Position} {m b : Nat}
    (reg : Regular m s) (a : Trap.Active m s) (win : Wins s b) (live : s.goals ≠ []) :
    0 < b ∧ ∃ z p, Budget t s.v m b z p ∧ Funding s b z p := by
  induction win generalizing m with
  | done h => contradiction
  | @next s q b edge rest ih =>
    obtain ⟨reg',adj⟩ := reg.next edge
    have act := a.next reg edge
    obtain ⟨r,hr,hstep⟩ := List.mem_flatMap.mp edge
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hstep
    obtain ⟨rr,rv⟩ := reg.pre hr
    have v : (readAll r r.ps).v = s.v := (read_v _ _).trans rv
    have eq : (tickTo r w).v = w := (rr.read.write (w := w) (by rwa [v])).2
    refine ⟨Nat.succ_pos _,?_⟩
    by_cases done : (tickTo r w).goals = []
    · have fin : (readAll r r.ps).goals = [] := by
        unfold tickTo Compact.write at done
        split at done <;> exact done
      have ar : Trap.Active m (readAll r r.ps) :=
        fun e => Trap.read_trap (Trap.pre_trap (a e) hr) rr.goals.1
      have clear := clear_last rr.read ar fin
      refine ⟨m,Four.zero,Budget.last ht reg.vertex clear,Funding.read hr rr (.refl _) ?_⟩
      intro _ _ _
      rw [fin,List.length_nil]
      exact Nat.zero_le _
    obtain ⟨pos,z,p,hb,hf⟩ := ih reg' act done
    rw [eq] at hb
    have plan := Budget.prepend ht reg.vertex hw reg.small pos hb
    refine ⟨z,_,plan,Funding.read hr rr plan.left ?_⟩
    intro u l ok
    have := legal_lt (List.mem_filter.mp hw).2
    have h := Funding.write (r := readAll r r.ps) (w := w) (by omega) hf u l ok
    rwa [v] at h

#print axioms winning
end GridWalk
