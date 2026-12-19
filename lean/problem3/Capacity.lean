import Winning

namespace GridWalk
open Gates Compact Distance Shadow Ledger

theorem keep_weight (p q : Nat) : weight p (keep q) = weight p q := by
  unfold keep
  split
  · rfl
  next h =>
    have off : far q = false := by
      simp [board] at h
      simp [far,show ¬ q ≥ 60 by omega]
    have h1 : q ≠ 62 := by rintro rfl; contradiction
    have h2 : q ≠ 54 := by rintro rfl; contradiction
    simp [weight,off,h1,h2,show far 0 = false from rfl]

theorem from_mem {a d : Nat} (h : MemView a d) (b i : Nat) (hi : legal i = true)
    (boardi : board i = true) :
    (buy i (Packed.get a i) b).within (pulse (weight i (Packed.get d i))) := by
  rw [h _ hi boardi,keep_weight]
  unfold buy
  split
  · exact Four.within_refl _
  · exact Four.zero_within _

theorem collect_four {f g : Nat → Four}
    (h : ∀ i, legal i = true → board i = true → (f i).within (g i)) :
    (collect f).within (collect g) :=
  ⟨(h 52 rfl rfl).1,(h 62 rfl rfl).2.1,(h 44 rfl rfl).2.2.1,(h 64 rfl rfl).2.2.2⟩

theorem to_saved (d : Nat) :
    (collect fun i => pulse (weight i (Packed.get d i))) = saved d := by
  have u (q : Nat) : (pulse (weight 52 q)).u = (q == 62).toNat := by
    simp only [pulse,weight]; cases q == 62 <;> rfl
  have a (q : Nat) : (pulse (weight 62 q)).a = (far q).toNat := by
    simp only [pulse,weight]; cases far q <;> rfl
  have l (q : Nat) : (pulse (weight 44 q)).l = (q == 54).toNat := by
    simp only [pulse,weight]; cases q == 54 <;> rfl
  have b (q : Nat) : (pulse (weight 64 q)).b = (far q).toNat := by
    simp only [pulse,weight]; cases far q <;> rfl
  simp only [collect,saved,u,a,l,b]

theorem stock_saved {a d : Nat} (h : MemView a d) (b : Nat) :
    (stock a b).within (saved d) := by
  rw [← to_saved]
  exact collect_four (f := fun i => buy i (Packed.get a i) b)
    (g := fun i => pulse (weight i (Packed.get d i))) (from_mem h b)

namespace Cut
theorem outside {u l : Cut} {z m i : Nat} (ok : allowed u l z) (left : Under z m)
    (off : reserved m i = false) : covered u l i = 0 := by
  cases e : board i
  · simp [board] at e
    have h : far i = false := by simp [far,show ¬ i ≥ 60 by omega]
    have h1 : i ≠ 62 := by omega
    have h2 : i ≠ 64 := by omega
    cases u <;> cases l <;> simp [covered,across,h,botLane,h1,h2,e]
  · rcases (hidden_gate e off).1 with rfl|rfl
    · have ne : u ≠ .gate := by
        intro eq
        apply ok.1 eq
        apply left.no
        simpa [avoid,reserved,board,Gates.gate] using off
      cases u <;> cases l <;> first | rfl | contradiction
    · have ne : l ≠ .gate := by
        intro eq
        apply ok.2 eq
        apply left.no
        simpa [avoid,reserved,board,Gates.gate] using off
      cases u <;> cases l <;> first | rfl | contradiction

theorem total_filter {u l : Cut} {z m : Nat} (ok : allowed u l z) (left : Under z m)
    (xs : List Nat) (b : Nat) :
    total u l b xs ≤ ((xs.filter (reserved m)).map (covered u l)).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.filter_cons] at *
    cases e : reserved m i
    · simpa [value,outside ok left e] using ih
    · simp only [↓reduceIte,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (by unfold value; split <;> omega) ih

theorem sum_across (u l : Cut) (xs : List Nat) :
    (xs.map (covered u l)).sum = tally far xs +
      u.across (topCount xs) (atU xs) + l.across (botCount xs) (atL xs) := by
  induction xs with
  | nil => cases u <;> cases l <;> rfl
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases u <;> cases l <;>
      simp only [covered,across,topCount,atU,botCount,atL,tally] <;> omega

def capacity (c : Cut) (ex en lane onGate : Nat) :=
  c.cost ex en + c.across lane onGate

theorem best (ex en lane onGate z bit : Nat) :
    ∃ c : Cut, (c = .gate → z &&& bit ≠ 0) ∧
      c.capacity ex en lane onGate ≤ ex ∧ c.capacity ex en lane onGate ≤ en + lane ∧
      (z &&& bit ≠ 0 → c.capacity ex en lane onGate ≤ lane + onGate) := by
  by_cases h : z &&& bit ≠ 0 ∧ lane + onGate ≤ ex ∧ onGate ≤ en
  · exact ⟨.gate,fun _ => h.1,by simp [capacity,cost,across];omega,
      by simp [capacity,cost,across];omega,by simp [capacity,cost,across]⟩
  by_cases g : ex ≤ en + lane
  · refine ⟨.exit,by simp,?_⟩
    simp only [capacity,cost,across]
    omega
  · refine ⟨.entry,by simp,?_⟩
    simp only [capacity,cost,across]
    omega

end Cut

theorem flow_bound {s : Position} {r : East} {z b : Nat} {p : Four}
    (rep : Represents s r) (left : Under z r.task) (f : Funding s b z p)
    {u l : Cut} (ok : Cut.allowed u l z) :
    let a := (saved r.pos.m).add p
    let xs := r.pos.ps
    nLeft r ≤ u.capacity a.a a.u (topCount xs) (atU xs) +
      l.capacity a.b a.l (botCount xs) (atL xs) := by
  have h := f u l ok
  have t := Cut.total_filter ok left s.ps b
  rw [(rep.stock.map (Cut.covered u l)).sum_nat, Cut.sum_across] at t
  have st := Cut.price_mono u l (stock_saved rep.mem b)
  have eq := Cut.price_add u l (saved r.pos.m) p
  rw [rep.goals] at h
  simp only [Cut.price] at eq h st
  simp only [nLeft,Cut.capacity]
  omega

theorem allocation {s : Position} {r : East} {z b : Nat} {p : Four}
    (rep : Represents s r) (left : Under z r.task) (f : Funding s b z p) :
    ∃ x, x ≤ nLeft r ∧
      let xs := r.pos.ps
      let d := requirements (nLeft r) (topCount xs) (botCount xs) x
      (d.sub (saved r.pos.m)).within p ∧
      (z &&& 8 ≠ 0 → d.u ≤ atU xs) ∧ (z &&& 16 ≠ 0 → d.l ≤ atL xs) := by
  let a := (saved r.pos.m).add p
  let xs := r.pos.ps
  obtain ⟨u,hu,ue,ui,ug⟩ := Cut.best a.a a.u (topCount xs) (atU xs) z 8
  obtain ⟨l,hl,le,li,lg⟩ := Cut.best a.b a.l (botCount xs) (atL xs) z 16
  have h := flow_bound rep left f (u := u) (l := l) ⟨hu,hl⟩
  refine ⟨min (nLeft r) (u.capacity a.a a.u (topCount xs) (atU xs)),?_⟩
  simp only [xs,a,requirements,Four.sub,Four.within,Four.add] at *
  omega

theorem needed_avoid {z m u l : Nat} {d : Four} (e : avoid z 39)
    (a : z &&& 8 ≠ 0 → d.u ≤ u) (b : z &&& 16 ≠ 0 → d.l ≤ l) :
    avoid (needed m u l d) z := by
  unfold needed avoid
  rw [Nat.and_assoc]
  suffices (39 + (if d.u > u then 8 else 0) + (if d.l > l then 16 else 0)) &&& z = 0 by
    rw [this,Nat.and_zero]
  unfold avoid at e
  rw [Nat.and_comm]
  split <;> split
  · rw [show 39 + 8 + 16 = 39 ||| 8 ||| 16 from rfl,
      Nat.and_or_distrib_left,Nat.and_or_distrib_left,e,
      show z &&& 8 = 0 by omega,show z &&& 16 = 0 by omega]; rfl
  · rw [show 39 + 8 + 0 = 39 ||| 8 from rfl,Nat.and_or_distrib_left,e,
      show z &&& 8 = 0 by omega]; rfl
  · rw [show 39 + 0 + 16 = 39 ||| 16 from rfl,Nat.and_or_distrib_left,e,
      show z &&& 16 = 0 by omega]; rfl
  · exact e

theorem Witness.room {t : Table} (ht : Valid t) (r : East) (b c : Nat)
    (win : Witness r b) (live : r.pos.goals ≠ []) (le : b ≤ c) : possible t r c = true := by
  obtain ⟨s,rep,reg,a,w⟩ := win
  obtain ⟨_,z,p,h,f⟩ := winning ht reg a w (fun e => live (rep.goals.symm.trans e))
  obtain ⟨x,hx,counts,up,lo⟩ := allocation rep h.left f
  apply possible_intro hx
  unfold fits
  dsimp only
  apply decide_eq_true
  rw [← rep.guide]
  refine Nat.le_trans (h.bound _ (Under.cut _ _) (needed_avoid h.clear up lo) _ ?_ counts)
    (Nat.sub_le_sub_right le 1)
  have size := reg.distinct.length_le_of_subset reg.goals.1
  rw [rep.goals] at size
  simp only [List.length_cons,List.length_nil] at size
  unfold nLeft at hx
  simp only [Four.small,Four.sub,requirements,nLeft]
  omega

#print axioms Witness.room
end GridWalk
