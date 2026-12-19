import Credits

namespace GridWalk
open Gates Compact Distance Shadow Ledger

-- For each channel cut just after the exit, at the entry arrow,
-- or (only while the gate remains shut) before the gate.
inductive Cut where
  | exit | entry | gate
  deriving DecidableEq

namespace Cut

def cost (c : Cut) (exitCount entryCount : Nat) : Nat :=
  match c with
  | .exit => exitCount
  | .entry => entryCount
  | .gate => 0

def across (c : Cut) (lane gateCount : Nat) : Nat :=
  match c with
  | .exit => 0
  | .entry => lane
  | .gate => lane + gateCount

def price (u l : Cut) (p : Four) := u.cost p.a p.u + l.cost p.b p.l

def covered (u l : Cut) (p : Nat) :=
  (far p).toNat + u.across (p == 62).toNat (p == 52).toNat +
                  l.across (botLane p).toNat (p == 44).toNat

def allowed (u l : Cut) (z : Nat) :=
  (u = .gate → z &&& 8 ≠ 0) ∧ (l = .gate → z &&& 16 ≠ 0)

theorem price_add (u l : Cut) (x y : Four) :
    price u l (x.add y) = price u l x + price u l y := by
  cases u <;> cases l <;> simp only [price,cost,Four.add] <;> omega

theorem price_mono {x y : Four} (u l : Cut) (h : x.within y) :
    price u l x ≤ price u l y := by
  unfold Four.within at h
  cases u <;> cases l <;> simp only [price,cost] <;> omega

@[simp] theorem price_zero (u l : Cut) : price u l Four.zero = 0 := by
  cases u <;> cases l <;> rfl

theorem source_value (u l : Cut) : covered u l 24 = 0 := by
  cases u <;> cases l <;> rfl

theorem target_value {q : Nat} (hq : q ∈ [101,104,106]) (u l : Cut) :
    near q = 0 ∧ covered u l q = 1 := by
  simp at hq
  rcases hq with rfl|rfl|rfl <;> cases u <;> cases l <;> exact ⟨rfl,rfl⟩

def levels : List Cut := [.exit,.entry,.gate]

theorem member (u : Cut) : u ∈ levels := by cases u <;> decide

set_option maxHeartbeats 8000000 in
theorem crossing_test : upto 128 (fun i => !legal i || (adjacent i).all fun j =>
    levels.all fun u => levels.all fun l =>
      decide (covered u l j ≤ covered u l i + price u l (pulse (weight i j))) ||
      (decide (u = .gate) && opens (zone i) (zone j) == 1) ||
      (decide (l = .gate) && opens (zone i) (zone j) == 2)) = true := by
  decide +kernel

theorem transition {u l : Cut} {z m a p : Nat} (ok : allowed u l z)
    (left : Under z m) (hm : Marks m a) (hp : legal p = true) :
    covered u l (dest a p) ≤ covered u l p + price u l (pulse (weight p (dest a p))) := by
  obtain ⟨edge,eq|good⟩ := good_dest hm hp
  · rw [eq]; exact Nat.le_add_right _ _
  have check := upto_elim crossing_test (legal_lt hp)
  simp only [hp,Bool.not_true,Bool.false_or] at check
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check _ edge) _ (member u)) _ (member l)
  have off := left.no good.2.2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with (r|⟨r,e⟩)|⟨r,e⟩
  · exact r
  · rw [e] at off; exact (ok.1 r off).elim
  · rw [e] at off; exact (ok.2 r off).elim

-- Ignore a particle if its distance already exceeds the time left.
def value (u l : Cut) (b q : Nat) := if near q ≤ b then covered u l q else 0
def total (u l : Cut) (b : Nat) (xs : List Nat) := (xs.map (value u l b)).sum

theorem one {u l : Cut} {z m a p b : Nat} (ok : allowed u l z)
    (left : Under z m) (hm : Marks m a) (hp : legal p = true) :
    value u l b (dest a p) ≤ value u l (b+1) p + price u l (buy p (dest a p) (b+1)) := by
  have nearStep := (routes_cover hp (good_dest hm hp).1).2.2.2
  by_cases e : near (dest a p) ≤ b
  · simp only [value,e,show near p ≤ b+1 by omega,buy,show near (dest a p) < b+1 by omega,
      ↓reduceIte]
    exact transition ok left hm hp
  · simp [value,e]

theorem hit {q : Nat} {gs : List Nat} (hg : gs ⊆ [101,104,106]) (u l : Cut) (b : Nat) :
    gs.length + total u l b (liveSlot gs q) = (gs.erase q).length + value u l b q := by
  by_cases h : q ∈ gs
  · have ht := target_value (hg h) u l
    have := List.length_pos_of_mem h
    simp [liveSlot,h,total,value,ht,List.length_erase_of_mem h]
    <;> omega
  · simp [liveSlot,h,total,List.erase_of_not_mem h]

theorem reads {u l : Cut} {z m : Nat} {s : Position} {xs : List Nat}
    (ok : allowed u l z) (left : Under z m) (hm : Marks m s.m)
    (hg : s.goals ⊆ [101,104,106]) (hp : Slots s.goals xs) (b : Nat) :
    s.goals.length + total u l b (readAll s xs).ps + price u l (stock (readAll s xs).m (b+1)) ≤
    (readAll s xs).goals.length + total u l (b+1) xs + price u l (stock s.m (b+1)) := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    have rest : Slots (consumed s p).goals xs := by
      intro i hi
      obtain ⟨a,c⟩ := hp i (List.mem_cons_of_mem _ hi)
      exact ⟨a,fun e => c (List.mem_of_mem_erase e)⟩
    have sub := ih (s := consumed s p) (hm.consume p)
      (fun _ e => hg (List.mem_of_mem_erase e)) rest
    have tr := one (b := b) ok left hm (hp p List.mem_cons_self).1
    have hx := hit (q := dest s.m p) hg u l b
    have st := price_mono u l (stock_read s.m p (b+1))
    rw [price_add] at st
    rw [read_cons]
    simp only [prepend,total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    rw [show (consumed s p).goals = s.goals.erase (dest s.m p) from rfl,
        show (consumed s p).m = consume s.m p from rfl] at sub
    omega

end Cut
end GridWalk
