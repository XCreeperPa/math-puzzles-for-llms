import Particles
import Distance

namespace GridWalk
open Compact Gates Distance

def avoid (m k : Nat) : Prop := m &&& k = 0
def reserved (m : Nat) (v : Nat) : Bool :=
  board v && (gate v == 0 || m &&& (8*gate v) != 0)

def GoodEdge (m v w : Nat) : Prop :=
  w ∈ adjacent v ∧ avoid m (goal w) ∧ avoid m (8*opens (zone v) (zone w))

def Marks (m a : Nat) : Prop :=
  ∀ i, legal i = true → Packed.get a i ≠ 0 → GoodEdge m i (Packed.get a i)

def Targets (m : Nat) (gs : List Nat) : Prop :=
  gs ⊆ [101,104,106] ∧ ∀ w ∈ [101,104,106], w ∉ gs → avoid m (goal w)

def Slots (gs : List Nat) (xs : List Nat) : Prop :=
  ∀ i ∈ xs, legal i = true ∧ i ∉ gs

structure Regular (m : Nat) (s : Position) : Prop where
  small : m < 64
  vertex : legal s.v = true
  marks : Marks m s.m
  goals : Targets m s.goals
  slots : Slots s.goals s.ps
  size : s.goals.length = s.rem + s.ps.length
  distinct : s.goals.Nodup

theorem regular_start : Regular 31 start := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, rfl, by decide⟩
  · simp [Marks,start]
  · refine ⟨fun _ h => h, fun _ h hn => (hn h).elim⟩
  · simp [Slots,start]

theorem avoid.sub {m k : Nat} (h : avoid m k) (a : Nat) : avoid (m &&& a) k := by
  unfold avoid at *
  rw [Nat.and_comm m, Nat.and_assoc, h, Nat.and_zero]

theorem Targets.sub {m : Nat} {gs : List Nat} (h : Targets m gs) (a : Nat) :
    Targets (m &&& a) gs := ⟨h.1,fun i hi hn => (h.2 i hi hn).sub a⟩

theorem Marks.sub {m a : Nat} (h : Marks m a) (k : Nat) : Marks (m &&& k) a := by
  intro i hi he
  obtain ⟨e,h1,h2⟩ := h i hi he
  exact ⟨e,h1.sub _,h2.sub _⟩

theorem Marks.consume {m a : Nat} (h : Marks m a) (p : Nat) : Marks m (Compact.consume a p) := by
  intro i hi hn
  rw [consume_get] at hn ⊢
  split
  next e => simp [e] at hn
  next e => simp only [e, ↓reduceIte] at hn; exact h i hi hn

theorem good_dest {m a p : Nat} (h : Marks m a) (hp : legal p = true) :
    dest a p ∈ adjacent p ∧ (dest a p = p ∨ GoodEdge m p (dest a p)) := by
  unfold dest
  dsimp only
  split
  · exact ⟨List.mem_filter.mpr ⟨by simp,hp⟩,.inl rfl⟩
  next e =>
    have ok := h p hp (by simpa using e)
    exact ⟨ok.1,.inr ok⟩

theorem read_rem (s : Position) (xs : List Nat) : (readAll s xs).rem = s.rem := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rw [read_cons]
    exact ih (consumed s p)

theorem read_sub (s : Position) (xs : List Nat) : (readAll s xs).goals ⊆ s.goals := by
  induction xs generalizing s with
  | nil => exact fun _ h => h
  | cons p xs ih =>
    rw [read_cons]
    exact fun _ h => List.mem_of_mem_erase (ih (consumed s p) h)

theorem read_size (s : Position) (xs : List Nat) :
    (readAll s xs).goals.length + xs.length = s.goals.length + (readAll s xs).ps.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    specialize ih (consumed s p)
    rw [read_cons]
    simp only [prepend, List.length_append, List.length_cons]
    have eh : (consumed s p).goals = s.goals.erase (dest s.m p) := rfl
    rw [eh] at ih
    by_cases hit : dest s.m p ∈ s.goals
    · rw [List.length_erase_of_mem hit] at ih
      have := List.length_pos_of_mem hit
      simp [liveSlot,hit]
      omega
    · rw [List.erase_of_not_mem hit] at ih
      simp [liveSlot,hit]
      omega

theorem read_regular {m : Nat} {s : Position} {xs : List Nat}
    (hm : Marks m s.m) (ht : Targets m s.goals) (hp : Slots s.goals xs)
    (hd : s.goals.Nodup) :
    Marks m (readAll s xs).m ∧ Targets m (readAll s xs).goals ∧
    Slots (readAll s xs).goals (readAll s xs).ps ∧ (readAll s xs).goals.Nodup := by
  induction xs generalizing s with
  | nil => exact ⟨hm,ht,fun _ h => (List.not_mem_nil h).elim,hd⟩
  | cons p xs ih =>
    obtain ⟨hpl,hng⟩ := hp p List.mem_cons_self
    let q := dest s.m p
    have ok := good_dest hm hpl
    have hq : legal q = true := (List.mem_filter.mp ok.1).2
    have ht' : Targets m (s.goals.erase q) := by
      refine ⟨fun _ h => ht.1 (List.mem_of_mem_erase h), ?_⟩
      intro i hi hn
      by_cases he : i ∈ s.goals
      · have heq : i = q := by
          by_cases h : i = q
          · exact h
          · exact (hn ((List.mem_erase_of_ne h).mpr he)).elim
        subst i
        rcases ok.2 with e|e
        · have eq : q = p := e
          exact (hng (eq ▸ he)).elim
        · exact e.2.1
      · exact ht.2 i hi he
    have hp' : Slots (s.goals.erase q) xs := by
      intro i hi
      obtain ⟨a,b⟩ := hp i (List.mem_cons_of_mem _ hi)
      exact ⟨a,fun h => b (List.mem_of_mem_erase h)⟩
    obtain ⟨am,atg,ap,ad⟩ := ih (s := consumed s p) (hm.consume p) ht' hp' (hd.erase q)
    rw [read_cons]
    refine ⟨am,atg,?_,ad⟩
    intro i hi
    rcases List.mem_append.mp hi with he | he
    · have h : i = q := by
        unfold liveSlot at he
        split at he
        · contradiction
        · exact List.mem_singleton.mp he
      subst i
      exact ⟨hq,fun h => hd.not_mem_erase (read_sub (consumed s p) xs h)⟩
    · exact ap i he

theorem Regular.pre {s r : Position} {m : Nat} (h : Regular m s) (hr : r ∈ Compact.pre s) :
    Regular m r ∧ r.v = s.v := by
  unfold Compact.pre at hr
  split at hr
  next ok =>
    simp at hr ok
    rcases hr with rfl|rfl
    · exact ⟨h,rfl⟩
    · refine ⟨⟨h.small,h.vertex,h.marks,h.goals,?_,?_,h.distinct⟩,rfl⟩
      · intro i hi
        rcases List.mem_append.mp hi with ha|ha
        · exact h.slots i ha
        · have : i = 24 := List.mem_singleton.mp ha
          subst i
          exact ⟨by decide,fun e => (by decide : 24 ∉ [101,104,106]) (h.goals.1 e)⟩
      · simp only [List.length_append,List.length_cons,List.length_nil]
        have := h.size
        omega
  · have := List.mem_singleton.mp hr
    subst r
    exact ⟨h,rfl⟩

theorem Regular.read {s : Position} {m : Nat} (h : Regular m s) :
    Regular m (readAll s s.ps) := by
  obtain ⟨hm,ht,hp,hd⟩ := read_regular h.marks h.goals h.slots h.distinct
  refine ⟨h.small,by rw [read_v]; exact h.vertex,hm,ht,hp,?_,hd⟩
  rw [read_rem]
  have := h.size
  have := read_size s s.ps
  omega

set_option maxHeartbeats 6000000 in
theorem check_enter : upto 128 (fun v => !legal v ||
    (adjacent v).all (fun w =>
      let c := 63 ^^^ cleared (zone v) (zone w)
      c &&& goal w == 0 && c &&& (8*opens (zone v) (zone w)) == 0)) = true := by
  decide +kernel

theorem Regular.write {s : Position} {m w : Nat} (h : Regular m s) (hw : w ∈ adjacent s.v) :
    Regular (after m (zone s.v) (zone w)) (Compact.write s w) ∧
      (Compact.write s w).v = w := by
  have legalw := (List.mem_filter.mp hw).2
  have hwlt := legal_lt legalw
  let a := 63 ^^^ cleared (zone s.v) (zone w)
  have small : m &&& a < 64 := Nat.lt_of_le_of_lt Nat.and_le_left h.small
  have good := upto_elim check_enter (legal_lt h.vertex)
  simp only [h.vertex, Bool.not_true,Bool.false_or] at good
  have edge := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good w hw)
  have new : GoodEdge (m &&& a) s.v w := by
    refine ⟨hw,?_,?_⟩
    · unfold avoid
      rw [Nat.and_assoc,show a &&& goal w = 0 from eq_of_beq edge.1,Nat.and_zero]
    · unfold avoid
      rw [Nat.and_assoc,show a &&& (8*opens (zone s.v) (zone w)) = 0 from eq_of_beq edge.2,Nat.and_zero]
  unfold Compact.write
  split
  next e =>
    exact ⟨⟨small,h.vertex,h.marks.sub _,h.goals.sub _,h.slots,h.size,h.distinct⟩,(eq_of_beq e).symm⟩
  · refine ⟨⟨small,legalw,?_,h.goals.sub _,h.slots,h.size,h.distinct⟩,rfl⟩
    intro i hi
    dsimp only
    rw [Packed.get_put _ _ _ _ (by omega)]
    split
    next e => subst i; exact fun _ => new
    · exact h.marks.sub a i hi

theorem Regular.next {s r : Position} {m : Nat} (h : Regular m s) (hr : r ∈ succ s) :
    Regular (after m (zone s.v) (zone r.v)) r ∧ r.v ∈ adjacent s.v := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  obtain ⟨h1,h2⟩ := h.pre hu
  have hv : (readAll u u.ps).v = s.v := (read_v _ _).trans h2
  obtain ⟨k,e⟩ := h1.read.write (w := w) (by rwa [hv])
  rw [hv] at k
  unfold tickTo
  rw [e]
  exact ⟨k,hw⟩

#print axioms Regular.next
end GridWalk
