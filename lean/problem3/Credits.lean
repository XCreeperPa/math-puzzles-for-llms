import Schedules
set_option maxHeartbeats 200000
namespace GridWalk
open Compact Gates Distance Shadow

-- Existing arrows are useful only while the destination can still reach a
-- target. An erased mark cannot be charged twice, even within the same tick.
def collect (f : Nat → Four) : Four :=
  ⟨(f 52).u,(f 62).a,(f 44).l,(f 64).b⟩

def stock (a time : Nat) := collect fun i => buy i (Packed.get a i) time

theorem Four.within_refl (x : Four) : x.within x := ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
theorem Four.within_trans {x y z : Four} (h : x.within y) (g : y.within z) :
    x.within z :=
  ⟨Nat.le_trans h.1 g.1,Nat.le_trans h.2.1 g.2.1,Nat.le_trans h.2.2.1 g.2.2.1,
    Nat.le_trans h.2.2.2 g.2.2.2⟩
theorem Four.zero_within (x : Four) : Four.zero.within x :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem buy_mono (p q time : Nat) : (buy p q time).within (buy p q (time+1)) := by
  unfold buy
  by_cases h : near q < time
  · simp only [h,show near q < time+1 by omega,↓reduceIte]
    exact Four.within_refl _
  · simp only [h,↓reduceIte]
    exact Four.zero_within _

theorem buy_clean (p time : Nat) : buy p 0 time = Four.zero := by
  have hw : weight p 0 = 0 := by simp [weight,far]
  simp [buy,hw,show pulse 0 = Four.zero from rfl]

theorem buy_wait (p time : Nat) : buy p p time = Four.zero := by
  have hw : weight p p = 0 := by
    by_cases h : p = 52
    · subst p; rfl
    by_cases k : p = 62
    · subst p; rfl
    by_cases l : p = 44
    · subst p; rfl
    by_cases e : p = 64
    · subst p; rfl
    simp [weight,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr k,
      beq_eq_false_iff_ne.mpr l,beq_eq_false_iff_ne.mpr e]
  unfold buy; split
  · rw [hw];rfl
  · rfl

theorem collect_mono {f g : Nat → Four} (h : ∀ i, (f i).within (g i)) :
    (collect f).within (collect g) :=
  ⟨(h 52).1,(h 62).2.1,(h 44).2.2.1,(h 64).2.2.2⟩

theorem collect_write {f g : Nat → Four} {x : Four} (h : ∀ i, (f i).within ((g i).add x)) :
    (collect f).within ((collect g).add x) :=
  ⟨(h 52).1,(h 62).2.1,(h 44).2.2.1,(h 64).2.2.2⟩

theorem collect_read {f g : Nat → Four} {x : Four} {p : Nat}
    (h : ∀ i, isErasable (point i) = true →
      ((f i).add (if p = i then x else Four.zero)).within (g i))
    (support : x.u = (if p = 52 then x else Four.zero).u ∧
      x.a = (if p = 62 then x else Four.zero).a ∧
      x.l = (if p = 44 then x else Four.zero).l ∧
      x.b = (if p = 64 then x else Four.zero).b) :
    ((collect f).add x).within (collect g) := by
  obtain ⟨h1,h2,h3,h4⟩ := support
  simp only [Four.within,Four.add,collect,h1,h2,h3,h4]
  exact ⟨(h 52 rfl).1,(h 62 rfl).2.1,(h 44 rfl).2.2.1,(h 64 rfl).2.2.2⟩

theorem stock_mono (a b : Nat) : (stock a b).within (stock a (b+1)) :=
  collect_mono (f := fun i => buy i (Packed.get a i) b)
    (g := fun i => buy i (Packed.get a i) (b+1)) (fun i => buy_mono i (Packed.get a i) b)

theorem stock_write (a v w b : Nat) (hw : w < 256) :
    (stock (Packed.put a v w) b).within ((stock a (b+1)).add (buy v w b)) := by
  have step (p : Nat) : (buy p (Packed.get (Packed.put a v w) p) b).within
      ((buy p (Packed.get a p) (b+1)).add (buy v w b)) := by
    rw [Packed.get_put _ _ _ _ hw]
    split
    next e => subst p; simp [Four.within,Four.add]
    · have h := buy_mono p (Packed.get a p) b
      simp only [Four.within,Four.add] at *
      omega
  exact collect_write (f := fun i => buy i (Packed.get (Packed.put a v w) i) b)
    (g := fun i => buy i (Packed.get a i) (b+1)) (x := buy v w b) step

theorem stock_read (a p b : Nat) :
    ((stock (consume a p) b).add (buy p (dest a p) b)).within (stock a b) := by
  have eq : buy p (dest a p) b = buy p (Packed.get a p) b := by
    unfold dest
    dsimp only
    split
    next e => rw [eq_of_beq e,buy_wait,buy_clean]
    · rfl
  rw [eq]
  have localRead (i : Nat) (hi : isErasable (point i) = true) :
      ((buy i (Packed.get (consume a p) i) b).add
        (if p = i then buy p (Packed.get a p) b else Four.zero)).within (buy i (Packed.get a i) b) := by
    by_cases h : p = i
    · subst p; simp [consume_get,hi,buy_clean,Four.within,Four.add,Four.zero]
    · simp [consume_get,h,Ne.symm h,Four.within,Four.add,Four.zero]
  have support (q : Nat) :
      (buy p q b).u = (if p = 52 then buy p q b else Four.zero).u ∧
      (buy p q b).a = (if p = 62 then buy p q b else Four.zero).a ∧
      (buy p q b).l = (if p = 44 then buy p q b else Four.zero).l ∧
      (buy p q b).b = (if p = 64 then buy p q b else Four.zero).b := by
    unfold buy
    split
    · unfold weight
      split
      next e => rw [(Bool.and_eq_true_iff.mp e).1 |> eq_of_beq]; decide
      split
      next e => rw [(Bool.and_eq_true_iff.mp e).1 |> eq_of_beq]; decide
      split
      next e => rw [(Bool.and_eq_true_iff.mp e).1 |> eq_of_beq]; decide
      split
      next e => rw [(Bool.and_eq_true_iff.mp e).1 |> eq_of_beq]; decide
      · simp only [show pulse 0 = Four.zero from rfl,ite_self,and_self]
    · simp
  exact collect_read (f := fun i => buy i (Packed.get (consume a p) i) b)
    (g := fun i => buy i (Packed.get a i) b) (p := p) (x := buy p (Packed.get a p) b)
    localRead (support (Packed.get a p))

#print axioms stock_read
end GridWalk
