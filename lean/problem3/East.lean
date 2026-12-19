import Projection

namespace GridWalk.Shadow
open Compact Gates Distance

def ins (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs => if n ≤ x then n :: x :: xs else x :: ins n xs

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (sort xs)

theorem ins_perm (n : Nat) (xs : List Nat) : (ins n xs).Perm (n :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [ins]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (ins_perm _ _).trans (ih.cons x)

structure East where
  task : Nat
  pos : Position
  deriving Repr, DecidableEq

structure Represents (s : Position) (r : East) : Prop where
  guide : zone s.v = r.pos.v
  mem : MemView s.m r.pos.m
  stock : (s.ps.filter (reserved r.task)).Perm r.pos.ps
  goals : s.goals = r.pos.goals

def options (r : East) : List (List Nat) :=
  [[],[52],[44],[52,44]].filter fun l =>
    l.length + r.pos.ps.length <= r.pos.goals.length && l.all (Ticket r.task r.pos.m)

theorem choices {r : East} {l : List Nat} (h : Offered r.task r.pos.m l)
    (hl : l.length + r.pos.ps.length ≤ r.pos.goals.length) :
    ∃ z ∈ options r, l.Perm z := by
  let z := [52,44].filter l.contains
  have hm : z ∈ [[],[52],[44],[52,44]] := by
    unfold z
    cases h1 : l.contains 52 <;> cases h2 : l.contains 44 <;>
      simp only [List.filter_cons,h1,h2,Bool.false_eq_true,↓reduceIte,List.filter_nil] <;> simp
  have nodup : z.Nodup := List.Nodup.sublist List.filter_sublist (by decide)
  have hp : l.Perm z := by
    apply (List.perm_ext_iff_of_nodup h.1 nodup).mpr
    intro x
    constructor
    · intro hx
      have t := h.2 x hx
      simp [Ticket] at t
      exact List.mem_filter.mpr ⟨by simpa using t.1.1,List.contains_iff_mem.mpr hx⟩
    · intro hx
      exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  refine ⟨z,List.mem_filter.mpr ⟨hm,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩,hp⟩
  · exact decide_eq_true (by rwa [← hp.length_eq])
  · exact List.all_eq_true.mpr (fun i hi => h.2 i (hp.symm.subset hi))

def update (a v w : Nat) :=
  if side v || w == v then a else Packed.put a v (if side w then 0 else w)

def finish (r : East) (u : Position) (w : Nat) : East :=
  let m := after r.task r.pos.v w
  ⟨m,⟨w,update u.m r.pos.v w,sort (u.ps.filter (reserved m)),0,u.goals⟩⟩

def eastSucc (r : East) : List East :=
  (options r).flatMap fun z =>
    let u := readAll r.pos (z ++ r.pos.ps)
    (routes r.pos.v).map (finish r u)

theorem after_filter (m k : Nat) (xs : List Nat) :
    (xs.filter (reserved m)).filter (reserved (m &&& k)) =
      xs.filter (reserved (m &&& k)) := by
  rw [List.filter_filter]
  congr 1
  funext x
  cases e : reserved (m &&& k) x with
  | false => rfl
  | true => simp [held_sub k e]

theorem mem_update {v w a b : Nat} (h : MemView a b) (hw : legal w = true) :
    MemView (if w == v then a else Packed.put a v w) (update b (zone v) (zone w)) := by
  intro p hp bp
  have lt := legal_lt hw
  by_cases bv : board v = true
  · have zv : zone v = v := by simp [zone,bv]
    have nv : side v = false := by simpa [zv,bv] using side_zone v
    rw [update,zv,nv]
    cases bw : board w
    · have bne : w ≠ v := fun e => by subst w; simp [bv] at bw
      have zn : zone w ≠ v := by
        intro e
        have := side_zone w
        simp [bw,e,nv] at this
      simp only [side_zone, bw, Bool.not_false, beq_eq_false_iff_ne.mpr bne,
        beq_eq_false_iff_ne.mpr zn, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [Packed.get_put _ _ _ _ (by decide),Packed.get_put _ _ _ _ (by omega)]
      split
      · simp [keep,bw]
      · exact h p hp bp
    · have zw : zone w = w := by simp [zone,bw]
      have nw : side w = false := by simpa [zw,bw] using side_zone w
      rw [zw,nw]
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      split
      · exact h p hp bp
      rw [Packed.get_put _ _ _ _ (by omega),Packed.get_put _ _ _ _ (by omega)]
      split
      · simp [keep,bw]
      · exact h p hp bp
  · have pne : p ≠ v := fun e => bv (e ▸ bp)
    have sv : side (zone v) = true := by simp [side_zone,bv]
    simp only [update,sv,Bool.true_or,↓reduceIte]
    split
    · exact h p hp bp
    · rw [Packed.get_put _ _ _ _ (by omega)]
      simp only [pne,↓reduceIte]
      exact h p hp bp

theorem Represents.pre {s t : Position} {r : East} (h : Represents s r) (ht : t ∈ pre s) :
    Represents t r := by
  unfold Compact.pre at ht
  split at ht
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact h
    refine ⟨h.guide,h.mem,?_,h.goals⟩
    have no : reserved r.task 24 = false := rfl
    simpa [List.filter_append,no] using h.stock
  · rw [List.mem_singleton.mp ht]
    exact h

theorem Represents.tick {s : Position} {w : Nat} {r : East} (h : Represents s r)
    (reg : Regular r.task s) (hw : w ∈ adjacent s.v) :
    ∃ q ∈ eastSucc r, q.task = after r.task (zone s.v) (zone w) ∧
      Represents (tickTo s w) q := by
  obtain ⟨l,offer,size,rel⟩ := read_project reg.marks reg.goals.1 reg.slots h.mem h.goals
  obtain ⟨z,hz,hp⟩ := choices (r := r) offer (by
    rw [← h.stock.length_eq,← h.goals,reg.size]; omega)
  let u := readAll r.pos (z ++ r.pos.ps)
  have result : Reads r.task (readAll s s.ps) u :=
    rel.perm (read_perm _ (hp.append h.stock))
  have route : zone w ∈ routes r.pos.v := h.guide ▸ (routes_cover reg.vertex hw).1
  refine ⟨finish r u (zone w),List.mem_flatMap.mpr ⟨z,hz,
    List.mem_map.mpr ⟨_,route,rfl⟩⟩,by simp [finish,h.guide],?_⟩
  have hw' := (List.mem_filter.mp hw).2
  have hv := read_v s s.ps
  have write_v := (reg.read.write (w := w) (by rwa [hv])).2
  constructor
  · exact congrArg zone write_v
  · simp only [tickTo,write,hv,finish,← h.guide]
    have upd := mem_update (v := s.v) result.marks hw'
    split at upd <;> split <;> simp_all only [beq_iff_eq] <;> first | assumption | contradiction
  · have e : (tickTo s w).ps = (readAll s s.ps).ps := by unfold tickTo write; split <;> rfl
    rw [e]
    simp only [finish,after]
    have vis := result.visible.filter (reserved (after r.task r.pos.v (zone w)))
    unfold after at vis
    rw [after_filter,after_filter] at vis
    exact vis.trans (sort_perm _).symm
  · unfold tickTo write
    split <;> exact result.goals

theorem Represents.next {s t : Position} {r : East} (h : Represents s r)
    (reg : Regular r.task s) (ht : t ∈ succ s) :
    ∃ q ∈ eastSucc r, Represents t q ∧ Regular q.task t := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  obtain ⟨a,b⟩ := reg.pre hu
  rw [← b] at hw
  obtain ⟨z,hz,hk,hr⟩ := (h.pre hu).tick a hw
  obtain ⟨hv,he⟩ := a.read.write (w := w) (by rwa [read_v])
  rw [read_v] at hv
  exact ⟨z,hz,hr,by rw [hk]; exact hv⟩

#print axioms Represents.next
end GridWalk.Shadow
