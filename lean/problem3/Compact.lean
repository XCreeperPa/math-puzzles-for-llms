import Ticks
import Bytes

namespace GridWalk.Compact
open Action

-- Same numbering as the search. Extra positions below 10 have distinct
-- out-of-board images so that decoding lists is injective unconditionally.
def point (n : Nat) : Vertex :=
  if n < 10 then (n,10) else (n/10-1,n%10)
def index (p : Vertex) := if p.2 == 10 then p.1 else 10+10*p.1+p.2

@[simp] theorem index_point (n : Nat) : index (point n) = n := by
  unfold point
  split <;> simp [index] <;> split <;> omega

@[simp] theorem point_inj (i j : Nat) : point i = point j ↔ i = j :=
  ⟨fun h => by simpa using congrArg index h, fun h => congrArg point h⟩

@[simp] theorem point_beq (i j : Nat) : (point i == point j) = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem legal_index {p : Vertex} (h : isVertex p = true) :
    point (index p) = p ∧ 0 < index p ∧ index p < 128 := by
  rcases p with ⟨x,y⟩
  simp [isVertex] at h
  simp [index, point, show y ≠ 10 by omega, show ¬10+10*x+y < 10 by omega]
  <;> omega

def legal (n : Nat) := isVertex (point n)

def arrow (m : Nat) (p : Vertex) : Option Vertex :=
  let v := index p
  let w := Packed.get m v
  if point v == p && w != 0 then some (point w) else none

theorem arrow_at (m i : Nat) :
    (arrow m (point i)).getD (point i) =
      point (if Packed.get m i == 0 then i else Packed.get m i) := by
  simp [arrow]
  split <;> simp_all

theorem arrow_put (m i w : Nat) (hw : w < 256) :
    arrow (Packed.put m i w) =
      fun p => if p == point i then (if w == 0 then none else some (point w)) else arrow m p := by
  funext p
  by_cases h : p = point i
  · subst p
    simp [arrow, Packed.get_put _ _ _ _ hw]
  · by_cases h' : index p = i
    · simp [arrow, h', h, Ne.symm h]
    · simp [arrow, h, Packed.get_put _ _ _ _ hw, h']

@[simp] theorem contains_point (i : Nat) (xs : List Nat) :
    (xs.map point).contains (point i) = xs.contains i := by
  simp

@[simp] theorem erase_point (i : Nat) (xs : List Nat) :
    (xs.map point).erase (point i) = (xs.erase i).map point := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.erase_cons, ih]; split <;> simp_all

structure Position where
  v : Nat
  m : Nat
  ps : List Nat
  rem : Nat
  goals : List Nat
  deriving Repr, DecidableEq

def start : Position := ⟨24,0,[],3,[101,104,106]⟩

def view (s : Position) : State :=
  ⟨point s.v, arrow s.m, s.ps.map point, s.rem, s.goals.map point⟩

theorem view_start : view start = {} := by
  have e : arrow 0 = fun _ => none := by funext p; simp [arrow]
  unfold view start
  rw [e]
  rfl

def readAll (s : Position) : List Nat → Position
  | [] => {s with ps := []}
  | i :: rest =>
    let w := Packed.get s.m i
    let q := if w == 0 then i else w
    let m := if isErasable (point i) then Packed.put s.m i 0 else s.m
    if s.goals.contains q then
      readAll {s with m, goals := s.goals.erase q} rest
    else
      let r := readAll {s with m} rest
      {r with ps := q :: r.ps}

theorem read_view (s : Position) (xs : List Nat) :
    advanceParticles (view s) (xs.map point) = view (readAll s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    have hm : (if isErasable (point i) then
          (fun p => if p == point i then none else arrow s.m p) else arrow s.m) =
        arrow (if isErasable (point i) then Packed.put s.m i 0 else s.m) := by
      split
      · exact (arrow_put s.m i 0 (by decide)).symm
      · rfl
    simp only [List.map_cons, advanceParticles, view, arrow_at, contains_point,
      erase_point, readAll, hm]
    generalize (if Packed.get s.m i == 0 then i else Packed.get s.m i) = q
    generalize (if isErasable (point i) then Packed.put s.m i 0 else s.m) = m
    by_cases h : s.goals.contains q = true
    · simp only [h, ↓reduceIte]
      exact ih {s with m, goals := s.goals.erase q}
    · have recEq := ih {s with m}
      simp only [view] at recEq
      simp only [h, Bool.false_eq_true, ↓reduceIte, recEq, List.map_cons]

theorem read_v (s : Position) (xs : List Nat) : (readAll s xs).v = s.v := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [readAll]
    dsimp only
    generalize (if Packed.get s.m i == 0 then i else Packed.get s.m i) = q
    split <;> simp only [ih]

def write (s : Position) (w : Nat) : Position :=
  if w == s.v then s else {s with v := w, m := Packed.put s.m s.v w}

def tickTo (s : Position) (w : Nat) := write (readAll s s.ps) w

def pre (s : Position) : List Position :=
  if s.rem > 0 && !s.ps.contains 24 then
    [s, {s with ps := s.ps ++ [24], rem := s.rem-1}]
  else [s]

def adjacent (v : Nat) :=
  [v+10,v-1,v+1,v-10,v].filter legal

def succ (s : Position) :=
  (pre s).flatMap fun r => (adjacent s.v).map (tickTo r)

theorem pre_view {s : Position} {t : State}
    (h : view s = t ∨ step (view s) E = some t) :
    ∃ r ∈ pre s, r.v = s.v ∧ view r = t := by
  rcases h with rfl | h
  · exact ⟨s, by unfold pre; split <;> simp, rfl, rfl⟩
  rw [step] at h
  change (if s.rem > 0 && !(s.ps.map point).contains (point 24) then _ else _) = _ at h
  rw [contains_point] at h
  split at h
  next h' =>
    cases h
    refine ⟨{s with ps := s.ps ++ [24], rem := s.rem-1}, by rw [pre, h']; simp, rfl, ?_⟩
    simp only [view, List.map_append]
    rfl
  · contradiction

theorem move_view {s : Position} {q : Vertex} {t : State}
    (h : move (view s) q = some t) (hne : index q ≠ s.v) :
    legal (index q) = true ∧ view (tickTo s (index q)) = t := by
  rw [move] at h
  split at h
  next good =>
    obtain ⟨he,hp,hb⟩ := legal_index good
    cases h
    refine ⟨by simp [legal,he,good], ?_⟩
    rw [show (view s).particles = s.ps.map point from rfl, read_view]
    simp [tickTo, write, read_v, hne, view, arrow_put _ _ _ (show index q < 256 by omega),
      Nat.ne_of_gt hp, he]
  · contradiction

theorem paid_view {s : Position} {t : State} {a : Action}
    (hs : legal s.v = true) (ha : a ≠ E) (h : step (view s) a = some t) :
    ∃ w ∈ adjacent s.v, view (tickTo s w) = t := by
  have hi := index_point s.v
  have hv := hs
  unfold legal at hv
  generalize he : point s.v = v at hv hi
  rcases v with ⟨x,y⟩
  simp [isVertex] at hv
  simp [index, show y ≠ 10 by omega] at hi
  have aux : ∀ q : Vertex, move (view s) q = some t →
      index q ≠ s.v → index q ∈ [s.v+10,s.v-1,s.v+1,s.v-10,s.v] →
      ∃ w ∈ adjacent s.v, view (tickTo s w) = t := by
    intro q hq hn hm
    obtain ⟨hl,ht⟩ := move_view hq hn
    exact ⟨index q, List.mem_filter.mpr ⟨hm,hl⟩,ht⟩
  cases a with
  | E => contradiction
  | W =>
    rw [step] at h
    cases h
    refine ⟨s.v,List.mem_filter.mpr ⟨by simp,hs⟩,?_⟩
    simp only [tickTo, write, read_v, beq_self_eq_true, ↓reduceIte]
    exact (read_view s s.ps).symm
  | _ =>
    rw [step] at h
    simp only [show (view s).guide = (x,y) from he] at h
    try split at h <;> first | contradiction | skip
    try simp_all only [beq_iff_eq]
    apply aux _ h <;> simp [index] <;> split <;> omega

theorem tick_view {s : Position} {t : State} (hs : legal s.v = true) (h : Tick (view s) t) :
    ∃ r ∈ succ s, view r = t ∧ legal r.v = true := by
  obtain ⟨u,a,hu,ha,ht⟩ := h
  obtain ⟨r,hr,hv,rfl⟩ := pre_view hu
  obtain ⟨w,hw,he⟩ := paid_view (hv.symm ▸ hs) ha ht
  have hl := (List.mem_filter.mp hw).2
  rw [hv] at hw
  refine ⟨tickTo r w, List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,he,?_⟩
  simp only [tickTo,write,read_v,hv]
  split
  · simpa [read_v,hv] using hs
  · exact hl

inductive Wins : Position → Nat → Prop where
  | done {s b} (h : s.goals = []) : Wins s b
  | next {s t b} (edge : t ∈ succ s) (rest : Wins t b) : Wins s (b+1)

theorem of_official {s : Position} {b : Nat} (hs : legal s.v = true)
    (h : WinWithin (view s) b) : Wins s b := by
  induction b generalizing s with
  | zero =>
    cases h with
    | done h => exact .done (by simpa [view] using h)
  | succ b ih =>
    cases h with
    | done h => exact .done (by simpa [view] using h)
    | next ht hw =>
      obtain ⟨r,hr,rfl,hl⟩ := tick_view hs ht
      exact .next hr (ih hl hw)

theorem short_to_compact (h : ShortWin) : Wins start 34 :=
  of_official (by decide) (by rw [view_start]; exact short_to_win h)

#print axioms short_to_compact
end GridWalk.Compact
