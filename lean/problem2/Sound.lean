import Batch
import Slide
import Start
open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {P Q : Placement n} {bs : List Bar} {a : Bar}

def expand (n : ℕ) (bs : List Bar) : Op → List (Move n)
  | .s M => batchMoves n bs M M
  | .r i =>
    if hi : i < n then [.rotate ⟨i,hi⟩ (pt 1000000 (B n)) (-(π/2))] else []
  | .g i x y =>
    if hi : i < n then
      match bs.find? (fun a => a.i == i) with
      | some a => [.translate ⟨i,hi⟩ (pt ((x:ℝ)-a.x) ((y:ℝ)-a.y))]
      | none => []
    else []

def decodeFrom (n : ℕ) (bs : List Bar) : List Op → List (Move n)
  | [] => []
  | o :: ops =>
    match step (n*d) bs o with
    | none => []
    | some (cs,_) => expand n bs o ++ decodeFrom n cs ops

def decode (n : ℕ) (ops : List Op) := decodeFrom n (initial n) ops

theorem stepSound {o : Op} {cs : List Bar} {k : ℕ}
    (hn : 3 ≤ n) (hg : Good n bs) (hf : Fits P bs) (ht : Top n bs)
    (hv : IsValid n P) (hs : step (n*d) bs o = some (cs,k)) :
    Top n cs ∧ Result P cs k (expand n bs o) := by
  have ht' (i) : Top n (rest bs i) :=
    fun z hz => ht z (List.mem_filter.mp hz).1
  cases o with
  | s M =>
    by_cases h : spin (n*d) bs M = true
    · simp [step,h,guard] at hs
      rcases hs with ⟨rfl,rfl⟩
      exact ⟨(spinSpec h).top,spinResult hn hg hf (spinSpec h)⟩
    · simp [step,guard,h] at hs
  | r i =>
    cases he : bs.find? (fun z => z.i == i) with
    | none => simp [step,he] at hs
    | some a =>
      have hi : a.i = i := by simpa using List.find?_some he
      subst i
      have ha := List.mem_of_find?_eq_some he
      by_cases h : turn (n*d) a (rest bs a.i) = true
      · unfold rest at h
        simp [step,he,h,guard] at hs
        obtain ⟨rfl,rfl⟩ := hs
        simp only [expand,dite_eq_left (hg.1 a ha)]
        refine ⟨?_,turnResult hn hg hf ht hv ha h⟩
        intro z hz
        rcases List.mem_cons.mp hz with he' | hz
        · subst z; simp
        exact ht' _ _ hz
      · simp [step,he,guard,rest] at hs h
        simp [h] at hs
  | g i x y =>
    cases he : bs.find? (fun z => z.i == i) with
    | none => simp [step,he] at hs
    | some a =>
      have hi : a.i = i := by simpa using List.find?_some he
      subst i
      have ha := List.mem_of_find?_eq_some he
      by_cases h : slide (n*d) a {a with x,y} (rest bs a.i) = true
      · have h' := h
        simp only [slide,Bool.and_eq_true,decide_eq_true_eq] at h'
        have hu := h'.1.1.2
        have hu' : y+a.h ≤ (n:ℤ)*d := le_trans (add_le_add_left (le_max_right _ _) _) hu
        have he' : step (n*d) bs (.g a.i x y) =
            some (update bs {a with x,y} (y+a.h ≤ 0),1) := by
          unfold rest at h
          simp [step,he,h,guard,update,rest]
        rw [he'] at hs
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs)
        simp only [expand,dite_eq_left (hg.1 a ha),he]
        refine ⟨?_,slideResult hn hg hf hv ha x y h⟩
        unfold update
        split
        · exact ht' _
        · intro z hz
          rcases List.mem_cons.mp hz with he'' | hz
          · subst z; exact hu'
          exact ht' _ _ hz
      · simp [step,he,guard,rest] at hs h
        simp [h] at hs

def loop (n : ℕ) (ops : List Op) (bs : List Bar) (cost : ℕ) : Except ℕ ℕ := do
  let mut bs := bs
  let mut cost := cost
  for o in ops do
    let some (next,k) := step (n*d) bs o | throw cost
    bs := next
    cost := cost + k
  unless bs.isEmpty do throw cost
  return cost

theorem loopSound (hn : 3 ≤ n) (ops : List Op) {cost total : ℕ}
    (hg : Good n bs) (hf : Fits P bs) (ht : Top n bs) (hv : IsValid n P)
    (h : loop n ops bs cost = .ok total) :
    SolvesFrom P (decodeFrom n bs ops) ∧ cost + (decodeFrom n bs ops).length = total := by
  induction ops generalizing bs P cost with
  | nil =>
    cases bs with
    | nil =>
      change Except.ok cost = (Except.ok total : Except ℕ ℕ) at h
      refine ⟨?_,by simp [decodeFrom,Except.ok.inj h]⟩
      change IsFinished P
      intro i
      exact Set.eq_empty_iff_forall_notMem.mpr (fun p hp => by simpa using hf i p hp)
    | cons a l =>
      change Except.error cost = (Except.ok total : Except ℕ ℕ) at h
      contradiction
  | cons o ops ih =>
    unfold loop at h
    simp only [List.forIn_cons] at h
    cases he : step (n*d) bs o with
    | none =>
      simp only [he] at h
      change Except.error cost = (Except.ok total : Except ℕ ℕ) at h
      contradiction
    | some pair =>
      obtain ⟨cs,k⟩ := pair
      simp only [he] at h
      change loop n ops cs (cost+k) = .ok total at h
      obtain ⟨ht',hg',Q,hq,hv',hf'⟩ := stepSound hn hg hf ht hv he
      obtain ⟨hs,es⟩ := ih hg' hf' ht' hv' h
      obtain ⟨ht'',et⟩ := hq.finish hs
      simp only [decodeFrom,he,List.length_append,et]
      exact ⟨ht'',by omega⟩

theorem check_sound {cost : ℕ} {ops : List Op} (h : check n cost ops = true) :
    IsSolution n (decode n ops) ∧ (decode n ops).length = cost ∧ cost ≤ 69*n := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hn,hc⟩,hr⟩ := h
  cases he : replay n ops with
  | error e => simp [he] at hr
  | ok k =>
    simp [he] at hr
    subst k
    obtain ⟨hs,es⟩ := loopSound hn ops (cost:=0) (startGood n) (startFits hn)
      (startTop n) (startValid hn) he
    exact ⟨hs,by simpa [decode] using es,hc⟩

#print axioms check_sound

end
end Cert
