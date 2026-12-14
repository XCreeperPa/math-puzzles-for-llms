import Founder
import Probe
namespace Seven.Pilot
theorem every_mem {α : Type} {f : α → Bool} {es : List α} (h : every f es = true) :
    ∀ x ∈ es, f x = true := by
  induction es with
  | nil => simp
  | cons a as ih =>
    change (match f a with | true => every f as | false => false) = true at h
    cases e : f a <;> simp [e] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact e
    · exact ih h x hx

theorem same_eq {a b : Arc} (h : same a b = true) : a = b := by
  cases a; cases b; simp [same] at h; simp_all

def Safe (k l : K) (s : Nat) (bs : List Block) : Prop :=
  ∀ b ∈ bs, ∀ e ∈ b.hits, ∀ t u : Nat, e.lo + t ≤ u + 32 → u + 32 ≤ e.hi + t →
  ∀ p q, Cell p (e.src.arc,e.src.box s t) → Cell q (e.dst.arc,e.dst.box s u) → ¬ Apart k l p q

theorem sound {k l : K} {s : Nat} {bs : List Block}
    (ok : every (go k l s) bs = true) : Safe k l s bs := by
  intro b hb e he t u hlo hhi p q hp hq
  have v := every_mem (every_mem ok b hb) e he
  simp only [one, Bool.and_eq_true, Nat.ble_eq] at v
  obtain ⟨⟨⟨⟨⟨ha,hb'⟩,_⟩,hx⟩,hy⟩,hf⟩ := v
  rw [← same_eq ha,← same_eq hb'] at hf
  apply strip_rect_not_apart (lo := (e.lo : Int)-32) (hi := (e.hi : Int)-32)
    hf _ _ _ _ (by omega) (by omega) hp hq
  · unfold mx
    change e.src.xh ≤ 900000000 + e.dst.xl at hx
    change ((900000000 + e.dst.xl - e.src.xh : Nat) : Int) - _ ≤ _
    omega
  · unfold px
    change _ ≤ ((900000000 + e.dst.xh - e.src.xl : Nat) : Int) - _
    omega
  · unfold my
    change e.src.yh + 32*s ≤ 900000000 + e.dst.yl + e.lo*s at hy
    change ((900000000 + e.dst.yl + e.lo*s - (e.src.yh + 32*s) : Nat) : Int) - _ ≤ _
    rw [Int.natCast_sub hy]
    push_cast
    linarith
  · unfold py
    change _ ≤ ((900000000 + e.dst.yh + e.hi*s - (e.src.yl + 32*s) : Nat) : Int) - _
    have h : ((900000000 + e.dst.yh + e.hi*s : Nat) : Int) - ((e.src.yl + 32*s : Nat) : Int) ≤
      ((900000000 + e.dst.yh + e.hi*s - (e.src.yl + 32*s) : Nat) : Int) := by omega
    push_cast at *
    linarith
#print axioms sound
end Seven.Pilot
