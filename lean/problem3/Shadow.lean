import Regular

namespace GridWalk.Shadow
open Compact Gates Distance

def keep (p : Nat) := if board p then p else 0

def MemView (a b : Nat) : Prop :=
  ∀ p, legal p = true → board p = true → Packed.get b p = keep (Packed.get a p)

theorem side_zone (p : Nat) : side (zone p) = !board p := by
  unfold zone
  split
  next h =>
    have hb := h
    simp [board] at hb
    simp [h,side]
    omega
  next h =>
    simp [side,h]
    omega

theorem at_goal {g : Nat} (h : g ∈ [101,104,106]) (m : Nat) : reserved m g = true := by
  simp at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem held_board {m p : Nat} (h : reserved m p = true) : board p = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem hidden_gate {m p : Nat} (b : board p = true) (h : reserved m p = false) :
    (p = 52 ∨ p = 44) ∧ isErasable (point p) = true := by
  have ng : gate p ≠ 0 := fun e => by simp [reserved,b,e] at h
  have g : p = 52 ∨ p = 44 := by
    by_cases e : p = 52
    · exact .inl e
    · by_cases e' : p = 44
      · exact .inr e'
      · simp [gate,e,e'] at ng
  exact ⟨g,by rcases g with rfl|rfl <;> rfl⟩

theorem crossing {m p q : Nat} (hp : legal p = true) (h : GoodEdge m p q) :
    (reserved m p = true → board q = true) ∧
    (board p = false → reserved m q = false) := by
  obtain ⟨_,h1,h2,_⟩ := routes_cover hp h.1
  have ho := h.2.2
  unfold avoid opens at ho
  rw [side_zone,side_zone] at ho
  constructor
  · intro r
    have b := held_board r
    cases hc : board q
    · simp [b,hc,zone] at h2 ho
      simp [reserved,h2,ho] at r
    · rfl
  · intro b
    cases hc : board q
    · simp [reserved,hc]
    · simp [b,hc,zone] at h1 ho
      simp [reserved,hc,h1,ho]

theorem held_sub {m p : Nat} (k : Nat) (h : reserved (m &&& k) p = true) :
    reserved m p = true := by
  simp [reserved] at h ⊢
  refine ⟨h.1,h.2.imp_right ?_⟩
  exact fun hn he => hn ((show avoid m (8 * gate p) from he).sub k)

theorem MemView.consume {a b : Nat} (h : MemView a b) (p : Nat) :
    MemView (Compact.consume a p) (Compact.consume b p) := by
  intro i hi hb
  rw [consume_get,consume_get]
  split
  · rfl
  · exact h i hi hb

-- Positions with an active east-facing gate arrow must be represented at
-- the instant of its first read. Later readers see the erased arrow.
def releases (m a p : Nat) :=
  board p && !reserved m p && board (Packed.get a p)

theorem ignore {m a b p : Nat} (h : MemView a b) (g : Marks m a)
    (hp : legal p = true) (off : reserved m p = false) (no : releases m a p = false) :
    MemView (consume a p) b ∧ reserved m (dest a p) = false := by
  constructor
  · intro i hi hbi
    rw [h i hi hbi,consume_get]
    split
    next e =>
      have hip := e.1
      subst i
      simp [releases,hbi,off] at no
      simp [keep,no]
    · rfl
  · unfold dest
    dsimp only
    split
    · exact off
    next hn =>
      cases he : board p
      · exact (crossing hp (g p hp (by simpa using hn))).2 he
      · simp [releases,he,off] at no
        simp [reserved,no]

theorem follow {m a b p : Nat} (h : MemView a b) (g : Marks m a)
    (hp : legal p = true) (on : reserved m p = true ∨ releases m a p = true) :
    dest b p = dest a p := by
  have bp : board p = true := by
    rcases on with hr|hr
    · exact held_board hr
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).1
  have hv := h p hp bp
  by_cases hn : Packed.get a p = 0
  · rw [hn] at hv
    change Packed.get b p = 0 at hv
    simp [dest,hv,hn]
  have hq : board (Packed.get a p) = true := by
    rcases on with hr|hr
    · exact (crossing hp (g p hp hn)).1 hr
    · exact (Bool.and_eq_true_iff.mp hr).2
  simp [dest,hv,keep,hq]

def Ticket (m b p : Nat) :=
  (p == 52 || p == 44) && !reserved m p && Packed.get b p != 0

theorem release_ticket {m a b p : Nat} (h : MemView a b)
    (hp : legal p = true) (he : releases m a p = true) : Ticket m b p = true := by
  simp [releases] at he
  have gate := hidden_gate he.1.1 he.1.2
  have hq : Packed.get a p ≠ 0 := fun z => by rw [z] at he; exact Bool.false_ne_true he.2
  simp [Ticket,h p hp he.1.1,keep,gate.1,he.1.2,he.2,hq]

theorem ticket_before {m b i p : Nat} (h : Ticket m (consume b p) i = true) :
    Ticket m b i = true ∧ (isErasable (point p) = true → i ≠ p) := by
  simp only [Ticket,consume_get] at h
  split at h
  next => simp at h
  next e => exact ⟨h,fun he heq => e ⟨heq,he⟩⟩

end GridWalk.Shadow
