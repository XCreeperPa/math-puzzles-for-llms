import Room
namespace GridWalk.Ledger
open Compact Gates Shadow Distance

-- Each row occupies 128 bytes. The first eight bytes store budget, tasks,
-- guide, remaining injections, unhit mask and three particle slots. The
-- remaining bytes hold the entire board, indexed by the source vertex.
def raw (book : Table) (i : Nat) :=
  ((book.row (i >>> 4)) >>> (1024*(i &&& 15))) &&& (2^1024-1)

def goals (g : Nat) : List Nat :=
  (if g &&& 1 != 0 then [101] else []) ++
  (if g &&& 2 != 0 then [104] else []) ++
  (if g &&& 4 != 0 then [106] else [])

def particles (s : Nat) : List Nat :=
  let a := Packed.get s 5
  let b := Packed.get s 6
  let c := Packed.get s 7
  if a == 0 then [] else if b == 0 then [a] else if c == 0 then [a,b] else [a,b,c]

def decode (s : Nat) : East :=
  ⟨Packed.get s 1,
   ⟨Packed.get s 2,(s >>> 64) <<< 64,particles s,Packed.get s 3,goals (Packed.get s 4)⟩⟩

def budget (s : Nat) := s &&& 255

def same (a b : East) :=
  a.task == b.task && a.pos.v == b.pos.v && a.pos.m == b.pos.m &&
  a.pos.rem == b.pos.rem && a.pos.ps == b.pos.ps && a.pos.goals == b.pos.goals

theorem same_eq {a b : East} (h : same a b = true) : a = b := by
  rcases a with ⟨k,⟨v,m,p,r,g⟩⟩
  rcases b with ⟨k',⟨v',m',p',r',g'⟩⟩
  simp [same] at h
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def matchRow (book : Table) (n b i : Nat) (r : East) :=
  let s := raw book i
  i < n && b <= budget s && same (decode s) r

def linked (test : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | wire, x :: xs => test (wire &&& 16777215) x && linked test (wire >>> 24) xs

theorem link_mem {test : Nat → α → Bool} {wire : Nat} {xs : List α} {x : α}
    (h : linked test wire xs = true) (hx : x ∈ xs) : ∃ i, test i x = true := by
  induction xs generalizing wire with
  | nil => contradiction
  | cons a as ih =>
    have e := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨_,e.1⟩
    · exact ih e.2 hm

def eastTest (t book : Table) (n b ref : Nat) (r : East) :=
  if ref == 0 then
    !r.pos.goals.isEmpty && (b == 0 || !possible t r b)
  else matchRow book n b (ref-1) r

def eastCheck (t book : Table) (n i wire : Nat) :=
  let s := raw book i
  let r := decode s
  let b := budget s
  !r.pos.goals.isEmpty && (b == 0 || linked (eastTest t book n (b-1)) wire (eastSucc r))

def chunk (test : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | i, w :: ws => test i w && chunk test (i+1) ws

/-- Component proofs expose an index interval. Their large witness arguments
do not occur in the public proposition. -/
def Covers (test : Nat → Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ wire, test i wire = true

theorem unpack {test : Nat → Nat → Bool} {lo : Nat} {ws : List Nat}
    (h : chunk test lo ws = true) : Covers test lo (lo+ws.length) := by
  induction ws generalizing lo with
  | nil => intro i hl hu; simp at hu; omega
  | cons w ws ih =>
    intro i hl hu
    have e := Bool.and_eq_true_iff.mp h
    by_cases h0 : i = lo
    · subst i; exact ⟨w,e.1⟩
    · simp only [List.length_cons] at hu
      exact ih e.2 i (by omega) (by omega)

theorem join {test : Nat → Nat → Bool} {l m r : Nat} (a : Covers test l m)
    (b : Covers test m r) : Covers test l r := by
  intro i lo hi
  by_cases k : i < m
  · exact a i lo k
  · exact b i (by omega) hi

-- A query is allowed to reference a larger budget, even in a different
-- shard. Induction on the length of an actual success prevents circularity.
def Excludes (book : Table) (n : Nat) (W : East → Nat → Prop) : Prop :=
  ∀ i, i < n → ∀ b, b ≤ budget (raw book i) → ¬ W (decode (raw book i)) b

theorem reject_ref {book : Table} {n ref b : Nat} {r : East} {W : East → Prop}
    (safe : ∀ i, i < n → b ≤ budget (raw book i) → ¬ W (decode (raw book i)))
    (h : matchRow book n b ref r = true) : ¬ W r := by
  simp only [matchRow, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← same_eq h.2]
  exact safe ref h.1.1 h.1.2

theorem east_sound {t book : Table} {n : Nat}
    (all : Covers (eastCheck t book n) 0 n)
    (W : East → Nat → Prop)
    (zero : ∀ r, W r 0 → r.pos.goals = [])
    (next : ∀ r b, W r (b+1) → r.pos.goals ≠ [] → ∃ q ∈ eastSucc r, W q b)
    (room : ∀ r b c, W r b → r.pos.goals ≠ [] → b ≤ c → possible t r c = true) :
    Excludes book n W := by
  intro i hi b
  induction b generalizing i with
  | zero =>
    intro _ hw
    obtain ⟨w,h⟩ := all i (Nat.zero_le _) hi
    simp [eastCheck,zero _ hw] at h
  | succ b ih =>
    intro le hw
    obtain ⟨w,h⟩ := all i (Nat.zero_le _) hi
    have pos : budget (raw book i) ≠ 0 := by omega
    simp only [eastCheck, beq_eq_false_iff_ne.mpr pos, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
    obtain ⟨q,hq,hwin⟩ := next _ b hw h.1
    obtain ⟨k,hk⟩ := link_mem h.2 hq
    unfold eastTest at hk
    split at hk
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk.2 with e|e
      · have h0 : b = 0 := by omega
        subst b
        exact hk.1 (zero _ hwin)
      · have := room q b (budget (raw book i)-1) hwin hk.1 (by omega)
        simp [e] at this
    · exact reject_ref (W := fun q => W q b) (fun j hj hjb => ih j hj (by omega)) hk hwin

#print axioms east_sound
end GridWalk.Ledger
