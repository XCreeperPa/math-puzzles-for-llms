import Trap
namespace GridWalk
open Gates Compact Shadow Ledger Distance

-- A timed guide move can provide a write only if a particle reading it on
-- the following tick still has time to reach at least one target.
def pulse (stride : Nat) : Four :=
  ⟨(stride == 64).toNat,(stride == 16).toNat,(stride == 4).toNat,(stride == 1).toNat⟩

def buy (v w time : Nat) : Four :=
  if near w < time then pulse (weight v w) else .zero

theorem stride_cases (v w : Nat) :
    weight v w = 0 ∨ weight v w = 64 ∨ weight v w = 16 ∨ weight v w = 4 ∨ weight v w = 1 := by
  simp only [weight]; repeat' first | decide | split

def Under (a b : Nat) := a &&& b = a
theorem Under.refl (a : Nat) : Under a a := Nat.and_self _
theorem Under.le {a b : Nat} (h : Under a b) : a ≤ b := h ▸ Nat.and_le_right (n:=a) (m:=b)
theorem Under.trans {a b c : Nat} (h : Under a b) (k : Under b c) : Under a c := by
  change a &&& c = a
  calc
    _ = a &&& b &&& c := by rw [show a &&& b = a from h]
    _ = a := by rw [Nat.and_assoc,show b &&& c = b from k]; exact h

theorem Under.cut (a b : Nat) : Under (a &&& b) a := by
  unfold Under; rw [Nat.and_assoc, Nat.and_comm b, ← Nat.and_assoc, Nat.and_self]

theorem Under.both {a b : Nat} (h : Under a b) (x : Nat) :
    Under (a &&& x) (b &&& x) := by
  unfold Under at *
  rw [Nat.and_assoc,← Nat.and_assoc x, Nat.and_comm x b, Nat.and_assoc b,Nat.and_self,
    ← Nat.and_assoc,h]

theorem Under.no {a b k : Nat} (h : Under a b) (e : avoid b k) : avoid a k := by
  calc
    a &&& k = a &&& b &&& k := by rw [show a &&& b = a from h]
    _ = 0 := by rw [Nat.and_assoc,show b &&& k = 0 from e,Nat.and_zero]

theorem Four.small_code {d : Four} (h : d.small) : d.code < 256 := by
  unfold Four.small at h; unfold Four.code; omega

def owed (d : Four) (s : Nat) := d.sub (pulse s)

-- Check the packed-field arithmetic once, independently of all labels.
set_option maxHeartbeats 8000000 in
theorem fieldCheck :
    upto 4 (fun u => upto 4 (fun a => upto 4 (fun l => upto 4 (fun b =>
      let x : Four := ⟨u,a,l,b⟩
      [0,64,16,4,1].all fun s =>
        ((owed x s).code == if pays x.code s then x.code-s else x.code) &&
        (!pays x.code s || s != 0))))) = true := by
  decide +kernel

theorem owed_code {x : Four} (h : x.small) (v w : Nat) :
    (owed x (weight v w)).code =
      (if pays x.code (weight v w) then x.code-weight v w else x.code) ∧
    (pays x.code (weight v w) = true → weight v w ≠ 0) := by
  obtain ⟨a,b,c,d⟩ := h
  have e := upto_elim (upto_elim (upto_elim (upto_elim fieldCheck a) b) c) d
  have hs : weight v w ∈ [0,64,16,4,1] := by simpa using stride_cases v w
  have f := Bool.and_eq_true_iff.mp (List.all_eq_true.mp e _ hs)
  exact ⟨eq_of_beq f.1, fun hp => bne_iff_ne.mp
    ((Bool.or_eq_true _ _).mp f.2 |>.resolve_left (by simp [hp]))⟩

theorem owed_fits {x y : Four} {s : Nat} {enough : Prop} [Decidable enough]
    (h : x.within (y.add (if enough then pulse s else Four.zero))) :
    (owed x s).within y := by
  unfold Four.within Four.add at h
  simp only [owed,Four.within,Four.sub]
  split at h <;> try simp only [Four.zero] at h
  all_goals omega

theorem owed_small {x : Four} (h : x.small) (s : Nat) : (owed x s).small := by
  unfold Four.small at h
  simp only [owed,Four.small,Four.sub]
  omega

-- z records the duties still untouched just before the final particle read.
structure Budget (t : Table) (v m b z : Nat) (earned : Four) : Prop where
  left : Under z m
  clear : avoid z 39
  approach : earned ≠ Four.zero → near v ≤ b-1
  bound : ∀ mask, Under mask m → avoid mask z →
    ∀ d : Four, d.small → d.within earned → dist t (zone v) mask d.code ≤ b-1

theorem Budget.last {t : Table} (ht : Valid t) {m v b : Nat} (hv : legal v = true)
    (e : avoid m 39) : Budget t v m b m Four.zero := by
  refine ⟨.refl _,e,fun ne => (ne rfl).elim,?_⟩
  intro k u a d hd h
  have eq : k = 0 := Eq.trans (Eq.symm u) a
  have z : d.code = 0 := by simp [Four.within,Four.zero] at h; simp [Four.code,h]
  rw [eq,z,ht.finish (zone_mem hv)]
  omega

theorem weight_map {v w : Nat} (h : legal v = true) (hw : w ∈ adjacent v) :
    weight (zone v) (zone w) = weight v w ∧
    (weight v w ≠ 0 → zone w = w) := by
  have check : upto 128 (fun i => !legal i || (adjacent i).all fun j =>
      weight (zone i) (zone j) == weight i j &&
      (weight i j == 0 || zone j == j)) = true := by decide +kernel
  have e := upto_elim check (legal_lt h)
  simp only [h,Bool.not_true,Bool.false_or] at e
  have x := List.all_eq_true.mp e w hw
  simp at x
  exact ⟨x.1,fun ne => x.2.resolve_left ne⟩

theorem Budget.prepend {t : Table} (ht : Valid t) {v w m b z : Nat} {p : Four}
    (hv : legal v = true) (hw : w ∈ adjacent v) (hm : m < 64) (hb : 0 < b)
    (h : Budget t w (after m (zone v) (zone w)) b z p) :
    Budget t v m (b+1) z (p.add (buy v w b)) := by
  have hc := routes_cover hv hw
  have tm : p ≠ Four.zero → near w < b := fun he => by have := h.approach he; omega
  refine ⟨h.left.trans (Under.cut _ _),h.clear,?_,?_⟩
  · intro he
    by_cases nearw : near w < b
    · omega
    · have eq : p = Four.zero := Decidable.byContradiction fun e => nearw (tm e)
      simp [buy,nearw,eq,Four.zero,Four.add] at he
  intro k hk ha d hd he
  have u : Under (after k (zone v) (zone w)) (after m (zone v) (zone w)) := hk.both _
  have a : avoid (after k (zone v) (zone w)) z := ha.sub _
  have hwgt := weight_map hv hw
  have ec := ht.step (zone_mem hv) hc.1 (Nat.lt_of_le_of_lt hk.le hm) (Four.small_code hd)
  rw [hwgt.1] at ec
  have eq := owed_code hd v w
  have f := h.bound _ u a _ (owed_small hd (weight v w))
    (owed_fits (enough := near w < b) he)
  rw [eq.1] at f
  apply Nat.le_trans ec
  split
  next paid =>
    simp only [paid,↓reduceIte] at f
    have enough : near w < b := by
      by_cases hnear : near w < b
      · exact hnear
      have ez : p = Four.zero := Decidable.byContradiction fun e => hnear (tm e)
      have dz : d.code = 0 := by
        simp [buy,hnear,ez,Four.within,Four.zero,Four.add] at he
        simp [Four.code,he]
      simp [pays,dz] at paid
    have wn : near (zone w) = near w := congrArg near (hwgt.2 (eq.2 paid))
    rw [wn]
    omega
  next unpaid =>
    simp only [unpaid,Bool.false_eq_true,↓reduceIte] at f
    omega

#print axioms Budget.prepend
end GridWalk
