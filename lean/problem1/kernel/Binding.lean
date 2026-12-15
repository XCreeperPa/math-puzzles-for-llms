import Checked
import Rows
namespace Seven.Pilot
theorem same_eq {a b : Arc} (h : same a b = true) : a = b := by
  cases a; cases b; simp [same] at h; simp_all


theorem one_sound {k l : K} {s : Nat} {a b : Arc} {rc : RayCert} {e : Hit}
    (v : one a b s (fastCertFList (a.cloud k) (b.cloud l) rc) e = true)
    (t u : Nat) (hlo : e.lo + t ≤ u + 32) (hhi : u + 32 ≤ e.hi + t)
    (p q : Pose) (hp : Cell p (e.src.arc,e.src.box s t)) (hq : Cell q (e.dst.arc,e.dst.box s u)) :
    ¬ Apart k l p q := by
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

theorem separated {pad start : Nat} {xs : List Col} (h : gaps pad xs start = true) :
    (∀ c ∈ xs, start + pad ≤ c.base ∧ c.len ≤ pad + 1) ∧
    ∀ i (hi : i < xs.length) j (hj : j < xs.length), i < j →
      xs[i].base + xs[i].len + pad ≤ xs[j].base := by
  induction xs generalizing start with
  | nil => simp
  | cons a xs ih =>
    change (Nat.ble (start+pad) a.base && Nat.ble a.len (pad+1) &&
      gaps pad xs (a.base+a.len)) = true at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨ha, hl⟩, hr⟩ := h
    obtain ⟨p, q⟩ := ih hr
    constructor
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨ha,hl⟩
      · have := p c hc
        omega
    · intro i hi j hj hij
      cases j with
      | zero => omega
      | succ j =>
        have hj' : j < xs.length := by simpa using hj
        cases i with
        | zero => exact (p _ (List.getElem_mem hj')).1
        | succ i => exact q i (by simpa using hi) j hj' (by omega)

theorem disjoint {pad : Nat} {xs : List Col} (h : gaps pad xs 0 = true) : ColsDisjoint xs := by
  intro i hi j hj ne
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · left; have := (separated h).2 i hi j hj hlt; omega
  · right; have := (separated h).2 j hj i hi hlt; omega

theorem short {pad : Nat} {xs : List Col} (h : gaps pad xs 0 = true) (hp : pad < 63) :
    ∀ c ∈ xs, c.len < 64 := by
  intro c hc
  have := ((separated h).1 c hc).2
  omega

theorem readCol {ct : T16 Col} {xs : List Col} (h : checkColTree ct xs 0 = true)
    {i : Nat} (hi : i < xs.length) : ct.get i = xs[i] := by
  simpa using checkColTree_eq h i hi

theorem insideInterval {d : Col} {lo hi x t : Nat} (hl : 32 ≤ d.base + lo)
    (h : (interval d lo hi <<< t).testBit x = true) :
    d.base + lo + t ≤ x + 32 ∧ x + 32 ≤ d.base + hi + t := by
  change ((((1 <<< (hi+1-lo))-1 : Nat) <<< (d.base+lo-32)) <<< t).testBit x = true at h
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem peel {k l : K} {s pad n first : Nat} {c : Col} {ct : T16 Col}
    {e : Entry} {es : List Entry}
    (h : checkEntries k l s pad n c ct (e::es) first = true) :
    first ≤ e.j ∧ e.check k l s pad n c ct = true ∧
      checkEntries k l s pad n c ct es (e.j+1) = true := by
  change (Nat.ble first e.j && e.check k l s pad n c ct &&
    checkEntries k l s pad n c ct es (e.j+1)) = true at h
  simpa only [Bool.and_eq_true, Nat.ble_eq, and_assoc] using h

theorem locate {k l : K} {s pad first : Nat} {c : Col} {ct : T16 Col} {xs : List Col}
    {es : List Entry} (hg : gaps pad xs 0 = true) (hc : checkColTree ct xs 0 = true)
    (ok : checkEntries k l s pad xs.length c ct es first = true)
    {i t u : Nat} (hi : i < xs.length) (ht : t ≤ pad) (hu : u < xs[i].len)
    (hit : (mask ct es <<< t).testBit (xs[i].base + u) = true) :
    first ≤ i ∧ ∃ e ∈ es, e.j = i ∧ e.check k l s pad xs.length c ct = true ∧
      e.lo+t ≤ u+32 ∧ u+32 ≤ e.hi+t := by
  induction es generalizing first with
  | nil => change ((0 : Nat) <<< t).testBit _ = true at hit; simp at hit
  | cons e es ih =>
    obtain ⟨hle,he,hs⟩ := peel ok
    change ((interval (ct.get e.j) e.lo e.hi ||| mask ct es) <<< t).testBit _ = true at hit
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with ⟨ht',h|h⟩
    · have hh := he
      simp only [Entry.check,Bool.and_eq_true,Nat.ble_eq] at hh
      obtain ⟨⟨⟨hj,hlo⟩,hhi⟩,_⟩ := hh
      change e.j < xs.length at hj
      change 32 ≤ e.lo + pad at hlo
      change e.hi + 1 ≤ 32 + (ct.get e.j).len at hhi
      rw [readCol hc hj] at hhi h
      have hb := ((separated hg).1 _ (List.getElem_mem hj)).1
      have hh' : (interval xs[e.j] e.lo e.hi <<< t).testBit (xs[i].base + u) = true := by
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true]; exact ⟨ht',h⟩
      have hr := insideInterval (by omega) hh'
      have eq : e.j = i := by
        rcases lt_trichotomy e.j i with hlt|eq|hlt
        · have := (separated hg).2 _ hj _ hi hlt; omega
        · exact eq
        · have := (separated hg).2 _ hi _ hj hlt; omega
      refine ⟨by omega,e,List.mem_cons_self ..,eq,he,?_⟩
      subst i; omega
    · have hh' : (mask ct es <<< t).testBit (xs[i].base+u) = true := by
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true]; exact ⟨ht',h⟩
      obtain ⟨hmin,f,hf,hfi,hfc,hr⟩ := ih hs hh'
      exact ⟨by omega,f,List.mem_cons_of_mem _ hf,hfi,hfc,hr⟩

theorem uniqueEntry {k l : K} {s pad first n : Nat} {c : Col} {ct : T16 Col}
    {es : List Entry} (ok : checkEntries k l s pad n c ct es first = true)
    {e f : Entry} (he : e ∈ es) (hf : f ∈ es) (eq : e.j = f.j) :
    first ≤ e.j ∧ e = f := by
  induction es generalizing first e f with
  | nil => simp at he
  | cons a es ih =>
    obtain ⟨hle,_,hs⟩ := peel ok
    rcases List.mem_cons.mp he with h1|h1 <;> rcases List.mem_cons.mp hf with h2|h2
    · subst e; subst f; exact ⟨hle,rfl⟩
    · subst e; have := (ih hs h2 h2 rfl).1; omega
    · subst f; have := (ih hs h1 h1 rfl).1; omega
    · have := ih hs h1 h2 eq; exact ⟨by omega,this.2⟩

theorem rowSound {k l : K} {s pad m : Nat} {c : Col} {ct : T16 Col} {xs : List Col}
    {es : List Entry} (hg : gaps pad xs 0 = true) (hc : checkColTree ct xs 0 = true)
    (hl : c.len ≤ pad+1) (ok : checkEntries k l s pad xs.length c ct es 0 = true)
    (sub : Nat.land m (mask ct es) = m) : ColKillConvex k l s c xs m := by
  intro lo hi hle hb d hd u hu h t ht ht' p q hp hq
  obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp hd
  have aux (a : Nat) (ha : (m <<< a).testBit (xs[i].base+u) = true) :
      (mask ct es <<< a).testBit (xs[i].base+u) = true := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at ha ⊢
    refine ⟨ha.1,?_⟩
    have v := ha.2
    have w : (m &&& mask ct es).testBit (xs[i].base+u-a) = true := by
      rw [show m &&& mask ct es = m from sub]; exact v
    rw [Nat.testBit_and,Bool.and_eq_true] at w
    exact w.2
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨_,e,he,ei,v,_,h1⟩ := locate hg hc ok hi' (by omega) hu (aux lo h.1)
  obtain ⟨_,f,hf,fi,_,h2,_⟩ := locate hg hc ok hi' (by omega) hu (aux hi h.2)
  obtain rfl := (uniqueEntry ok he hf (ei.trans fi.symm)).2
  simp only [Entry.check,Bool.and_eq_true] at v
  obtain ⟨rc,heq⟩ := e.plane.spec k l
  have hv := v.2
  rw [heq] at hv
  have hn := one_sound hv t u (by simp only [Entry.hit]; omega) (by simp only [Entry.hit]; omega) p q hp
  simp only [Entry.hit, ei, readCol hc hi'] at hn
  exact hn hq

def Span (k l : K) (s : Nat) (xs ys : List Col) (m : T16 Nat) (start stop : Nat) : Prop :=
  ∀ i (hi : i < xs.length), start ≤ i → i < stop → ColKillConvex k l s xs[i] ys (m.get i)

theorem spanSound {k l : K} {s pad start stop : Nat} {src dst : T16 Col} {xs ys : List Col}
    {m : T16 Nat} {rs : List (List Entry)}
    (hx : gaps pad xs 0 = true) (hy : gaps pad ys 0 = true)
    (ha : checkColTree src xs 0 = true) (hb : checkColTree dst ys 0 = true)
    (ok : checkRows k l s pad ys.length src dst m stop rs start = true) :
    Span k l s xs ys m start stop := by
  induction rs generalizing start with
  | nil =>
    change Nat.beq start stop = true at ok
    have := Nat.eq_of_beq_eq_true ok
    intro i hi h1 h2; omega
  | cons es rs ih =>
    change (checkEntries k l s pad ys.length (src.get start) dst es 0 &&
      Nat.beq (Nat.land (m.get start) (mask dst es)) (m.get start) &&
      checkRows k l s pad ys.length src dst m stop rs (start+1)) = true at ok
    simp only [Bool.and_eq_true] at ok
    intro i hi h1 h2
    rcases h1.eq_or_lt with rfl|hlt
    · have h := ok.1.1
      rw [readCol ha hi] at h
      exact rowSound hy hb ((separated hx).1 _ (List.getElem_mem hi)).2 h
        (Nat.eq_of_beq_eq_true ok.1.2)
    · exact ih ok.2 i hi hlt h2

theorem joinSpan {k l : K} {s a b c : Nat} {xs ys : List Col} {m : T16 Nat}
    (h : Span k l s xs ys m a b) (g : Span k l s xs ys m b c) :
    Span k l s xs ys m a c := by
  intro i hi h1 h2
  rcases lt_or_ge i b with p|p
  · exact h i hi h1 p
  · exact g i hi p h2

theorem fullSpan {k l : K} {s n : Nat} {xs ys : List Col} {m : T16 Nat}
    (h : Span k l s xs ys m 0 n) (hn : xs.length = n) :
    ∀ i (hi : i < xs.length), ColKillConvex k l s xs[i] ys (m.get i) :=
  fun i hi => h i hi (Nat.zero_le _) (hn ▸ hi)

#print axioms spanSound
end Seven.Pilot
namespace Seven
open Pilot

theorem sliceMem {ct : T16 Col} {i start n : Nat} (lo : start ≤ i) (hi : i < start+n) :
    ct.get i ∈ colSlice ct n start := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    change ct.get i ∈ ct.get start :: colSlice ct n (start+1)
    rcases lo.eq_or_lt with rfl|hlt
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hlt (by omega))

def Transfer (k : K) (s s' kept : Nat) (xs ys : List Col) : Prop :=
  ∀ {p : Pose}, Normal k p → Inside k p →
    ∀ {i}, ColPlaced s xs p i → kept.testBit i = true →
    ∃ j, ColPlaced s' ys p j ∧ (allBitsCols ys 0).testBit j = true

def TransferPart (k : K) (s s' kept : Nat) (xs ys : List Col) (a b : Nat) : Prop :=
  ∀ i (hi : i < xs.length), a ≤ i → i < b → Transfer k s s' kept [xs[i]] ys

theorem transferPart {k : K} {s s' kept a b : Nat} {xs ys : List Col} {src dst : T16 Col}
    {cs : List CellRefineCert} (ha : checkColTree src xs 0 = true)
    (hb : checkColTree dst ys 0 = true)
    (ok : checkRefineCover k true s s' kept (colSlice src (b-a) a) ys.length dst cs = true) :
    TransferPart k s s' kept xs ys a b := by
  intro i hi lo bound p hn hp j hj hk
  obtain ⟨r,hr,t,ht,hj,cell⟩ := hj
  have hz : r = 0 := by simp at hr; omega
  subst r
  have mem : xs[i] ∈ colSlice src (b-a) a := by
    rw [← readCol ha hi]
    exact sliceMem lo (by omega)
  obtain ⟨v,hv,eq⟩ := List.mem_iff_getElem.mp mem
  apply checkRefineCover_sound hb ok hn hp _ hk
  refine ⟨v,hv,t,?_,?_,?_⟩ <;> rw [eq]
  · exact ht
  · exact hj
  · exact cell

theorem joinTransfer {k : K} {s s' kept a b c : Nat} {xs ys : List Col}
    (f : TransferPart k s s' kept xs ys a b) (g : TransferPart k s s' kept xs ys b c) :
    TransferPart k s s' kept xs ys a c := by
  intro i hi lo bound
  rcases lt_or_ge i b with h|h
  · exact f i hi lo h
  · exact g i hi h bound

theorem finishTransfer {k : K} {s s' kept n : Nat} {xs ys : List Col}
    (f : TransferPart k s s' kept xs ys 0 n) (h : xs.length = n) :
    Transfer k s s' kept xs ys := by
  intro p hn hp j hj hk
  obtain ⟨i,hi,t,ht,eq,cell⟩ := hj
  exact f i hi (Nat.zero_le _) (h ▸ hi) hn hp ⟨0,by simp,t,ht,eq,cell⟩ hk
end Seven
