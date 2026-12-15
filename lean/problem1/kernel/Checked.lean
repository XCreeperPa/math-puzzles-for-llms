import Rows
import Seven.Grid
import Seven.Fan

noncomputable section
namespace Seven

/-! ### 0. 基础位运算与辅助引理 -/

private theorem arc_eq_of_fields {a b : Arc}
    (hq : a.q = b.q) (hf : a.f = b.f) (hi : a.i = b.i) (hd : a.d = b.d) : a = b := by
  cases a; cases b; simp_all

private theorem col_eq_of_fields {a b : Col}
    (ha : a.arc = b.arc) (hxl : a.xl = b.xl) (hxh : a.xh = b.xh)
    (hyl : a.yl = b.yl) (hyh : a.yh = b.yh) (hix : a.ix = b.ix)
    (hiy : a.iy0 = b.iy0) (hlen : a.len = b.len) (hbase : a.base = b.base) : a = b := by
  cases a; cases b; simp_all

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private theorem nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
private theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private theorem nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem nat_ble_eq_true (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by simp
private theorem nat_beq_eq_true (a b : Nat) : Nat.beq a b = true ↔ a = b := by simp

private theorem eq_true_of_not_ne_true {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

private theorem testBit_bitRun (start width b : Nat) :
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 width) 1) start).testBit b =
      decide (start ≤ b ∧ b < start + width) := by
  simp only [nat_shl_eq, nat_sub_eq]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mul_two_pow]
  by_cases hs : start ≤ b
  · simp only [hs, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, true_and]
    by_cases hw : b - start < width
    · simp [hw, show b < start + width by omega]
    · simp [hw, show ¬ (b < start + width) by omega]
  · simp [hs]

private theorem testBit_land_self {sv k b : Nat}
    (heq : Nat.land sv k = sv) (hb : sv.testBit b = true) : k.testBit b = true := by
  have h : (sv &&& k).testBit b = true := by
    rw [← nat_land_eq, heq]; exact hb
  rw [Nat.testBit_and, hb, Bool.true_and] at h
  exact h

private theorem testBit_xor_land {sv k b : Nat}
    (hb : sv.testBit b = true) (hk : k.testBit b = false) :
    (Nat.xor sv (Nat.land sv k)).testBit b = true := by
  simp only [nat_xor_eq, nat_land_eq]
  rw [Nat.testBit_xor, Nat.testBit_and, hb, hk]; rfl

private theorem dropCols_mem {n : Nat} {cs : List Col} {c : Col} {rest : List Col}
    (h : dropCols n cs = c :: rest) : c ∈ cs ∧ ∀ x ∈ rest, x ∈ cs := by
  induction n generalizing cs with
  | zero =>
    simp only [dropCols] at h; subst h
    exact ⟨List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ hx⟩
  | succ n ih =>
    cases cs with
    | nil => simp [dropCols] at h
    | cons y ys =>
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

private theorem dropGroups_mem {n : Nat} {gs : List ArcGroup} {g : ArcGroup} {rest : List ArcGroup}
    (h : dropGroups n gs = g :: rest) : g ∈ gs ∧ ∀ x ∈ rest, x ∈ gs := by
  induction n generalizing gs with
  | zero =>
    simp only [dropGroups] at h; subst h
    exact ⟨List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ hx⟩
  | succ n ih =>
    cases gs with
    | nil => simp [dropGroups] at h
    | cons y ys =>
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

/-! ### 1. `fastCertFList` 与 `FList.allFail` 正确性 -/

private theorem listGetPair_eq (n : Nat) (ps : List (V × V)) : listGetPair n ps = ps[n]? := by
  induction n generalizing ps with
  | zero => cases ps <;> rfl
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons p rest => simpa [listGetPair] using ih rest

private theorem intGe0_iff (z : Int) : intGe0 z = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n => simp [intGe0]
  | negSucc n => simp [intGe0]

private theorem intGt0_iff (z : Int) : intGt0 z = true ↔ 0 < z := by
  cases z with
  | ofNat n => simp [intGt0]; omega
  | negSucc n => simp [intGt0]

private theorem checkCloudEq_eq {l1 l2 : List (V × V)} (h : checkCloudEq l1 l2 = true) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [checkCloudEq] at h
  | cons p rest ih =>
    cases l2 with
    | nil => simp [checkCloudEq] at h
    | cons q rest2 =>
      unfold checkCloudEq at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hx1, hy1⟩, hx2⟩, hy2⟩, hrest⟩ := h
      have htail := ih hrest
      rcases p with ⟨⟨px1, py1⟩, ⟨px2, py2⟩⟩
      rcases q with ⟨⟨qx1, qy1⟩, ⟨qx2, qy2⟩⟩
      simp_all

private theorem fastLineCons_eq (n : V) (h : Int) (tl : FList) :
    fastLineCons n h tl =
      .cons (fast ⟨n, h⟩).xp (fast ⟨n, h⟩).yp (fast ⟨n, h⟩).x (fast ⟨n, h⟩).y (fast ⟨n, h⟩).h tl := by
  unfold fastLineCons fast
  cases hnx : n.x <;> cases hny : n.y <;> simp

private theorem toFListAppend_append (l1 l2 : List Line) (acc : FList) :
    toFListAppend (l1 ++ l2) acc = toFListAppend l1 (toFListAppend l2 acc) := by
  induction l1 with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append]
    unfold toFListAppend
    dsimp only
    exact congrArg _ ih

private theorem certPathFList_eq (ps qs : List (V × V)) (endN : V) (ivE iwE : Nat) (tl : FList)
    (ms : List (V × Nat × Nat)) (n : V) (z : Int) :
    certPathFList ps qs endN ivE iwE tl ms n z =
      toFListAppend (certPath ps qs n z (ms ++ [(endN, ivE, iwE)])) tl := by
  induction ms generalizing n z with
  | nil =>
    simp only [List.nil_append]
    unfold certPathFList certPath
    dsimp only
    by_cases hd : 0 < n.det endN
    · have hgt : intGt0 (n.det endN) = true := (intGt0_iff _).mpr hd
      simp only [hgt, hd, ↓reduceIte]
      unfold toFListAppend
      dsimp only
      rw [fastLineCons_eq, fastLineCons_eq]
      cases hge : intGe0 ((pickLowerFast ps n endN ivE).1 + (pickLowerFast qs n.neg endN.neg iwE).1 - z)
      · have hlt : ¬ (0 ≤ (pickLowerFast ps n endN ivE).1 + (pickLowerFast qs n.neg endN.neg iwE).1 - z) := by
          intro h; have := (intGe0_iff _).mpr h; rw [hge] at this; cases this
        rw [min_eq_right (by omega)]
      · have hle := (intGe0_iff _).mp hge
        rw [min_eq_left (by omega)]
    · have hgt : intGt0 (n.det endN) = false := by
        cases h : intGt0 (n.det endN)
        · rfl
        · exact absurd ((intGt0_iff _).mp h) hd
      simp only [hgt, hd, ↓reduceIte]
      unfold toFListAppend
      dsimp only
      rw [fastLineCons_eq]
  | cons step rest ih =>
    rcases step with ⟨m, iv, iw⟩
    simp only [List.cons_append]
    unfold certPathFList certPath
    dsimp only
    by_cases hd : 0 < n.det m
    · have hgt : intGt0 (n.det m) = true := (intGt0_iff _).mpr hd
      simp only [hgt, hd, ↓reduceIte]
      unfold toFListAppend
      dsimp only
      rw [fastLineCons_eq]
      have htl : certPathFList ps qs endN ivE iwE tl rest m
          ((pickLowerFast ps n m iv).2 + (pickLowerFast qs n.neg m.neg iw).2) =
          toFListAppend (certPath ps qs m ((pickLowerFast ps n m iv).2 + (pickLowerFast qs n.neg m.neg iw).2)
            (rest ++ [(endN, ivE, iwE)])) tl := ih m _
      change FList.cons _ _ _ _ _ (certPathFList ps qs endN ivE iwE tl rest m _) =
             FList.cons _ _ _ _ _ (toFListAppend (certPath ps qs m _ (rest ++ [(endN, ivE, iwE)])) tl)
      rw [htl]
      cases hge : intGe0 ((pickLowerFast ps n m iv).1 + (pickLowerFast qs n.neg m.neg iw).1 - z)
      · have hlt : ¬ (0 ≤ (pickLowerFast ps n m iv).1 + (pickLowerFast qs n.neg m.neg iw).1 - z) := by
          intro h; have := (intGe0_iff _).mpr h; rw [hge] at this; cases this
        rw [min_eq_right (by omega)]
      · have hle := (intGe0_iff _).mp hge
        rw [min_eq_left (by omega)]
    · have hgt : intGt0 (n.det m) = false := by
        cases h : intGt0 (n.det m)
        · rfl
        · exact absurd ((intGt0_iff _).mp h) hd
      simp only [hgt, hd, ↓reduceIte]
      unfold toFListAppend
      dsimp only
      rw [fastLineCons_eq]

private theorem fastCertFList_eq (k l : K) (a b : Arc) (rc : RayCert) :
    fastCertFList (a.cloud k) (b.cloud l) rc =
      toFList (certTests k l a b
        (rc.upInit ++ [((X.smul 10000000).neg, rc.iv1, rc.iw1)])
        (rc.dnInit ++ [(X.smul 10000000, rc.iv2, rc.iw2)])) := by
  unfold fastCertFList toFList certTests
  rw [toFListAppend_append]
  have he : (⟨10000000, 0⟩ : V) = X.smul 10000000 := by decide
  have heNeg : (⟨-10000000, 0⟩ : V) = (X.smul 10000000).neg := by decide
  have h2e : (20000000000000000 : Int) = 200000000 * U := by decide
  rw [he, heNeg, h2e, certPathFList_eq, certPathFList_eq]

theorem pickLowerFast_sound {p : Pose} {a : Arc} (ha : Sweeps a p) (k : K) (n m : V) (idx : Nat) :
    Supports k p n m (pickLowerFast (a.cloud k) n m idx) := by
  unfold pickLowerFast
  rw [listGetPair_eq]
  cases h : (a.cloud k)[idx]? with
  | none =>
    refine ⟨0, body_zero _, ?_⟩
    cases hf : p.f <;> simp [Pose.act, hf, mir, conj, rot, dot]
  | some pt =>
    dsimp only
    cases hx : intGe0 (lower n pt)
    · refine ⟨0, body_zero _, ?_⟩
      cases hf : p.f <;> simp [Pose.act, hf, mir, conj, rot, dot]
    · cases hy : intGe0 (lower m pt)
      · refine ⟨0, body_zero _, ?_⟩
        cases hf : p.f <;> simp [Pose.act, hf, mir, conj, rot, dot]
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
        exact ⟨_, sample_body hu, ha.project _ _ ((intGe0_iff _).mp hx), ha.project _ _ ((intGe0_iff _).mp hy)⟩

theorem certPath_head {d : W} {ps qs : List (V × V)} {n : V} {z : Int} {rs : List (V × Nat × Nat)}
    (hf : ∀ s ∈ certPath ps qs n z rs, Fails d s) : (U : ℝ) * dot n.real d < z := by
  cases rs with
  | nil => exact hf ⟨n, z⟩ (List.mem_cons_self ..)
  | cons seg ms =>
    rcases seg with ⟨m, iv, iw⟩
    simp only [certPath] at hf
    split at hf
    · have h := hf _ (List.mem_cons_self ..)
      simp only [Fails, Int.cast_min, lt_min_iff] at h
      exact h.1
    · have h := hf _ (List.mem_cons_self ..)
      simp [Fails, dot, V.real] at h

theorem certSector_sound {a b : Arc} {p q : Pose} {k l : K} (hp : Sweeps a p) (hq : Sweeps b q)
    {f : W} (hn : f ≠ 0)
    (hs : ∀ v w, body k v → body l w → dot f (p.place v) ≤ dot f (q.place w))
    {n u : V} {iv iw : Nat} {z : Int} {us : List (V × Nat × Nat)}
    (hl : 0 ≤ cross n.real f) (hu : 0 ≤ cross f u.real)
    (bad : ∀ s ∈ certPath (a.cloud k) (b.cloud l) n z ((u, iv, iw) :: us), Fails (q.o - p.o) s) :
    False := by
  unfold certPath at bad
  dsimp only at bad
  split at bad
  · rename_i hc
    have h1 := bad _ (List.mem_cons_self ..)
    have h2 := certPath_head (fun s h => bad s (List.mem_cons_of_mem _ h))
    obtain ⟨v, hv, hx, hy⟩ := pickLowerFast_sound hp k n u iv
    obtain ⟨w, hw, hx', hy'⟩ := pickLowerFast_sound hq l n.neg u.neg iw
    have hi : 0 < cross n.real u.real := by rw [← V.real_det]; exact_mod_cast hc
    have hpos : (0 : ℝ) < U := by norm_num [U]
    have he := hs v w hv hw
    apply (not_lt_of_ge (sub_nonneg.mpr he))
    rw [← dot_sub]
    apply cross_block hn hi hl hu
    · simp only [Fails, Int.cast_min, lt_min_iff] at h1
      have hlo := h1.2
      simp only [Int.cast_add, dot_sub] at hlo
      rw [V.real_neg, dot_neg] at hx'
      apply neg_of_mul_neg_right _ hpos.le
      rw [dot_sub, Pose.place, Pose.place, dot_add, dot_add]
      linarith
    · rw [Int.cast_add, dot_sub] at h2
      rw [V.real_neg, dot_neg] at hy'
      apply neg_of_mul_neg_right _ hpos.le
      rw [dot_sub, Pose.place, Pose.place, dot_add, dot_add]
      linarith
  · have h := bad _ (List.mem_cons_self ..)
    simp [Fails, dot, V.real] at h

theorem certPath_sound {a b : Arc} {p q : Pose} {k l : K} (hp : Sweeps a p) (hq : Sweeps b q)
    {f : W} (hn : f ≠ 0)
    (hs : ∀ v w, body k v → body l w → dot f (p.place v) ≤ dot f (q.place w))
    {n e : V} (hl : 0 ≤ cross n.real f) (hr : 0 ≤ cross f e.real)
    (ms : List (V × Nat × Nat)) (iv iw : Nat) (z : Int)
    (hf : ∀ s ∈ certPath (a.cloud k) (b.cloud l) n z (ms ++ [(e, iv, iw)]), Fails (q.o - p.o) s) :
    False := by
  induction ms generalizing n z with
  | nil => exact certSector_sound hp hq hn hs hl hr (us := []) (z := z) hf
  | cons seg ms ih =>
    rcases seg with ⟨m, i1, i2⟩
    by_cases hh : 0 ≤ cross f m.real
    · exact certSector_sound hp hq hn hs hl hh (us := ms ++ [(e, iv, iw)]) (z := z) hf
    · simp only [List.cons_append, certPath] at hf
      split at hf
      · apply ih (n := m) (by unfold cross at *; linarith) _
        exact fun s h => hf s (List.mem_cons_of_mem _ h)
      · have h := hf _ (List.mem_cons_self ..)
        simp [Fails, dot, V.real] at h

theorem allFail_toFList {xp xm yp ym : Nat} {ls : List Line}
    (hf : (toFList ls).allFail xp xm yp ym = true) :
    ∀ s ∈ ls, ¬ ((if (fast s).xp then xp else xm) * (fast s).x +
                 (if (fast s).yp then yp else ym) * (fast s).y ≥ (fast s).h) := by
  induction ls with
  | nil => intro _ h; cases h
  | cons s rest ih =>
    simp only [toFList, toFListAppend, FList.allFail, nat_add_eq, nat_mul_eq] at hf
    intro t ht
    set rhs := (match (fast s).xp with | true => xp | false => xm) * (fast s).x +
               (match (fast s).yp with | true => yp | false => ym) * (fast s).y
    change (match Nat.ble (fast s).h rhs with | true => false | false => FList.allFail xp xm yp ym (toFList rest)) = true at hf
    have hble : Nat.ble (fast s).h rhs = false := by
      cases hb : Nat.ble (fast s).h rhs
      · rfl
      · rw [hb] at hf; cases hf
    rw [hble] at hf
    rcases List.mem_cons.mp ht with rfl | hmem
    · intro hge
      have hbt : Nat.ble (fast t).h rhs = true := by
        rw [nat_ble_eq_true]
        cases hxp : (fast t).xp <;> cases hyp : (fast t).yp <;> simp_all [rhs]
      rw [hble] at hbt; exact Bool.false_ne_true hbt
    · exact ih hf t hmem

theorem biased_allFail_all_fail {rx0B rx1B ry0B ry1B : Nat} {d : W}
    (hx1 : ((rx0B : Int) - 900000000 : ℝ) ≤ (U : ℝ) * d.1)
    (hx2 : (U : ℝ) * d.1 ≤ ((rx1B : Int) - 900000000 : ℝ))
    (hy1 : ((ry0B : Int) - 900000000 : ℝ) ≤ (U : ℝ) * d.2)
    (hy2 : (U : ℝ) * d.2 ≤ ((ry1B : Int) - 900000000 : ℝ))
    {ls : List Line}
    (hf : (toFList ls).allFail rx1B (Nat.sub 1800000000 rx0B) ry1B (Nat.sub 1800000000 ry0B) = true) :
    ∀ s ∈ ls, Fails d s := by
  intro s hs
  have hnf := allFail_toFList hf s hs
  have hrx1 : (((rx1B : Int) - 900000000) + 900000000).toNat = rx1B := by omega
  have hrx0 : (-((rx0B : Int) - 900000000) + 900000000).toNat = Nat.sub 1800000000 rx0B := by
    simp only [nat_sub_eq]; omega
  have hry1 : (((ry1B : Int) - 900000000) + 900000000).toNat = ry1B := by omega
  have hry0 : (-((ry0B : Int) - 900000000) + 900000000).toNat = Nat.sub 1800000000 ry0B := by
    simp only [nat_sub_eq]; omega
  have hx := extent_bound (n := s.n.x) (l := (rx1B : Int) - 900000000) (r := -((rx0B : Int) - 900000000))
    (v := (U : ℝ) * d.1) (by push_cast at hx2 ⊢; exact hx2) (by push_cast at hx1 ⊢; linarith)
  have hy := extent_bound (n := s.n.y) (l := (ry1B : Int) - 900000000) (r := -((ry0B : Int) - 900000000))
    (v := (U : ℝ) * d.2) (by push_cast at hy2 ⊢; exact hy2) (by push_cast at hy1 ⊢; linarith)
  by_contra hn
  apply hnf
  have hgoal : (s.h + 900000000 * ((s.n.x.natAbs : Int) + s.n.y.natAbs)).toNat ≤
      extent s.n.x ((rx1B : Int) - 900000000) (-((rx0B : Int) - 900000000)) +
      extent s.n.y ((ry1B : Int) - 900000000) (-((ry0B : Int) - 900000000)) := by
    rw [Int.toNat_le]
    unfold Fails dot V.real at hn
    have e : (s.h : ℝ) + 900000000 * ((s.n.x.natAbs : ℝ) + (s.n.y.natAbs : ℝ)) ≤
        (extent s.n.x ((rx1B : Int) - 900000000) (-((rx0B : Int) - 900000000)) : ℝ) +
        (extent s.n.y ((ry1B : Int) - 900000000) (-((ry0B : Int) - 900000000)) : ℝ) := by linarith
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    simpa using e
  simpa only [ge_iff_le, fast, extent, hrx1, hrx0, hry1, hry0] using hgoal

theorem fastCertFList_allFail_not_apart {k l : K} {a b : Arc} {p q : Pose} {rc : RayCert}
    (hp : Sweeps a p) (hq : Sweeps b q)
    {rx0B rx1B ry0B ry1B : Nat}
    (hx1 : ((rx0B : Int) - 900000000 : ℝ) ≤ (U : ℝ) * (q.o.1 - p.o.1))
    (hx2 : (U : ℝ) * (q.o.1 - p.o.1) ≤ ((rx1B : Int) - 900000000 : ℝ))
    (hy1 : ((ry0B : Int) - 900000000 : ℝ) ≤ (U : ℝ) * (q.o.2 - p.o.2))
    (hy2 : (U : ℝ) * (q.o.2 - p.o.2) ≤ ((ry1B : Int) - 900000000 : ℝ))
    (hf : (fastCertFList (a.cloud k) (b.cloud l) rc).allFail
      rx1B (Nat.sub 1800000000 rx0B) ry1B (Nat.sub 1800000000 ry0B) = true) :
    ¬ Apart k l p q := by
  intro hap
  obtain ⟨f, hn, hs⟩ := hap
  rw [fastCertFList_eq] at hf
  have hh := biased_allFail_all_fail (d := q.o - p.o) hx1 hx2 hy1 hy2 hf
  simp only [certTests, List.mem_append] at hh
  let e := X.smul 10000000
  rcases le_total 0 f.2 with hu | hu
  · apply certPath_sound hp hq hn hs (n := e) (e := e.neg) _ _ rc.upInit rc.iv1 rc.iw1
      (200000000 * U) (fun s h => hh s (.inl h))
    all_goals norm_num [cross, e, V.real, V.neg, V.smul, X]; linarith
  · apply certPath_sound hp hq hn hs (n := e.neg) (e := e) _ _ rc.dnInit rc.iv2 rc.iw2
      (200000000 * U) (fun s h => hh s (.inr h))
    all_goals norm_num [cross, e, V.real, V.neg, V.smul, X]; linarith

/-! ### 2. 列杀伤凸性 `ColKillConvex` 与 `verifyGeoShard` 正确性 -/

def ColKillConvex (k1 k2 : K) (stepY : Nat) (c1 : Col) (cols2 : List Col) (mask : Nat) : Prop :=
  ∀ tLo tHi, tLo ≤ tHi → tHi < c1.len →
    ∀ c2 ∈ cols2, ∀ t2 < c2.len,
      ((mask <<< tLo) &&& (mask <<< tHi)).testBit (c2.base + t2) = true →
      ∀ t, tLo ≤ t → t ≤ tHi →
        ∀ p q, Cell p (c1.arc, c1.box stepY t) → Cell q (c2.arc, c2.box stepY t2) →
          ¬ Apart k1 k2 p q

theorem ColKillConvex.zero (k1 k2 : K) (stepY : Nat) (c1 : Col) (cols2 : List Col) :
    ColKillConvex k1 k2 stepY c1 cols2 0 := by
  intro _ _ _ _ _ _ _ _ h
  simp at h

theorem strip_rect_not_apart {k1 k2 : K} {stepY : Nat} {c1 c2 : Col} {rc : RayCert}
    {rx0B rx1B ry0B ry1B : Nat} {lo hi : Int}
    (hfail : (fastCertFList (c1.arc.cloud k1) (c2.arc.cloud k2) rc).allFail
      rx1B (Nat.sub 1800000000 rx0B) ry1B (Nat.sub 1800000000 ry0B) = true)
    (hx0 : (rx0B : Int) - 900000000 ≤ (c2.xl : Int) - (c1.xh : Int))
    (hx1 : (c2.xh : Int) - (c1.xl : Int) ≤ (rx1B : Int) - 900000000)
    (hy0 : (ry0B : Int) - 900000000 ≤ ((c2.yl : Int) - (c1.yh : Int)) + lo * (stepY : Int))
    (hy1 : ((c2.yh : Int) - (c1.yl : Int)) + hi * (stepY : Int) ≤ (ry1B : Int) - 900000000)
    {t1 t2 : Nat} (hlo : lo ≤ (t2 : Int) - (t1 : Int)) (hhi : (t2 : Int) - (t1 : Int) ≤ hi)
    {p q : Pose} (hp : Cell p (c1.arc, c1.box stepY t1)) (hq : Cell q (c2.arc, c2.box stepY t2)) :
    ¬ Apart k1 k2 p q := by
  apply fastCertFList_allFail_not_apart hp.1 hq.1 _ _ _ _ hfail
  · have h1 := hp.2.2.1; have h2 := hq.2.1
    simp only [Col.box] at h1 h2
    have hx0' : ((rx0B : Int) - 900000000 : ℝ) ≤ (c2.xl : ℝ) - (c1.xh : ℝ) := by exact_mod_cast hx0
    push_cast at h1 h2 hx0' ⊢
    linarith
  · have h1 := hp.2.1; have h2 := hq.2.2.1
    simp only [Col.box] at h1 h2
    have hx1' : (c2.xh : ℝ) - (c1.xl : ℝ) ≤ ((rx1B : Int) - 900000000 : ℝ) := by exact_mod_cast hx1
    push_cast at h1 h2 hx1' ⊢
    linarith
  · have h1 := hp.2.2.2.2; have h2 := hq.2.2.2.1
    simp only [Col.box, nat_add_eq, nat_mul_eq] at h1 h2
    have hmul : (lo : ℝ) * (stepY : ℝ) ≤ ((t2 : ℝ) - (t1 : ℝ)) * (stepY : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast hlo
    have hy0' : ((ry0B : Int) - 900000000 : ℝ) ≤ ((c2.yl : ℝ) - (c1.yh : ℝ)) + (lo : ℝ) * (stepY : ℝ) := by
      exact_mod_cast hy0
    push_cast at h1 h2
    linarith
  · have h1 := hp.2.2.2.1; have h2 := hq.2.2.2.2
    simp only [Col.box, nat_add_eq, nat_mul_eq] at h1 h2
    have hmul : ((t2 : ℝ) - (t1 : ℝ)) * (stepY : ℝ) ≤ (hi : ℝ) * (stepY : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast hhi
    have hy1' : ((c2.yh : ℝ) - (c1.yl : ℝ)) + (hi : ℝ) * (stepY : ℝ) ≤ ((ry1B : Int) - 900000000 : ℝ) := by
      exact_mod_cast hy1
    push_cast at h1 h2
    linarith

theorem State7.ext {a b : State7} (h0 : a.m0 = b.m0) (h1 : a.m1 = b.m1)
    (h2 : a.m2 = b.m2) (h3 : a.m3 = b.m3) (h4 : a.m4 = b.m4) (h5 : a.m5 = b.m5)
    (h6 : a.m6 = b.m6) : a = b := by cases a; cases b; congr

/-- `checkTreeZeroOutside` 正确性：若 `i < maxIdx` 且 `t.get i ≠ 0`，则 `covered.testBit i = true`。 -/
theorem checkTreeZeroOutside_sound {maxIdx covered : Nat} {t : T16 Nat} {base stride : Nat}
    (h : checkTreeZeroOutside maxIdx covered t base stride = true)
    {i : Nat} (hi : i < maxIdx) (hmod : i % stride = base) (hpos : 0 < stride)
    (hne : t.get (i / stride) ≠ 0) :
    covered.testBit i = true := by
  induction t generalizing base stride with
  | leaf v =>
    unfold checkTreeZeroOutside at h
    simp only [T16.get] at hne
    have hbeqF : Nat.beq v 0 = false := by
      cases hb : Nat.beq v 0
      · rfl
      · exact absurd ((nat_beq_eq_true _ _).mp hb) hne
    dsimp only at h; rw [hbeqF] at h
    simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq] at h
    obtain ⟨⟨_, hmaxLe⟩, hcov⟩ := h
    have hq0 : i / stride = 0 := by
      have hdiv := Nat.div_add_mod i stride
      have hlt : stride * (i / stride) < stride := by omega
      cases hq : i / stride with
      | zero => rfl
      | succ k => rw [hq] at hlt; nlinarith
    have hieq : i = base := by
      have hdiv := Nat.div_add_mod i stride
      rw [hq0, hmod] at hdiv; omega
    rwa [hieq]
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
         ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    simp only [checkTreeZeroOutside, Bool.and_eq_true, nat_add_eq, nat_mul_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
    have hs16 : Nat.shiftLeft stride 4 = stride * 16 := by rw [nat_shl_eq, Nat.shiftLeft_eq]
    have hpos16 : 0 < Nat.shiftLeft stride 4 := by rw [hs16]; omega
    have hdiv : Nat.shiftRight (i / stride) 4 = i / Nat.shiftLeft stride 4 := by
      rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, hs16, Nat.div_div_eq_div_mul]
    have hland : Nat.land (i / stride) 15 = (i / stride) % 16 := by
      change (i / stride) &&& (2 ^ 4 - 1) = (i / stride) % 2 ^ 4
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have hrem : i % Nat.shiftLeft stride 4 = base + ((i / stride) % 16) * stride := by
      rw [hs16]
      have h1 := Nat.div_add_mod i stride
      have h2 := Nat.div_add_mod (i / stride) 16
      have hb : base < stride := by rw [← hmod]; exact Nat.mod_lt i hpos
      have hm16 : (i / stride) % 16 < 16 := Nat.mod_lt _ (by decide)
      have heq : i = (i / stride / 16) * (stride * 16) + (base + ((i / stride) % 16) * stride) := by
        nlinarith
      have hlt16 : base + ((i / stride) % 16) * stride < stride * 16 := by nlinarith
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt16]
    have hklt : Nat.land (i / stride) 15 < 16 := by rw [hland]; exact Nat.mod_lt _ (by decide)
    unfold T16.get at hne
    dsimp only at hne
    rw [hdiv] at hne
    generalize hkdef : Nat.land (i / stride) 15 = k at hklt hne
    have hkeq : k = (i / stride) % 16 := hkdef.symm.trans hland
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
                  k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ih0 h0 (by rw [hrem, ← hkeq]; simp) hpos16 hne
    · exact ih1 h1 (by rw [hrem, ← hkeq]; simp) hpos16 hne
    · exact ih2 h2 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih3 h3 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih4 h4 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih5 h5 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih6 h6 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih7 h7 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih8 h8 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih9 h9 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih10 h10 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih11 h11 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih12 h12 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih13 h13 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih14 h14 (by rw [hrem, ← hkeq]) hpos16 hne
    · exact ih15 h15 (by rw [hrem, ← hkeq]) hpos16 hne

theorem checkColTree_eq {colTree : T16 Col} {cols : List Col} {off : Nat}
    (h : checkColTree colTree cols off = true) :
    ∀ i (hi : i < cols.length), colTree.get (off + i) = cols[i] := by
  induction cols generalizing off with
  | nil => intro _ hi; cases hi
  | cons c rest ih =>
    unfold checkColTree at h
    simp only [Bool.and_eq_true, beq_iff_eq, nat_beq_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hf⟩, hi⟩, hd⟩, hxl⟩, hxh⟩, hyl⟩, hyh⟩, hix⟩, hiy⟩, hlen⟩, hbase⟩, hrest⟩ := h
    intro i hilt
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      exact col_eq_of_fields (arc_eq_of_fields hq hf hi hd) hxl hxh hyl hyh hix hiy hlen hbase
    | succ i =>
      have h1 := ih hrest i (Nat.lt_of_succ_lt_succ hilt)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1

theorem checkBLTree_eq {blTree : T16 Nat} {cols : List Col} {off : Nat}
    (h : checkBLTree blTree cols off = true) :
    ∀ i (hi : i < cols.length), blTree.get (off + i) = (cols[i]).base * 64 + (cols[i]).len := by
  induction cols generalizing off with
  | nil => intro _ hi; cases hi
  | cons c rest ih =>
    unfold checkBLTree at h; dsimp only at h
    cases hbeq : Nat.beq (blTree.get off) (Nat.add (Nat.shiftLeft c.base 6) c.len)
    · rw [hbeq] at h; cases h
    · rw [hbeq] at h
      have heq : blTree.get off = c.base * 64 + c.len := by
        have := (nat_beq_eq_true _ _).mp hbeq
        simp only [nat_add_eq, nat_shl_eq] at this
        rw [Nat.shiftLeft_eq] at this
        simpa using this
      intro i hilt
      cases i with
      | zero => simpa using heq
      | succ i =>
        have h1 := ih h i (Nat.lt_of_succ_lt_succ hilt)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1

/-! ### 3. 字节码虚拟机 `checkBC` 与分片 `checkBranchChunk` 正确性 -/

def kOf : Nat → K
  | 0 => .a
  | 1 => .e
  | 2 => .d
  | 3 => .c
  | 4 => .t
  | _ => .b

/-- 姿态 `p` 落入 `cols` 的唯一列与偏移 `(i, t)`，其全局位索引为 `idx = cols[i].base + t`。 -/
def ColPlaced (stepY : Nat) (cols : List Col) (p : Pose) (idx : Nat) : Prop :=
  ∃ (i : Nat) (hi : i < cols.length) (t : Nat),
    t < (cols[i]).len ∧ idx = (cols[i]).base + t ∧ Cell p ((cols[i]).arc, (cols[i]).box stepY t)

/-- 同一形状的列两两不交（从 `checkGroupsWf` 自动推出）：任意 `c1 ≠ c2` 在 `cols` 中位区间不交。 -/
def ColsDisjoint (cols : List Col) : Prop :=
  ∀ i (hi : i < cols.length) j (hj : j < cols.length), i ≠ j →
    (cols[i]).base + (cols[i]).len ≤ (cols[j]).base ∨
    (cols[j]).base + (cols[j]).len ≤ (cols[i]).base

structure LevelMatsValid (stepY : Nat) (colsVec : Nat → List Col) (lm : LevelMats) : Prop where
  disj : ∀ k < 6, ColsDisjoint (colsVec k)
  lenLt64 : ∀ k < 6, ∀ c ∈ colsVec k, c.len < 64
  blOk : ∀ u < 7, ∀ i (hi : i < (colsVec (varShape u)).length),
    lm.getBL u i = ((colsVec (varShape u))[i]).base * 64 + ((colsVec (varShape u))[i]).len
  blZeroOut : ∀ u < 7, ∀ i, (colsVec (varShape u)).length ≤ i → i < 65536 → (lm.getBL u i) % 64 = 0
  killOk : ∀ ku < 6, ∀ kv < 6, (ku ≠ kv ∨ ku = 4) →
    ∀ i (hi : i < (colsVec ku).length),
      ColKillConvex (kOf ku) (kOf kv) stepY ((colsVec ku)[i]) (colsVec kv) ((lm.getKillTree ku kv).get i)

structure ValidConfig7 (stepY : Nat) (colsVec : Nat → List Col) (symFG : Bool)
    (s : State7) (P : Nat → Pose) (x : Nat → Nat) : Prop where
  apart : ∀ u < 7, ∀ v < 7, u ≠ v → Apart (kOf (varShape u)) (kOf (varShape v)) (P u) (P v)
  placed : ∀ v < 7, ColPlaced stepY (colsVec (varShape v)) (P v) (x v)
  inState : ∀ v < 7, (s.get v).testBit (x v) = true
  ordFG : symFG = true → x 4 ≤ x 5

private theorem applySymKill_testBit {symFG : Bool} {u v idx j mask : Nat}
    (hm : mask.testBit j = true)
    (hord : symFG = true → (u = 4 → v = 5 → idx ≤ j) ∧ (u = 5 → v = 4 → j ≤ idx)) :
    (applySymKill symFG u v idx mask).testBit j = true := by
  unfold applySymKill
  cases hsym : symFG
  · exact hm
  · obtain ⟨h45, h54⟩ := hord hsym
    cases hu4 : Nat.beq u 4
    · cases hu5 : Nat.beq u 5
      · exact hm
      · cases hv4 : Nat.beq v 4
        · exact hm
        · have hji : j ≤ idx := h54 ((nat_beq_eq_true _ _).mp hu5) ((nat_beq_eq_true _ _).mp hv4)
          simp only [nat_land_eq, nat_sub_eq, nat_shl_eq, nat_add_eq]
          rw [Nat.testBit_and, hm, Bool.true_and, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
    · cases hv5 : Nat.beq v 5
      · exact hm
      · have hij : idx ≤ j := h45 ((nat_beq_eq_true _ _).mp hu4) ((nat_beq_eq_true _ _).mp hv5)
        simp only [nat_shl_eq, nat_shr_eq]
        rw [Nat.testBit_shiftLeft, decide_eq_true hij, Bool.true_and, Nat.testBit_shiftRight]
        have : idx + (j - idx) = j := by omega
        rwa [this]

private theorem bcStream_pop_lt (st : BCStream) : st.pop.1 < 65536 := by
  unfold BCStream.pop
  cases st.rem with
  | zero =>
    cases st.rest with
    | nil => dsimp only; decide
    | cons c cs =>
      dsimp only
      have : Nat.land c 65535 = c % 2 ^ 16 := by
        change c &&& (2 ^ 16 - 1) = c % 2 ^ 16
        exact Nat.and_two_pow_sub_one_eq_mod c 16
      rw [this]; exact Nat.mod_lt c (by decide)
  | succ r =>
    dsimp only
    have : Nat.land st.cur 65535 = st.cur % 2 ^ 16 := by
      change st.cur &&& (2 ^ 16 - 1) = st.cur % 2 ^ 16
      exact Nat.and_two_pow_sub_one_eq_mod st.cur 16
    rw [this]; exact Nat.mod_lt st.cur (by decide)

private theorem bl_lookup_col {stepY : Nat} {colsVec : Nat → List Col} {lm : LevelMats}
    (hvm : LevelMatsValid stepY colsVec lm) {u colIdx t : Nat} (hu : u < 7) (hbound : colIdx < 65536)
    (ht : t < Nat.land (lm.getBL u colIdx) 63) :
    ∃ (hi : colIdx < (colsVec (varShape u)).length),
      Nat.shiftRight (lm.getBL u colIdx) 6 = ((colsVec (varShape u))[colIdx]).base ∧
      Nat.land (lm.getBL u colIdx) 63 = ((colsVec (varShape u))[colIdx]).len := by
  have hmod : Nat.land (lm.getBL u colIdx) 63 = (lm.getBL u colIdx) % 64 := by
    change lm.getBL u colIdx &&& (2 ^ 6 - 1) = lm.getBL u colIdx % 2 ^ 6
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have hlt : colIdx < (colsVec (varShape u)).length := by
    by_contra hge
    have hz := hvm.blZeroOut u hu colIdx (Nat.le_of_not_lt hge) hbound
    rw [hmod, hz] at ht; omega
  have hbl := hvm.blOk u hu colIdx hlt
  have hku : varShape u < 6 := by
    unfold varShape; have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlen64 := hvm.lenLt64 _ hku _ (List.getElem_mem hlt)
  refine ⟨hlt, ?_, ?_⟩
  · rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, hbl]; change (_ * 64 + _) / 64 = _; omega
  · rw [hmod, hbl]; omega

private theorem kill_contradiction {stepY : Nat} {colsVec : Nat → List Col} {lm : LevelMats}
    (hvm : LevelMatsValid stepY colsVec lm) {symFG : Bool} {s : State7} {P : Nat → Pose} {x : Nat → Nat}
    (hvc : ValidConfig7 stepY colsVec symFG s P x)
    {u v colIdx tLo tHi t : Nat} (hu : u < 7) (hv : v < 7) (huv : u ≠ v)
    (hcol : colIdx < (colsVec (varShape u)).length)
    (hle : tLo ≤ tHi) (ht1 : tLo ≤ t) (ht2 : t ≤ tHi) (htHi : tHi < ((colsVec (varShape u))[colIdx]).len)
    (hx : x u = ((colsVec (varShape u))[colIdx]).base + t)
    (hkill : ((Nat.shiftLeft (lm.getKill u v colIdx) tLo) &&& (Nat.shiftLeft (lm.getKill u v colIdx) tHi)).testBit (x v) = true) :
    False := by
  have hku : varShape u < 6 := by
    unfold varShape; have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hkv : varShape v < 6 := by
    unfold varShape; have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpair : varShape u ≠ varShape v ∨ varShape u = 4 := by
    unfold varShape
    have h1 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
    have h2 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  obtain ⟨iu, hiu, tu, htu, hxu, hcellu⟩ := hvc.placed u hu
  obtain ⟨iv, hiv, tv, htv, hxv, hcellv⟩ := hvc.placed v hv
  -- By ColsDisjoint, iu = colIdx and tu = t!
  have hsameCol : iu = colIdx := by
    by_contra hne
    rcases hvm.disj _ hku iu hiu colIdx hcol hne with h1 | h2 <;> omega
  subst hsameCol
  have hsameT : tu = t := by omega
  subst hsameT
  have hconv := hvm.killOk _ hku _ hkv hpair iu hiu
  rw [hxv] at hkill
  exact hconv tLo tHi hle htHi ((colsVec (varShape v))[iv]) (List.getElem_mem hiv) tv htv hkill
    tu ht1 ht2 (P u) (P v) hcellu hcellv (hvc.apart u hu v hv huv)

private theorem narrowStateKill_valid {stepY : Nat} {colsVec : Nat → List Col} {lm : LevelMats}
    (hvm : LevelMatsValid stepY colsVec lm) {symFG : Bool} {s : State7} {P : Nat → Pose} {x : Nat → Nat}
    (hvc : ValidConfig7 stepY colsVec symFG s P x)
    {u colIdx t targets : Nat} (hu : u < 7)
    (hcol : colIdx < (colsVec (varShape u)).length)
    (ht : t < ((colsVec (varShape u))[colIdx]).len)
    (hx : x u = ((colsVec (varShape u))[colIdx]).base + t) :
    ValidConfig7 stepY colsVec symFG
      (narrowStateKill lm symFG u colIdx (((colsVec (varShape u))[colIdx]).base + t) t targets s) P x := by
  refine ⟨hvc.apart, hvc.placed, ?_, hvc.ordFG⟩
  intro v hv
  have hget : (narrowStateKill lm symFG u colIdx (((colsVec (varShape u))[colIdx]).base + t) t targets s).get v =
      narrowOneKill lm symFG u colIdx (((colsVec (varShape u))[colIdx]).base + t) t targets v (s.get v) := by
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hget]
  unfold narrowOneKill
  cases htg : Nat.beq (Nat.land targets (Nat.shiftLeft 1 v)) 0
  · cases hvu : Nat.beq v u
    · have huv : u ≠ v := fun he => by
        have : Nat.beq v u = true := (nat_beq_eq_true _ _).mpr he.symm
        rw [hvu] at this; cases this
      have hsv : (applySymKill symFG u v (((colsVec (varShape u))[colIdx]).base + t) (s.get v)).testBit (x v) = true := by
        apply applySymKill_testBit (hvc.inState v hv)
        intro hsym
        exact ⟨fun hu4 hv5 => by subst hu4; subst hv5; rw [← hx]; exact hvc.ordFG hsym,
               fun hu5 hv4 => by subst hu5; subst hv4; rw [← hx]; exact hvc.ordFG hsym⟩
      have hkF : (Nat.shiftLeft (lm.getKill u v colIdx) t).testBit (x v) = false := by
        cases hkb : (Nat.shiftLeft (lm.getKill u v colIdx) t).testBit (x v)
        · rfl
        · exfalso
          apply kill_contradiction hvm hvc hu hv huv hcol (le_refl t) (le_refl t) (le_refl t) ht hx
          rw [Nat.testBit_and, hkb]; rfl
      exact testBit_xor_land hsv hkF
    · exact hvc.inState v hv
  · exact hvc.inState v hv

private theorem checkBCBranches_sound {stepY : Nat} {colsVec : Nat → List Col} {lm : LevelMats}
    (hvm : LevelMatsValid stepY colsVec lm) {symFG : Bool}
    {subCheck : State7 → BCStream → Bool × BCStream}
    {P : Nat → Pose} {x : Nat → Nat}
    (hsub : ∀ s' st', (subCheck s' st').1 = true → ValidConfig7 stepY colsVec symFG s' P x → False)
    {u : Nat} {s : State7} (hu : u < 7) (hvc : ValidConfig7 stepY colsVec symFG s P x)
    (fuel : Nat) :
    ∀ colIdx cBase cLen acc st,
      (cLen = 0 ∨ ∃ (hi : colIdx < (colsVec (varShape u)).length),
        cBase = ((colsVec (varShape u))[colIdx]).base ∧ cLen = ((colsVec (varShape u))[colIdx]).len) →
      (checkBCBranches lm symFG subCheck u s fuel colIdx cBase cLen acc st).1 = true →
      (checkBCBranches lm symFG subCheck u s fuel colIdx cBase cLen acc st).2.1.testBit (x u) = true →
      acc.testBit (x u) = true := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [checkBCBranches] at h
  | succ fuel ih =>
    intro colIdx cBase cLen acc st hcolInv hok hbit
    unfold checkBCBranches at hok hbit
    dsimp only at hok hbit
    set p := st.pop
    set op := Nat.land p.1 7
    cases hble3 : Nat.ble op 3
    · rw [hble3] at hok hbit
      cases hop4 : Nat.beq op 4
      · rw [hop4] at hok hbit
        cases hop5 : Nat.beq op 5
        · rw [hop5] at hok hbit
          cases hop6 : Nat.beq op 6
          · -- op = 7 (SET_COL_LONG)
            rw [hop6] at hok hbit
            set p2 := p.2.pop
            set cIdx := p2.1
            set bl := lm.getBL u cIdx
            have hnewInv : Nat.land bl 63 = 0 ∨ ∃ (hi : cIdx < (colsVec (varShape u)).length),
                Nat.shiftRight bl 6 = ((colsVec (varShape u))[cIdx]).base ∧
                Nat.land bl 63 = ((colsVec (varShape u))[cIdx]).len := by
              by_cases hz : Nat.land bl 63 = 0
              · exact .inl hz
              · exact .inr (bl_lookup_col hvm hu (bcStream_pop_lt p.2) (Nat.pos_of_ne_zero hz))
            exact ih cIdx (Nat.shiftRight bl 6) (Nat.land bl 63) acc p2.2 hnewInv hok hbit
          · -- op = 6 (STEP)
            rw [hop6] at hok hbit
            set t := Nat.land (Nat.shiftRight p.1 3) 31
            set targets := Nat.land (Nat.shiftRight p.1 8) 127
            cases htLen : Nat.ble (Nat.add t 1) cLen
            · rw [htLen] at hok; cases hok
            · rw [htLen] at hok hbit
              have htLt : t < cLen := by have := (nat_ble_eq_true _ _).mp htLen; simp only [nat_add_eq] at this; omega
              rcases hcolInv with rfl | ⟨hcol, rfl, rfl⟩
              · omega
              · set idx := Nat.add ((colsVec (varShape u))[colIdx]).base t
                set s' := narrowStateKill lm symFG u colIdx idx t targets s
                set sub := subCheck s' p.2
                cases hsub1 : sub.1
                · rw [hsub1] at hok; cases hok
                · rw [hsub1] at hok hbit
                  have hacc' := ih colIdx _ _ (Nat.lor acc (Nat.shiftLeft 1 idx)) sub.2
                    (.inr ⟨hcol, rfl, rfl⟩) hok hbit
                  simp only [nat_lor_eq, nat_shl_eq] at hacc'
                  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
                      Bool.or_eq_true, decide_eq_true_eq] at hacc'
                  rcases hacc' with ha | heq
                  · exact ha
                  · exfalso
                    exact hsub s' p.2 hsub1 (narrowStateKill_valid hvm hvc hu hcol htLt heq.symm)
        · -- op = 5 (DEAD_RANGE)
          rw [hop5] at hok hbit
          set tLo := Nat.land (Nat.shiftRight p.1 3) 31
          set tHi := Nat.land (Nat.shiftRight p.1 8) 31
          set v := Nat.land (Nat.shiftRight p.1 13) 7
          cases hleB : Nat.ble tLo tHi
          · rw [hleB] at hok; cases hok
          · rw [hleB] at hok hbit
            cases htHiB : Nat.ble (Nat.add tHi 1) cLen
            · rw [htHiB] at hok; cases hok
            · rw [htHiB] at hok hbit
              cases hvB : Nat.ble v 6
              · rw [hvB] at hok; cases hok
              · rw [hvB] at hok hbit
                cases hvuB : Nat.beq v u
                · rw [hvuB] at hok hbit
                  have hle : tLo ≤ tHi := (nat_ble_eq_true _ _).mp hleB
                  have htHiLt : tHi < cLen := by have := (nat_ble_eq_true _ _).mp htHiB; simp only [nat_add_eq] at this; omega
                  have hv : v < 7 := by have := (nat_ble_eq_true _ _).mp hvB; omega
                  have huv : u ≠ v := fun he => by
                    have : Nat.beq v u = true := (nat_beq_eq_true _ _).mpr he.symm
                    rw [hvuB] at this; cases this
                  rcases hcolInv with rfl | ⟨hcol, rfl, rfl⟩
                  · omega
                  · set tCol := lm.getKill u v colIdx
                    set k := Nat.land (Nat.shiftLeft tCol tLo) (Nat.shiftLeft tCol tHi)
                    set sv := s.get v
                    cases hkillB : Nat.beq (Nat.land sv k) sv
                    · rw [hkillB] at hok; cases hok
                    · rw [hkillB] at hok hbit
                      have hland : Nat.land sv k = sv := (nat_beq_eq_true _ _).mp hkillB
                      set span := Nat.sub (Nat.add tHi 1) tLo
                      set bits := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 span) 1)
                                    (Nat.add ((colsVec (varShape u))[colIdx]).base tLo)
                      have hacc' := ih colIdx _ _ (Nat.lor acc bits) p.2
                        (.inr ⟨hcol, rfl, rfl⟩) hok hbit
                      simp only [nat_lor_eq] at hacc'
                      rw [Nat.testBit_or, Bool.or_eq_true] at hacc'
                      rcases hacc' with ha | hbits
                      · exact ha
                      · exfalso
                        rw [testBit_bitRun, decide_eq_true_eq] at hbits
                        dsimp only [span] at hbits
                        simp only [nat_add_eq, nat_sub_eq] at hbits
                        set t := x u - ((colsVec (varShape u))[colIdx]).base
                        have hxu : x u = ((colsVec (varShape u))[colIdx]).base + t := by omega
                        have hkBit := testBit_land_self hland (hvc.inState v hv)
                        exact kill_contradiction hvm hvc hu hv huv hcol hle (by omega) (by omega) htHiLt hxu hkBit
                · rw [hvuB] at hok; cases hok
      · -- op = 4 (DEAD)
        rw [hop4] at hok hbit
        set t := Nat.land (Nat.shiftRight p.1 3) 31
        set v := Nat.land (Nat.shiftRight p.1 8) 7
        cases htLen : Nat.ble (Nat.add t 1) cLen
        · rw [htLen] at hok; cases hok
        · rw [htLen] at hok hbit
          cases hvB : Nat.ble v 6
          · rw [hvB] at hok; cases hok
          · rw [hvB] at hok hbit
            cases hvuB : Nat.beq v u
            · rw [hvuB] at hok hbit
              have htLt : t < cLen := by have := (nat_ble_eq_true _ _).mp htLen; simp only [nat_add_eq] at this; omega
              have hv : v < 7 := by have := (nat_ble_eq_true _ _).mp hvB; omega
              have huv : u ≠ v := fun he => by
                have : Nat.beq v u = true := (nat_beq_eq_true _ _).mpr he.symm
                rw [hvuB] at this; cases this
              rcases hcolInv with rfl | ⟨hcol, rfl, rfl⟩
              · omega
              · set idx := Nat.add ((colsVec (varShape u))[colIdx]).base t
                set sv := applySymKill symFG u v idx (s.get v)
                set k := Nat.shiftLeft (lm.getKill u v colIdx) t
                cases hkillB : Nat.beq (Nat.land sv k) sv
                · rw [hkillB] at hok; cases hok
                · rw [hkillB] at hok hbit
                  have hland : Nat.land sv k = sv := (nat_beq_eq_true _ _).mp hkillB
                  have hacc' := ih colIdx _ _ (Nat.lor acc (Nat.shiftLeft 1 idx)) p.2
                    (.inr ⟨hcol, rfl, rfl⟩) hok hbit
                  simp only [nat_lor_eq, nat_shl_eq] at hacc'
                  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
                      Bool.or_eq_true, decide_eq_true_eq] at hacc'
                  rcases hacc' with ha | heq
                  · exact ha
                  · exfalso
                    have hsvBit : sv.testBit (x v) = true := by
                      apply applySymKill_testBit (hvc.inState v hv)
                      intro hsym
                      exact ⟨fun hu4 hv5 => by subst hu4; rw [hv5, heq]; exact hvc.ordFG hsym,
                             fun hu5 hv4 => by subst hu5; rw [hv4, heq]; exact hvc.ordFG hsym⟩
                    have hkBit := testBit_land_self hland hsvBit
                    apply kill_contradiction hvm hvc hu hv huv hcol (le_refl t) (le_refl t) (le_refl t) htLt heq.symm
                    rw [Nat.testBit_and, hkBit]; rfl
            · rw [hvuB] at hok; cases hok
    · rw [hble3] at hok hbit
      cases hop0 : Nat.beq op 0
      · rw [hop0] at hok hbit
        cases hop3 : Nat.beq op 3
        · rw [hop3] at hok; cases hok
        · -- op = 3 (SET_COL)
          rw [hop3] at hok hbit
          set cIdx := Nat.shiftRight p.1 3
          set bl := lm.getBL u cIdx
          have hcIdxLt : cIdx < 65536 := by
            have h1 := bcStream_pop_lt st
            change Nat.shiftRight p.1 3 < 65536
            rw [nat_shr_eq, Nat.shiftRight_eq_div_pow]
            exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1
          have hnewInv : Nat.land bl 63 = 0 ∨ ∃ (hi : cIdx < (colsVec (varShape u)).length),
              Nat.shiftRight bl 6 = ((colsVec (varShape u))[cIdx]).base ∧
              Nat.land bl 63 = ((colsVec (varShape u))[cIdx]).len := by
            by_cases hz : Nat.land bl 63 = 0
            · exact .inl hz
            · exact .inr (bl_lookup_col hvm hu hcIdxLt (Nat.pos_of_ne_zero hz))
          exact ih cIdx (Nat.shiftRight bl 6) (Nat.land bl 63) acc p.2 hnewInv hok hbit
      · -- op = 0 (END_SPLIT)
        rw [hop0] at hbit; exact hbit

theorem checkBC_sound {stepY : Nat} {colsVec : Nat → List Col} {lm : LevelMats}
    (hvm : LevelMatsValid stepY colsVec lm) {symFG : Bool} {brFuel : Nat}
    {P : Nat → Pose} {x : Nat → Nat} (depth : Nat) :
    ∀ s st, (checkBC lm symFG brFuel depth s st).1 = true →
      ValidConfig7 stepY colsVec symFG s P x → False := by
  induction depth with
  | zero => intro _ _ h; simp [checkBC] at h
  | succ depth ih =>
    intro s st hok hvc
    unfold checkBC at hok
    dsimp only at hok
    set p := st.pop
    set op := Nat.land p.1 7
    cases hop1 : Nat.beq op 1
    · rw [hop1] at hok
      cases hop2 : Nat.beq op 2
      · rw [hop2] at hok; cases hok
      · rw [hop2] at hok
        set u := Nat.land (Nat.shiftRight p.1 3) 7
        cases hu6 : Nat.ble u 6
        · rw [hu6] at hok; cases hok
        · rw [hu6] at hok
          have hu : u < 7 := by have := (nat_ble_eq_true _ _).mp hu6; omega
          set res := checkBCBranches lm symFG (checkBC lm symFG brFuel depth) u s brFuel 0 0 0 0 p.2
          change (match res.1 with
            | true => (Nat.beq (Nat.land (s.get u) res.2.1) (s.get u), res.2.2)
            | false => (false, res.2.2)).1 = true at hok
          cases hres1 : res.1
          · rw [hres1] at hok; cases hok
          · rw [hres1] at hok
            have hland : Nat.land (s.get u) res.2.1 = s.get u := (nat_beq_eq_true _ _).mp hok
            have hbit := testBit_land_self hland (hvc.inState u hu)
            have h0 := checkBCBranches_sound hvm ih hu hvc brFuel 0 0 0 0 p.2 (.inl rfl) hres1 hbit
            simp at h0
    · rw [hop1] at hok
      set v := Nat.land (Nat.shiftRight p.1 3) 7
      cases hv6 : Nat.ble v 6
      · rw [hv6] at hok; cases hok
      · rw [hv6] at hok
        have hv : v < 7 := by have := (nat_ble_eq_true _ _).mp hv6; omega
        have hz : s.get v = 0 := (nat_beq_eq_true _ _).mp hok
        have hb := hvc.inState v hv
        rw [hz, Nat.zero_testBit] at hb
        exact Bool.false_ne_true hb

theorem checkBranchChunk_sound {stepY : Nat} {colsVec : Nat → List Col} {lm : LevelMats}
    (hvm : LevelMatsValid stepY colsVec lm) {symFG : Bool} {u : Nat} {s : State7}
    {brFuel : Nat} {chunks : List Nat} {expectedCovered : Nat}
    (hchk : checkBranchChunk lm symFG u s brFuel chunks expectedCovered = true)
    {P : Nat → Pose} {x : Nat → Nat} (hvc : ValidConfig7 stepY colsVec symFG s P x) :
    expectedCovered.testBit (x u) = false := by
  unfold checkBranchChunk at hchk
  cases hu6 : Nat.ble u 6
  · rw [hu6] at hchk; cases hchk
  · rw [hu6] at hchk
    have hu : u < 7 := by have := (nat_ble_eq_true _ _).mp hu6; omega
    dsimp only at hchk
    set res := checkBCBranches lm symFG (checkBC lm symFG brFuel 8) u s brFuel 0 0 0 0 (BCStream.init chunks)
    cases hok : res.1
    · rw [hok] at hchk; cases hchk
    · rw [hok] at hchk
      have heq : res.2.1 = expectedCovered := (nat_beq_eq_true _ _).mp hchk
      cases hb : expectedCovered.testBit (x u)
      · rfl
      · exfalso
        rw [← heq] at hb
        have h0 := checkBCBranches_sound hvm (checkBC_sound hvm 8) hu hvc brFuel 0 0 0 0 (BCStream.init chunks) (.inl rfl) hok hb
        simp at h0

theorem branchChunksOk_sound {stepY : Nat} {colsVec : Nat → List Col} {lm : LevelMats}
    (hvm : LevelMatsValid stepY colsVec lm) {symFG : Bool} {u : Nat} {s : State7} {cov : Nat}
    (h : BranchChunksOk lm symFG u s cov)
    {P : Nat → Pose} {x : Nat → Nat} (hvc : ValidConfig7 stepY colsVec symFG s P x) :
    cov.testBit (x u) = false := by
  induction h with
  | single _ _ _ hchk => exact checkBranchChunk_sound hvm hchk hvc
  | union _ _ heq ih1 ih2 =>
    have h12 := (nat_beq_eq_true _ _).mp heq
    rw [← h12]
    simp only [nat_lor_eq]
    rw [Nat.testBit_or, ih1 hvc, ih2 hvc]; rfl
  | @step u s colIdx t targets u' s' cov' bitCov hchk _ ih =>
    unfold checkStepSplit at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, nat_ble_eq_true, nat_beq_eq_true, nat_add_eq] at hchk
    obtain ⟨⟨⟨hu6, hu'6⟩, hcol65⟩, htLen, hbitEq, ⟨⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩, hm6⟩, hcov'⟩ := hchk
    have hu : u < 7 := by omega
    have hu' : u' < 7 := by omega
    cases hb : bitCov.testBit (x u)
    · rfl
    · exfalso
      rw [← hbitEq, nat_shl_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      obtain ⟨hcolLt, hbaseEq, hlenEq⟩ := bl_lookup_col (colIdx := colIdx) (t := t) hvm hu hcol65 htLen
      have htLt : t < ((colsVec (varShape u))[colIdx]).len := by omega
      have hxu : x u = ((colsVec (varShape u))[colIdx]).base + t := by rw [← hb, hbaseEq]
      have hvcN := narrowStateKill_valid (targets := targets) hvm hvc hu hcolLt htLt hxu
      have hsEq : narrowStateKill lm symFG u colIdx (((colsVec (varShape u))[colIdx]).base + t) t targets s = s' := by
        rw [← hbaseEq]
        apply State7.ext <;> assumption
      rw [hsEq] at hvcN
      have hinU' := testBit_land_self hcov' (hvcN.inState u' hu')
      rw [ih hvcN] at hinU'
      exact Bool.false_ne_true hinU'

/-- 合并多个并行分片的结果，彻底反驳初始状态 `s`！ -/
theorem refute_by_chunks {stepY : Nat} {colsVec : Nat → List Col} {symFG : Bool}
    {u : Nat} {s : State7} {covUnion : Nat}
    (hu : u < 7)
    (hcov : Nat.beq (Nat.land (s.get u) covUnion) (s.get u) = true)
    (href : ∀ P x, ValidConfig7 stepY colsVec symFG s P x → covUnion.testBit (x u) = false)
    {P : Nat → Pose} {x : Nat → Nat} (hvc : ValidConfig7 stepY colsVec symFG s P x) :
    False := by
  have hbit := testBit_land_self ((nat_beq_eq_true _ _).mp hcov) (hvc.inState u hu)
  rw [href P x hvc] at hbit
  exact Bool.false_ne_true hbit

/-! ### 4. 第 0 层覆盖、层间细化覆盖与级联剪枝 -/

theorem allBitsCols_testBit {cols : List Col} {acc : Nat} {c : Col} {t : Nat}
    (hc : c ∈ cols) (ht : t < c.len) :
    (allBitsCols cols acc).testBit (c.base + t) = true := by
  have hmono : ∀ l a b, a.testBit b = true → (allBitsCols l a).testBit b = true := by
    intro l
    induction l with
    | nil => intro a b h; exact h
    | cons x xs ih =>
      intro a b h
      apply ih
      simp only [nat_lor_eq]
      rw [Nat.testBit_or, h, Bool.true_or]
  induction cols generalizing acc with
  | nil => cases hc
  | cons x xs ih =>
    unfold allBitsCols
    rcases List.mem_cons.mp hc with rfl | hm
    · apply hmono
      simp only [nat_lor_eq]
      rw [Nat.testBit_or, testBit_bitRun]
      simp [show c.base ≤ c.base + t by omega, show c.base + t < c.base + c.len by omega]
    · exact ih hm

private theorem col_y_cover {stepY : Nat} (_hstep : 0 < stepY) {c : Col} {y : ℝ}
    (hlen : 1 ≤ c.len) (hstepY : c.yl + stepY ≤ c.yh ∨ c.len = 1)
    (hy1 : (c.yl : ℝ) ≤ y) (hy2 : y ≤ (c.yh : ℝ) + ((c.len - 1 : Nat) : ℝ) * (stepY : ℝ)) :
    ∃ t < c.len,
      (((Nat.add c.yl (Nat.mul t stepY) : Nat) : Int) : ℝ) ≤ y ∧
      y ≤ (((Nat.add c.yh (Nat.mul t stepY) : Nat) : Int) : ℝ) := by
  rcases hstepY with hgap | h1
  · by_cases hlast : ((c.yl : ℝ) + ((c.len - 1 : Nat) : ℝ) * (stepY : ℝ)) ≤ y
    · refine ⟨c.len - 1, by omega, ?_, ?_⟩
      · simp only [Int.cast_natCast, nat_add_eq, nat_mul_eq]; push_cast; exact hlast
      · simp only [Int.cast_natCast, nat_add_eq, nat_mul_eq]; push_cast; exact hy2
    · have hlt : y < (c.yl : ℝ) + ((c.len - 1 : Nat) : ℝ) * (stepY : ℝ) := not_le.mp hlast
      have hpos : 0 < c.len - 1 := by
        by_contra h0
        have heq : c.len - 1 = 0 := by omega
        rw [heq] at hlt; simp at hlt; linarith
      obtain ⟨t, ht, h1, h2⟩ := crossing (fun i => ((c.yl : ℝ) + (i : ℝ) * (stepY : ℝ)) - y) hpos
        (by simp [hy1]) (by linarith)
      refine ⟨t, by omega, ?_, ?_⟩
      · simp only [Int.cast_natCast, nat_add_eq, nat_mul_eq]; push_cast; linarith
      · have hgapR : (c.yl : ℝ) + (stepY : ℝ) ≤ (c.yh : ℝ) := by exact_mod_cast hgap
        simp only [Int.cast_natCast, nat_add_eq, nat_mul_eq]; push_cast at h2 ⊢; linarith
  · refine ⟨0, by omega, ?_, ?_⟩
    · simp only [Int.cast_natCast, nat_add_eq, nat_mul_eq, Nat.zero_mul, Nat.add_zero]; exact hy1
    · rw [h1] at hy2
      simp only [Int.cast_natCast, nat_add_eq, nat_mul_eq, Nat.zero_mul, Nat.add_zero]
      simpa using hy2

private theorem checkYStrip_sound {stepY : Nat} (hstep : 0 < stepY)
    {curY targetY xl xh : Nat} {a : Arc} {cols afterY : List Col}
    (hok : checkYStrip stepY curY targetY xl xh a cols = (true, afterY))
    {p : Pose} (hsw : Sweeps a p)
    (hx1 : (xl : ℝ) ≤ (U : ℝ) * p.o.1) (hx2 : (U : ℝ) * p.o.1 ≤ (xh : ℝ))
    (hy1 : (curY : ℝ) ≤ (U : ℝ) * p.o.2) (hy2 : (U : ℝ) * p.o.2 ≤ (targetY : ℝ))
    (hstrict : curY < targetY ∨ (curY : ℝ) < (U : ℝ) * p.o.2) :
    ∃ c ∈ cols, ∃ t < c.len, Cell p (c.arc, c.box stepY t) := by
  induction cols generalizing curY with
  | nil =>
    simp only [checkYStrip, Prod.mk.injEq, nat_ble_eq_true] at hok
    have hle : (targetY : ℝ) ≤ (curY : ℝ) := by exact_mod_cast hok.1
    rcases hstrict with hlt | hlt
    · have : (curY : ℝ) < (targetY : ℝ) := by exact_mod_cast hlt
      linarith
    · linarith
  | cons c rest ih =>
    unfold checkYStrip at hok
    split at hok
    · rename_i hmatch
      simp only [Bool.and_eq_true, nat_beq_eq_true, beq_iff_eq] at hmatch
      obtain ⟨⟨⟨⟨⟨hxl, hxh⟩, hq⟩, hf⟩, hi⟩, hd⟩ := hmatch
      have harc : c.arc = a := arc_eq_of_fields hq hf hi hd
      split at hok
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, nat_ble_eq_true, nat_beq_eq_true, nat_add_eq] at hcond
        obtain ⟨⟨hyl, hstepC⟩, hlen1⟩ := hcond
        set nextY := Nat.add c.yh (Nat.mul (Nat.sub c.len 1) stepY)
        by_cases hcov : (U : ℝ) * p.o.2 ≤ (nextY : ℝ)
        · have hy1' : (c.yl : ℝ) ≤ (U : ℝ) * p.o.2 := le_trans (by exact_mod_cast hyl) hy1
          have hy2' : (U : ℝ) * p.o.2 ≤ (c.yh : ℝ) + ((c.len - 1 : Nat) : ℝ) * (stepY : ℝ) := by
            have hnext : (nextY : ℝ) = (c.yh : ℝ) + ((c.len - 1 : Nat) : ℝ) * (stepY : ℝ) := by
              dsimp only [nextY]; simp only [nat_add_eq, nat_mul_eq, nat_sub_eq]; push_cast; rfl
            linarith
          obtain ⟨t, ht, hty1, hty2⟩ := col_y_cover hstep hlen1 hstepC hy1' hy2'
          refine ⟨c, List.mem_cons_self .., t, ht, ?_, ?_⟩
          · rwa [harc]
          · simp only [R.contains, Col.box, Int.cast_natCast]
            rw [hxl, hxh]
            exact ⟨hx1, hx2, by simpa using hty1, by simpa using hty2⟩
        · have hgt : (nextY : ℝ) < (U : ℝ) * p.o.2 := not_le.mp hcov
          have hmaxLe : ((max curY nextY : Nat) : ℝ) ≤ (U : ℝ) * p.o.2 := by
            rw [Nat.cast_max]; exact max_le hy1 hgt.le
          have hstrict' : max curY nextY < targetY ∨ ((max curY nextY : Nat) : ℝ) < (U : ℝ) * p.o.2 := by
            rcases lt_or_eq_of_le hy1 with hlt | heq
            · right; rw [Nat.cast_max]; exact max_lt hlt hgt
            · left
              have hleCur : nextY ≤ curY := by
                apply (Nat.cast_le (α := ℝ)).mp; linarith
              rw [max_eq_left hleCur]
              rcases hstrict with hlt | hlt
              · exact hlt
              · linarith
          obtain ⟨c', hc'm, t, ht, hcell⟩ := ih hok hmaxLe hstrict'
          exact ⟨c', List.mem_cons_of_mem _ hc'm, t, ht, hcell⟩
      · simp at hok
    · simp only [Prod.mk.injEq, nat_ble_eq_true] at hok
      have hle : (targetY : ℝ) ≤ (curY : ℝ) := by exact_mod_cast hok.1
      rcases hstrict with hlt | hlt
      · have : (curY : ℝ) < (targetY : ℝ) := by exact_mod_cast hlt
        linarith
      · linarith

private theorem checkYStrip_tail_sub {stepY : Nat} {curY targetY xl xh : Nat} {a : Arc}
    {cols afterY : List Col} (h : checkYStrip stepY curY targetY xl xh a cols = (true, afterY)) :
    ∀ c ∈ afterY, c ∈ cols := by
  induction cols generalizing curY with
  | nil => simp only [checkYStrip, Prod.mk.injEq] at h; rw [← h.2]; intro _ hm; cases hm
  | cons c rest ih =>
    unfold checkYStrip at h
    split at h
    · split at h
      · intro x hx; exact List.mem_cons_of_mem _ (ih h x hx)
      · simp at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]; intro _ hm; exact hm

private theorem checkXStrips_sound {stepY : Nat} (hstep : 0 < stepY)
    {curX targetX yl yh : Nat} {a : Arc} {fuel : Nat} {cols : List Col}
    (hok : checkXStrips stepY curX targetX yl yh a fuel cols = true)
    {p : Pose} (hsw : Sweeps a p)
    (hx1 : (curX : ℝ) ≤ (U : ℝ) * p.o.1) (hx2 : (U : ℝ) * p.o.1 ≤ (targetX : ℝ))
    (hy1 : (yl : ℝ) ≤ (U : ℝ) * p.o.2) (hy2 : (U : ℝ) * p.o.2 ≤ (yh : ℝ))
    (hylh : yl < yh)
    (hstrict : curX < targetX ∨ (curX : ℝ) < (U : ℝ) * p.o.1) :
    ∃ c ∈ cols, ∃ t < c.len, Cell p (c.arc, c.box stepY t) := by
  induction fuel generalizing curX cols with
  | zero =>
    simp only [checkXStrips, nat_ble_eq_true] at hok
    have hle : (targetX : ℝ) ≤ (curX : ℝ) := by exact_mod_cast hok
    rcases hstrict with hlt | hlt
    · have : (curX : ℝ) < (targetX : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    · linarith
  | succ fuel ih =>
    cases cols with
    | nil =>
      simp only [checkXStrips, nat_ble_eq_true] at hok
      have hle : (targetX : ℝ) ≤ (curX : ℝ) := by exact_mod_cast hok
      rcases hstrict with hlt | hlt
      · have : (curX : ℝ) < (targetX : ℝ) := Nat.cast_lt.mpr hlt
        linarith
      · linarith
    | cons c rest =>
      unfold checkXStrips at hok
      split at hok
      · rename_i hge
        have hle : (targetX : ℝ) ≤ (curX : ℝ) := by exact_mod_cast ((nat_ble_eq_true _ _).mp hge)
        rcases hstrict with hlt | hlt
        · have : (curX : ℝ) < (targetX : ℝ) := Nat.cast_lt.mpr hlt
          linarith
        · linarith
      · split at hok
        · rename_i hxl
          have hxlLe : c.xl ≤ curX := (nat_ble_eq_true _ _).mp hxl
          cases hys : checkYStrip stepY yl yh c.xl c.xh a (c :: rest) with
          | mk okY afterY =>
            rw [hys] at hok
            cases okY
            · simp at hok
            · dsimp only at hok
              by_cases hcovX : (U : ℝ) * p.o.1 ≤ (c.xh : ℝ)
              · exact checkYStrip_sound hstep hys hsw (le_trans (by exact_mod_cast hxlLe) hx1) hcovX hy1 hy2 (.inl hylh)
              · have hgt : (c.xh : ℝ) < (U : ℝ) * p.o.1 := not_le.mp hcovX
                have hmaxLe : ((max curX c.xh : Nat) : ℝ) ≤ (U : ℝ) * p.o.1 := by
                  rw [Nat.cast_max]; exact max_le hx1 hgt.le
                have hstrict' : max curX c.xh < targetX ∨ ((max curX c.xh : Nat) : ℝ) < (U : ℝ) * p.o.1 := by
                  rcases lt_or_eq_of_le hx1 with hlt | heq
                  · right; rw [Nat.cast_max]; exact max_lt hlt hgt
                  · left
                    have hleCur : c.xh ≤ curX := by apply (Nat.cast_le (α := ℝ)).mp; linarith
                    rw [max_eq_left hleCur]
                    rcases hstrict with hlt | hlt
                    · exact hlt
                    · linarith
                obtain ⟨c', hc'm, t, ht, hcell⟩ := ih hok hmaxLe hstrict'
                exact ⟨c', checkYStrip_tail_sub hys c' hc'm, t, ht, hcell⟩
        · simp at hok

theorem Pilot.firstCover_sound {k : K} {stepY : Nat} (hstep : 0 < stepY) {gs : List ArcGroup}
    (hinit : Pilot.firstCover k stepY gs = true) {p : Pose} (hn : Normal k p) (hb : Inside k p) :
    ∃ idx, ColPlaced stepY (allCols gs) p idx ∧ (allBitsCols (allCols gs) 0).testBit idx = true := by
  unfold Pilot.firstCover at hinit
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hinit
  obtain ⟨hlen, hall⟩ := hinit
  -- Find an arc a ∈ Pilot.firstArcs k with Sweeps a p
  have harc : ∃ a ∈ Pilot.firstArcs k, Sweeps a p := by
    let d := if k = .b then 10 else (14 : Nat)
    by_cases he : k = .e
    · have hu := hn.disk he
      exact ⟨diskArc, by simp [Pilot.firstArcs, he], hu.2, .inl ⟨rfl, hu.1⟩⟩
    · have hd : 2 < d := by unfold d; split <;> decide
      rw [Normal, ite_eq_right he] at hn
      obtain ⟨q, hq, hs⟩ := hn
      obtain ⟨i, hi, ha⟩ := sector_covers hd hs
      refine ⟨⟨q, p.f, i, d⟩, ?_, ha⟩
      simp only [Pilot.firstArcs, he, ↓reduceIte]
      exact List.mem_flatMap.mpr ⟨(q, p.f), hq, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩
  obtain ⟨a, haMem, hsw⟩ := harc
  obtain ⟨idxA, hidxA, rfl⟩ := List.mem_iff_getElem.mp haMem
  have hidxG : idxA < gs.length := by omega
  have hzipMem : ((Pilot.firstArcs k)[idxA], gs[idxA]) ∈ (Pilot.firstArcs k).zip gs := by
    rw [List.mem_iff_getElem]
    refine ⟨idxA, by simp [List.length_zip, hlen]; exact hidxG, ?_⟩
    simp
  have hgcov := hall _ hzipMem
  unfold checkArcGroupCover at hgcov
  simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_eq_true, beq_iff_eq] at hgcov
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hxl0, hxlh⟩, hyl0⟩, hylh⟩, _⟩, _⟩, _⟩, _⟩, hxst⟩ := hgcov
  have hfr := frame_contains hsw hb hn.disk
  set fr := frame k (Pilot.firstArcs k)[idxA]
  have hxlNat : ((fr.xl.toNat : Nat) : ℝ) = (fr.xl : ℝ) := by
    have : (fr.xl.toNat : Int) = fr.xl := Int.toNat_of_nonneg hxl0
    exact_mod_cast this
  have hxhNat : ((fr.xh.toNat : Nat) : ℝ) = (fr.xh : ℝ) := by
    have : (fr.xh.toNat : Int) = fr.xh := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hylNat : ((fr.yl.toNat : Nat) : ℝ) = (fr.yl : ℝ) := by
    have : (fr.yl.toNat : Int) = fr.yl := Int.toNat_of_nonneg hyl0
    exact_mod_cast this
  have hyhNat : ((fr.yh.toNat : Nat) : ℝ) = (fr.yh : ℝ) := by
    have : (fr.yh.toNat : Int) = fr.yh := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  obtain ⟨c, hcInG, t, ht, hcell⟩ := checkXStrips_sound hstep hxst hsw
    (hxlNat.symm ▸ hfr.1) (hxhNat.symm ▸ hfr.2.1)
    (hylNat.symm ▸ hfr.2.2.1) (hyhNat.symm ▸ hfr.2.2.2) (by omega) (.inl (by omega))
  have hcInAll : c ∈ allCols gs := List.mem_flatMap.mpr ⟨gs[idxA], List.getElem_mem hidxG, hcInG⟩
  obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hcInAll
  exact ⟨((allCols gs)[ci]).base + t, ⟨ci, hci, t, ht, rfl, hcell⟩,
         allBitsCols_testBit (List.getElem_mem hci) ht⟩

private theorem checkQuads_sound {nextStepY : Nat} {nextColsTree : T16 Col} {nextCols : List Col}
    (hct : checkColTree nextColsTree nextCols 0 = true)
    {b : R} {mx my : Int} {a' : Arc} {fr' : R} {rem q : Nat} {qts qts' : List QuadTarget}
    (hchk : checkQuads nextStepY nextCols.length nextColsTree b mx my a' fr' rem q qts = (true, qts'))
    {p : Pose} (hsw : Sweeps a' p) (hfr : fr'.contains p.o)
    (hquad : ∃ dq < rem, (quadBox b mx my (q + dq)).contains p.o) :
    ∃ idx, ColPlaced nextStepY nextCols p idx ∧ (allBitsCols nextCols 0).testBit idx = true := by
  induction rem generalizing q qts with
  | zero => obtain ⟨dq, hdq, _⟩ := hquad; omega
  | succ rem ih =>
    cases qts with
    | nil => simp [checkQuads] at hchk
    | cons qt rest =>
      unfold checkQuads at hchk
      dsimp only at hchk
      cases hg : ((quadBox b mx my q).meet fr').good with
      | false =>
        simp only [hg, Bool.not_false, ↓reduceIte] at hchk
        obtain ⟨dq, hdq, hqbox⟩ := hquad
        cases dq with
        | zero =>
          simp only [Nat.add_zero] at hqbox
          have hgood := (hqbox.meet hfr).good
          rw [hgood] at hg; cases hg
        | succ dq =>
          exact ih hchk ⟨dq, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 dq] using hqbox⟩
      | true =>
        simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        split at hchk
        · rename_i hok
          obtain ⟨dq, hdq, hqbox⟩ := hquad
          cases dq with
          | zero =>
            simp only [Nat.add_zero] at hqbox
            have hmeet := hqbox.meet hfr
            simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq] at hok
            obtain ⟨hidxLe, hcont⟩ := hok
            have hci : qt.cIdx < nextCols.length := by omega
            have hcolEq : nextColsTree.get qt.cIdx = nextCols[qt.cIdx] := by
              simpa using checkColTree_eq hct qt.cIdx hci
            rw [hcolEq] at hcont
            unfold colContainsBox at hcont
            simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq, nat_beq_eq_true, beq_iff_eq, decide_eq_true_eq] at hcont
            obtain ⟨⟨⟨⟨⟨htLen, hq1⟩, hf1⟩, hi1⟩, hd1⟩, ⟨⟨⟨hxl, hxh⟩, hyl⟩, hyh⟩⟩ := hcont
            have harc : (nextCols[qt.cIdx]).arc = a' := arc_eq_of_fields hq1 hf1 hi1 hd1
            have hcell : Cell p ((nextCols[qt.cIdx]).arc, (nextCols[qt.cIdx]).box nextStepY qt.t) := by
              refine ⟨by rwa [harc], ?_, ?_, ?_, ?_⟩
              · exact le_trans (by exact_mod_cast hxl) hmeet.1
              · exact le_trans hmeet.2.1 (by exact_mod_cast hxh)
              · exact le_trans (by exact_mod_cast hyl) hmeet.2.2.1
              · exact le_trans hmeet.2.2.2 (by exact_mod_cast hyh)
            exact ⟨(nextCols[qt.cIdx]).base + qt.t,
                   ⟨qt.cIdx, hci, qt.t, by omega, rfl, hcell⟩,
                   allBitsCols_testBit (List.getElem_mem hci) (by omega)⟩
          | succ dq =>
            exact ih hchk ⟨dq, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 dq] using hqbox⟩
        · simp at hchk

private theorem quadBox_covers {b : R} {v : W} (hb : b.contains v) (mx my : Int) :
    ∃ dq < 4, (quadBox b mx my (0 + dq)).contains v := by
  rcases le_total ((U : ℝ) * v.1) (mx : ℝ) with hx | hx <;>
  rcases le_total ((U : ℝ) * v.2) (my : ℝ) with hy | hy
  · refine ⟨0, by decide, ?_⟩
    simp only [quadBox, R.contains, Int.cast_min, le_min_iff]
    exact ⟨hb.1, ⟨hb.2.1, hx⟩, hb.2.2.1, ⟨hb.2.2.2, hy⟩⟩
  · refine ⟨1, by decide, ?_⟩
    simp only [quadBox, R.contains, Int.cast_min, Int.cast_max, le_min_iff, max_le_iff]
    exact ⟨hb.1, ⟨hb.2.1, hx⟩, ⟨hb.2.2.1, hy⟩, hb.2.2.2⟩
  · refine ⟨2, by decide, ?_⟩
    simp only [quadBox, R.contains, Int.cast_min, Int.cast_max, le_min_iff, max_le_iff]
    exact ⟨⟨hb.1, hx⟩, hb.2.1, hb.2.2.1, ⟨hb.2.2.2, hy⟩⟩
  · refine ⟨3, by decide, ?_⟩
    simp only [quadBox, R.contains, Int.cast_max, max_le_iff]
    exact ⟨⟨hb.1, hx⟩, hb.2.1, ⟨hb.2.2.1, hy⟩, hb.2.2.2⟩

private theorem checkChildArcs_sound {k : K} {nextStepY : Nat} {nextColsTree : T16 Col}
    {nextCols : List Col} (hct : checkColTree nextColsTree nextCols 0 = true)
    {b : R} {mx my : Int} {arcs : List Arc} {qts : List QuadTarget}
    (hchk : checkChildArcs k nextStepY nextCols.length nextColsTree b mx my arcs qts = true)
    {p : Pose} (hn : Normal k p) (hb : Inside k p) (hbox : b.contains p.o)
    {a' : Arc} (ha' : a' ∈ arcs) (hsw : Sweeps a' p) :
    ∃ idx, ColPlaced nextStepY nextCols p idx ∧ (allBitsCols nextCols 0).testBit idx = true := by
  induction arcs generalizing qts with
  | nil => cases ha'
  | cons a rest ih =>
    unfold checkChildArcs at hchk
    cases hq : checkQuads nextStepY nextCols.length nextColsTree b mx my a (frame k a) 4 0 qts with
    | mk ok qts' =>
      rw [hq] at hchk
      cases ok
      · simp at hchk
      · dsimp only at hchk
        rcases List.mem_cons.mp ha' with rfl | hmem
        · exact checkQuads_sound hct hq hsw (frame_contains hsw hb hn.disk) (quadBox_covers hbox mx my)
        · exact ih hchk hmem

private theorem checkColRefine_sound {k : K} {refAngle : Bool} {stepY nextStepY : Nat} {keepMask : Nat}
    {nextColsTree : T16 Col} {nextCols : List Col}
    (hct : checkColTree nextColsTree nextCols 0 = true)
    {c : Col} {rem t0 : Nat} {certs certs' : List CellRefineCert}
    (hchk : checkColRefine k refAngle stepY nextStepY keepMask nextCols.length nextColsTree c rem t0 certs = (true, certs'))
    {p : Pose} (hn : Normal k p) (hb : Inside k p)
    {t : Nat} (ht1 : t0 ≤ t) (ht2 : t < t0 + rem)
    (hcell : Cell p (c.arc, c.box stepY t)) (hkeep : keepMask.testBit (c.base + t) = true) :
    ∃ idx, ColPlaced nextStepY nextCols p idx ∧ (allBitsCols nextCols 0).testBit idx = true := by
  induction rem generalizing t0 certs with
  | zero => omega
  | succ rem ih =>
    unfold checkColRefine at hchk
    by_cases hsame : t = t0
    · subst hsame
      simp only [nat_add_eq, hkeep, ↓reduceIte] at hchk
      cases certs with
      | nil => simp at hchk
      | cons cert rest =>
        dsimp only at hchk

        cases hca : checkChildArcs k nextStepY nextCols.length nextColsTree (c.box stepY t) cert.mx cert.my (if refAngle then children k c.arc else [c.arc]) cert.qs with
        | false => simp [hca] at hchk
        | true => cases refAngle
                  · exact checkChildArcs_sound hct hca hn hb hcell.2 (List.mem_cons_self ..) hcell.1
                  · obtain ⟨a', ha'm, hsw'⟩ := hcell.1.child k
                    exact checkChildArcs_sound hct hca hn hb hcell.2 ha'm hsw'

    · split at hchk
      · cases certs with
        | nil => simp at hchk
        | cons cert rest =>
          dsimp only at hchk
          cases hca : checkChildArcs k nextStepY nextCols.length nextColsTree (c.box stepY t0) cert.mx cert.my (if refAngle then children k c.arc else [c.arc]) cert.qs
          · simp [hca] at hchk
          · simp only [hca, ↓reduceIte] at hchk; exact ih hchk (by omega) (by omega)
      · exact ih hchk (by omega) (by omega)

theorem checkRefineCover_sound {k : K} {refAngle : Bool} {stepY nextStepY : Nat} {keepMask : Nat}
    {prevCols nextCols : List Col} {nextColsTree : T16 Col} {certs : List CellRefineCert}
    (hct : checkColTree nextColsTree nextCols 0 = true)
    (href : checkRefineCover k refAngle stepY nextStepY keepMask prevCols nextCols.length nextColsTree certs = true)
    {p : Pose} (hn : Normal k p) (hb : Inside k p)
    {idx : Nat} (hpl : ColPlaced stepY prevCols p idx) (hkeep : keepMask.testBit idx = true) :
    ∃ idx', ColPlaced nextStepY nextCols p idx' ∧ (allBitsCols nextCols 0).testBit idx' = true := by
  obtain ⟨ci, hci, t, ht, rfl, hcell⟩ := hpl
  have aux : ∀ (l : List Col) (cs : List CellRefineCert),
      checkRefineCover.go k refAngle stepY nextStepY keepMask nextCols.length nextColsTree l cs = true →
      ∀ c ∈ l, t < c.len → Cell p (c.arc, c.box stepY t) → keepMask.testBit (c.base + t) = true →
      ∃ idx', ColPlaced nextStepY nextCols p idx' ∧ (allBitsCols nextCols 0).testBit idx' = true := by
    intro l
    induction l with
    | nil => intro _ _ _ hm; cases hm
    | cons c rest ih =>
      intro cs hgo x hx hxt hxc hxk
      unfold checkRefineCover.go at hgo
      cases hcr : checkColRefine k refAngle stepY nextStepY keepMask nextCols.length nextColsTree c c.len 0 cs with
      | mk ok cs' =>
        rw [hcr] at hgo
        cases ok
        · simp at hgo
        · dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact checkColRefine_sound hct hcr hn hb (Nat.zero_le _) (by omega) hxc hxk
          · exact ih cs' hgo x hmem hxt hxc hxk
  exact aux prevCols certs href (prevCols[ci]) (List.getElem_mem hci) ht hcell hkeep

/-! ### 5. 级联剪枝与终层 `Near` 检验正确性 -/

/-- 7 姿态交换 `F`（下标 4）与 `G`（下标 5）。 -/
def swapIdx : Nat → Nat
  | 4 => 5
  | 5 => 4
  | v => v

def swap45 {α : Type} (f : Nat → α) (v : Nat) : α := f (swapIdx v)

private theorem swapIdx_lt {v : Nat} (hv : v < 7) : swapIdx v < 7 := by
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem swapIdx_swapIdx (v : Nat) : swapIdx (swapIdx v) = v := by
  match v with
  | 4 => rfl
  | 5 => rfl
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 6 => rfl

private theorem swapIdx_ne {u v : Nat} (h : u ≠ v) : swapIdx u ≠ swapIdx v := by
  intro heq
  apply h
  simpa only [swapIdx_swapIdx] using congrArg swapIdx heq

private theorem varShape_swapIdx (v : Nat) : varShape (swapIdx v) = varShape v := by
  match v with
  | 4 => rfl
  | 5 => rfl
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 6 => rfl

private theorem swap45_valid_apart {P : Nat → Pose}
    (h : ∀ u < 7, ∀ v < 7, u ≠ v → Apart (kOf (varShape u)) (kOf (varShape v)) (P u) (P v)) :
    ∀ u < 7, ∀ v < 7, u ≠ v → Apart (kOf (varShape u)) (kOf (varShape v)) (swap45 P u) (swap45 P v) := by
  intro u hu v hv huv
  rw [← varShape_swapIdx u, ← varShape_swapIdx v]
  exact h (swapIdx u) (swapIdx_lt hu) (swapIdx v) (swapIdx_lt hv) (swapIdx_ne huv)

private theorem keep_of_dead_refuted {allM keepM deadM idx : Nat}
    (hpart : Nat.beq (Nat.lor keepM deadM) allM = true)
    (hinAll : allM.testBit idx = true)
    (hnotDead : deadM.testBit idx = true → False) :
    keepM.testBit idx = true := by
  have heq : Nat.lor keepM deadM = allM := (nat_beq_eq_true _ _).mp hpart
  rw [← heq] at hinAll
  simp only [nat_lor_eq] at hinAll
  rw [Nat.testBit_or, Bool.or_eq_true] at hinAll
  rcases hinAll with hk | hd
  · exact hk
  · exact absurd hd hnotDead

/-- 单层 6 步级联剪枝（E-优先）：
从 6 个死区反驳定理直接推出：任何满足全集覆盖的合法 7-配置，其全部 7 个形状必落在 `keep` 中！ -/
theorem cascade_E_first {stepY : Nat} {colsVec : Nat → List Col}
    {allA allE allD allC allT allB : Nat}
    {keepA keepE keepD keepC keepT keepB : Nat}
    {deadA deadE deadD deadC deadT deadB : Nat}
    (hpA : Nat.beq (Nat.lor keepA deadA) allA = true)
    (hpE : Nat.beq (Nat.lor keepE deadE) allE = true)
    (hpD : Nat.beq (Nat.lor keepD deadD) allD = true)
    (hpC : Nat.beq (Nat.lor keepC deadC) allC = true)
    (hpT : Nat.beq (Nat.lor keepT deadT) allT = true)
    (hpB : Nat.beq (Nat.lor keepB deadB) allB = true)
    (hrefE : ∀ P x, ValidConfig7 stepY colsVec true ⟨allA, deadE, allD, allC, allT, allT, allB⟩ P x → False)
    (hrefA : ∀ P x, ValidConfig7 stepY colsVec true ⟨deadA, keepE, allD, allC, allT, allT, allB⟩ P x → False)
    (hrefD : ∀ P x, ValidConfig7 stepY colsVec true ⟨keepA, keepE, deadD, allC, allT, allT, allB⟩ P x → False)
    (hrefC : ∀ P x, ValidConfig7 stepY colsVec true ⟨keepA, keepE, keepD, deadC, allT, allT, allB⟩ P x → False)
    (hrefT : ∀ P x, ValidConfig7 stepY colsVec false ⟨keepA, keepE, keepD, keepC, deadT, allT, allB⟩ P x → False)
    (hrefB : ∀ P x, ValidConfig7 stepY colsVec true ⟨keepA, keepE, keepD, keepC, keepT, keepT, deadB⟩ P x → False)
    {P : Nat → Pose} {x : Nat → Nat}
    (hvc : ValidConfig7 stepY colsVec false ⟨allA, allE, allD, allC, allT, allT, allB⟩ P x) :
    ValidConfig7 stepY colsVec false ⟨keepA, keepE, keepD, keepC, keepT, keepT, keepB⟩ P x := by
  have runOrd : ∀ (Q : Nat → Pose) (y : Nat → Nat),
      ValidConfig7 stepY colsVec true ⟨allA, allE, allD, allC, allT, allT, allB⟩ Q y →
      ValidConfig7 stepY colsVec false ⟨keepA, keepE, keepD, keepC, keepT, keepT, keepB⟩ Q y := by
    intro Q y hq
    have hE : keepE.testBit (y 1) = true := keep_of_dead_refuted hpE (hq.inState 1 (by decide)) fun hd =>
      hrefE Q y ⟨hq.apart, hq.placed, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq.inState 0 (by decide)
        · exact hd
        · exact hq.inState 2 (by decide)
        · exact hq.inState 3 (by decide)
        · exact hq.inState 4 (by decide)
        · exact hq.inState 5 (by decide)
        · exact hq.inState 6 (by decide), hq.ordFG⟩
    have hA : keepA.testBit (y 0) = true := keep_of_dead_refuted hpA (hq.inState 0 (by decide)) fun hd =>
      hrefA Q y ⟨hq.apart, hq.placed, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd
        · exact hE
        · exact hq.inState 2 (by decide)
        · exact hq.inState 3 (by decide)
        · exact hq.inState 4 (by decide)
        · exact hq.inState 5 (by decide)
        · exact hq.inState 6 (by decide), hq.ordFG⟩
    have hD : keepD.testBit (y 2) = true := keep_of_dead_refuted hpD (hq.inState 2 (by decide)) fun hd =>
      hrefD Q y ⟨hq.apart, hq.placed, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA
        · exact hE
        · exact hd
        · exact hq.inState 3 (by decide)
        · exact hq.inState 4 (by decide)
        · exact hq.inState 5 (by decide)
        · exact hq.inState 6 (by decide), hq.ordFG⟩
    have hC : keepC.testBit (y 3) = true := keep_of_dead_refuted hpC (hq.inState 3 (by decide)) fun hd =>
      hrefC Q y ⟨hq.apart, hq.placed, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA
        · exact hE
        · exact hD
        · exact hd
        · exact hq.inState 4 (by decide)
        · exact hq.inState 5 (by decide)
        · exact hq.inState 6 (by decide), hq.ordFG⟩
    have hF : keepT.testBit (y 4) = true := keep_of_dead_refuted hpT (hq.inState 4 (by decide)) fun hd =>
      hrefT Q y ⟨hq.apart, hq.placed, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA
        · exact hE
        · exact hD
        · exact hC
        · exact hd
        · exact hq.inState 5 (by decide)
        · exact hq.inState 6 (by decide), fun hc => by cases hc⟩
    have hG : keepT.testBit (y 5) = true := keep_of_dead_refuted hpT (hq.inState 5 (by decide)) fun hd =>
      hrefT (swap45 Q) (swap45 y) ⟨swap45_valid_apart hq.apart, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq.placed 0 (by decide)
        · exact hq.placed 1 (by decide)
        · exact hq.placed 2 (by decide)
        · exact hq.placed 3 (by decide)
        · exact hq.placed 5 (by decide)
        · exact hq.placed 4 (by decide)
        · exact hq.placed 6 (by decide),
      fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA
        · exact hE
        · exact hD
        · exact hC
        · exact hd
        · exact hq.inState 4 (by decide)
        · exact hq.inState 6 (by decide), fun hc => by cases hc⟩
    have hB : keepB.testBit (y 6) = true := keep_of_dead_refuted hpB (hq.inState 6 (by decide)) fun hd =>
      hrefB Q y ⟨hq.apart, hq.placed, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA
        · exact hE
        · exact hD
        · exact hC
        · exact hF
        · exact hG
        · exact hd, hq.ordFG⟩
    exact ⟨hq.apart, hq.placed, fun v hv => by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hA
      · exact hE
      · exact hD
      · exact hC
      · exact hF
      · exact hG
      · exact hB, fun hc => by cases hc⟩
  rcases le_total (x 4) (x 5) with hle | hge
  · exact runOrd P x ⟨hvc.apart, hvc.placed, hvc.inState, fun _ => hle⟩
  · have hsw := runOrd (swap45 P) (swap45 x) ⟨swap45_valid_apart hvc.apart, fun v hv => by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hvc.placed 0 (by decide)
      · exact hvc.placed 1 (by decide)
      · exact hvc.placed 2 (by decide)
      · exact hvc.placed 3 (by decide)
      · exact hvc.placed 5 (by decide)
      · exact hvc.placed 4 (by decide)
      · exact hvc.placed 6 (by decide),
    fun v hv => by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hvc.inState 0 (by decide)
      · exact hvc.inState 1 (by decide)
      · exact hvc.inState 2 (by decide)
      · exact hvc.inState 3 (by decide)
      · exact hvc.inState 5 (by decide)
      · exact hvc.inState 4 (by decide)
      · exact hvc.inState 6 (by decide),
    fun _ => hge⟩
    exact ⟨hvc.apart, hvc.placed, fun v hv => by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsw.inState 0 (by decide)
      · exact hsw.inState 1 (by decide)
      · exact hsw.inState 2 (by decide)
      · exact hsw.inState 3 (by decide)
      · exact hsw.inState 5 (by decide)
      · exact hsw.inState 4 (by decide)
      · exact hsw.inState 6 (by decide), fun hc => by cases hc⟩

private theorem checkMaskPredCol_sound {stepY : Nat} {mask : Nat} {pred : Arc × R → Bool}
    {c : Col} {rem t0 : Nat} (h : checkMaskPredCol stepY mask pred c rem t0 = true)
    {t : Nat} (ht1 : t0 ≤ t) (ht2 : t < t0 + rem) (hm : mask.testBit (c.base + t) = true) :
    pred (c.arc, c.box stepY t) = true := by
  induction rem generalizing t0 with
  | zero => omega
  | succ rem ih =>
    unfold checkMaskPredCol at h
    simp only [nat_add_eq] at h
    by_cases hbit : mask.testBit (c.base + t0) = true
    · simp only [hbit, ↓reduceIte] at h
      cases hp : pred (c.arc, c.box stepY t0) with
      | false => simp [hp] at h
      | true =>
        simp only [hp, ↓reduceIte] at h
        by_cases he : t = t0
        · subst he; exact hp
        · exact ih h (by omega) (by omega)
    · simp only [hbit] at h
      by_cases he : t = t0
      · subst he; exact absurd hm hbit
      · exact ih h (by omega) (by omega)

private theorem checkMaskPred_sound {stepY : Nat} {mask : Nat} {pred : Arc × R → Bool}
    {cols : List Col} (h : checkMaskPred stepY mask pred cols = true)
    {p : Pose} {idx : Nat} (hpl : ColPlaced stepY cols p idx) (hm : mask.testBit idx = true) :
    ∃ x, Cell p x ∧ pred x = true := by
  obtain ⟨ci, hci, t, ht, rfl, hcell⟩ := hpl
  rw [checkMaskPred, List.all_eq_true] at h
  have hc := h (cols[ci]) (List.getElem_mem hci)
  exact ⟨_, hcell, checkMaskPredCol_sound hc (Nat.zero_le _) (by omega) hm⟩

private theorem badMaskCol_testBit {stepY : Nat} {mask : Nat} {pred : Arc × R → Bool}
    {c : Col} {rem t0 acc : Nat} :
    (∀ b, acc.testBit b = true → (badMaskCol stepY mask pred c rem t0 acc).testBit b = true) ∧
    (∀ t, t0 ≤ t → t < t0 + rem → mask.testBit (c.base + t) = true → pred (c.arc, c.box stepY t) = false →
      (badMaskCol stepY mask pred c rem t0 acc).testBit (c.base + t) = true) := by
  induction rem generalizing t0 acc with
  | zero => exact ⟨fun _ h => h, fun _ h1 h2 => by omega⟩
  | succ rem ih =>
    refine ⟨?_, ?_⟩
    · intro b hb
      unfold badMaskCol
      apply (ih (t0 := t0 + 1)).1
      split
      · simp only [nat_lor_eq]; rw [Nat.testBit_or, hb, Bool.true_or]
      · exact hb
    · intro t ht1 ht2 hm hp
      unfold badMaskCol
      by_cases he : t = t0
      · subst he
        apply (ih (t0 := t + 1)).1
        simp only [nat_add_eq, nat_lor_eq, nat_shl_eq, hm, hp, Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        simp
      · exact (ih (t0 := t0 + 1)).2 t (by omega) (by omega) hm hp

private theorem badMaskCols_testBit {stepY : Nat} {mask : Nat} {pred : Arc × R → Bool}
    {cols : List Col} {c : Col} {t : Nat}
    (hc : c ∈ cols) (ht : t < c.len) (hm : mask.testBit (c.base + t) = true)
    (hp : pred (c.arc, c.box stepY t) = false) :
    (badMaskCols stepY mask pred cols).testBit (c.base + t) = true := by
  have aux : ∀ (l : List Col) (acc : Nat),
      (∀ b, acc.testBit b = true → (l.foldl (fun a c => badMaskCol stepY mask pred c c.len 0 a) acc).testBit b = true) ∧
      (c ∈ l → (l.foldl (fun a c => badMaskCol stepY mask pred c c.len 0 a) acc).testBit (c.base + t) = true) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨fun _ h => h, fun hm => by cases hm⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      refine ⟨fun b hb => (ih _).1 b (badMaskCol_testBit.1 b hb), ?_⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact (ih _).1 _ (badMaskCol_testBit.2 t (Nat.zero_le _) (by omega) hm hp)
      · exact (ih _).2 htail
  exact (aux cols 0).2 hc

private theorem checkABranchCol_sound {stepY : Nat} {maskA badC0 badC1 badG0 badG1 : Nat}
    {killAC killAT : T16 Nat} {cIdx : Nat} {c : Col} {rem t0 : Nat}
    (h : checkABranchCol stepY maskA badC0 badC1 badG0 badG1 killAC killAT cIdx c rem t0 = true)
    {t : Nat} (ht1 : t0 ≤ t) (ht2 : t < t0 + rem) (hm : maskA.testBit (c.base + t) = true) :
    ∃ two : Bool,
      tight (goalA two) (c.arc, c.box stepY t) = true ∧
      (let bC := if two then badC1 else badC0
       let bG := if two then badG1 else badG0
       Nat.land bC (Nat.shiftLeft (killAC.get cIdx) t) = bC ∧
       Nat.land bG (Nat.shiftLeft (killAT.get cIdx) t) = bG) := by
  induction rem generalizing t0 with
  | zero => omega
  | succ rem ih =>
    unfold checkABranchCol at h
    simp only [nat_add_eq] at h
    by_cases hbit : maskA.testBit (c.base + t0) = true
    · simp only [hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hok
        by_cases he : t = t0
        · subst he
          simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_eq_true] at hok
          rcases hok with ⟨⟨ha, hc⟩, hg⟩ | ⟨⟨ha, hc⟩, hg⟩
          · exact ⟨false, ha, hc, hg⟩
          · exact ⟨true, ha, hc, hg⟩
        · exact ih h (by omega) (by omega)
      · cases h
    · simp only [hbit, Bool.not_false, ↓reduceIte] at h
      by_cases he : t = t0
      · subst he; exact absurd hm hbit
      · exact ih h (by omega) (by omega)

/-- 终层 `checkFinalNear` 正确性定理：直接推出存在 `two : Bool` 使 7 个形状全部满足 `near` / `tight`！ -/
theorem checkFinalNear_sound {stepY : Nat}
    {colsA colsE colsD colsC colsT colsB : List Col}
    {keepA keepE keepD keepC keepF keepG keepB : Nat}
    {killAC killAT : T16 Nat}
    (hfin : checkFinalNear stepY colsA colsE colsD colsC colsT colsB
      keepA keepE keepD keepC keepF keepG keepB killAC killAT = true)
    (hAC : ∀ i (hi : i < colsA.length), ColKillConvex .a .c stepY (colsA[i]) colsC (killAC.get i))
    (hAT : ∀ i (hi : i < colsA.length), ColKillConvex .a .t stepY (colsA[i]) colsT (killAT.get i))
    {P : Nat → Pose} {x : Nat → Nat}
    (hplA : ColPlaced stepY colsA (P 0) (x 0)) (hmA : keepA.testBit (x 0) = true)
    (hplE : ColPlaced stepY colsE (P 1) (x 1)) (hmE : keepE.testBit (x 1) = true)
    (hplD : ColPlaced stepY colsD (P 2) (x 2)) (hmD : keepD.testBit (x 2) = true)
    (hplC : ColPlaced stepY colsC (P 3) (x 3)) (hmC : keepC.testBit (x 3) = true)
    (hplF : ColPlaced stepY colsT (P 4) (x 4)) (hmF : keepF.testBit (x 4) = true)
    (hplG : ColPlaced stepY colsT (P 5) (x 5)) (hmG : keepG.testBit (x 5) = true)
    (hplB : ColPlaced stepY colsB (P 6) (x 6)) (hmB : keepB.testBit (x 6) = true)
    (hapAC : Apart .a .c (P 0) (P 3)) (hapAG : Apart .a .t (P 0) (P 5)) :
    ∃ two : Bool,
      (∃ xA, Cell (P 0) xA ∧ tight (goalA two) xA = true) ∧
      (∃ xE, Cell (P 1) xE ∧ near goalE 500000 1000000 xE = true) ∧
      (∃ xD, Cell (P 2) xD ∧ tight goalD xD = true) ∧
      (∃ xC, Cell (P 3) xC ∧ tight (goalC two) xC = true) ∧
      (∃ xF, Cell (P 4) xF ∧ tight goalF xF = true) ∧
      (∃ xG, Cell (P 5) xG ∧ tight (goalG two) xG = true) ∧
      (∃ xB, Cell (P 6) xB ∧ near goalB 3000000 625 xB = true) := by
  unfold checkFinalNear at hfin
  dsimp only at hfin
  simp only [Bool.and_eq_true] at hfin
  obtain ⟨⟨⟨⟨hE, hB⟩, hD⟩, hF⟩, hgoA⟩ := hfin
  have wE := checkMaskPred_sound hE hplE hmE
  have wB := checkMaskPred_sound hB hplB hmB
  have wD := checkMaskPred_sound hD hplD hmD
  have wF := checkMaskPred_sound hF hplF hmF
  obtain ⟨iA, hiA, tA, htA, hxA, hcellA⟩ := hplA
  obtain ⟨iC, hiC, tC, htC, hxC, hcellC⟩ := hplC
  obtain ⟨iG, hiG, tG, htG, hxG, hcellG⟩ := hplG
  have hbrA : checkABranchCol stepY keepA
      (badMaskCols stepY keepC (tight (goalC false)) colsC)
      (badMaskCols stepY keepC (tight (goalC true)) colsC)
      (badMaskCols stepY keepG (tight (goalG false)) colsT)
      (badMaskCols stepY keepG (tight (goalG true)) colsT)
      killAC killAT iA (colsA[iA]) (colsA[iA]).len 0 = true := by
    have aux : ∀ (l : List Col) (off : Nat),
        checkFinalNear.goA stepY keepA killAC killAT
          (badMaskCols stepY keepC (tight (goalC false)) colsC)
          (badMaskCols stepY keepC (tight (goalC true)) colsC)
          (badMaskCols stepY keepG (tight (goalG false)) colsT)
          (badMaskCols stepY keepG (tight (goalG true)) colsT)
          l off = true →
        ∀ j (hj : j < l.length),
          checkABranchCol stepY keepA
            (badMaskCols stepY keepC (tight (goalC false)) colsC)
            (badMaskCols stepY keepC (tight (goalC true)) colsC)
            (badMaskCols stepY keepG (tight (goalG false)) colsT)
            (badMaskCols stepY keepG (tight (goalG true)) colsT)
            killAC killAT (off + j) (l[j]) (l[j]).len 0 = true := by
      intro l
      induction l with
      | nil => intro _ _ _ hj; cases hj
      | cons c rest ih =>
        intro off hg j hj
        unfold checkFinalNear.goA at hg
        split at hg
        · rename_i hhead
          cases j with
          | zero => simpa using hhead
          | succ j =>
            have := ih (off + 1) hg j (Nat.lt_of_succ_lt_succ hj)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · cases hg
    simpa using aux colsA 0 hgoA iA hiA
  obtain ⟨two, htightA, hkC, hkG⟩ := checkABranchCol_sound hbrA (Nat.zero_le _) (by omega) (hxA ▸ hmA)
  have htightC : tight (goalC two) ((colsC[iC]).arc, (colsC[iC]).box stepY tC) = true := by
    cases htc : tight (goalC two) ((colsC[iC]).arc, (colsC[iC]).box stepY tC)
    · exfalso
      have hbad : (badMaskCols stepY keepC (tight (goalC two)) colsC).testBit ((colsC[iC]).base + tC) = true :=
        badMaskCols_testBit (List.getElem_mem hiC) htC (hxC ▸ hmC) htc
      have hland : Nat.land (badMaskCols stepY keepC (tight (goalC two)) colsC) (Nat.shiftLeft (killAC.get iA) tA) =
          badMaskCols stepY keepC (tight (goalC two)) colsC := by cases two <;> exact hkC
      have hkb := testBit_land_self hland hbad
      simp only [nat_shl_eq] at hkb
      have hconv := hAC iA hiA tA tA (le_refl _) htA (colsC[iC]) (List.getElem_mem hiC) tC htC
      apply hconv _ tA (le_refl _) (le_refl _) (P 0) (P 3) hcellA hcellC hapAC
      rw [Nat.testBit_and, hkb]; rfl
    · rfl
  have htightG : tight (goalG two) ((colsT[iG]).arc, (colsT[iG]).box stepY tG) = true := by
    cases htg : tight (goalG two) ((colsT[iG]).arc, (colsT[iG]).box stepY tG)
    · exfalso
      have hbad : (badMaskCols stepY keepG (tight (goalG two)) colsT).testBit ((colsT[iG]).base + tG) = true :=
        badMaskCols_testBit (List.getElem_mem hiG) htG (hxG ▸ hmG) htg
      have hland : Nat.land (badMaskCols stepY keepG (tight (goalG two)) colsT) (Nat.shiftLeft (killAT.get iA) tA) =
          badMaskCols stepY keepG (tight (goalG two)) colsT := by cases two <;> exact hkG
      have hkb := testBit_land_self hland hbad
      simp only [nat_shl_eq] at hkb
      have hconv := hAT iA hiA tA tA (le_refl _) htA (colsT[iG]) (List.getElem_mem hiG) tG htG
      apply hconv _ tA (le_refl _) (le_refl _) (P 0) (P 5) hcellA hcellG hapAG
      rw [Nat.testBit_and, hkb]; rfl
    · rfl
  exact ⟨two, ⟨_, hcellA, htightA⟩, wE, wD, ⟨_, hcellC, htightC⟩, wF, ⟨_, hcellG, htightG⟩, wB⟩

/-! ### 6. 顶层胶水辅助引理（供证书汇总模块调用） -/

theorem blZeroOut_of_checkTreeZeroOutside {cols : List Col} {blTree : T16 Nat}
    (h : checkTreeZeroOutside 65536 ((1 <<< cols.length) - 1) blTree 0 1 = true) :
    ∀ i, cols.length ≤ i → i < 65536 → (blTree.get i) % 64 = 0 := by
  intro i hge hlt
  by_cases hz : blTree.get i = 0
  · simp [hz]
  · exfalso
    have hbit := checkTreeZeroOutside_sound h hlt (Nat.mod_one i) Nat.zero_lt_one (by simpa using hz)
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hbit
    omega

theorem covLor_sound {P : Nat → Prop} {c1 c2 : Nat}
    (h1 : ∀ i, c1.testBit i = true → P i) (h2 : ∀ i, c2.testBit i = true → P i) :
    ∀ i, (Nat.lor c1 c2).testBit i = true → P i := by
  intro i hb
  simp only [nat_lor_eq] at hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb1 | hb2
  · exact h1 i hb1
  · exact h2 i hb2

theorem covEq_sound {P : Nat → Prop} {a b : Nat}
    (heq : Nat.beq a b = true) (ha : ∀ i, a.testBit i = true → P i) :
    ∀ i, b.testBit i = true → P i := by
  have h := (nat_beq_eq_true _ _).mp heq
  intro i hb; exact ha i (h ▸ hb)

theorem lor_testBit_false {a b i : Nat}
    (ha : a.testBit i = false) (hb : b.testBit i = false) :
    (Nat.lor a b).testBit i = false := by
  simp only [nat_lor_eq]
  rw [Nat.testBit_or, ha, hb]; rfl

theorem refute_by_zero {stepY : Nat} {colsVec : Nat → List Col} {symFG : Bool}
    {s : State7} {v : Nat} (hv : v < 7) (hz : s.get v = 0)
    {P : Nat → Pose} {x : Nat → Nat} (hvc : ValidConfig7 stepY colsVec symFG s P x) :
    False := by
  have h := hvc.inState v hv
  rw [hz] at h; simp at h

theorem cascade_FG_final {stepY : Nat} {colsVec : Nat → List Col}
    {keepA keepE keepD keepC keepT keepB keepF keepG : Nat}
    {deadF deadG : Nat}
    (hpF : Nat.beq (Nat.lor keepF deadF) keepT = true)
    (hpG : Nat.beq (Nat.lor keepG deadG) keepT = true)
    (hrefF : ∀ P x, ValidConfig7 stepY colsVec true ⟨keepA, keepE, keepD, keepC, deadF, keepT, keepB⟩ P x → False)
    (hrefG : ∀ P x, ValidConfig7 stepY colsVec true ⟨keepA, keepE, keepD, keepC, keepF, deadG, keepB⟩ P x → False)
    {P : Nat → Pose} {x : Nat → Nat}
    (hvc : ValidConfig7 stepY colsVec false ⟨keepA, keepE, keepD, keepC, keepT, keepT, keepB⟩ P x) :
    ValidConfig7 stepY colsVec true ⟨keepA, keepE, keepD, keepC, keepF, keepG, keepB⟩ P x ∨
    ValidConfig7 stepY colsVec true ⟨keepA, keepE, keepD, keepC, keepF, keepG, keepB⟩ (swap45 P) (swap45 x) := by
  have go : ∀ (Q : Nat → Pose) (y : Nat → Nat),
      ValidConfig7 stepY colsVec true ⟨keepA, keepE, keepD, keepC, keepT, keepT, keepB⟩ Q y →
      ValidConfig7 stepY colsVec true ⟨keepA, keepE, keepD, keepC, keepF, keepG, keepB⟩ Q y := by
    intro Q y hq
    have hF : keepF.testBit (y 4) = true := keep_of_dead_refuted hpF (hq.inState 4 (by decide)) fun hd =>
      hrefF Q y ⟨hq.apart, hq.placed, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq.inState 0 (by decide)
        · exact hq.inState 1 (by decide)
        · exact hq.inState 2 (by decide)
        · exact hq.inState 3 (by decide)
        · exact hd
        · exact hq.inState 5 (by decide)
        · exact hq.inState 6 (by decide), hq.ordFG⟩
    have hG : keepG.testBit (y 5) = true := keep_of_dead_refuted hpG (hq.inState 5 (by decide)) fun hd =>
      hrefG Q y ⟨hq.apart, hq.placed, fun v hv => by
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq.inState 0 (by decide)
        · exact hq.inState 1 (by decide)
        · exact hq.inState 2 (by decide)
        · exact hq.inState 3 (by decide)
        · exact hF
        · exact hd
        · exact hq.inState 6 (by decide), hq.ordFG⟩
    exact ⟨hq.apart, hq.placed, fun v hv => by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq.inState 0 (by decide)
      · exact hq.inState 1 (by decide)
      · exact hq.inState 2 (by decide)
      · exact hq.inState 3 (by decide)
      · exact hF
      · exact hG
      · exact hq.inState 6 (by decide), hq.ordFG⟩
  rcases le_total (x 4) (x 5) with hle | hle
  · exact .inl (go P x ⟨hvc.apart, hvc.placed, hvc.inState, fun _ => hle⟩)
  · refine .inr (go (swap45 P) (swap45 x) ⟨swap45_valid_apart hvc.apart, ?_, ?_, fun _ => hle⟩)
    · intro v hv; rw [← varShape_swapIdx v]; exact hvc.placed (swapIdx v) (swapIdx_lt hv)
    · intro v hv
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hvc.inState 0 (by decide)
      · exact hvc.inState 1 (by decide)
      · exact hvc.inState 2 (by decide)
      · exact hvc.inState 3 (by decide)
      · exact hvc.inState 5 (by decide)
      · exact hvc.inState 4 (by decide)
      · exact hvc.inState 6 (by decide)

end Seven
end

