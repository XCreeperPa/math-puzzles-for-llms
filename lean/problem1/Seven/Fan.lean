import Seven.Arc

/-! 分离方向的有限证书。每条相邻射线之间用同一对采样点。
不需要角度排序器正确的假设，检查失败的扇区直接保留候选。 -/
noncomputable section
namespace Seven

def extent (n l r : Int) : Nat :=
  (if decide (n ≥ 0) then (l+900000000).toNat else (r+900000000).toNat) * n.natAbs

theorem extent_bound {n l r : Int} {v : ℝ} (hu : v ≤ l) (hd : -v ≤ r) :
    (n:ℝ)*v + 900000000*(n.natAbs:ℝ) ≤ (extent n l r:ℝ) := by
  have hn : 0 ≤ (n.natAbs:ℝ) := by positivity
  by_cases h : n ≥ 0
  · have he : (n:ℝ) = n.natAbs := by
      rw [← Int.cast_natCast,show (n.natAbs:Int) = n by omega]
    have hl : v + 900000000 ≤ ((l+900000000).toNat:ℝ) := by
      apply le_trans (b:=(l:ℝ)+900000000) (by linarith)
      exact_mod_cast (show l+900000000 ≤ ((l+900000000).toNat:Int) by omega)
    simp only [extent,h,decide_true,↓reduceIte,Nat.cast_mul]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hl hn]
  · have he : (n:ℝ) = -(n.natAbs:ℝ) := by exact_mod_cast (show n = -(n.natAbs:Int) by omega)
    have hl : -v + 900000000 ≤ ((r+900000000).toNat:ℝ) := by
      apply le_trans (b:=(r:ℝ)+900000000) (by linarith)
      exact_mod_cast (show r+900000000 ≤ ((r+900000000).toNat:Int) by omega)
    simp only [extent,h,decide_false,Bool.false_eq_true,↓reduceIte,Nat.cast_mul]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hl hn]

def Fails (d : W) (s : Line) := (U:ℝ)*dot s.n.real d < s.h

theorem all_fail {r t : R} {p q : W} (hr : r.contains p) (ht : t.contains q)
    {ls : List Line} (hf : ¬ compat r t (ls.map fast)) :
    ∀ s ∈ ls, Fails (q-p) s := by
  intro s hs
  obtain ⟨r1,r2,r3,r4⟩ := hr
  obtain ⟨t1,t2,t3,t4⟩ := ht
  have hx := extent_bound (n:=s.n.x) (l:=t.xh-r.xl) (r:=r.xh-t.xl)
    (v:=(U:ℝ)*(q.1-p.1)) (by push_cast; linarith) (by push_cast; linarith)
  have hy := extent_bound (n:=s.n.y) (l:=t.yh-r.yl) (r:=r.yh-t.yl)
    (v:=(U:ℝ)*(q.2-p.2)) (by push_cast; linarith) (by push_cast; linarith)
  by_contra hn
  apply hf
  refine List.any_eq_true.mpr ⟨fast s,List.mem_map.mpr ⟨s,hs,rfl⟩,?_⟩
  apply decide_eq_true
  change (s.h + 900000000*((s.n.x.natAbs:Int)+s.n.y.natAbs)).toNat ≤
    extent s.n.x (t.xh-r.xl) (r.xh-t.xl) + extent s.n.y (t.yh-r.yl) (r.yh-t.yl)
  rw [Int.toNat_le]
  unfold Fails dot V.real at hn
  simp only [Prod.fst_sub,Prod.snd_sub] at hn
  have e : (s.h:ℝ)+900000000*((s.n.x.natAbs:ℝ)+s.n.y.natAbs) ≤
      (extent s.n.x (t.xh-r.xl) (r.xh-t.xl):ℝ) +
      (extent s.n.y (t.yh-r.yl) (r.yh-t.yl):ℝ) := by linarith
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  simpa using e

def Supports (k : K) (p : Pose) (n m : V) (z : Int × Int) : Prop :=
  ∃ v, body k v ∧ (z.1:ℝ) ≤ (U:ℝ)*dot n.real (p.act v) ∧
    (z.2:ℝ) ≤ (U:ℝ)*dot m.real (p.act v)

theorem choose_sound {p : Pose} {a : Arc} (ha : Sweeps a p) (k : K) (n m : V) :
    Supports k p n m (choose n m (a.cloud k)) := by
  have hz : Supports k p n m (0,0) := by
    refine ⟨0,body_zero _,?_⟩
    cases h : p.f <;> simp [Pose.act,h,mir,conj,rot,dot]
  suffices aux : ∀ ps : List (V × V), (∀ x ∈ ps, x ∈ a.cloud k) →
      ∀ z, Supports k p n m z → Supports k p n m (ps.foldl
      (fun (w : Int × Int) v =>
        let x := lower n v
        let y := lower m v
        if x ≥ 0 && y ≥ 0 && x+y > w.1+w.2 then (x,y) else w) z) from
    aux _ (fun _ h => h) _ hz
  intro ps
  induction ps with
  | nil => exact fun _ _ h => h
  | cons v vs ih =>
    intro hall z hw
    apply ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    dsimp
    split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hall v (by simp))
      exact ⟨_,sample_body hu,ha.project _ _ h.1.1,ha.project _ _ h.1.2⟩
    · exact hw


theorem path_head {d : W} {ps qs : List (V × V)} {n : V} {z : Int} {rs : List V}
    (hf : ∀ s ∈ path ps qs n z rs, Fails d s) : (U:ℝ)*dot n.real d < z := by
  cases rs with
  | nil => exact hf ⟨n,z⟩ (List.mem_cons_self ..)
  | cons m ms =>
    simp only [path] at hf
    split at hf
    · have h := hf _ (List.mem_cons_self ..)
      simp only [Fails,Int.cast_min,lt_min_iff] at h
      exact h.1
    · have h := hf _ (List.mem_cons_self ..)
      simp [Fails,dot,V.real] at h

theorem cross_block {f x y d : W} (hn : f ≠ 0)
    (hc : 0 < cross x y) (hl : 0 ≤ cross x f) (hr : 0 ≤ cross f y)
    (hx : dot x d < 0) (hy : dot y d < 0) : dot f d < 0 := by
  have hh := cone_pos hc hn hl hr
  apply neg_of_mul_neg_right _ hc.le
  rw [cone_id]
  rcases lt_or_eq_of_le hl with ht|ht
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hr hx.le)
      (mul_neg_of_pos_of_neg ht hy)
  · rw [← ht,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg (by linarith) hx

theorem sector_sound {a b : Arc} {p q : Pose} {k l : K} (hp : Sweeps a p) (hq : Sweeps b q)
    {f : W} (hn : f ≠ 0)
    (hs : ∀ v w, body k v → body l w → dot f (p.place v) ≤ dot f (q.place w))
    {n u : V} {z : Int} {us : List V} (hl : 0 ≤ cross n.real f) (hu : 0 ≤ cross f u.real)
    (bad : ∀ s ∈ path (a.cloud k) (b.cloud l) n z (u::us), Fails (q.o-p.o) s) : False := by
  rw [path] at bad
  split at bad
  · rename_i hc
    have h1 := bad _ (List.mem_cons_self ..)
    have h2 := path_head (fun s h => bad s (List.mem_cons_of_mem _ h))
    obtain ⟨v,hv,hx,hy⟩ := choose_sound hp k n u
    obtain ⟨w,hw,hx',hy'⟩ := choose_sound hq l n.neg u.neg
    have hi : 0 < cross n.real u.real := by rw [← V.real_det]; exact_mod_cast hc
    have hpos : (0:ℝ) < U := by norm_num [U]
    have he := hs v w hv hw
    apply (not_lt_of_ge (sub_nonneg.mpr he))
    rw [← dot_sub]
    apply cross_block hn hi hl hu
    · simp only [Fails,Int.cast_min,lt_min_iff] at h1
      have hlo := h1.2
      simp only [Int.cast_add,dot_sub] at hlo
      rw [V.real_neg,dot_neg] at hx'
      apply neg_of_mul_neg_right _ hpos.le
      rw [dot_sub,Pose.place,Pose.place,dot_add,dot_add]
      linarith
    · rw [Int.cast_add,dot_sub] at h2
      rw [V.real_neg,dot_neg] at hy'
      apply neg_of_mul_neg_right _ hpos.le
      rw [dot_sub,Pose.place,Pose.place,dot_add,dot_add]
      linarith
  · have h := bad _ (List.mem_cons_self ..)
    simp [Fails,dot,V.real] at h

theorem path_sound {a b : Arc} {p q : Pose} {k l : K} (hp : Sweeps a p) (hq : Sweeps b q)
    {f : W} (hn : f ≠ 0)
    (hs : ∀ v w, body k v → body l w → dot f (p.place v) ≤ dot f (q.place w))
    {n e : V} (hl : 0 ≤ cross n.real f) (hr : 0 ≤ cross f e.real)
    (ms : List V) (z : Int)
    (hf : ∀ s ∈ path (a.cloud k) (b.cloud l) n z (ms ++ [e]), Fails (q.o-p.o) s) : False := by
  induction ms generalizing n z with
  | nil => exact sector_sound hp hq hn hs hl hr (us:=[]) (z:=z) hf
  | cons m ms ih =>
    by_cases hh : 0 ≤ cross f m.real
    · exact sector_sound hp hq hn hs hl hh (us:=ms ++ [e]) (z:=z) hf
    · simp only [List.cons_append,path] at hf
      split at hf
      · apply ih (n:=m) (by unfold cross at *; linarith) _
        exact fun s h => hf s (List.mem_cons_of_mem _ h)
      · have h := hf _ (List.mem_cons_self ..)
        simp [Fails,dot,V.real] at h

theorem pair_sound {p q : Pose} {k l : K} {x y : Arc × R} (hp : Cell p x)
    (hq : Cell q y) (h : Apart k l p q) : pairTest k l x y := by
  obtain ⟨f,hn,hs⟩ := h
  by_contra hc
  have hh := all_fail hp.pos hq.pos (ls:=tests k l x.1 y.1) hc
  simp only [tests,List.mem_append] at hh
  let e := X.smul 10000000
  let rs := x.1.rays k ++ (y.1.rays l).map V.neg
  rcases le_total 0 f.2 with hu | hu
  · apply path_sound hp.angles hq.angles hn hs (n:=e) (e:=e.neg) _ _ (halfRays rs)
      (200000000*U) (fun s h => hh s (.inl h))
    all_goals norm_num [cross,e,V.real,V.neg,V.smul,X]; linarith
  · apply path_sound hp.angles hq.angles hn hs (n:=e.neg) (e:=e) _ _
      ((halfRays (rs.map V.neg)).map V.neg) (200000000*U) (fun s h => hh s (.inr h))
    all_goals norm_num [cross,e,V.real,V.neg,V.smul,X]; linarith

end Seven
end
