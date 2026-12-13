import Seven.Arc
/-! 初始网格、角度二分和位移二分对所有实参数的覆盖。 -/
noncomputable section
namespace Seven

theorem crossing (f : Nat → ℝ) {n : Nat} (hn : 0 < n) (h0 : f 0 ≤ 0) (he : 0 ≤ f n) :
    ∃ i < n, f i ≤ 0 ∧ 0 ≤ f (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (f n) 0 with h|h
    · exact ⟨n,by omega,h,he⟩
    by_cases e : n = 0
    · subst n
      exact ⟨0,by decide,h0,he⟩
    obtain ⟨i,hi,r⟩ := ih (by omega) h
    exact ⟨i,by omega,r⟩

theorem split_covers {l h : Int} {x : ℝ} {n : Nat} (hl : l ≤ x) (hh : x ≤ h)
    (hn : 0 < n) : ∃ p ∈ split1 l h n, (p.1:ℝ) ≤ x ∧ x ≤ p.2 := by
  have hn' : (n:Int) ≠ 0 := by omega
  obtain ⟨i,hi,a,b⟩ := crossing (fun i => ((l + (h-l)*(i:Int)/n : Int):ℝ)-x) hn
    (by simp [hl]) (by simpa [Int.mul_ediv_cancel _ hn'] using hh)
  refine ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,sub_nonpos.mp a,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using sub_nonneg.mp b

theorem grid_covers {r : R} {v : W} (h : r.contains v) {nx ny : Nat}
    (hx : 0 < nx) (hy : 0 < ny) : ∃ t ∈ grid r nx ny, t.contains v := by
  obtain ⟨x,mx,x1,x2⟩ := split_covers h.1 h.2.1 hx
  obtain ⟨y,my,y1,y2⟩ := split_covers h.2.2.1 h.2.2.2 hy
  exact ⟨_,List.mem_flatMap.mpr ⟨x,mx,List.mem_map.mpr ⟨y,my,rfl⟩⟩,x1,x2,y1,y2⟩

theorem R.contains.meet {r t : R} {v : W} (hr : r.contains v) (ht : t.contains v) :
    (r.meet t).contains v := by
  simp only [R.meet,contains,Int.cast_max,Int.cast_min,max_le_iff,le_min_iff]
  exact ⟨⟨hr.1,ht.1⟩,⟨hr.2.1,ht.2.1⟩,⟨hr.2.2.1,ht.2.2.1⟩,hr.2.2.2,ht.2.2.2⟩

theorem R.contains.good {r : R} {v : W} (h : r.contains v) : r.good := by
  simp only [R.good,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨Int.cast_le.mp (h.1.trans h.2.1),Int.cast_le.mp (h.2.2.1.trans h.2.2.2)⟩

def dirAt (q d i : Nat) : W := Arc.dir ⟨q,false,0,d⟩ i

theorem dirAt_zero {q d : Nat} (hd : 0 < d) :
    dirAt q d 0 = (((base q).x:ℝ)/5,((base q).y:ℝ)/5) := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  ext <;> simp [dirAt,Arc.dir,Arc.num,V.mul,Arc.den] <;> field_simp

theorem dirAt_last {q d : Nat} (hd : 0 < d) :
    dirAt q d d = (-((base q).y:ℝ)/5,((base q).x:ℝ)/5) := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  ext <;> simp [dirAt,Arc.dir,Arc.num,V.mul,Arc.den] <;> field_simp <;> ring

theorem dirAt_double (q d i : Nat) (hd : 0 < d) :
    dirAt q (2*d) (2*i) = dirAt q d i := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  ext <;> simp [dirAt,Arc.dir,Arc.num,V.mul,Arc.den] <;> field_simp

theorem arc_ends {q d i : Nat} {f : Bool} (hd : 2 < d) :
    Arc.dir ⟨q,f,i,d⟩ (Arc.last ⟨q,f,i,d⟩) = dirAt q d (i+1) := by
  simp [Arc.last,show d ≠ 2 by omega,dirAt,Arc.dir,Arc.num,Arc.den]

def Sector (q : Nat) (u : W) :=
  0 ≤ cross (base q).real u ∧ 0 ≤ dot (base q).real u

def Normal (k : K) (p : Pose) :=
  if k = .e then p.u = ex ∧ p.f = false else
    ∃ q, (q,p.f) ∈ charts k ∧ Sector q p.u

theorem Normal.disk {k : K} {p : Pose} (h : Normal k p) (he : k = .e) :
    p.u = ex ∧ p.f = false := by simpa [Normal,he] using h

theorem sector_covers {d q : Nat} {p : Pose} (hd : 2 < d) (hq : Sector q p.u) :
    ∃ i < d, Sweeps ⟨q,p.f,i,d⟩ p := by
  have h : 0 < d := by omega
  obtain ⟨i,hi,a,b⟩ := crossing (fun i => cross p.u (dirAt q d i)) h
    (by rw [dirAt_zero h]; simp [cross]; unfold Sector cross V.real at hq; linarith)
    (by rw [dirAt_last h]; simp [cross]; unfold Sector dot V.real at hq; linarith)
  refine ⟨i,hi,rfl,.inr ⟨hd,?_,?_⟩⟩
  · change 0 ≤ cross (dirAt q d i) p.u
    unfold cross at *
    linarith
  · rwa [arc_ends hd]


theorem Sweeps.child {a : Arc} {p : Pose} (h : Sweeps a p) (k : K) :
    ∃ b ∈ children k a, Sweeps b p := by
  unfold children
  split
  · exact ⟨a,by simp,h⟩
  have hf := h.flip
  rcases h.side with ⟨rfl,hu⟩ | ⟨hd,hl,hr⟩
  · exact ⟨_,List.mem_cons_self ..,hf,.inr (by
      norm_num [hu,diskArc,Arc.last,Arc.dir,Arc.num,Arc.den,V.mul,base,cross,ex])⟩
  have h2 : 2 < 2*a.d := by omega
  change 0 ≤ cross (dirAt a.q a.d a.i) p.u at hl
  have he : a.dir a.last = dirAt a.q a.d (a.i+1) := arc_ends hd
  rw [he] at hr
  rcases le_total 0 (cross p.u (dirAt a.q (2*a.d) (2*a.i+1))) with h'|h'
  · refine ⟨_,List.mem_cons_self ..,hf,.inr ⟨h2,?_,?_⟩⟩
    · change 0 ≤ cross (dirAt a.q (2*a.d) (2*a.i)) p.u
      rwa [dirAt_double _ _ _ (by omega)]
    · rwa [arc_ends h2]
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),hf,.inr ⟨h2,?_,?_⟩⟩
    · change 0 ≤ cross (dirAt a.q (2*a.d) (2*a.i+1)) p.u
      unfold cross at *
      linarith
    · rw [arc_ends h2,show 2*a.i+1+1 = 2*(a.i+1) by omega,dirAt_double _ _ _ (by omega)]
      exact hr

def Covered (d : Domain) (p : Pose) := ∃ x ∈ flatten d, Cell p x

theorem covered_group {d : Domain} {g : Group} {r : R} {p : Pose}
    (hg : g ∈ d) (hr : r ∈ g.rs) (ha : Sweeps g.arc p) (hc : r.contains p.o) :
    Covered d p :=
  ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨r,hr,rfl⟩⟩,ha,hc⟩

theorem start_covered {k : K} {p : Pose} (hn : Normal k p) (hb : Inside k p) :
    Covered (start k) p := by
  let step := if k = .b then 34000000 else (31000000:Int)
  let d := if k = .b then 10 else (14:Nat)
  have h : ∃ a, initial k a step ∈ start k ∧ Sweeps a p := by
    by_cases he : k = .e
    · have hu := hn.disk he
      exact ⟨diskArc,by simp [start,he,step],hu.2,.inl ⟨rfl,hu.1⟩⟩
    · have hd : 2 < d := by unfold d; split <;> decide
      rw [Normal,ite_eq_right he] at hn
      obtain ⟨q,hq,hs⟩ := hn
      obtain ⟨i,hi,ha⟩ := sector_covers hd hs
      refine ⟨_,?_,ha⟩
      simp only [start,he,↓reduceIte]
      exact List.mem_flatMap.mpr ⟨_,hq,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩
  obtain ⟨a,hm,ha⟩ := h
  have hc := frame_contains ha hb hn.disk
  let w := frame k a
  let n := fun l h : Int => max 1 ((h-l+step-1)/step).toNat
  obtain ⟨r,hr,hp⟩ := grid_covers hc (nx:=n w.xl w.xh) (ny:=n w.yl w.yh)
    (by unfold n; omega) (by unfold n; omega)
  exact covered_group hm hr ha hp

theorem Covered.refine {k : K} {p : Pose} {d : Domain} (h : Covered d p)
    (hn : Normal k p) (hb : Inside k p) : Covered (refineAll k d) p := by
  obtain ⟨x,hx,ha,hp⟩ := h
  obtain ⟨g,hg,hmap⟩ := List.mem_flatMap.mp hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hmap
  obtain ⟨b,hb',hs⟩ := ha.child k
  obtain ⟨s,hs',hc⟩ := grid_covers hp (nx:=2) (ny:=2) (by decide) (by decide)
  let w := frame k b
  let rs := g.rs.flatMap (fun r => grid r 2 2)
  let v : Group := ⟨b,(rs.map (·.meet w)).filter R.good⟩
  have hu := hc.meet (frame_contains hs hb hn.disk)
  have hm : s.meet w ∈ v.rs :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,List.mem_flatMap.mpr ⟨r,hr,hs'⟩,rfl⟩,hu.good⟩
  apply covered_group (g:=v) _ hm hs hu
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨b,hb',rfl⟩⟩,?_⟩
  cases hv : v.rs with
  | nil => simp [hv] at hm
  | cons => rfl

end Seven
end
