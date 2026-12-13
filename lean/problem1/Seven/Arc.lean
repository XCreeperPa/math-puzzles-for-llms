import Seven.Vector

/-! 角区间的覆盖与支撑下界。扇区上的任一单位向量是两端的非负组合，
系数和至少为一。因此两个端点共同给出的非负投影下界对整个扇区成立。 -/
noncomputable section
namespace Seven

def Arc.dir (a : Arc) (j : Int) : W :=
  (((a.num j).x : ℝ)/a.den j, ((a.num j).y : ℝ)/a.den j)

theorem base_norm (q : Nat) : dot (base q).real (base q).real = 25 := by
  match q with
  | 0 | 1 | 2 | _+3 => norm_num [base,dot,V.real]

theorem Arc.den_pos {a : Arc} (h : 0 < a.d) (j : Int) : 0 < (a.den j : ℝ) := by
  simp only [den,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
  have hd : 0 < (a.d : ℝ) := by exact_mod_cast h
  nlinarith [sq_pos_of_pos hd,sq_nonneg (j : ℝ)]

theorem Arc.dir_unit {a : Arc} (h : 0 < a.d) (j : Int) : UnitV (a.dir j) := by
  have hd := den_pos h j
  unfold UnitV dot dir
  dsimp
  field_simp
  have he := base_norm a.q
  simp only [dot,V.real] at he
  simp only [num,V.mul,den,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  linear_combination ((a.d:ℝ)^2+(j:ℝ)^2)^2 * he

theorem Arc.dir_cross {a : Arc} (h : 2 < a.d) :
    0 < cross (a.dir a.i) (a.dir a.last) := by
  have h0 : 0 < a.d := by omega
  rw [show a.last = (a.i : Int)+1 by simp [last,show a.d ≠ 2 by omega]]
  have hd := den_pos h0 a.i
  have hd' := den_pos h0 (a.i+1)
  unfold cross dir
  dsimp
  field_simp
  simp only [num,V.mul,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
    Int.cast_ofNat,Int.cast_one]
  have hx : 0 < (a.d : ℝ) := by exact_mod_cast h0
  have ht : 0 < 50*(a.d : ℝ)*((a.d:ℝ)^2+(a.i:ℝ)^2+a.i) := by positivity
  have he := base_norm a.q
  simp only [dot,V.real] at he
  convert ht using 1
  · ring
  · linear_combination 2*(a.d:ℝ)*((a.d:ℝ)^2+(a.i:ℝ)^2+a.i)*he

structure Sweeps (a : Arc) (p : Pose) : Prop where
  flip : p.f = a.f
  side : (a = diskArc ∧ p.u = ex) ∨
    (2 < a.d ∧ 0 ≤ cross (a.dir a.i) p.u ∧ 0 ≤ cross p.u (a.dir a.last))

theorem Sweeps.pos {a : Arc} {p : Pose} (h : Sweeps a p) : 0 < a.d := by
  rcases h.side with ⟨rfl,_⟩|⟨h',_⟩
  · decide
  · omega

theorem Sweeps.bound {a : Arc} {p : Pose} (h : Sweeps a p) {z : W} {b : ℝ}
    (h0 : 0 ≤ b) (h1 : b ≤ dot (a.dir a.i) z) (h2 : b ≤ dot (a.dir a.last) z) :
    b ≤ dot p.u z := by
  rcases h.side with ⟨rfl,he⟩|⟨hd,hl,hr⟩
  · have hx : diskArc.dir diskArc.i = ex := by
      norm_num [diskArc,Arc.dir,Arc.num,Arc.den,base,V.mul,ex]
    rwa [he,← hx]
  exact cone_le (Arc.dir_unit h.pos _) (Arc.dir_unit h.pos _) p.unit
    (Arc.dir_cross hd) hl hr h0 h1 h2


-- 一个向下取整的坐标至多损失一个单位。
theorem round_proj (n x d : Int) (hd : 0 < (d : ℝ)) :
    (n : ℝ)*(↑(x/d) : ℝ) - (n.natAbs : ℝ) ≤ (n : ℝ)*((x : ℝ)/d) := by
  have hd' : 0 < d := by exact_mod_cast hd
  have he : (x : ℝ) = (↑(x/d) : ℝ)*d + ↑(x%d) := by
    exact_mod_cast (Int.ediv_mul_add_emod x d).symm
  have h1 : (0:ℝ) ≤ ↑(x%d) := by exact_mod_cast Int.emod_nonneg x hd'.ne'
  have h2 : (↑(x%d) : ℝ) < d := by exact_mod_cast Int.emod_lt_of_pos x hd'
  have h3 : (0:ℝ) ≤ (n.natAbs : ℝ) := by positivity
  have h4 : -(n.natAbs : ℝ) ≤ (n:ℝ) := by exact_mod_cast (show -(n.natAbs : Int) ≤ n by omega)
  rw [← mul_div_assoc, le_div_iff₀ hd,he]
  nlinarith [mul_le_mul_of_nonneg_right h4 h1,mul_le_mul_of_nonneg_left h2.le h3]

theorem end_lower (n v : V) (a : Arc) (j : Int) (hd : 0 < a.d) :
    ((n.dot (a.atEnd j v) : Int) : ℝ) - n.x.natAbs - n.y.natAbs ≤
    dot (a.dir j) (rot n.real (conj (mir a.f v.real))) := by
  let p := (a.num j).mul (v.flip a.f)
  have hp : rot (a.dir j) (mir a.f v.real) =
      (((p.x : ℝ)/a.den j), ((p.y : ℝ)/a.den j)) := by
    rw [← V.real_flip]
    ext <;> simp [p,rot,Arc.dir,V.mul,V.real] <;> ring
  rw [dot_comm (a.dir j),← dot_rot,hp,V.real_dot]
  have hx := round_proj n.x p.x _ (Arc.den_pos hd j)
  have hy := round_proj n.y p.y _ (Arc.den_pos hd j)
  change (n.x:ℝ)*↑(p.x/a.den j) + (n.y:ℝ)*↑(p.y/a.den j) - _ - _ ≤
    (n.x:ℝ)*((p.x:ℝ)/a.den j) + (n.y:ℝ)*((p.y:ℝ)/a.den j)
  linarith

theorem sample_scale (p : Pose) (v n : V) :
    dot p.u (rot n.real (conj (mir p.f v.real))) =
      (U:ℝ) * dot n.real (p.act (sample v)) := by
  rw [dot_comm,← dot_rot]
  unfold Pose.act
  cases h : p.f <;> norm_num [sample,mir,conj,dot,rot,V.real,U] <;> ring

theorem Sweeps.project {a : Arc} {p : Pose} (h : Sweeps a p)
    (n v : V) (hl : 0 ≤ lower n (a.ends v)) :
    (lower n (a.ends v) : ℝ) ≤ (U:ℝ) * dot n.real (p.act (sample v)) := by
  rw [← sample_scale,h.flip]
  apply h.bound (by exact_mod_cast hl)
  · apply le_trans _ (end_lower n v a a.i h.pos)
    simp only [lower,Arc.ends,Int.cast_sub,Int.cast_natCast]
    gcongr
    exact_mod_cast min_le_left _ _
  · apply le_trans _ (end_lower n v a a.last h.pos)
    simp only [lower,Arc.ends,Int.cast_sub,Int.cast_natCast]
    gcongr
    exact_mod_cast min_le_right _ _


def R.contains (r : R) (v : W) : Prop :=
  r.xl ≤ (U:ℝ)*v.1 ∧ (U:ℝ)*v.1 ≤ r.xh ∧ r.yl ≤ (U:ℝ)*v.2 ∧ (U:ℝ)*v.2 ≤ r.yh

structure Cell (p : Pose) (x : Arc × R) : Prop where
  angles : Sweeps x.1 p
  pos : x.2.contains p.o

theorem wall_bound {k : K} {a : Arc} {p : Pose} (h : Sweeps a p)
    (n : V) : ∃ v, body k v ∧
      (wall (a.cloud k) n : ℝ) ≤ (U:ℝ)*dot n.real (p.act v) := by
  suffices aux : ∀ (ps : List (V × V)), (∀ x ∈ ps, x ∈ a.cloud k) →
      ∀ z : Int, 0 ≤ z → (∃ v, body k v ∧ (z : ℝ) ≤ (U:ℝ)*dot n.real (p.act v)) →
      ∃ v, body k v ∧ ((ps.foldl (fun w x => max w (lower n x)) z : Int) : ℝ) ≤
        (U:ℝ)*dot n.real (p.act v) by
    apply aux _ (fun _ h => h) 0 le_rfl
    exact ⟨0,body_zero k,by cases hf : p.f <;> simp [Pose.act,hf,mir,conj,rot,dot]⟩
  intro ps
  induction ps with
  | nil => exact fun _ _ _ h => h
  | cons v vs ih =>
    intro hall z hz hw
    apply ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) _ (hz.trans (le_max_left _ _))
    rcases le_total (lower n v) z with e | e
    · rwa [max_eq_left e]
    · rw [max_eq_right e]
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hall v (by simp))
      exact ⟨_,sample_body hu,h.project n u (hz.trans e)⟩


theorem disk_bound {p : Pose} (h : Inside .e p) (hu : p.u = ex) (hf : p.f = false) :
    2 ≤ p.o.1 ∧ p.o.1 ≤ 7 ∧ 2 ≤ p.o.2 ∧ p.o.2 ≤ 7 := by
  have a := h (2,0) (by norm_num [body,shape,origin,center])
  have b := h (-2,0) (by norm_num [body,shape,origin,center])
  have c := h (0,2) (by norm_num [body,shape,origin,center])
  have d := h (0,-2) (by norm_num [body,shape,origin,center])
  simp [Pose.place,Pose.act,InSquare,hu,hf,mir,rot_one] at a b c d
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem frame_contains {k : K} {a : Arc} {p : Pose} (h : Sweeps a p)
    (hb : Inside k p) (he : k = .e → p.u = ex ∧ p.f = false) : (frame k a).contains p.o := by
  unfold frame
  split
  · rename_i hk
    subst k
    obtain ⟨h1,h2,h3,h4⟩ := disk_bound hb (he rfl).1 (he rfl).2
    norm_num [R.contains,U]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · unfold R.contains
    obtain ⟨v,hv,h1⟩ := wall_bound (k:=k) h X.neg
    obtain ⟨w,hw,h2⟩ := wall_bound (k:=k) h X
    obtain ⟨s,hs,h3⟩ := wall_bound (k:=k) h Y.neg
    obtain ⟨t,ht,h4⟩ := wall_bound (k:=k) h Y
    have a1 := (hb v hv).1
    have a2 := (hb w hw).2.1
    have a3 := (hb s hs).2.2.1
    have a4 := (hb t ht).2.2.2
    norm_num [Pose.place,X,Y,V.real,V.neg,dot,U] at h1 h2 h3 h4 a1 a2 a3 a4 ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩


def Target.pos (t : Target) : W := ((t.x:ℝ)/100,(t.y:ℝ)/100)
def Target.axis (t : Target) : W := ((t.c:ℝ)/5,(t.s:ℝ)/5)

structure Close (p : Pose) (t : Target) (ε m : ℝ) : Prop where
  flip : p.f = t.f
  dx : |p.o.1 - t.pos.1| ≤ ε
  dy : |p.o.2 - t.pos.2| ≤ ε
  cos : 1 - 1/(2*m) ≤ dot t.axis p.u

theorem close_dir {t : Target} {a : Arc} {m j : Int} (hd : 0 < a.d) (hm : 0 < m)
    (hc : t.closeDir a m j) :
    1 - 1/(2*(m:ℝ)) ≤ dot (a.dir j) t.axis := by
  have h := Arc.den_pos hd j
  have h' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold Target.closeDir at hc
  have he := of_decide_eq_true hc
  have hh : (2*(m:ℝ)-1)*5*(a.den j:ℝ) ≤
      2*(m:ℝ)*((t.c:ℝ)*(a.num j).x+(t.s:ℝ)*(a.num j).y) := by exact_mod_cast he
  unfold dot Arc.dir Target.axis
  dsimp
  field_simp
  linarith

theorem near_sound {t : Target} {x : Arc × R} {e m : Int} {p : Pose}
    (h : Cell p x) (hm : 0 < m) (hb : near t e m x) :
    Close p t ((e:ℝ)/100000000) m := by
  rcases x with ⟨a,r⟩
  obtain ⟨ha,hp⟩ := h
  change Sweeps a p at ha
  change r.contains p.o at hp
  simp only [near,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := hb
  obtain ⟨b1,b2,b3,b4⟩ := hp
  have hx1 : (t.x:ℝ)*1000000-e ≤ r.xl := by exact_mod_cast h1
  have hx2 : (r.xh:ℝ) ≤ (t.x:ℝ)*1000000+e := by exact_mod_cast h2
  have hy1 : (t.y:ℝ)*1000000-e ≤ r.yl := by exact_mod_cast h3
  have hy2 : (r.yh:ℝ) ≤ (t.y:ℝ)*1000000+e := by exact_mod_cast h4
  norm_num [U] at b1 b2 b3 b4
  refine ⟨ha.flip.trans h0,?_,?_,?_⟩
  · simp only [Target.pos,abs_le]; constructor <;> linarith
  · simp only [Target.pos,abs_le]; constructor <;> linarith
  · rw [dot_comm]
    apply ha.bound _ (close_dir ha.pos hm h5) (close_dir ha.pos hm h6)
    have h : (1:ℝ) ≤ m := by exact_mod_cast (show (1:Int) ≤ m by omega)
    have hm' : (0:ℝ) < m := by linarith
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
end Seven
end
