import Seven.Residual
import Seven.Bridge

/-! 圆盘相切的二阶约束。B 的顶边取一点检验，负转角时沿边回退 -4 sin θ。 -/
noncomputable section
namespace Seven
open ShapeId

set_option maxHeartbeats 600000 in
theorem tangent_estimate {a b u v c s k : ℝ}
    (hunit : c^2 + s^2 = 1) (hc : 999/1000 ≤ c) (hs : |s| ≤ 1/25)
    (hb : 0 ≤ b) (hb' : b ≤ 8/100) (ha : 4*a ≤ 3*b)
    (hl : -2*(1-c) ≤ a) (hl' : 2*s-2*(1-c) ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 5/1000) (huv : 3*u ≤ v^2)
    (hk : (k = 0 ∧ 0 ≤ s) ∨ (k = 4 ∧ s ≤ 0))
    (ht : 4 ≤ (a-u+(k*c-2)*s)^2+(2-(b+v-2*(1-c)+k*s^2))^2) :
    b = 0 ∧ s = 0 ∧ a = 0 ∧ u = 0 ∧ v = 0 ∧ c = 1 := by
  have hc' : c ≤ 1 := by nlinarith only [hunit,sq_nonneg s,hc]
  have he : 2*(1-c) ≤ 11/10*s^2 := by
    nlinarith only [hunit,hc',mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc')]
  have hss : s^2 ≤ 1/625 := by
    rw [abs_le] at hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)]
  have huv' : u ≤ v/500 := by nlinarith only [huv,hv,hv']
  have hm : |a-u| ≤ 1/10 := by rw [abs_le]; constructor <;> linarith
  have hm' : |a-u| ≤ 3/4*b+11/10*s^2+v/500 := by rw [abs_le]; constructor <;> linarith
  have hm2 : (a-u)^2 ≤ 3/40*b+11/100*s^2+v/5000 := by
    have hmul := mul_le_mul hm hm' (abs_nonneg _) (by norm_num)
    rw [← sq,sq_abs] at hmul
    linarith
  have hd : ((k*c-2)*s)^2 ≤ 4*s^2 := by
    have h : (k*c-2)^2 ≤ 4 := by
      rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩ <;> nlinarith only [mul_nonneg
        (show 0 ≤ c by linarith only [hc]) (sub_nonneg.mpr hc')]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have dx : (a-u+(k*c-2)*s)^2 ≤ 3/20*b+822/100*s^2+v/2500 := by
    nlinarith only [hd,hm2,sq_nonneg (a-u-(k*c-2)*s)]
  let z := b+v-2*(1-c)+k*s^2
  have hk0 : k=0 → s^2 ≤ b/25 := by
    intro hk0
    have hpos : 0 ≤ s := by rcases hk with h|h <;> linarith only [h,hk0]
    have hle : s^2 ≤ s/25 := by nlinarith only [hpos,(abs_le.mp hs).2]
    linarith only [hle,he,hl',ha,hpos]
  have hz : 0 ≤ z ∧ z ≤ 1 := by
    unfold z
    rcases hk with ⟨hk,_⟩|⟨hk,_⟩
    · have h := hk0 hk
      rw [hk]; constructor <;> linarith
    · rw [hk]; constructor <;> linarith [sq_nonneg s]
  have dy : 3*z ≤ (a-u+(k*c-2)*s)^2 := by
    change 4 ≤ _+(2-z)^2 at ht
    nlinarith only [ht,mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  have key : 0 ≤ -b-v-s^2/10 := by
    unfold z at dy
    rcases hk with ⟨hk,_⟩|⟨hk,_⟩
    · rw [hk] at dy dx
      linarith [hk0 hk,sq_nonneg s]
    · rw [hk] at dy dx
      linarith [sq_nonneg s]
  have sz : s = 0 := by nlinarith only [key,hb,hv]
  have cz : c = 1 := by nlinarith only [hunit,hc,sz]
  have bz : b = 0 := by linarith only [key,hb,hv,sq_nonneg s]
  have vz : v = 0 := by linarith only [key,hb,hv,sq_nonneg s]
  exact ⟨bz,sz,by linarith only [bz,cz,ha,hl],by linarith only [hu,huv',vz],vz,cz⟩


theorem exact_BE {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    (P B).o = (1,4) ∧ (P B).u = ex ∧ (P E).o = (2,7) := by
  obtain ⟨hu,_,hv,hv'⟩ := disk_bounds g h
  obtain ⟨t,ht,ht',hd⟩ := sliding g h
  have huv : 3*diskX P ≤ (diskY P)^2 := by
    have he := disk_slide g h ht ht' hd
    split at he <;> linarith
  obtain ⟨hb,ha⟩ := corner_bounds g h
  obtain ⟨hl,hl'⟩ := B_walls g h
  have hs := abs_le.mp h.b_bounds.sin
  obtain ⟨k,hk,h1,h2⟩ : ∃ k : ℝ,
      ((k = 0 ∧ 0 ≤ (P B).u.2) ∨ (k = 4 ∧ (P B).u.2 ≤ 0)) ∧
      -2 ≤ k*(P B).u.2 ∧ k*(P B).u.2 ≤ 0 := by
    rcases le_total 0 (P B).u.2 with he|he
    · exact ⟨0, .inl ⟨rfl,he⟩,by linarith,by linarith⟩
    · exact ⟨4, .inr ⟨rfl,he⟩,by linarith,by linarith⟩
  obtain ⟨eb,es,ea,eu,ev,ec⟩ := tangent_estimate (P B).unit.sq h.b_bounds.cos
    h.b_bounds.sin hb (abs_le.mp h.b_bounds.low).2 ha hl hl' hu hv hv' huv hk (B_top g h k h1 h2)
  unfold offsetX at ea
  unfold offsetY at eb
  unfold diskX at eu
  unfold diskY at ev
  refine ⟨?_,?_,?_⟩
  all_goals ext <;> simp [ex] <;> linarith

theorem exact_C {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    (motions P two C).fixed := by
  refine ⟨(fixed_C g h).1,?_⟩
  obtain ⟨t,ht,ht',hd⟩ := sliding g h
  obtain ⟨bo,bu,eo⟩ := exact_BE g h
  rw [hd]
  suffices t = 0 by rw [this]; cases two <;> ext <;> norm_num [drag]
  cases two
  · by_contra he
    have hp := lt_of_le_of_ne ht (Ne.symm he)
    have hw : Site false C (2,3) := by
      norm_num [Site,body,shape,localPt,mir,conj,rot,kind,origin,center,target,goalC,
        Target.axis,Target.pos]
    have hm := slide_own g h hw
    let v : W := (1-4*t/5,-1+3*t/5)
    have hf : (P B).f = false := h.b_bounds.hand
    apply square_clear g (i:=C) (by decide) (v:=v) _ _ hf
    · rw [show (P B).place v = (2,3) + (motions P false C).d by
        rw [hd]; ext <;> simp [Pose.place,Pose.act,bo,bu,hf,mir,rot_one,drag,v] <;> ring]
      exact hm
    all_goals simp only [v,abs_lt]; constructor <;> linarith
  · have hh := disk_slide g h ht ht' hd
    norm_num [diskX,diskY,eo] at hh
    linarith

def ExactPose (p : Pose) (t : Target) := p.o = t.pos ∧ p.u = t.axis ∧ p.f = t.f

theorem exact_of_fixed {P : Config} {two : Bool} (h : Near P two) {i : ShapeId}
    (hx : (motions P two i).fixed) : ExactPose (P i) (target two i) := by
  obtain ⟨hu,hd⟩ := hx
  refine ⟨sub_eq_zero.mp hd,?_,(h i).flip⟩
  have he := resolve_axes (axis_unit two i) (P i).u
  change rot (target two i).axis (motions P two i).u = (P i).u at he
  rw [hu,rot_comm,rot_one] at he
  exact he.symm

theorem unique {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    ∀ i, ExactPose (P i) (target two i) := by
  obtain ⟨bo,bu,eo⟩ := exact_BE g h
  intro i
  cases i
  case B =>
    refine ⟨?_,?_,(h B).flip⟩ <;> norm_num [target,goalB,Target.pos,Target.axis,bo,bu,ex]
  case E =>
    obtain ⟨eu,_⟩ := (g.normal E).disk rfl
    refine ⟨?_,?_,(h E).flip⟩ <;> norm_num [target,goalE,Target.pos,Target.axis,eo,eu,ex]
  case C => exact exact_of_fixed h (exact_C g h)
  all_goals exact exact_of_fixed h (fixed g h (by simp [Solid]))

end Seven
end
