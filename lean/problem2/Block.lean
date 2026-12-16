import Route
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

variable {a b : Cell} {W : Zone} {l h x y X Y u v θ φ : ℝ}
def lim (s : Bool) (u l : ℝ) := if s then 0 < u ∧ u < l else 0 ≤ u ∧ u ≤ l
def block (l h x y : ℝ) : Cell := fun s r t => lim s (r-x) l ∧ lim s (t-y) h
def bar (l x y θ : ℝ) : Cell := fun s r t =>
  ∃ u v, lim s u l ∧ lim s v 1 ∧
    r = x-u*cos θ+v*sin θ ∧ t = y-u*sin θ-v*cos θ

theorem horiz (l x y : ℝ) : bar l x y 0 = block l 1 (x-l) (y-1) := by
  funext s r t
  apply propext
  simp only [bar,block,cos_zero,sin_zero,mul_zero,mul_one,add_zero,sub_zero]
  constructor
  · rintro ⟨u,v,hu,hv,rfl,rfl⟩
    cases s <;> simp [lim] at * <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro H
    refine ⟨x-r,y-t,?_,?_,by ring,by ring⟩ <;>
      cases s <;> simp [lim] at * <;> constructor <;> linarith

theorem vert (l x y : ℝ) : bar l x y (π/2) = block 1 l x (y-l) := by
  funext s r t
  apply propext
  simp only [bar,block,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,sub_zero]
  constructor
  · rintro ⟨u,v,hu,hv,rfl,rfl⟩
    cases s <;> simp [lim] at * <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro H
    refine ⟨y-t,r-x,?_,?_,by ring,by ring⟩ <;>
      cases s <;> simp [lim] at * <;> constructor <;> linarith

theorem trans (hn : 3 ≤ n) (dx dy : ℝ)
    (safe : ∀ t ∈ Icc (0:ℝ) 1, ∀ x y, a true x y →
        Room n (x+t*dx) (y+t*dy) ∧ W (x+t*dx) (y+t*dy))
    (fin : (∀ s x y, a s x y → b s (x+dx) (y+dy)) ∨
      (∀ x y, a false x y → y+dy ≤ 0)) : Job n W 1 a b := by
  let v : Plane := !₂[dx,dy]
  refine move hn (fun i => .translate i v) (fun t p => translatePoint p v t)
    (fun _ _ _ _ => rfl) (by intro t; unfold translatePoint; fun_prop)
    (fun _ _ _ he => add_right_cancel he) (fun t ht p => safe t ht (p 0) (p 1)) ?_
  change (∀ s (p : Plane), a s (p 0) (p 1) → b s (p 0+1*dx) (p 1+1*dy)) ∨
    (∀ p : Plane, a false (p 0) (p 1) → p 1+1*dy ≤ 0)
  simp only [one_mul]
  exact fin.imp (fun g s p => g s _ _) (fun g p => g _ _)

theorem rectMove (hn : 3 ≤ n) (x' y' : ℝ)
    (safe : ∀ r t, min x x' < r → r < max x x'+l → min y y' < t → t < max y y'+h →
      Room n r t ∧ W r t) :
    Job n W 1 (block l h x y) (block l h x' y') := by
  refine trans hn (x'-x) (y'-y) ?_ (.inl ?_)
  · intro t ht r s hp
    simp [block,lim] at hp
    have line {p z z' w : ℝ} (h1 : z < p) (h2 : p-z < w) :
        min z z' < p+t*(z'-z) ∧ p+t*(z'-z) < max z z'+w := by
      rcases ht with ⟨ht,hu⟩
      rcases le_total z z' with h|h
      · rw [min_eq_left h,max_eq_right h]
        constructor <;> nlinarith
      · rw [min_eq_right h,max_eq_left h]
        constructor <;> nlinarith
    have hx := line (z':=x') hp.1.1 hp.1.2
    have hy := line (z':=y') hp.2.1 hp.2.2
    exact safe _ _ hx.1 hx.2 hy.1 hy.2
  · intro s r t hp
    simpa only [block,show r+(x'-x)-x'=r-x by ring,show t+(y'-y)-y'=t-y by ring] using hp

theorem exitMove (hn : 3 ≤ n) (hy : 0 ≤ y+l) (hy' : y+l ≤ n)
    (safe : ∀ r t, (n:ℝ)-2 < r → r < (n:ℝ)-1 → t < y+l → W r t) :
    Job n W 1 (block 1 l (n-2) y) void := by
  refine trans hn 0 (-(y+l)) ?_ (.inr ?_)
  · intro t ht r s hp
    simp [block,lim] at hp
    have hN : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hu := mul_nonneg ht.1 hy
    refine ⟨⟨by linarith,by linarith,by linarith,.inr ⟨by linarith,by linarith⟩⟩,
      safe _ _ (by linarith) (by linarith) (by linarith)⟩
  · intro r t hp
    simp [block,lim] at hp
    linarith

theorem shift (hn : 3 ≤ n) (x' y' : ℝ)
    (safe : ∀ t ∈ Icc (0:ℝ) 1, ∀ r s,
      bar l (x+t*(x'-x)) (y+t*(y'-y)) θ true r s → Room n r s ∧ W r s) :
    Job n W 1 (bar l x y θ) (bar l x' y' θ) := by
  refine trans hn (x'-x) (y'-y) ?_ (.inl ?_)
  · rintro t ht r s ⟨u,v,hu,hv,rfl,rfl⟩
    exact safe t ht _ _ ⟨u,v,hu,hv,by ring,by ring⟩
  · rintro s r t ⟨u,v,hu,hv,rfl,rfl⟩
    exact ⟨u,v,hu,hv,by ring,by ring⟩

-- The pivot is offset by z along the long side.
theorem pivot (hn : 3 ≤ n) (hθ : θ ≤ φ) (z : ℝ)
    (safe : ∀ α ∈ Icc θ φ, ∀ r s,
      bar l (x+z*cos α) (y+z*sin α) α true r s → Room n r s ∧ W r s) :
    Job n W 1 (bar l (x+z*cos θ) (y+z*sin θ) θ)
      (bar l (x+z*cos φ) (y+z*sin φ) φ) := by
  let c : Plane := !₂[x,y]
  have motion (t : ℝ) (s : Bool) (p : Plane)
      (hp : bar l (x+z*cos θ) (y+z*sin θ) θ s (p 0) (p 1)) :
      let α := θ+t*(φ-θ)
      bar l (x+z*cos α) (y+z*sin α) α s
        (rotatePoint p c (φ-θ) t 0) (rotatePoint p c (φ-θ) t 1) := by
    obtain ⟨u,v,hu,hv,hx,hy⟩ := hp
    refine ⟨u,v,hu,hv,?_,?_⟩
    · change x+(p 0-x)*cos (t*(φ-θ))-(p 1-y)*sin (t*(φ-θ)) = _
      rw [hx,hy,cos_add,sin_add]; ring
    · change y+(p 0-x)*sin (t*(φ-θ))+(p 1-y)*cos (t*(φ-θ)) = _
      rw [hx,hy,cos_add,sin_add]; ring
  refine move hn (fun i => .rotate i c (φ-θ)) (fun t p => rotatePoint p c (φ-θ) t)
    (fun _ _ _ _ => rfl) ?_ ?_ ?_ (.inl ?_)
  · intro t; simp only [Cert.rotAction]; exact Cert.rotCont _ _
  · intro t; simp only [Cert.rotAction]; exact Cert.rotInj _ _
  · intro t ht p hp
    have ht' : θ+t*(φ-θ) ∈ Icc θ φ := by
      rcases ht with ⟨ht,hu⟩
      constructor <;> nlinarith
    exact safe _ ht' _ _ (motion t true p hp)
  · intro s p hp
    simpa only [one_mul,add_sub_cancel] using motion 1 s p hp

theorem turn (hn : 3 ≤ n) (hθ : θ ≤ φ)
    (safe : ∀ α ∈ Icc θ φ, ∀ r s, bar l x y α true r s → Room n r s ∧ W r s) :
    Job n W 1 (bar l x y θ) (bar l x y φ) := by
  simpa only [zero_mul,add_zero] using pivot (W:=W) (l:=l) (x:=x) (y:=y) hn hθ 0
    (by simpa only [zero_mul,add_zero] using safe)

end
end Large
