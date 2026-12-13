import Seven.Data
/-! 两组对偶证书的共同推论。取五块的最大绝对正弦作半径，
得到 r ≤ 9 r / 10。矩形 C 只剩沿长边的移动。 -/
noncomputable section
namespace Seven
open ShapeId

def radius (M : ShapeId → Motion) :=
  max |(M A).u.2| (max |(M D).u.2| (max |(M C).u.2| (max |(M F).u.2| |(M G).u.2|)))

theorem radius_ok (M : ShapeId → Motion) : Radius M (radius M) := by
  intro i hi
  cases i <;> simp [radius,Main,le_max_iff] at hi ⊢

theorem key_sin {i : ShapeId} (hi : Main i) (two : Bool) : keyS i ∈ keys two := by
  cases i <;> simp [keys,Main] at hi ⊢

theorem radius_zero {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    radius (motions P two) = 0 := by
  obtain ⟨ts,ws,ok⟩ := stress_exists two
  let M := motions P two
  have hr := radius_ok M
  have h0 := (abs_nonneg _).trans (hr A (by simp [Main]))
  have small (i : ShapeId) (hi : Main i) : |(M i).u.2| ≤ 9/10 * radius M := by
    have he := bounds g h ok hr (key_sin hi two)
    rw [keyS,eval_atom] at he
    simpa [evalC,M] using he
  have hh : radius M ≤ 9/10 * radius M := by
    unfold radius
    rw [max_le_iff,max_le_iff,max_le_iff,max_le_iff]
    exact ⟨small A (by simp [Main]),small D (by simp [Main]),small C (by simp [Main]),
      small F (by simp [Main]),small G (by simp [Main])⟩
  change radius M = 0
  linarith

theorem locked_axes {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {i : ShapeId} (hi : Main i) : (motions P two i).u = ex := by
  have hs := radius_ok (motions P two) i hi
  rw [radius_zero g h,abs_nonpos_iff] at hs
  have hc := (h.small hi).cos
  have he := (h.small hi).unit.sq
  rw [hs] at he
  ext
  · change (motions P two i).u.1 = 1
    nlinarith
  · exact hs

theorem locked_coords {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {f : Form} (hf : f ∈ keys two) : evalF (motions P two) f = 0 := by
  obtain ⟨ts,ws,ok⟩ := stress_exists two
  have h1 := bounds g h ok (radius_ok _) hf
  rwa [radius_zero g h,mul_zero,abs_nonpos_iff] at h1

def Solid (i : ShapeId) := i = A ∨ i = D ∨ i = F ∨ i = G

theorem fixed {P : Config} {two : Bool} (g : Good P) (h : Near P two)
    {i : ShapeId} (hi : Solid i) : (motions P two i).fixed := by
  have hm : Main i := by rcases hi with rfl|rfl|rfl|rfl <;> simp [Main]
  have hx := locked_coords g h (f:=keyX i) (by rcases hi with rfl|rfl|rfl|rfl <;> simp [keys])
  have hy := locked_coords g h (f:=keyY i) (by rcases hi with rfl|rfl|rfl|rfl <;> simp [keys])
  refine ⟨locked_axes g h hm,?_⟩
  ext
  · simpa [keyX,eval_atom,evalC] using hx
  · simpa [keyY,eval_atom,evalC] using hy

theorem fixed_C {P : Config} {two : Bool} (g : Good P) (h : Near P two) :
    (motions P two C).u = ex ∧
    (if two then (motions P two C).d.2 = 0
      else 3*(motions P two C).d.1+4*(motions P two C).d.2 = 0) := by
  refine ⟨locked_axes g h (by simp [Main]),?_⟩
  have e := locked_coords g h (f:=keyN two) (by simp [keys])
  cases two <;> norm_num [keyN,eval_atom,evalC] at e ⊢ <;> linarith
end Seven
end
