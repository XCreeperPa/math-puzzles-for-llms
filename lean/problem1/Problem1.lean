import Seven.Normalize
import Seven.Tangent

noncomputable section
namespace Seven

def answer (two : Bool) : Placement := if two then sol₂ else sol₁

theorem answer_rep {p : Pose} {two : Bool} {i : ShapeId}
    (h : ExactPose p (target two i)) : Represents (answer two) i p := by
  apply PlacedBy.rep
  intro v
  simp only [Pose.place,Pose.act,h.1,h.2.1,h.2.2]
  cases two <;> cases i <;> ext j <;> fin_cases j <;>
    norm_num [answer,sol₁,sol₂,Packing.rigid_apply,vec,origin,center,kind,
      target,goalA,goalB,goalC,goalD,goalE,goalF,goalG,Target.pos,Target.axis,rot,mir,conj] <;> ring

theorem align {P : Placement} {g : Plane ≃ᵢ Plane} {p : Pose} {i j : ShapeId} {two : Bool}
    (hp : Represents (push g P) i p) (he : ExactPose p (target two j)) (hk : kind i = kind j)
    (v : Plane) : v ∈ placedShape P i ↔ g v ∈ placedShape (answer two) j := by
  rw [push_mem g P i,← vec_of (g v),hp,answer_rep he,hk]

theorem classify (P : Placement) (val : IsValid P) : ∃ two, SamePlacement P (answer two) := by
  obtain ⟨g,Q,hg,hq,good⟩ := normalize P val
  rcases global_cover good with ⟨two,h⟩|⟨two,h⟩
  · exact ⟨two,g,hg,.inl (fun i => align (hq i) (unique good h i) rfl)⟩
  · exact ⟨two,g,hg,.inr (fun i => align (hq (swapFG i)) (unique good.swap h i) (kind_swap i))⟩

end Seven
end

#print axioms problem1_basic

-- 进阶要求：除这两种外不存在其他合法放置
theorem problem1_advanced :
    ∀ (P : Placement), IsValid P →
      SamePlacement P sol₁ ∨ SamePlacement P sol₂ := by
  intro P hP
  obtain ⟨two, h⟩ := Seven.classify P hP
  cases two
  · exact .inl h
  · exact .inr h

#print axioms problem1_advanced
