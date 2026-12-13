import Seven.Bridge

/-! 利用梯形 D 的手性选择整体镜像，再用四分之一转动选取方向。
对 A、B、C 的坐标变换只改变模板参数，不移动其占据的点集。 -/
noncomputable section
namespace Seven
open ShapeId

theorem Represents.change {P : Placement} {i : ShapeId} {p : Pose} (hp : Represents P i p)
    (q : Pose) (f g : W → W)
    (hf : ∀ v, body (kind i) v → body (kind i) (f v))
    (hg : ∀ v, body (kind i) v → body (kind i) (g v))
    (hfg : ∀ v, f (g v) = v) (e : ∀ v, q.place v = p.place (f v)) : Represents P i q := by
  intro z
  rw [hp z]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨g v,hg _ hv,by rw [e,hfg]⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨f v,hf _ hv,(e v).symm⟩

theorem mir_mir (b : Bool) (v : W) : mir b (mir b v) = v := by
  cases b <;> simp [mir,conj]

def positive (p : Pose) : Pose := {p with f := false}
def spin (p : Pose) : Pose := ⟨p.o,turn p.u,false,p.unit.turn⟩
def reverseDir (p : Pose) : Pose := ⟨p.o,-p.u,false,p.unit.neg⟩

theorem Represents.positive {P : Placement} {i : ShapeId} {p : Pose} (hp : Represents P i p)
    (hi : i = A ∨ i = B ∨ i = C) : Represents P i (Seven.positive p) := by
  have h (v : W) : body (kind i) v → body (kind i) (mir p.f v) := by
    intro hv
    rcases hi with rfl|rfl|rfl <;> cases p.f <;>
      norm_num [kind,body,shape,origin,center,mir,conj] at hv ⊢ <;>
      repeat' apply And.intro
    all_goals linarith
  apply hp.change _ _ _ h h (mir_mir _)
  intro v
  simp [Pose.place,Pose.act,Seven.positive,mir_mir,show mir false v = v by rfl]

theorem Represents.spin {P : Placement} {i : ShapeId} {p : Pose} (hp : Represents P i p)
    (hi : i = A ∨ i = B) (hf : p.f = false) : Represents P i (Seven.spin p) := by
  apply hp.change _ turn (fun v => -turn v)
  · intro v h
    rcases hi with rfl|rfl <;> norm_num [kind,body,shape,origin,center,turn] at h ⊢ <;>
      repeat' apply And.intro
    all_goals linarith
  · intro v h
    rcases hi with rfl|rfl <;> norm_num [kind,body,shape,origin,center,turn] at h ⊢ <;>
      repeat' apply And.intro
    all_goals linarith
  · intro v; simp [turn]
  · intro v
    ext <;> simp [Pose.place,Pose.act,Seven.spin,hf,mir,rot,turn] <;> ring

theorem Represents.reverseDir {P : Placement} {p : Pose} (hp : Represents P C p)
    (hf : p.f = false) : Represents P C (Seven.reverseDir p) := by
  have h (v : W) (hv : body (kind C) v) : body (kind C) (-v) := by
    norm_num [kind,body,shape,origin,center] at hv ⊢
    repeat' apply And.intro
    all_goals linarith
  apply hp.change _ _ _ h h neg_neg
  intro v
  ext <;> simp [Pose.place,Pose.act,Seven.reverseDir,hf,mir,rot]

theorem body_disk (v : W) : body (kind E) v ↔ dot v v ≤ 4 := by
  norm_num [kind,body,shape,origin,center,dot,pow_two]

theorem act_disk {u : W} (hu : UnitV u) (f : Bool) (v : W) (hv : body (kind E) v) :
    body (kind E) (rot u (mir f v)) := by
  rw [body_disk] at *
  have h : dot (rot u (mir f v)) (rot u (mir f v)) = dot u u * dot v v := by
    cases f <;> simp [dot,rot,mir,conj] <;> ring
  rwa [h,show dot u u = 1 from hu,one_mul]

theorem Represents.disk {P : Placement} {p : Pose} (hp : Represents P E p) :
    Represents P E ⟨p.o,ex,false,by simp [UnitV,ex,dot]⟩ := by
  apply hp.change _ (fun v => mir p.f (rot (conj p.u) v)) p.act
  · intro v hv
    have h := act_disk (u:=conj p.u) (by simp [UnitV,conj,dot]; nlinarith [p.unit.sq]) false v hv
    rw [body_disk] at h ⊢
    cases p.f <;> simpa [mir,conj,dot] using h
  · exact act_disk p.unit p.f
  · intro v
    simp [Pose.act,rot_inv p.unit,mir_mir]
  · intro v
    have h : UnitV (conj p.u) := by simp [UnitV,conj,dot]; nlinarith [p.unit.sq]
    have he := rot_inv h v
    rw [show conj (conj p.u) = p.u by simp [conj]] at he
    simp [Pose.place,Pose.act,mir_mir,he,show mir false v = v by rfl,rot_one]

theorem sectors (u : W) : Sector 0 u ∨ Sector 1 u ∨ Sector 2 u ∨ Sector 3 u := by
  rcases le_total 0 (cross (base 0).real u) with h|h <;>
    rcases le_total 0 (dot (base 0).real u) with e|e
  · exact .inl ⟨h,e⟩
  · right; left; norm_num [Sector,base,V.real,cross,dot] at *; constructor <;> linarith
  · right; right; right; norm_num [Sector,base,V.real,cross,dot] at *; constructor <;> linarith
  · right; right; left; norm_num [Sector,base,V.real,cross,dot] at *; constructor <;> linarith

theorem quadrants (u : W) :
    Sector 0 u ∨ Sector 0 (turn u) ∨ Sector 0 (turn (turn u)) ∨
      Sector 0 (turn (turn (turn u))) := by
  rcases sectors u with h|h|h|h
  · exact .inl h
  · right; right; right; norm_num [Sector,base,V.real,cross,dot,turn] at *; constructor <;> linarith
  · right; right; left; norm_num [Sector,base,V.real,cross,dot,turn] at *; constructor <;> linarith
  · right; left; norm_num [Sector,base,V.real,cross,dot,turn] at *; constructor <;> linarith

theorem normalized_square {P : Placement} {i : ShapeId} (hi : i = A ∨ i = B) :
    ∃ p, Represents P i p ∧ Normal (kind i) p := by
  obtain ⟨r,hr⟩ := raw_pose P i
  have h := hr.rep.positive (hi.imp_right Or.inl)
  have h1 := h.spin hi rfl
  have h2 := h1.spin hi rfl
  have h3 := h2.spin hi rfl
  have hn (p : Pose) (hf : p.f = false) (hs : Sector 0 p.u) : Normal (kind i) p := by
    rcases hi with rfl|rfl <;> exact ⟨0,by simp [kind,hf,charts],hs⟩
  rcases quadrants r.u with e|e|e|e
  · exact ⟨_,h,hn _ rfl e⟩
  · exact ⟨_,h1,hn _ rfl e⟩
  · exact ⟨_,h2,hn _ rfl e⟩
  · exact ⟨_,h3,hn _ rfl e⟩

theorem normalized_C (P : Placement) : ∃ p, Represents P C p ∧ Normal (kind C) p := by
  obtain ⟨r,hr⟩ := raw_pose P C
  have h := hr.rep.positive (.inr (.inr rfl))
  have h' := h.reverseDir rfl
  simp only [Normal,kind,reduceCtorEq,↓reduceIte]
  rcases sectors r.u with e|e|e|e
  · exact ⟨_,h,0,by simp [positive,charts],e⟩
  · exact ⟨_,h,1,by simp [positive,charts],e⟩
  · refine ⟨_,h',0,by simp [reverseDir,charts],?_⟩
    norm_num [Sector,reverseDir,positive,base,V.real,dot,cross] at e ⊢
    constructor <;> linarith
  · refine ⟨_,h',1,by simp [reverseDir,charts],?_⟩
    norm_num [Sector,reverseDir,positive,base,V.real,dot,cross] at e ⊢
    constructor <;> linarith

theorem normal_triangle (p : Pose) : Normal .t p := by
  simp only [Normal,reduceCtorEq,↓reduceIte]
  rcases sectors p.u with h|h|h|h
  · exact ⟨0,by cases p.f <;> decide,h⟩
  · exact ⟨1,by cases p.f <;> decide,h⟩
  · exact ⟨2,by cases p.f <;> decide,h⟩
  · exact ⟨3,by cases p.f <;> decide,h⟩


def push (g : Plane ≃ᵢ Plane) (P : Placement) : Placement := fun i => (P i).trans g

theorem push_mem (g : Plane ≃ᵢ Plane) (P : Placement) (i : ShapeId) (v : Plane) :
    v ∈ placedShape P i ↔ g v ∈ placedShape (push g P) i := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨w,hw,g.injective he⟩

theorem push_valid {g : Plane ≃ᵢ Plane} {P : Placement} (hg : IsBoxSymmetry g)
    (hp : IsValid P) : IsValid (push g P) where
  in_box i := by
    rintro _ ⟨v,hv,rfl⟩
    exact (hg _).mp (hp.in_box i ⟨v,hv,rfl⟩)
  no_overlap i j ne := by
    have e (k : ShapeId) : placedShape (push g P) k = g.toHomeomorph '' placedShape P k := by
      ext v
      obtain ⟨w,rfl⟩ := g.surjective v
      change g w ∈ _ ↔ g w ∈ g '' _
      rw [← push_mem g P k]
      exact ⟨fun h => ⟨w,h,rfl⟩,by rintro ⟨z,hz,he⟩; rwa [← g.injective he]⟩
    rw [e,e,← Homeomorph.image_interior,← Homeomorph.image_interior,Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    obtain rfl := g.toHomeomorph.injective he
    exact Set.disjoint_left.mp (hp.no_overlap i j ne) hu hv

def mirrorBox := Packing.rigid 0 9 1 0 0 (-1) (by norm_num)
def turnBox := Packing.rigid 9 0 0 (-1) 1 0 (by norm_num)

theorem mirror_sym : IsBoxSymmetry mirrorBox := by
  intro p
  simp [mirrorBox,Packing.rigid_apply,Box]
  exact fun _ _ => and_comm

theorem turn_sym : IsBoxSymmetry turnBox := by
  intro p
  simp [turnBox,Packing.rigid_apply,Box]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def rotPose (p : Pose) : Pose := ⟨(9-p.o.2,p.o.1),turn p.u,p.f,p.unit.turn⟩

theorem PlacedBy.rotPose {P : Placement} {g : Plane ≃ᵢ Plane} {p : Pose}
    (h : PlacedBy (push g P) D p) :
    PlacedBy (push (g.trans turnBox) P) D (Seven.rotPose p) := by
  intro v
  change turnBox (push g P D _) = _
  rw [h]
  simp [turnBox,Packing.rigid_apply,Seven.rotPose,Pose.place,Pose.act,vec,rot,turn]
  congr 1; ring

theorem positive_D (P : Placement) :
    ∃ g p, IsBoxSymmetry g ∧ PlacedBy (push g P) D p ∧ p.f = false := by
  obtain ⟨p,hp⟩ := raw_pose P D
  cases hf : p.f with
  | false => exact ⟨IsometryEquiv.refl Plane,p,fun _ => Iff.rfl,hp,hf⟩
  | true =>
    have h : UnitV (conj p.u) := by simp [UnitV,conj,dot]; nlinarith [p.unit.sq]
    refine ⟨mirrorBox,⟨(p.o.1,9-p.o.2),conj p.u,false,h⟩,mirror_sym,?_,rfl⟩
    intro v
    change mirrorBox (P D _) = _
    rw [hp]
    simp [mirrorBox,Packing.rigid_apply,Pose.place,Pose.act,vec,rot,hf,mir,conj]
    congr 1; ring

theorem normalized_D (P : Placement) :
    ∃ g p, IsBoxSymmetry g ∧ Represents (push g P) D p ∧ Normal (kind D) p := by
  obtain ⟨g,p,hg,hp,hf⟩ := positive_D P
  have next {k : Plane ≃ᵢ Plane} (h : IsBoxSymmetry k) : IsBoxSymmetry (k.trans turnBox) :=
    fun v => (h v).trans (turn_sym (k v))
  have hn (q : Pose) (f : q.f = false) (s : Sector 0 q.u) : Normal (kind D) q := by
    simp only [Normal,kind,reduceCtorEq,↓reduceIte]
    exact ⟨0,by simp [f,charts],s⟩
  rcases quadrants p.u with h|h|h|h
  · exact ⟨_,_,hg,hp.rep,hn _ hf h⟩
  · exact ⟨_,_,next hg,hp.rotPose.rep,hn _ hf h⟩
  · exact ⟨_,_,next (next hg),hp.rotPose.rotPose.rep,hn _ hf h⟩
  · exact ⟨_,_,next (next (next hg)),hp.rotPose.rotPose.rotPose.rep,hn _ hf h⟩


theorem normalize (P : Placement) (val : IsValid P) :
    ∃ g Q, IsBoxSymmetry g ∧ (∀ i, Represents (push g P) i (Q i)) ∧ Good Q := by
  obtain ⟨g,p,hg,hp,hn⟩ := normalized_D P
  have h (i : ShapeId) : ∃ q, Represents (push g P) i q ∧ Normal (kind i) q := by
    cases i
    · exact normalized_square (.inl rfl)
    · exact normalized_square (.inr rfl)
    · exact normalized_C _
    · exact ⟨_,hp,hn⟩
    · obtain ⟨r,h⟩ := raw_pose (push g P) E
      exact ⟨_,h.rep.disk,by simp [Normal,kind]⟩
    · obtain ⟨r,h⟩ := raw_pose (push g P) F
      exact ⟨_,h.rep,normal_triangle _⟩
    · obtain ⟨r,h⟩ := raw_pose (push g P) G
      exact ⟨_,h.rep,normal_triangle _⟩
  let Q := fun i => (h i).choose
  have hr (i : ShapeId) : Represents (push g P) i (Q i) := (h i).choose_spec.1
  have hv := push_valid hg val
  exact ⟨g,Q,hg,hr,fun i => (h i).choose_spec.2,
    fun i => (hr i).inside hv, fun i j => (hr i).apart (hr j) hv⟩

end Seven
end
