import Start
import Turn
open Staircase Real Set
namespace Large
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n k l : ℕ} {P Q : Placement n}

-- true 表示内部点，false 表示含边界的全部点。
abbrev Cell := Bool → ℝ → ℝ → Prop
abbrev Layout := ℕ → Cell
abbrev Zone := ℝ → ℝ → Prop
def void : Cell := fun _ _ _ => False
def parts (s : Bool) (S : Set Plane) := if s then interior S else S
def Rep (S : Set Plane) (a : Cell) :=
  ∀ s p, p ∈ parts s S → a s (p 0) (p 1)



theorem subRep {S T : Set Plane} {a : Cell} (h : Rep S a) (e : T ⊆ S) : Rep T a := by
  intro s p hp
  apply h
  cases s
  · exact e hp
  · exact interior_mono e hp

def Config (P : Placement n) (A : Layout) := ∀ i : Fin n, Rep (P i) (A i.val)

def Clear (P : Placement n) (i : Fin n) (W : Zone) :=
  ∀ j : Fin n, j ≠ i → ∀ p ∈ interior (P j), ¬W (p 0) (p 1)

-- 一块矩形的至多 k 步操作。其他矩形只能保持原样或被自动取走。
def Job (n : ℕ) (W : Zone) (k : ℕ) (a b : Cell) :=
  ∀ (P : Placement n) (i : Fin n), IsValid n P → Rep (P i) a → Clear P i W →
    ∃ Q r ms, r ≤ k ∧ Cert.Path P Q r ms ∧ IsValid n Q ∧ Rep (Q i) b ∧
      ∀ j, j ≠ i → Q j ⊆ P j

def Route (n k : ℕ) (A B : Layout) :=
  ∀ P : Placement n, IsValid n P → Config P A →
    ∃ Q r ms, r ≤ k ∧ Cert.Path P Q r ms ∧ IsValid n Q ∧ Config Q B

variable {a b c : Cell} {W V : Zone} {A B C : Layout}
theorem stay (h : ∀ s x y, a s x y → b s x y) : Job n W k a b := by
  intro P i hv hp _
  exact ⟨P,0,[],Nat.zero_le _,.nil _,hv,fun s p e => h _ _ _ (hp s p e),fun _ _ => Subset.rfl⟩

theorem idle : Job n W k a a := stay fun _ _ _ h => h

theorem Job.more (h : Job n W k a b) (he : k ≤ l) : Job n W l a b := by
  intro P i hv hp hc
  obtain ⟨Q,r,u,e,hs⟩ := h P i hv hp hc
  exact ⟨Q,r,u,e.trans he,hs⟩

theorem Job.zone (h : Job n V k a b) (e : ∀ x y, V x y → W x y) : Job n W k a b := by
  intro P i hv hp hc
  exact h P i hv hp fun j hj p hq hv' => hc j hj p hq (e _ _ hv')

theorem Job.join (h : Job n W k a b) (g : Job n W l b c) : Job n W (k+l) a c := by
  intro P i hv hp hc
  obtain ⟨Q,r,u,e,f,v,t,z⟩ := h P i hv hp hc
  obtain ⟨R,s,w,d,j,v',t',z'⟩ := g Q i v t (fun j hj p hq => hc j hj p (interior_mono (z j hj) hq))
  exact ⟨R,_,_,Nat.add_le_add e d,f.join j,v',t',fun j hj => (z' j hj).trans (z j hj)⟩

theorem Route.join (h : Route n k A B) (g : Route n l B C) : Route n (k+l) A C := by
  intro P hv hp
  obtain ⟨Q,r,u,e,f,v,t⟩ := h P hv hp
  obtain ⟨R,s,w,d,j,v',t'⟩ := g Q v t
  exact ⟨R,_,_,Nat.add_le_add e d,f.join j,v',t'⟩

-- 当前编号 i 的下方编号遵循布局 L，上方编号遵循布局 U。
def Free (n : ℕ) (L U : Layout) (i : ℕ) : Zone := fun x y =>
  ∀ j : ℕ, j < n → (j < i → ¬L j true x y) ∧ (i < j → ¬U j true x y)

theorem perform {i : Fin n} (hv : IsValid n P)
    (hp : Rep (P i) a) (lo : ∀ j : Fin n, j.val < i.val → Rep (P j) (A j.val))
    (hi : ∀ j : Fin n, i.val < j.val → Rep (P j) (B j.val))
    (h : Job n (Free n A B i.val) k a b) :
    ∃ Q r ms, r ≤ k ∧ Cert.Path P Q r ms ∧ IsValid n Q ∧ Rep (Q i) b ∧
      ∀ j, j ≠ i → Q j ⊆ P j := by
  apply h P i hv hp
  intro j hj p hq hw
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with he|he
  · exact (hw _ j.isLt).1 he (lo j he true p hq)
  · exact (hw _ j.isLt).2 he (hi j he true p hq)

theorem ascend (h : ∀ i, i < n → Job n (Free n B A i) k (A i) (B i)) :
    Route n (k*n) A B := by
  intro P hv hp
  have aux (m : ℕ) (hm : m ≤ n) :
      ∃ Q r ms, r ≤ k*m ∧ Cert.Path P Q r ms ∧ IsValid n Q ∧
        ∀ j : Fin n, Rep (Q j) (if j.val < m then B j.val else A j.val) := by
    induction m with
    | zero => exact ⟨P,0,[],by simp,.nil _,hv,by simpa [Config] using hp⟩
    | succ m ih =>
      obtain ⟨Q,r,u,e,f,v,t⟩ := ih (by omega)
      let i : Fin n := ⟨m,hm⟩
      obtain ⟨R,s,w,d,g,v',t',z⟩ := perform (i:=i) v
        (by simpa [i] using t i)
        (fun j hj => by simpa [show j.val < m from hj] using t j)
        (fun j hj => by simpa [show ¬j.val < m by change m < j.val at hj; omega] using t j)
        (h m hm)
      refine ⟨R,_,_,by rw [Nat.mul_succ]; exact Nat.add_le_add e d,f.join g,v',?_⟩
      intro j
      by_cases eq : j = i
      · subst j; simpa [i] using t'
      have ne : j.val ≠ m := Fin.val_ne_of_ne eq
      simp only [show j.val < m+1 ↔ j.val < m by omega]
      exact subRep (t j) (z j eq)
  obtain ⟨Q,r,u,e,f,v,t⟩ := aux n le_rfl
  exact ⟨Q,r,u,e,f,v,fun j => by simpa [j.isLt] using t j⟩

theorem descend (h : ∀ i, i < n → Job n (Free n A B i) k (A i) (B i)) :
    Route n (k*n) A B := by
  intro P hv hp
  have aux (m : ℕ) (hm : m ≤ n) :
      ∃ Q r ms, r ≤ k*m ∧ Cert.Path P Q r ms ∧ IsValid n Q ∧
        ∀ j : Fin n, Rep (Q j) (if j.val < n-m then A j.val else B j.val) := by
    induction m with
    | zero =>
      exact ⟨P,0,[],by simp,.nil _,hv,fun j => by simpa [j.isLt] using hp j⟩
    | succ m ih =>
      obtain ⟨Q,r,u,e,f,v,t⟩ := ih (by omega)
      let i : Fin n := ⟨n-(m+1),by omega⟩
      have eq : n-m = i.val+1 := by simp [i]; omega
      obtain ⟨R,s,w,d,g,v',t',z⟩ := perform (i:=i) v
        (by simpa [eq] using t i)
        (fun j hj => by simpa [show j.val < n-m by omega] using t j)
        (fun j hj => by simpa [show ¬j.val < n-m by omega] using t j)
        (h i.val i.isLt)
      refine ⟨R,_,_,by rw [Nat.mul_succ]; exact Nat.add_le_add e d,f.join g,v',?_⟩
      intro j
      by_cases e' : j = i
      · subst j; simpa [i] using t'
      have ne := Fin.val_ne_of_ne e'
      change Rep _ (if j.val < i.val then _ else _)
      simp only [show j.val < i.val ↔ j.val < n-m by omega]
      exact subRep (t j) (z j e')
  obtain ⟨Q,r,u,e,f,v,t⟩ := aux n le_rfl
  exact ⟨Q,r,u,e,f,v,fun j => by simpa using t j⟩

def Room (n : ℕ) (x y : ℝ) := 0 < x ∧ x < n ∧ y < n ∧
  (0 < y ∨ (n-2 < x ∧ x < n-1))

theorem move (hn : 3 ≤ n) (m : Fin n → Move n) (f : ℝ → Plane → Plane)
    (hm : ∀ (P : Placement n) i t j, applyMove P (m i) t j =
       if j = i then f t '' P i else P j)
    (hc : ∀ t, Continuous (f t)) (hinj : ∀ t, Function.Injective (f t))
    (safe : ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Plane, a true (p 0) (p 1) →
      Room n (f t p 0) (f t p 1) ∧ W (f t p 0) (f t p 1))
    (fin : (∀ s (p : Plane), a s (p 0) (p 1) → b s (f 1 p 0) (f 1 p 1)) ∨
      (∀ p : Plane, a false (p 0) (p 1) → f 1 p 1 ≤ 0)) :
    Job n W 1 a b := by
  intro P i hv hp hz
  have inside (t : ℝ) (s : Bool) (p : Plane) (h : p ∈ parts s (applyMove P (m i) t i)) :
      ∃ q, a s (q 0) (q 1) ∧ f t q = p := by
    rw [hm,ite_eq_left rfl] at h
    cases s
    · obtain ⟨q,hq,eq⟩ := h
      exact ⟨q,hp false q hq,eq⟩
    · obtain ⟨q,hq,eq⟩ := Cert.imageInt (hc t) (hinj t) h
      exact ⟨q,hp true q hq,eq⟩
  have legal : IsLegalMove P (m i) := by
    intro t ht
    have h (p : Plane) (e : p ∈ interior (applyMove P (m i) t i)) :
        Room n (p 0) (p 1) ∧ W (p 0) (p 1) := by
      obtain ⟨q,hq,rfl⟩ := inside t true p e
      exact safe t ht q hq
    have sep (j : Fin n) (hj : j ≠ i) :
        Disjoint (interior (applyMove P (m i) t i)) (interior (applyMove P (m i) t j)) := by
      rw [hm P i t j,ite_eq_right hj]
      exact Set.disjoint_left.mpr fun p e he => hz j hj p he (h p e).2
    constructor
    · intro j
      by_cases he : j = i
      · subst j
        apply Set.disjoint_left.mpr
        intro p e
        apply Cert.wallFree hn
        unfold Cert.X Cert.Y Cert.B
        obtain ⟨h1,h2,h3,h4⟩ := (h p e).1
        refine ⟨by linarith,by linarith,by linarith,?_⟩
        rcases h4 with h4|h4
        · left; linarith
        · right; constructor <;> linarith
      rw [hm,ite_eq_right he]
      exact hv.wall j
    · intro j j' e
      by_cases he : j = i
      · subst j; exact sep j' e.symm
      by_cases he' : j' = i
      · subst j'; exact (sep j he).symm
      rw [hm,hm,ite_eq_right he,ite_eq_right he']
      exact hv.pairwise j j' e
  refine ⟨_,1,_,le_rfl,.single legal,Cert.nextValid legal,?_,?_⟩
  · rcases fin with fin|fin
    · refine subRep ?_ (Cert.nextSub P (m i) i)
      intro s p he
      obtain ⟨q,hq,rfl⟩ := inside 1 s p he
      exact fin s q hq
    have out : IsOutside n (applyMove P (m i) 1 i) := by
      apply Set.disjoint_left.mpr
      intro p hp' hbox
      obtain ⟨q,hq,rfl⟩ := inside 1 false p hp'
      have hy := Cert.boxHigh hbox
      unfold Cert.Y at hy
      linarith [fin q hq]
    intro s p he
    cases s <;> simp [parts,nextPlacement,removeOutside,out] at he
  · intro j hj
    have sub := Cert.nextSub P (m i) j
    rwa [hm,ite_eq_right hj] at sub

end
end Large
