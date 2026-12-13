import Seven.Grid
import Seven.Fan
import Seven.Certificate

/-! 全局定理。每一层独立选择两个全等三角形的顺序。 -/
noncomputable section
namespace Seven
open ShapeId

abbrev Config := ShapeId → Pose

def kind : ShapeId → K
  | A => .a
  | B => .b
  | C => .c
  | D => .d
  | E => .e
  | F | G => .t

def dom (r : Round) : K → Domain
  | .a => r.a
  | .e => r.e
  | .d => r.d
  | .c => r.c
  | .t => r.t
  | .b => r.b

structure Good (P : Config) : Prop where
  normal : ∀ i, Normal (kind i) (P i)
  inside : ∀ i, Inside (kind i) (P i)
  apart : ∀ i j, i ≠ j → Apart (kind i) (kind j) (P i) (P j)

theorem swap_swap (i : ShapeId) : swapFG (swapFG i) = i := by cases i <;> rfl
theorem kind_swap (i : ShapeId) : kind (swapFG i) = kind i := by cases i <;> rfl

theorem Good.swap {P : Config} (h : Good P) : Good (P ∘ swapFG) where
  normal i := by rw [← kind_swap i]; exact h.normal _
  inside i := by rw [← kind_swap i]; exact h.inside _
  apart i j hij := by
    rw [← kind_swap i,← kind_swap j]
    apply h.apart
    intro he
    exact hij (by simpa only [swap_swap] using congrArg swapFG he)

def Boxed (r : Round) (P : Config) := ∀ i, Covered (dom r (kind i)) (P i)

def Indexed (r : Round) (P : Config) :=
  ∃ (z : Sel) (a e d c f g b : Arc × R), Pick r z a e d c f g b ∧ z.f ≤ z.g ∧
    Cell (P A) a ∧ Cell (P E) e ∧ Cell (P D) d ∧ Cell (P C) c ∧
    Cell (P F) f ∧ Cell (P G) g ∧ Cell (P B) b

theorem Boxed.indices {r : Round} {P : Config} (h : Boxed r P) :
    Indexed r P ∨ Indexed r (P ∘ swapFG) := by
  obtain ⟨a,ha,pa⟩ := h A
  obtain ⟨e,he,pe⟩ := h E
  obtain ⟨d,hd,pd⟩ := h D
  obtain ⟨c,hc,pc⟩ := h C
  obtain ⟨f,hf,pf⟩ := h F
  obtain ⟨g,hg,pg⟩ := h G
  obtain ⟨b,hb,pb⟩ := h B
  obtain ⟨ia,ea⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨ie,ee⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨id,ed⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨ic,ec⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨fi,ef⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨gi,eg⟩ := List.mem_iff_getElem?.mp hg
  obtain ⟨ib,eb⟩ := List.mem_iff_getElem?.mp hb
  rcases le_total fi gi with h'|h'
  · exact .inl ⟨⟨ia,ie,id,ic,fi,gi,ib⟩,a,e,d,c,f,g,b,⟨ea,ee,ed,ec,ef,eg,eb⟩,
      h',pa,pe,pd,pc,pf,pg,pb⟩
  · exact .inr ⟨⟨ia,ie,id,ic,gi,fi,ib⟩,a,e,d,c,g,f,b,⟨ea,ee,ed,ec,eg,ef,eb⟩,
      h',pa,pe,pd,pc,pg,pf,pb⟩

theorem picked {P : Config} (h : Good P) {r : Round} {z : Sel} {a e d c f g b : Arc × R}
    (p : Pick r z a e d c f g b) (ord : z.f ≤ z.g)
    (pa : Cell (P A) a) (pe : Cell (P E) e) (pd : Cell (P D) d) (pc : Cell (P C) c)
    (pf : Cell (P F) f) (pg : Cell (P G) g) (pb : Cell (P B) b) : Found z (collect r) := by
  apply collect_found _ (List.getElem?_eq_some_iff.mp p.ha).choose
  refine ⟨ord,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact edge_of_pair p.ha p.he (pair_sound pa pe (h.apart A E (by decide)))
  · exact edge_of_pair p.ha p.hd (pair_sound pa pd (h.apart A D (by decide)))
  · exact edge_of_pair p.ha p.hc (pair_sound pa pc (h.apart A C (by decide)))
  · exact edge_of_pair p.ha p.hf (pair_sound pa pf (h.apart A F (by decide)))
  · exact edge_of_pair p.ha p.hg (pair_sound pa pg (h.apart A G (by decide)))
  · exact edge_of_pair p.ha p.hb (pair_sound pa pb (h.apart A B (by decide)))
  · exact edge_of_pair p.he p.hd (pair_sound pe pd (h.apart E D (by decide)))
  · exact edge_of_pair p.he p.hc (pair_sound pe pc (h.apart E C (by decide)))
  · exact edge_of_pair p.he p.hf (pair_sound pe pf (h.apart E F (by decide)))
  · exact edge_of_pair p.he p.hg (pair_sound pe pg (h.apart E G (by decide)))
  · exact edge_of_pair p.he p.hb (pair_sound pe pb (h.apart E B (by decide)))
  · exact edge_of_pair p.hd p.hc (pair_sound pd pc (h.apart D C (by decide)))
  · exact edge_of_pair p.hd p.hf (pair_sound pd pf (h.apart D F (by decide)))
  · exact edge_of_pair p.hd p.hg (pair_sound pd pg (h.apart D G (by decide)))
  · exact edge_of_pair p.hd p.hb (pair_sound pd pb (h.apart D B (by decide)))
  · exact edge_of_pair p.hc p.hf (pair_sound pc pf (h.apart C F (by decide)))
  · exact edge_of_pair p.hc p.hg (pair_sound pc pg (h.apart C G (by decide)))
  · exact edge_of_pair p.hc p.hb (pair_sound pc pb (h.apart C B (by decide)))
  · exact edge_of_pair p.hf p.hg (pair_sound pf pg (h.apart F G (by decide)))
  · exact edge_of_pair p.hf p.hb (pair_sound pf pb (h.apart F B (by decide)))
  · exact edge_of_pair p.hg p.hb (pair_sound pg pb (h.apart G B (by decide)))

theorem Indexed.keep {P : Config} {r : Round} (idx : Indexed r P) (h : Good P) :
    Boxed (retain r (collect r)) P := by
  obtain ⟨z,a,e,d,c,f,g,b,p,ord,pa,pe,pd,pc,pf,pg,pb⟩ := idx
  have hd := picked h p ord pa pe pd pc pf pg pb
  intro i
  cases i
  · exact ⟨a,mem_keep p.ha hd.a,pa⟩
  · exact ⟨b,mem_keep p.hb hd.b,pb⟩
  · exact ⟨c,mem_keep p.hc hd.c,pc⟩
  · exact ⟨d,mem_keep p.hd hd.d,pd⟩
  · exact ⟨e,mem_keep p.he hd.e,pe⟩
  · exact ⟨f,mem_keep (mask := (collect r).f ||| (collect r).g) p.hf
      (by simp [Nat.testBit_or,hd.f]),pf⟩
  · exact ⟨g,mem_keep (mask := (collect r).f ||| (collect r).g) p.hg
      (by simp [Nat.testBit_or,hd.g]),pg⟩

theorem Boxed.keep {P : Config} {r : Round} (hb : Boxed r P) (h : Good P) :
    Boxed (retain r (collect r)) P := by
  rcases hb.indices with i|i
  · exact i.keep h
  · intro j
    simpa only [kind_swap,Function.comp_apply,swap_swap] using i.keep h.swap (swapFG j)

theorem boxed_rounds {P : Config} (h : Good P) (n : Nat) : Boxed (rounds n) P := by
  induction n with
  | zero =>
    intro i
    have e : dom (rounds 0) (kind i) = start (kind i) := by cases i <;> rfl
    rw [e]
    exact start_covered (h.normal _) (h.inside _)
  | succ n ih =>
    intro i
    rw [rounds]
    have e (r : Round) : dom (refineRound r) (kind i) = refineAll (kind i) (dom r (kind i)) :=
      by cases i <;> rfl
    rw [e]
    exact (ih.keep h i).refine (h.normal _) (h.inside _)

def target (two : Bool) : ShapeId → Target
  | A => goalA two
  | B => goalB
  | C => goalC two
  | D => goalD
  | E => goalE
  | F => goalF
  | G => goalG two

def Near (P : Config) (two : Bool) := ∀ i,
  Close (P i) (target two i)
    (match i with | B => 3/100 | E => 5/1000 | _ => 3/1000)
    (match i with | B => 625 | _ => 1000000)

theorem finish {P : Config} (h : Good P) (idx : Indexed (rounds 10) P) :
    ∃ two, Near P two := by
  obtain ⟨z,a,e,d,c,f,g,b,p,ord,pa,pe,pd,pc,pf,pg,pb⟩ := idx
  have hd := picked h p ord pa pe pd pc pf pg pb
  obtain ⟨two,w⟩ := checks_spec (r:=rounds 10) (m:=collect (rounds 10)) certificate p hd
    (pair_sound pa pc (h.apart A C (by decide))) (pair_sound pa pg (h.apart A G (by decide)))
  refine ⟨two,?_⟩
  intro i
  cases i
  · convert near_sound pa (by decide) w.ha using 1 <;> norm_num [target]
  · convert near_sound pb (by decide) w.hb using 1 <;> norm_num [target]
  · convert near_sound pc (by decide) w.hc using 1 <;> norm_num [target]
  · convert near_sound pd (by decide) w.hd using 1 <;> norm_num [target]
  · convert near_sound pe (by decide) w.he using 1 <;> norm_num [target]
  · convert near_sound pf (by decide) w.hf using 1 <;> norm_num [target]
  · convert near_sound pg (by decide) w.hg using 1 <;> norm_num [target]

theorem global_cover {P : Config} (h : Good P) :
    (∃ two, Near P two) ∨ (∃ two, Near (P ∘ swapFG) two) :=
  (boxed_rounds h 10).indices.imp (finish h) (finish h.swap)

end Seven
end
