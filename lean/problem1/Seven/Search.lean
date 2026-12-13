import Seven.Engine
/-! 兼容图的位集回溯。只需证明单向的覆盖性，任何可行七元组的每个索引都会被保留。 -/
namespace Seven

def Bit (r : Row) (i : Nat) : Prop := (r[i/60]?.getD 0).testBit (i%60)
def Has (s : Sparse) (i : Nat) : Prop :=
  ∃ w, (i/60,w) ∈ s ∧ w.testBit (i%60) = true

theorem bit_single (i j : Nat) :
    (1 <<< i : Nat).testBit j = decide (i = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem bit_ne {i w : Nat} (h : w.testBit i) : w ≠ 0 := by
  rintro rfl
  simp at h

theorem Bit.sparse {r : Row} {i : Nat} (h : Bit r i) : Has (Seven.sparse r) i := by
  unfold Bit at h
  cases e : r[i/60]? with
  | none => simp [e] at h
  | some w =>
    simp only [e, Option.getD_some] at h
    refine ⟨w,List.mem_filterMap.mpr ⟨(w,i/60),?_,?_⟩,h⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simpa using e
    · simp [bit_ne h]

theorem Has.inter {s : Sparse} {r : Row} {i : Nat}
    (h : Has s i) (b : Bit r i) : Has (Seven.inter s r) i := by
  obtain ⟨w,hw,hv⟩ := h
  let u := w &&& r[i/60]?.getD 0
  have hu : u.testBit (i%60) := by rw [show u = _ from rfl, Nat.testBit_and, hv, b]; rfl
  refine ⟨u,List.mem_filterMap.mpr ⟨(i/60,w),hw,?_⟩,hu⟩
  simp
  exact ⟨bit_ne hu,rfl⟩

theorem Has.hits {s : Sparse} {r : Row} {i : Nat}
    (h : Has s i) (b : Bit r i) : Seven.hits s r = true := by
  obtain ⟨w,hw,hv⟩ := h
  refine List.any_eq_true.mpr ⟨(i/60,w),hw,?_⟩
  have hu : (w &&& r[i/60]?.getD 0).testBit (i%60) := by
    rw [Nat.testBit_and,hv,b]; rfl
  simp [bit_ne hu]

theorem Has.nonempty {s : Sparse} {i : Nat} (h : Has s i) : s.isEmpty = false := by
  obtain ⟨w,hw,_⟩ := h
  cases s <;> simp_all

theorem fold_cover {α β : Type} (P : β → Prop) (f : β → α → β)
    (carry : ∀ b x, P b → P (f b x)) (xs : List α) (b : β)
    (h : P b ∨ ∃ x ∈ xs, ∀ c, P (f c x)) : P (xs.foldl f b) := by
  induction xs generalizing b with
  | nil => simpa using h
  | cons x xs ih =>
    apply ih
    rcases h with hb | ⟨y,hy,he⟩
    · exact .inl (carry b x hb)
    rcases List.mem_cons.mp hy with rfl | h'
    · exact .inl (he _)
    · exact .inr ⟨y,h',he⟩

theorem Has.dense {s : Sparse} {i : Nat} (h : Has s i) :
    (Seven.dense s).testBit i = true := by
  obtain ⟨w,hw,hv⟩ := h
  apply fold_cover (fun x : Nat => x.testBit i = true)
  · intro b x hb
    simp [Nat.testBit_or,hb]
  · refine .inr ⟨(i/60,w),hw,fun c => ?_⟩
    have he : i - 60*(i/60) = i%60 := by omega
    have hl : i ≥ 60*(i/60) := by omega
    simp [Nat.testBit_or,Nat.testBit_shiftLeft,hl,he,hv]

structure Sel where
  a : Nat
  e : Nat
  d : Nat
  c : Nat
  f : Nat
  g : Nat
  b : Nat

structure Found (z : Sel) (m : Masks) : Prop where
  a : m.a.testBit z.a
  e : m.e.testBit z.e
  d : m.d.testBit z.d
  c : m.c.testBit z.c
  f : m.f.testBit z.f
  g : m.g.testBit z.g
  b : m.b.testBit z.b

theorem Found.left {z : Sel} {p : Masks} (h : Found z p) (q : Masks) :
    Found z (union p q) := by
  unfold union
  rw [ite_eq_right (bit_ne h.a)]
  split
  · exact h
  · cases h
    constructor <;> simp_all [Nat.testBit_or]

theorem Found.right {z : Sel} {q : Masks} (h : Found z q) (p : Masks) :
    Found z (union p q) := by
  unfold union
  split
  · exact h
  · rw [ite_eq_right (bit_ne h.a)]
    cases h
    constructor <;> simp_all [Nat.testBit_or]

theorem scanWord_carry {z : Sel} (f : Nat → Masks) (off n w : Nat)
    {acc : Masks} (h : Found z acc) : Found z (scanWord f off n w acc) := by
  induction n generalizing w acc with
  | zero => exact h
  | succ n ih =>
    rw [scanWord]
    split
    · exact h
    · exact ih _ (h.left _)

theorem scanWord_found {z : Sel} {f : Nat → Masks} {off n w i : Nat}
    (hw : w < 2^n) (hi : w.testBit i) (hf : Found z (f (off+i))) (acc : Masks) :
    Found z (scanWord f off n w acc) := by
  induction n generalizing w acc with
  | zero =>
    have : w = 0 := by simpa using hw
    exact (bit_ne hi this).elim
  | succ n ih =>
    rw [scanWord, ite_eq_right (bit_ne hi)]
    by_cases he : w.log2 = i
    · rw [he]
      exact scanWord_carry _ _ _ _ (hf.right _)
    apply ih
    · let v := w ^^^ (1 <<< w.log2)
      change v < _
      by_cases hv : v = 0
      · rw [hv]; exact Nat.two_pow_pos _
      apply (Nat.log2_lt hv).mp
      have hn := (Nat.log2_lt (bit_ne hi)).mpr hw
      have ht := Nat.testBit_log2 hv
      change (w ^^^ (1 <<< w.log2)).testBit v.log2 = true at ht
      rw [Nat.testBit_xor,bit_single] at ht
      by_cases eq : w.log2 = v.log2
      · rw [← eq, Nat.testBit_log2 (bit_ne hi)] at ht
        simp at ht
      · have hit : w.testBit v.log2 := by simpa [eq] using ht
        apply Nat.lt_of_not_ge
        intro hle
        have hh : w < 2^v.log2 := (Nat.log2_lt (bit_ne hi)).mp (by omega)
        simp [Nat.testBit_lt_two_pow hh] at hit
    · rw [Nat.testBit_xor,bit_single,hi]; simp [he]


theorem Has.scan {s : Sparse} {i : Nat} {z : Sel} {f : Nat → Masks}
    (hi : Has s i) (hf : Found z (f i)) : Found z (Seven.scan s f) := by
  obtain ⟨w,hw,hv⟩ := hi
  apply fold_cover (Found z)
  · intro b x hb
    exact scanWord_carry _ _ _ _ hb
  · refine .inr ⟨(i/60,w),hw,fun c => ?_⟩
    exact scanWord_found Nat.lt_log2_self hv (by simpa only [Nat.div_add_mod] using hf) c

def Edge (m : Mat) (i j : Nat) := Bit (getRow m i) j

structure Clique (h : Graph) (z : Sel) : Prop where
  order : z.f ≤ z.g
  ae : Edge h.ae z.a z.e
  ad : Edge h.ad z.a z.d
  ac : Edge h.ac z.a z.c
  af : Edge h.at' z.a z.f
  ag : Edge h.at' z.a z.g
  ab : Edge h.ab z.a z.b
  ed : Edge h.ed z.e z.d
  ec : Edge h.ec z.e z.c
  ef : Edge h.et z.e z.f
  eg : Edge h.et z.e z.g
  eb : Edge h.eb z.e z.b
  dc : Edge h.dc z.d z.c
  df : Edge h.dt z.d z.f
  dg : Edge h.dt z.d z.g
  db : Edge h.db z.d z.b
  cf : Edge h.ct z.c z.f
  cg : Edge h.ct z.c z.g
  cb : Edge h.cb z.c z.b
  fg : Edge h.tt z.f z.g
  fb : Edge h.tb z.f z.b
  gb : Edge h.tb z.g z.b

theorem searchT_found {h : Graph} {z : Sel} (cl : Clique h z)
    {ts bs : Sparse} (hf : Has ts z.f) (hg : Has ts z.g) (hb : Has bs z.b) :
    Found z (searchT h z.a z.e z.d z.c ts bs) := by
  apply hf.scan
  have bx := hb.inter cl.fb
  have bl := bx.inter cl.gb
  simp only [hg.hits cl.fg, Bool.not_true, bx.nonempty, Bool.false_eq_true, ↓reduceIte]
  apply (hg.inter cl.fg).scan
  have he := Nat.not_lt.mpr cl.order
  simp [leaf,he,bl.nonempty]
  exact ⟨by rw [bit_single]; simp, by rw [bit_single]; simp, by rw [bit_single]; simp,
    by rw [bit_single]; simp, by rw [bit_single]; simp, by rw [bit_single]; simp,bl.dense⟩

theorem searchC_found {h : Graph} {z : Sel} (cl : Clique h z)
    {cs ts bs : Sparse} (hc : Has cs z.c) (hf : Has ts z.f) (hg : Has ts z.g) (hb : Has bs z.b) :
    Found z (searchC h z.a z.e z.d cs ts bs) := by
  simp only [searchC,hf.nonempty,hb.nonempty,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  apply hc.scan
  simp only [hb.hits cl.cb,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  exact searchT_found cl (hf.inter cl.cf) (hg.inter cl.cg) (hb.inter cl.cb)

theorem searchA_found {h : Graph} {z : Sel} (cl : Clique h z) :
    Found z (searchA h z.a) := by
  apply (Bit.sparse cl.ae).scan
  apply ((Bit.sparse cl.ad).inter cl.ed).scan
  exact searchC_found cl
    (((Bit.sparse cl.ac).inter cl.ec).inter cl.dc)
    (((Bit.sparse cl.af).inter cl.ef).inter cl.df)
    (((Bit.sparse cl.ag).inter cl.eg).inter cl.dg)
    (((Bit.sparse cl.ab).inter cl.eb).inter cl.db)

theorem parallel_eq {α β : Type} (f : α → β) (xs : List α) :
    parallel f xs = xs.map f := by
  rw [parallel,List.map_map]
  rfl

theorem collect_found {r : Round} {z : Sel} (cl : Clique (graph r) z)
    (ha : z.a < (flatten r.a).length) : Found z (collect r) := by
  simp only [collect,parallel_eq]
  apply fold_cover (Found z) union (fun _ x h => h.left x)
  exact .inr ⟨_,List.mem_map.mpr ⟨z.a,List.mem_range.mpr ha,rfl⟩,(searchA_found cl).right⟩


-- 按顺序写入相容位。最后一个字可未写满。
def CoversBits (out : Row) (w i t : Nat) (l : List Bool) :=
  (t < 60*out.size+i ∧ Bit (out.push w) t) ∨
  ∃ j, t = 60*out.size+i+j ∧ l[j]? = some true

theorem next_bit {out : Row} {w i t : Nat} {b : Bool} {bs : List Bool}
    (hi : i < 60) (ht : CoversBits out w i t (b :: bs)) :
    CoversBits out (if b then w ||| (1 <<< i) else w) (i+1) t bs := by
  rcases ht with ⟨lt,hb⟩ | ⟨j,hj,hb⟩
  · left
    refine ⟨by omega,?_⟩
    unfold Bit at *
    rw [Array.getElem?_push] at hb ⊢
    split
    · split at hb
      · cases b
        · exact hb
        · simp only [↓reduceIte, Option.getD_some, Nat.testBit_or] at hb ⊢
          simp [hb]
      · contradiction
    · split at hb <;> first | contradiction | assumption
  cases j with
  | zero =>
    have eq : t/60 = out.size := by omega
    have rem : t%60 = i := by omega
    have : b = true := by simpa using hb
    left
    refine ⟨by omega,?_⟩
    simp only [Bit,Array.getElem?_push,eq,↓reduceIte,Option.getD_some,this,
      Nat.testBit_or,bit_single,rem]
    simp
  | succ j => exact .inr ⟨j,by omega,hb⟩

theorem flush_bit {out : Row} {w t : Nat} {bs : List Bool}
    (ht : CoversBits out w 60 t bs) : CoversBits (out.push w) 0 0 t bs := by
  rcases ht with ⟨lt,hb⟩ | ⟨j,hj,hb⟩
  · left
    refine ⟨by rw [Array.size_push]; omega,?_⟩
    have h : t/60 ≠ (out.push w).size := by rw [Array.size_push]; omega
    unfold Bit
    rw [Array.getElem?_push,ite_eq_right h]
    exact hb
  · exact .inr ⟨j,by rw [Array.size_push]; omega,hb⟩

theorem pack_bits {p : R} {ls : List Fast} (qs : List R) {out : Row} {w i t : Nat}
    (hi : i < 60) {bs : List Bool}
    (ht : CoversBits out w i t (qs.map (fun q => compat p q ls) ++ bs)) :
    let s := pack p ls qs out w i
    s.2.2 < 60 ∧ CoversBits s.1 s.2.1 s.2.2 t bs := by
  induction qs generalizing out w i with
  | nil => exact ⟨hi,ht⟩
  | cons q qs ih =>
    simp only [List.map_cons,List.cons_append] at ht
    have hn := next_bit hi ht
    rw [pack]
    by_cases h : i = 59
    · subst i
      exact ih (by decide : 0 < 60) (flush_bit hn)
    · simp only [h,↓reduceIte]
      exact ih (by omega) hn

def bits (p : R) (parts : List (List Fast × List R)) :=
  parts.flatMap fun (ls,qs) => qs.map fun q => compat p q ls

theorem packAll_bits {p : R} (parts : List (List Fast × List R)) {out : Row} {w i t : Nat}
    (hi : i < 60) (ht : CoversBits out w i t (bits p parts)) :
    Bit (packAll p parts out w i) t := by
  induction parts generalizing out w i with
  | nil =>
    rcases ht with ⟨_,hb⟩ | ⟨j,_,hb⟩
    · exact hb
    · simp [bits] at hb
  | cons x xs ih =>
    rcases x with ⟨ls,qs⟩
    have h := pack_bits (p := p) (ls := ls) qs (bs := bits p xs) hi ht
    exact ih h.1 h.2

def pairTest (k l : K) (p q : Arc × R) : Bool :=
  compat p.2 q.2 ((tests k l p.1 q.1).map fast)

theorem makeBits (k l : K) (p : Arc × R) (d : Domain) :
    bits p.2 (mkPart k l p.1 d) = (flatten d).map (pairTest k l p) := by
  simp [bits,mkPart,flatten,List.flatMap_def,Function.comp_def,pairTest]

def rowAt (k l : K) (e : Domain) (p : Arc × R) : Row :=
  packAll p.2 (mkPart k l p.1 e) #[] 0 0

theorem matrix_eq (k l : K) (d e : Domain) :
    matrix k l d e = ((flatten d).map (rowAt k l e)).toArray := by
  simp [matrix,parallel_eq,flatten,rowAt,Function.comp_def,List.flatMap_def]
  rfl

theorem edge_of_pair {k l : K} {d e : Domain} {p q : Arc × R} {i j : Nat}
    (hi : (flatten d)[i]? = some p) (hj : (flatten e)[j]? = some q)
    (hp : pairTest k l p q) : Edge (matrix k l d e) i j := by
  simp only [Edge,getRow,matrix_eq,List.getElem?_toArray,List.getElem?_map,hi,
    Option.map_some,Option.getD_some,rowAt]
  apply packAll_bits _ (by decide)
  right
  exact ⟨j,by simp,by rw [makeBits,List.getElem?_map,hj,Option.map_some,hp]⟩


theorem mem_keep_from {d : Domain} {i mask off : Nat} {p : Arc × R}
    (hi : (flatten d)[i]? = some p) (hb : mask.testBit (off+i)) :
    p ∈ flatten (keepFrom mask d off) := by
  induction d generalizing off i with
  | nil => simp [flatten] at hi
  | cons g gs ih =>
    change (g.rs.map (g.arc, ·) ++ flatten gs)[i]? = some p at hi
    rw [List.getElem?_append,List.length_map] at hi
    let xs := (g.rs.zipIdx off).filterMap fun (r,j) => if mask.testBit j then some r else none
    change p ∈ flatten (if xs.isEmpty then keepFrom mask gs (off+g.rs.length)
      else ⟨g.arc,xs⟩ :: keepFrom mask gs (off+g.rs.length))
    split at hi
    · rw [List.getElem?_map] at hi
      cases he : g.rs[i]? with
      | none => simp [he] at hi
      | some r =>
        have hm : r ∈ xs := by
          apply List.mem_filterMap.mpr
          refine ⟨(r,off+i),List.mem_of_getElem? (i:=i) ?_,by simp [hb]⟩
          rw [List.getElem?_zipIdx,he]
          rfl
        have hn : xs.isEmpty = false := by
          cases hx : xs with
          | nil => simp [hx] at hm
          | cons => rfl
        simp only [he, Option.map_some, Option.some.injEq] at hi
        rw [hn]
        exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r,hm,hi⟩))
    · have h := ih (off := off + g.rs.length) hi (by
        rw [show off+g.rs.length+(i-g.rs.length) = off+i by omega]
        exact hb)
      split
      · exact h
      · exact List.mem_append.mpr (.inr h)

theorem mem_keep {d : Domain} {i mask : Nat} {p : Arc × R}
    (hi : (flatten d)[i]? = some p) (hb : mask.testBit i) :
    p ∈ flatten (keep d mask) := mem_keep_from hi (by simpa)

structure Pick (r : Round) (z : Sel) (a e d c f g b : Arc × R) : Prop where
  ha : (flatten r.a)[z.a]? = some a
  he : (flatten r.e)[z.e]? = some e
  hd : (flatten r.d)[z.d]? = some d
  hc : (flatten r.c)[z.c]? = some c
  hf : (flatten r.t)[z.f]? = some f
  hg : (flatten r.t)[z.g]? = some g
  hb : (flatten r.b)[z.b]? = some b

structure Within (a e d c f g b : Arc × R) (two : Bool) : Prop where
  ha : tight (goalA two) a
  he : near goalE 500000 1000000 e
  hd : tight goalD d
  hc : tight (goalC two) c
  hf : tight goalF f
  hg : tight (goalG two) g
  hb : near goalB 3000000 625 b

theorem checks_spec {r : Round} {m : Masks} {z : Sel} {a e d c f g b : Arc × R}
    (hs : (checks r m).all id) (p : Pick r z a e d c f g b) (h : Found z m)
    (ac : pairTest .a .c a c) (ag : pairTest .a .t a g) :
    ∃ two, Within a e d c f g b two := by
  simp only [checks,List.all_cons,List.all_nil,Bool.and_true,id_eq,Bool.and_eq_true] at hs
  obtain ⟨he,hb,hd,hf,ha⟩ := hs
  have h1 := List.all_eq_true.mp he _ (mem_keep p.he h.e)
  have h2 := List.all_eq_true.mp hb _ (mem_keep p.hb h.b)
  have h3 := List.all_eq_true.mp hd _ (mem_keep p.hd h.d)
  have h4 := List.all_eq_true.mp hf _ (mem_keep p.hf h.f)
  have h5 := List.all_eq_true.mp ha _ (mem_keep p.ha h.a)
  have hm : ∃ two, branch (keep r.c m.c) (keep r.t m.g) a two = true := by
    rcases Bool.or_eq_true_iff.mp h5 with h'|h'
    · exact ⟨false,h'⟩
    · exact ⟨true,h'⟩
  obtain ⟨two,ht⟩ := hm
  simp only [branch,Bool.and_eq_true] at ht
  obtain ⟨⟨ha',hc⟩,hg⟩ := ht
  have h6 := List.all_eq_true.mp hc _ (mem_keep p.hc h.c)
  have h7 := List.all_eq_true.mp hg _ (mem_keep p.hg h.g)
  unfold pairTest at ac ag
  simp [relCheck,ac,ag] at h6 h7
  exact ⟨two,ha',h1,h3,h6,h4,h7,h2⟩

end Seven
