import Seven.Engine

/-!
零 Mathlib 依赖的纯内核验证核心（仅 `import Seven.Engine`）。
所有证书分片文件只导入本模块并置于 `noncomputable section` 内（跳过 LCNF/IR 代码生成，编译启动 ~0.5s）。

核心组件：
1. `FList` / `fastCertFList`：预计算 `cloud` + 单遍 `List.rec` 无装箱分离线与 `allFail` 矩形碰撞检验；
2. 纯 `Nat` `Col` / `ArcGroup` / `verifyGeoShard`：512-bit 十六进制打包 `GeoStream`、全纯 `Nat` 原语校验（零 `Int` / `decide` 内核开销）；
3. `T16`：显式 `T16.rec` 自适应深度 16 叉查找树（零 `.brecOn` / `PProd`）；
4. `checkBC` / `checkBranchChunk` / `BranchChunksOk`：支持递归 `.step` 拆分的 512-bit 打包字节码 UNSAT 虚拟机；
5. `checkInitCover` / `checkRefineCover` / `checkFinalNear`：支持分轴/分角细化与第 14 层 `Near` 检验。
-/

noncomputable section
namespace Seven

/-! ### 1. 无装箱分离线与 `fastCertFList` -/

inductive FList where
  | nil
  | cons (xp yp : Bool) (x y h : Nat) (tl : FList)

def toFListAppend (l : List Line) (acc : FList) : FList :=
  List.rec (motive := fun _ => FList)
    acc
    (fun s _ ih =>
      let f := fast s
      .cons f.xp f.yp f.x f.y f.h ih)
    l

def toFList (l : List Line) : FList := toFListAppend l .nil

def FList.allFail (xp xm yp ym : Nat) (l : FList) : Bool :=
  FList.rec (motive := fun _ => Bool)
    true
    (fun bx by_ x y h _ ih =>
      let vx := match bx with | true => xp | false => xm
      let vy := match by_ with | true => yp | false => ym
      match Nat.ble h (Nat.add (Nat.mul vx x) (Nat.mul vy y)) with
      | true => false
      | false => ih)
    l

def listGetPair (n : Nat) : List (V × V) → Option (V × V) :=
  Nat.rec (motive := fun _ => List (V × V) → Option (V × V))
    (fun ps => match ps with | [] => none | p :: _ => some p)
    (fun _ ih ps => match ps with | [] => none | _ :: rest => ih rest)
    n

@[inline] def intGe0 (z : Int) : Bool :=
  match z with
  | .ofNat _ => true
  | .negSucc _ => false

@[inline] def intGt0 (z : Int) : Bool :=
  match z with
  | .ofNat n => Nat.ble 1 n
  | .negSucc _ => false

@[inline] def pickLowerFast (ps : List (V × V)) (n m : V) (idx : Nat) : Int × Int :=
  match listGetPair idx ps with
  | some p =>
    let x := lower n p
    let y := lower m p
    match intGe0 x with
    | true => match intGe0 y with | true => (x, y) | false => (0, 0)
    | false => (0, 0)
  | none => (0, 0)

@[inline] def fastLineCons (n : V) (h : Int) (tl : FList) : FList :=
  let (xp, ax) := match n.x with | .ofNat m => (true, m) | .negSucc m => (false, Nat.add m 1)
  let (yp, ay) := match n.y with | .ofNat m => (true, m) | .negSucc m => (false, Nat.add m 1)
  let hNat := (h + (Nat.mul 900000000 (Nat.add ax ay) : Int)).toNat
  .cons xp yp ax ay hNat tl

def certPath (ps qs : List (V × V)) (n : V) (z : Int) (ms : List (V × Nat × Nat)) : List Line :=
  List.rec (motive := fun _ => V → Int → List Line)
    (fun n z => [⟨n, z⟩])
    (fun step _ ih n z =>
      let (m, iv, iw) := step
      let x := pickLowerFast ps n m iv
      let y := pickLowerFast qs n.neg m.neg iw
      if n.det m > 0 then
        ⟨n, min z (x.1 + y.1)⟩ :: ih m (x.2 + y.2)
      else [⟨⟨0, 0⟩, 0⟩])
    ms n z

def certTests (k l : K) (a b : Arc) (up dn : List (V × Nat × Nat)) : List Line :=
  let ps := a.cloud k
  let qs := b.cloud l
  let x := X.smul 10000000
  certPath ps qs x (200000000 * U) up ++
  certPath ps qs x.neg (200000000 * U) dn

structure RayCert where
  upInit : List (V × Nat × Nat)
  iv1 : Nat
  iw1 : Nat
  dnInit : List (V × Nat × Nat)
  iv2 : Nat
  iw2 : Nat

/-- 单遍构造 `FList`（无中间 `List Line`，无 `++`，零 `.brecOn`）。 -/
def certPathFList (ps qs : List (V × V)) (endN : V) (ivE iwE : Nat) (tl : FList)
    (ms : List (V × Nat × Nat)) : V → Int → FList :=
  List.rec (motive := fun _ => V → Int → FList)
    (fun n z =>
      let x := pickLowerFast ps n endN ivE
      let y := pickLowerFast qs n.neg endN.neg iwE
      match intGt0 (n.det endN) with
      | true =>
        let h1 := match intGe0 ((x.1 + y.1) - z) with | true => z | false => x.1 + y.1
        fastLineCons n h1 (fastLineCons endN (x.2 + y.2) tl)
      | false => fastLineCons ⟨0, 0⟩ 0 tl)
    (fun step _ ih n z =>
      let (m, iv, iw) := step
      let x := pickLowerFast ps n m iv
      let y := pickLowerFast qs n.neg m.neg iw
      match intGt0 (n.det m) with
      | true =>
        let h1 := match intGe0 ((x.1 + y.1) - z) with | true => z | false => x.1 + y.1
        fastLineCons n h1 (ih m (x.2 + y.2))
      | false => fastLineCons ⟨0, 0⟩ 0 tl)
    ms

def fastCertFList (ps qs : List (V × V)) (rc : RayCert) : FList :=
  let e : V := ⟨10000000, 0⟩
  let eNeg : V := ⟨-10000000, 0⟩
  let dnFL := certPathFList ps qs e rc.iv2 rc.iw2 .nil rc.dnInit eNeg 20000000000000000
  certPathFList ps qs eNeg rc.iv1 rc.iw1 dnFL rc.upInit e 20000000000000000

def checkCloudEq (l1 : List (V × V)) : List (V × V) → Bool :=
  List.rec (motive := fun _ => List (V × V) → Bool)
    (fun l2 => match l2 with | [] => true | _ :: _ => false)
    (fun p _ ih l2 =>
      match l2 with
      | [] => false
      | q :: rest =>
        p.1.x == q.1.x && p.1.y == q.1.y && p.2.x == q.2.x && p.2.y == q.2.y && ih rest)
    l1

/-! ### 2. 纯 `Nat` 列结构 `Col` 与弧组 `ArcGroup` -/

structure Col where
  arc : Arc
  xl : Nat
  xh : Nat
  yl : Nat
  yh : Nat
  ix : Nat
  iy0 : Nat
  len : Nat
  base : Nat
  deriving Repr, Inhabited

@[inline] def Col.box (stepY : Nat) (c : Col) (t : Nat) : R :=
  ⟨(c.xl : Int), (c.xh : Int),
   (Nat.add c.yl (Nat.mul t stepY) : Int),
   (Nat.add c.yh (Nat.mul t stepY) : Int)⟩

@[inline] def Col.fitsGrid (stepX stepY ox oy : Nat) (c : Col) : Bool :=
  Nat.ble (Nat.add ox (Nat.mul c.ix stepX)) c.xl &&
  Nat.ble c.xh (Nat.add ox (Nat.mul (Nat.add c.ix 1) stepX)) &&
  Nat.ble (Nat.add oy (Nat.mul c.iy0 stepY)) c.yl &&
  Nat.ble c.yh (Nat.add oy (Nat.mul (Nat.add c.iy0 1) stepY))

structure ArcGroup where
  arc : Arc
  ox : Nat
  oy : Nat
  bitStart : Nat
  cloud : List (V × V)
  cols : List Col
  deriving Repr, Inhabited

def checkColsWf (stepX stepY ox oy : Nat) (arc : Arc) (pad bitStart : Nat) (cs : List Col) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
    (fun c _ ih minB =>
      Nat.beq c.arc.q arc.q && (c.arc.f == arc.f) && Nat.beq c.arc.i arc.i && Nat.beq c.arc.d arc.d &&
      c.fitsGrid stepX stepY ox oy &&
      Nat.ble 1 c.len &&
      Nat.ble c.len (Nat.add pad 1) &&
      Nat.ble pad c.base &&
      Nat.ble bitStart (Nat.sub c.base pad) &&
      Nat.ble minB (Nat.sub c.base pad) &&
      ih (Nat.add c.base c.len))
    cs

def ArcGroup.wf (k : K) (stepX stepY : Nat) (pad : Nat) (g : ArcGroup) : Bool :=
  checkCloudEq g.cloud (g.arc.cloud k) &&
  checkColsWf stepX stepY g.ox g.oy g.arc pad g.bitStart g.cols 0

def checkGroupsWf (k : K) (stepX stepY : Nat) (pad : Nat) (gs : List ArcGroup) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
    (fun g _ ih minB =>
      Nat.ble minB g.bitStart &&
      g.wf k stepX stepY pad &&
      let nextMin := match g.cols.getLast? with
        | some c => Nat.add c.base c.len
        | none => g.bitStart
      ih nextMin)
    gs

def allCols (gs : List ArcGroup) : List Col :=
  gs.flatMap ArcGroup.cols

def allBitsCols (cs : List Col) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun c _ ih acc =>
      let bits := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 c.len) 1) c.base
      ih (Nat.lor acc bits))
    cs

/-! ### 3. 16 叉自适应深度查找树 `T16`（显式 `T16.rec`） -/

inductive T16 (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : T16 α)
  deriving Inhabited

def T16.get {α : Type} (t : T16 α) : Nat → α :=
  T16.rec (motive := fun _ => Nat → α)
    (fun v _ => v)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 idx =>
      let k := Nat.land idx 15
      let nextIdx := Nat.shiftRight idx 4
      match Nat.ble k 7 with
      | true =>
        match Nat.ble k 3 with
        | true =>
          match Nat.ble k 1 with
          | true => match Nat.beq k 0 with | true => r0 nextIdx | false => r1 nextIdx
          | false => match Nat.beq k 2 with | true => r2 nextIdx | false => r3 nextIdx
        | false =>
          match Nat.ble k 5 with
          | true => match Nat.beq k 4 with | true => r4 nextIdx | false => r5 nextIdx
          | false => match Nat.beq k 6 with | true => r6 nextIdx | false => r7 nextIdx
      | false =>
        match Nat.ble k 11 with
        | true =>
          match Nat.ble k 9 with
          | true => match Nat.beq k 8 with | true => r8 nextIdx | false => r9 nextIdx
          | false => match Nat.beq k 10 with | true => r10 nextIdx | false => r11 nextIdx
        | false =>
          match Nat.ble k 13 with
          | true => match Nat.beq k 12 with | true => r12 nextIdx | false => r13 nextIdx
          | false => match Nat.beq k 14 with | true => r14 nextIdx | false => r15 nextIdx)
    t

/-! ### 4. 纯 `Nat` 填充通道几何检验器 `verifyGeoShard` -/

/-- 偏置 `+900000000` 的矩形检验记录（全纯 `Nat`：`rx0B = rx0 + 9e8` 等）。 -/
structure BoxRect where
  rx0B : Nat
  rx1B : Nat
  ry0B : Nat
  ry1B : Nat

/-- 偏置 `+32768` 的统一网格条带（全纯 `Nat`：`dxB = dx + 32768` 等）。 -/
structure UniStrip where
  dxB : Nat
  uyLoB : Nat
  uyHiB : Nat

/-- 64-bit 打包的二进制几何证书流（每块 512-bit 含 8 个 64-bit 字）。 -/
structure GeoStream where
  cur : Nat
  rem : Nat
  rest : List Nat

@[inline] def GeoStream.init (chunks : List Nat) : GeoStream :=
  match chunks with
  | [] => ⟨0, 0, []⟩
  | c :: cs => ⟨c, 8, cs⟩

@[inline] def GeoStream.pop (st : GeoStream) : Nat × GeoStream :=
  match st.rem with
  | 0 =>
    match st.rest with
    | [] => (0, ⟨0, 0, []⟩)
    | c :: cs => (Nat.land c 18446744073709551615, ⟨Nat.shiftRight c 64, 7, cs⟩)
  | r + 1 =>
    (Nat.land st.cur 18446744073709551615, ⟨Nat.shiftRight st.cur 64, r, st.rest⟩)

/-- 解包 `n` 条射线步 `(⟨x, y⟩, iv, iw)`（每步 1 个 64-bit 字：x:26+bias2^25, y:26+bias2^25, iv:6, iw:6）。 -/
def readRaySteps (n : Nat) : GeoStream → List (V × Nat × Nat) × GeoStream :=
  Nat.rec (motive := fun _ => GeoStream → List (V × Nat × Nat) × GeoStream)
    (fun st => ([], st))
    (fun _ ih st =>
      let (w, st1) := st.pop
      let x : Int := (Nat.land w 67108863 : Int) - 33554432
      let y : Int := (Nat.land (Nat.shiftRight w 26) 67108863 : Int) - 33554432
      let iv := Nat.land (Nat.shiftRight w 52) 63
      let iw := Nat.land (Nat.shiftRight w 58) 63
      let (tl, st2) := ih st1
      ((⟨x, y⟩, iv, iw) :: tl, st2))
    n

/-- 解包 `n` 条偏置 `Nat` `UniStrip`（每条 1 个 64-bit 字：dxB, uyLoB, uyHiB 各 16-bit）。 -/
def readUniStrips (n : Nat) : GeoStream → List UniStrip × GeoStream :=
  Nat.rec (motive := fun _ => GeoStream → List UniStrip × GeoStream)
    (fun st => ([], st))
    (fun _ ih st =>
      let (w, st1) := st.pop
      let dxB := Nat.land w 65535
      let uyLoB := Nat.land (Nat.shiftRight w 16) 65535
      let uyHiB := Nat.land (Nat.shiftRight w 32) 65535
      let (tl, st2) := ih st1
      (⟨dxB, uyLoB, uyHiB⟩ :: tl, st2))
    n

/-- 解包 `n` 个偏置 `+900000000` 的 `BoxRect`（每个 2 个 64-bit 字：4 × 32-bit `Nat`）。 -/
def readBoxRects (n : Nat) : GeoStream → List BoxRect × GeoStream :=
  Nat.rec (motive := fun _ => GeoStream → List BoxRect × GeoStream)
    (fun st => ([], st))
    (fun _ ih st =>
      let (w1, st1) := st.pop
      let (w2, st2) := st1.pop
      let rx0B := Nat.land w1 4294967295
      let rx1B := Nat.shiftRight w1 32
      let ry0B := Nat.land w2 4294967295
      let ry1B := Nat.shiftRight w2 32
      let (tl, st3) := ih st2
      (⟨rx0B, rx1B, ry0B, ry1B⟩ :: tl, st3))
    n

def checkUniStrips (stepX stepY oxOff oxSub oyOff oySub : Nat) (ls : FList) (us : List UniStrip) : Bool :=
  let s2x := Nat.mul 2 stepX
  List.rec (motive := fun _ => Bool)
    true
    (fun u _ ih =>
      let xPos := Nat.add oxOff (Nat.mul u.dxB stepX)
      let yPos0 := Nat.add oyOff (Nat.mul u.uyLoB stepY)
      let yPos1 := Nat.add oyOff (Nat.mul (Nat.add u.uyHiB 2) stepY)
      match Nat.ble oxSub xPos with
      | false => false
      | true =>
        match Nat.ble oySub yPos0 with
        | false => false
        | true =>
          match Nat.ble oySub yPos1 with
          | false => false
          | true =>
            let rx0B := Nat.sub xPos oxSub
            let rx1B := Nat.add rx0B s2x
            let ry0B := Nat.sub yPos0 oySub
            let ry1B := Nat.sub yPos1 oySub
            match ls.allFail rx1B (Nat.sub 1800000000 rx0B) ry1B (Nat.sub 1800000000 ry0B) with
            | true => ih
            | false => false)
    us

def checkBoxRects (ls : FList) (rs : List BoxRect) : Bool :=
  List.rec (motive := fun _ => Bool)
    true
    (fun r _ ih =>
      match ls.allFail r.rx1B (Nat.sub 1800000000 r.rx0B) r.ry1B (Nat.sub 1800000000 r.ry0B) with
      | true => ih
      | false => false)
    rs

def getBoxRect (n : Nat) : List BoxRect → Option BoxRect :=
  Nat.rec (motive := fun _ => List BoxRect → Option BoxRect)
    (fun rs => match rs with | [] => none | r :: _ => some r)
    (fun _ ih rs => match rs with | [] => none | _ :: rest => ih rest)
    n

def dropCols (n : Nat) : List Col → List Col :=
  Nat.rec (motive := fun _ => List Col → List Col)
    (fun cs => cs)
    (fun _ ih cs => match cs with | [] => [] | _ :: rest => ih rest)
    n

/-- 在排序的 `uniStrips` 中按偏置 `dxB` 查找（全纯 `Nat` 线性推进）。 -/
def findUni (dxB : Nat) (us : List UniStrip) : Option (Nat × Nat) × List UniStrip :=
  List.rec (motive := fun _ => Option (Nat × Nat) × List UniStrip)
    (none, [])
    (fun u rest ih =>
      match Nat.beq u.dxB dxB with
      | true => (some (u.uyLoB, u.uyHiB), u :: rest)
      | false =>
        match Nat.ble (Nat.add u.dxB 1) dxB with
        | true => ih
        | false => (none, u :: rest))
    us

/-- 全纯 `Nat` 构造局部掩码 `localSlice`（零 `Int` / 零 `decide`）。 -/
def buildArcSlice (stepY pad bitStart : Nat) (c1 : Col)
    (clipRects : List BoxRect) (rem : Nat) :
    List Col → List UniStrip → GeoStream → Nat → Nat → Option (Nat × GeoStream) :=
  let step32 := Nat.mul 32 stepY
  let minLo := Nat.sub 32 pad
  let c1iy32 := Nat.add c1.iy0 32
  let c1yh32 := Nat.add c1.yh step32
  let c1yl32 := Nat.add c1.yl step32
  Nat.rec (motive := fun _ => List Col → List UniStrip → GeoStream → Nat → Nat → Option (Nat × GeoStream))
    (fun _ _ st _ acc => some (acc, st))
    (fun _ ih cols2 unis st minB acc =>
      let (w, st') := st.pop
      let c2Skip := Nat.land w 65535
      let loOff := Nat.land (Nat.shiftRight w 16) 63
      let hiOff := Nat.land (Nat.shiftRight w 22) 63
      let useClip := Nat.beq (Nat.land (Nat.shiftRight w 28) 1) 1
      let clipId := Nat.land (Nat.shiftRight w 29) 65535
      match dropCols c2Skip cols2 with
      | [] => none
      | c2 :: cols2Rest =>
        match Nat.ble pad c2.base with
        | false => none
        | true =>
          let c2Lo := Nat.sub c2.base pad
          match Nat.ble bitStart c2Lo with
          | false => none
          | true =>
            match Nat.ble minB c2Lo with
            | false => none
            | true =>
              let (ok, unis') : Bool × List UniStrip :=
                match useClip with
                | false =>
                  match Nat.ble c1.ix (Nat.add c2.ix 32768) with
                  | false => (false, unis)
                  | true =>
                    let dxB := Nat.sub (Nat.add c2.ix 32768) c1.ix
                    let (res, uRest) := findUni dxB unis
                    match res with
                    | none => (false, uRest)
                    | some (uyLoB, uyHiB) =>
                      let c2iyB := Nat.add c2.iy0 32768
                      let ok1 := Nat.ble (Nat.add uyLoB c1iy32) (Nat.add loOff c2iyB)
                      let ok2 := Nat.ble (Nat.add hiOff c2iyB) (Nat.add uyHiB c1iy32)
                      (match ok1 with | true => ok2 | false => false, uRest)
                | true =>
                  match getBoxRect clipId clipRects with
                  | none => (false, unis)
                  | some r =>
                    let ok1 := Nat.ble (Nat.add r.rx0B c1.xh) (Nat.add c2.xl 900000000)
                    let ok2 := Nat.ble (Nat.add c2.xh 900000000) (Nat.add r.rx1B c1.xl)
                    let ok3 := Nat.ble (Nat.add r.ry0B c1yh32) (Nat.add (Nat.add c2.yl 900000000) (Nat.mul loOff stepY))
                    let ok4 := Nat.ble (Nat.add (Nat.add c2.yh 900000000) (Nat.mul hiOff stepY)) (Nat.add r.ry1B c1yl32)
                    (match ok1 with | false => false | true => match ok2 with | false => false | true => match ok3 with | false => false | true => ok4, unis)
              match ok with
              | false => none
              | true =>
                match Nat.ble minLo loOff with
                | false => none
                | true =>
                  match Nat.ble loOff hiOff with
                  | false => none
                  | true =>
                    match Nat.ble hiOff (Nat.add 31 c2.len) with
                    | false => none
                    | true =>
                      let startPos := Nat.sub (Nat.add c2.base loOff) 32
                      let relShift := Nat.sub startPos bitStart
                      let width := Nat.sub (Nat.add hiOff 1) loOff
                      let run := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 width) 1) relShift
                      ih cols2Rest unis' st' (Nat.add c2.base c2.len) (Nat.lor acc run))
    rem

def dropGroups (n : Nat) : List ArcGroup → List ArcGroup :=
  Nat.rec (motive := fun _ => List ArcGroup → List ArcGroup)
    (fun gs => gs)
    (fun _ ih gs => match gs with | [] => [] | _ :: rest => ih rest)
    n

def applySlicesToAccs (stepY pad bitStart : Nat) (cols2 : List Col)
    (unis : List UniStrip) (clipRects : List BoxRect)
    (accs : List (Col × Nat)) :
    Nat → Nat → GeoStream → Option (List (Col × Nat) × GeoStream) :=
  List.rec (motive := fun _ => Nat → Nat → GeoStream → Option (List (Col × Nat) × GeoStream))
    (fun nSlices _ st => match nSlices with | 0 => some ([], st) | _ + 1 => none)
    (fun p restAccs ih nSlices curIdx st =>
      match nSlices with
      | 0 => some (p :: restAccs, st)
      | nSlices' + 1 =>
        let (c1, acc) := p
        let (hdr, st1) := st.pop
        let idx := Nat.land hdr 65535
        let nCmds := Nat.land (Nat.shiftRight hdr 16) 65535
        match Nat.beq curIdx idx with
        | true =>
          match buildArcSlice stepY pad bitStart c1 clipRects nCmds cols2 unis st1 0 0 with
          | none => none
          | some (slice, st2) =>
            let acc' := Nat.lor acc (Nat.shiftLeft slice bitStart)
            match ih nSlices' (Nat.add curIdx 1) st2 with
            | none => none
            | some (tl, st3) => some ((c1, acc') :: tl, st3)
        | false =>
          match ih (nSlices' + 1) (Nat.add curIdx 1) st with
          | none => none
          | some (tl, st3) => some ((c1, acc) :: tl, st3))
    accs

def verifySourceArcLoop (stepX stepY pad : Nat) (g1 : ArcGroup) (nTargets : Nat) :
    List ArcGroup → List (Col × Nat) → Nat → GeoStream → Option (List (Col × Nat) × GeoStream) :=
  let oxSub := Nat.add g1.ox (Nat.mul 32769 stepX)
  let oySub := Nat.add g1.oy (Nat.mul 32769 stepY)
  Nat.rec (motive := fun _ => List ArcGroup → List (Col × Nat) → Nat → GeoStream → Option (List (Col × Nat) × GeoStream))
    (fun _ accs _ st => some (accs, st))
    (fun _ ih gs2 accs minArcBit st =>
      let (h1, st1) := st.pop
      let (h2, st2) := st1.pop
      let a2Skip := Nat.land h1 65535
      let nUp := Nat.land (Nat.shiftRight h1 16) 255
      let iv1 := Nat.land (Nat.shiftRight h1 24) 63
      let iw1 := Nat.land (Nat.shiftRight h1 30) 63
      let nDn := Nat.land (Nat.shiftRight h1 36) 255
      let iv2 := Nat.land (Nat.shiftRight h1 44) 63
      let iw2 := Nat.land (Nat.shiftRight h1 50) 63
      let nUni := Nat.land h2 65535
      let nClip := Nat.land (Nat.shiftRight h2 16) 65535
      let nSlices := Nat.land (Nat.shiftRight h2 32) 65535
      let (upInit, st3) := readRaySteps nUp st2
      let (dnInit, st4) := readRaySteps nDn st3
      let (unis, st5) := readUniStrips nUni st4
      let (clips, st6) := readBoxRects nClip st5
      match dropGroups a2Skip gs2 with
      | [] => none
      | g2 :: gs2Rest =>
        match Nat.ble minArcBit g2.bitStart with
        | false => none
        | true =>
          let ls := fastCertFList g1.cloud g2.cloud ⟨upInit, iv1, iw1, dnInit, iv2, iw2⟩
          match checkUniStrips stepX stepY (Nat.add g2.ox 900000000) oxSub (Nat.add g2.oy 900000000) oySub ls unis with
          | false => none
          | true =>
            match checkBoxRects ls clips with
            | false => none
            | true =>
              match applySlicesToAccs stepY pad g2.bitStart g2.cols unis clips accs nSlices 0 st6 with
              | none => none
              | some (accs', st7) =>
                let nextMin := match g2.cols.getLast? with
                  | some c => Nat.add c.base c.len
                  | none => g2.bitStart
                ih gs2Rest accs' nextMin st7)
    nTargets

def checkMasksInTree (killTree : T16 Nat) (rs : List (Col × Nat)) : List Nat → Nat → Option Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Option Nat)
    (fun idxs cov => match idxs with | [] => some cov | _ :: _ => none)
    (fun p _ ih idxs cov =>
      match idxs with
      | [] => none
      | cIdx :: idxs' =>
        match Nat.beq (killTree.get cIdx) p.2 with
        | true => ih idxs' (Nat.lor cov (Nat.shiftLeft 1 cIdx))
        | false => none)
    rs

def readSrcCols (g1 : ArcGroup) (colTree1 : T16 Col) (stepX stepY pad : Nat) (n : Nat) :
    GeoStream → Option (List (Col × Nat) × List Nat × GeoStream) :=
  Nat.rec (motive := fun _ => GeoStream → Option (List (Col × Nat) × List Nat × GeoStream))
    (fun st => some ([], [], st))
    (fun _ ih st =>
      let (cIdx, st1) := st.pop
      let c := colTree1.get cIdx
      if Nat.beq c.arc.q g1.arc.q && (c.arc.f == g1.arc.f) && Nat.beq c.arc.i g1.arc.i && Nat.beq c.arc.d g1.arc.d &&
         c.fitsGrid stepX stepY g1.ox g1.oy && Nat.ble 1 c.len && Nat.ble c.len (Nat.add pad 1) then
        match ih st1 with
        | none => none
        | some (accs, idxs, st2) => some ((c, 0) :: accs, cIdx :: idxs, st2)
      else none)
    n

def verifyGeoBatchLoop (stepX stepY pad : Nat)
    (colTree1 : T16 Col) (gs2 : List ArcGroup) (killTree : T16 Nat) (nSrcArcs : Nat) :
    List ArcGroup → GeoStream → Nat → Option Nat :=
  Nat.rec (motive := fun _ => List ArcGroup → GeoStream → Nat → Option Nat)
    (fun _ _ cov => some cov)
    (fun _ ih gs1 st cov =>
      let (hdr, st1) := st.pop
      let a1Skip := Nat.land hdr 65535
      let nSrc := Nat.land (Nat.shiftRight hdr 16) 65535
      let nTargets := Nat.land (Nat.shiftRight hdr 32) 65535
      match dropGroups a1Skip gs1 with
      | [] => none
      | g1 :: gs1Rest =>
        match readSrcCols g1 colTree1 stepX stepY pad nSrc st1 with
        | none => none
        | some (initAccs, idxs, st2) =>
          match verifySourceArcLoop stepX stepY pad g1 nTargets gs2 initAccs 0 st2 with
          | none => none
          | some (finalAccs, st3) =>
            match checkMasksInTree killTree finalAccs idxs cov with
            | none => none
            | some cov' => ih gs1Rest st3 cov')
    nSrcArcs

def verifyGeoShard (stepX stepY pad : Nat)
    (colTree1 : T16 Col) (gs1 gs2 : List ArcGroup) (killTree : T16 Nat)
    (nSrcArcs : Nat) (chunks : List Nat) (expectedCov : Nat) : Bool :=
  match verifyGeoBatchLoop stepX stepY pad colTree1 gs2 killTree nSrcArcs gs1 (GeoStream.init chunks) 0 with
  | none => false
  | some cov => Nat.beq cov expectedCov

inductive GeoShardsOk (stepX stepY pad : Nat)
    (colTree1 : T16 Col) (gs1 gs2 : List ArcGroup) (killTree : T16 Nat) : Nat → Prop where
  | single (nSrcArcs : Nat) (chunks : List Nat) (cov : Nat)
      (h : verifyGeoShard stepX stepY pad colTree1 gs1 gs2 killTree nSrcArcs chunks cov = true) :
      GeoShardsOk stepX stepY pad colTree1 gs1 gs2 killTree cov
  | union {c1 c2 c12 : Nat}
      (h1 : GeoShardsOk stepX stepY pad colTree1 gs1 gs2 killTree c1)
      (h2 : GeoShardsOk stepX stepY pad colTree1 gs1 gs2 killTree c2)
      (heq : Nat.beq (Nat.lor c1 c2) c12 = true) :
      GeoShardsOk stepX stepY pad colTree1 gs1 gs2 killTree c12

def checkTreeZeroOutside (maxIdx covered : Nat) (t : T16 Nat) : Nat → Nat → Bool :=
  T16.rec (motive := fun _ => Nat → Nat → Bool)
    (fun v base stride =>
      match Nat.beq v 0 with
      | true => true
      | false =>
        Nat.ble (Nat.add base 1) maxIdx &&
        Nat.ble maxIdx (Nat.add base stride) &&
        covered.testBit base)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 base stride =>
      let s16 := Nat.shiftLeft stride 4
      r0 base s16 &&
      r1 (Nat.add base stride) s16 &&
      r2 (Nat.add base (Nat.mul 2 stride)) s16 &&
      r3 (Nat.add base (Nat.mul 3 stride)) s16 &&
      r4 (Nat.add base (Nat.mul 4 stride)) s16 &&
      r5 (Nat.add base (Nat.mul 5 stride)) s16 &&
      r6 (Nat.add base (Nat.mul 6 stride)) s16 &&
      r7 (Nat.add base (Nat.mul 7 stride)) s16 &&
      r8 (Nat.add base (Nat.mul 8 stride)) s16 &&
      r9 (Nat.add base (Nat.mul 9 stride)) s16 &&
      r10 (Nat.add base (Nat.mul 10 stride)) s16 &&
      r11 (Nat.add base (Nat.mul 11 stride)) s16 &&
      r12 (Nat.add base (Nat.mul 12 stride)) s16 &&
      r13 (Nat.add base (Nat.mul 13 stride)) s16 &&
      r14 (Nat.add base (Nat.mul 14 stride)) s16 &&
      r15 (Nat.add base (Nat.mul 15 stride)) s16)
    t

/-! ### 5. 512-bit 十六进制打包 16-bit 字节码 UNSAT 虚拟机 `checkBC` 与递归 `.step` 拆分 -/

structure State7 where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  m5 : Nat
  m6 : Nat

@[inline] def State7.get (s : State7) (v : Nat) : Nat :=
  match Nat.ble v 3 with
  | true =>
    match Nat.ble v 1 with
    | true => match Nat.beq v 0 with | true => s.m0 | false => s.m1
    | false => match Nat.beq v 2 with | true => s.m2 | false => s.m3
  | false =>
    match Nat.ble v 5 with
    | true => match Nat.beq v 4 with | true => s.m4 | false => s.m5
    | false => s.m6

@[inline] def varShape (v : Nat) : Nat :=
  match Nat.ble v 4 with
  | true => v
  | false => match Nat.beq v 5 with | true => 4 | false => 5

structure LevelMats where
  blA : T16 Nat
  blE : T16 Nat
  blD : T16 Nat
  blC : T16 Nat
  blT : T16 Nat
  blB : T16 Nat
  m01 : T16 Nat
  m02 : T16 Nat
  m03 : T16 Nat
  m04 : T16 Nat
  m05 : T16 Nat
  m10 : T16 Nat
  m12 : T16 Nat
  m13 : T16 Nat
  m14 : T16 Nat
  m15 : T16 Nat
  m20 : T16 Nat
  m21 : T16 Nat
  m23 : T16 Nat
  m24 : T16 Nat
  m25 : T16 Nat
  m30 : T16 Nat
  m31 : T16 Nat
  m32 : T16 Nat
  m34 : T16 Nat
  m35 : T16 Nat
  m40 : T16 Nat
  m41 : T16 Nat
  m42 : T16 Nat
  m43 : T16 Nat
  m44 : T16 Nat
  m45 : T16 Nat
  m50 : T16 Nat
  m51 : T16 Nat
  m52 : T16 Nat
  m53 : T16 Nat
  m54 : T16 Nat

@[inline] def LevelMats.getBL (lm : LevelMats) (u colIdx : Nat) : Nat :=
  let t := match Nat.ble u 2 with
    | true => match Nat.beq u 0 with | true => lm.blA | false => match Nat.beq u 1 with | true => lm.blE | false => lm.blD
    | false => match Nat.beq u 3 with | true => lm.blC | false => match Nat.ble u 5 with | true => lm.blT | false => lm.blB
  t.get colIdx

@[inline] def LevelMats.getKillTree (lm : LevelMats) (ku kv : Nat) : T16 Nat :=
  match Nat.ble ku 2 with
  | true =>
    match Nat.beq ku 0 with
    | true =>
      match Nat.ble kv 2 with
      | true => match Nat.beq kv 1 with | true => lm.m01 | false => match Nat.beq kv 2 with | true => lm.m02 | false => .leaf 0
      | false => match Nat.beq kv 3 with | true => lm.m03 | false => match Nat.beq kv 4 with | true => lm.m04 | false => lm.m05
    | false =>
      match Nat.beq ku 1 with
      | true =>
        match Nat.ble kv 2 with
        | true => match Nat.beq kv 0 with | true => lm.m10 | false => match Nat.beq kv 2 with | true => lm.m12 | false => .leaf 0
        | false => match Nat.beq kv 3 with | true => lm.m13 | false => match Nat.beq kv 4 with | true => lm.m14 | false => lm.m15
      | false =>
        match Nat.ble kv 2 with
        | true => match Nat.beq kv 0 with | true => lm.m20 | false => match Nat.beq kv 1 with | true => lm.m21 | false => .leaf 0
        | false => match Nat.beq kv 3 with | true => lm.m23 | false => match Nat.beq kv 4 with | true => lm.m24 | false => lm.m25
  | false =>
    match Nat.beq ku 3 with
    | true =>
      match Nat.ble kv 2 with
      | true => match Nat.beq kv 0 with | true => lm.m30 | false => match Nat.beq kv 1 with | true => lm.m31 | false => lm.m32
      | false => match Nat.beq kv 4 with | true => lm.m34 | false => match Nat.beq kv 5 with | true => lm.m35 | false => .leaf 0
    | false =>
      match Nat.beq ku 4 with
      | true =>
        match Nat.ble kv 2 with
        | true => match Nat.beq kv 0 with | true => lm.m40 | false => match Nat.beq kv 1 with | true => lm.m41 | false => lm.m42
        | false => match Nat.beq kv 3 with | true => lm.m43 | false => match Nat.beq kv 4 with | true => lm.m44 | false => lm.m45
      | false =>
        match Nat.ble kv 2 with
        | true => match Nat.beq kv 0 with | true => lm.m50 | false => match Nat.beq kv 1 with | true => lm.m51 | false => lm.m52
        | false => match Nat.beq kv 3 with | true => lm.m53 | false => match Nat.beq kv 4 with | true => lm.m54 | false => .leaf 0

@[inline] def LevelMats.getKill (lm : LevelMats) (u v colIdx : Nat) : Nat :=
  (lm.getKillTree (varShape u) (varShape v)).get colIdx

@[inline] def applySymKill (symFG : Bool) (u v idx mask : Nat) : Nat :=
  match symFG with
  | false => mask
  | true =>
    match Nat.beq u 4 with
    | true =>
      match Nat.beq v 5 with
      | true => Nat.shiftLeft (Nat.shiftRight mask idx) idx
      | false => mask
    | false =>
      match Nat.beq u 5 with
      | true =>
        match Nat.beq v 4 with
        | true => Nat.land mask (Nat.sub (Nat.shiftLeft 1 (Nat.add idx 1)) 1)
        | false => mask
      | false => mask

@[inline] def narrowOneKill (lm : LevelMats) (symFG : Bool)
    (u colIdx idx t targets v cur : Nat) : Nat :=
  match Nat.beq (Nat.land targets (Nat.shiftLeft 1 v)) 0 with
  | true => cur
  | false =>
    match Nat.beq v u with
    | true => cur
    | false =>
      let sv := applySymKill symFG u v idx cur
      let k := Nat.shiftLeft (lm.getKill u v colIdx) t
      Nat.xor sv (Nat.land sv k)

@[inline] def narrowStateKill (lm : LevelMats) (symFG : Bool)
    (u colIdx idx t targets : Nat) (s : State7) : State7 :=
  ⟨narrowOneKill lm symFG u colIdx idx t targets 0 s.m0,
   narrowOneKill lm symFG u colIdx idx t targets 1 s.m1,
   narrowOneKill lm symFG u colIdx idx t targets 2 s.m2,
   narrowOneKill lm symFG u colIdx idx t targets 3 s.m3,
   narrowOneKill lm symFG u colIdx idx t targets 4 s.m4,
   narrowOneKill lm symFG u colIdx idx t targets 5 s.m5,
   narrowOneKill lm symFG u colIdx idx t targets 6 s.m6⟩

structure BCStream where
  cur : Nat
  rem : Nat
  rest : List Nat

@[inline] def BCStream.init (chunks : List Nat) : BCStream :=
  match chunks with
  | [] => ⟨0, 0, []⟩
  | c :: cs => ⟨c, 32, cs⟩

@[inline] def BCStream.pop (st : BCStream) : Nat × BCStream :=
  match st.rem with
  | 0 =>
    match st.rest with
    | [] => (0, ⟨0, 0, []⟩)
    | c :: cs => (Nat.land c 65535, ⟨Nat.shiftRight c 16, 31, cs⟩)
  | r + 1 =>
    (Nat.land st.cur 65535, ⟨Nat.shiftRight st.cur 16, r, st.rest⟩)

def checkBCBranches (lm : LevelMats) (symFG : Bool)
    (subCheck : State7 → BCStream → Bool × BCStream)
    (u : Nat) (s : State7) (fuel : Nat) :
    Nat → Nat → Nat → Nat → BCStream → Bool × Nat × BCStream :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → BCStream → Bool × Nat × BCStream)
    (fun _ _ _ acc st => (false, acc, st))
    (fun _ ih colIdx cBase cLen acc st =>
      let (w, st1) := st.pop
      let op := Nat.land w 7
      match Nat.ble op 3 with
      | true =>
        match Nat.beq op 0 with
        | true => (true, acc, st1)
        | false =>
          match Nat.beq op 3 with
          | true =>
            let cIdx := Nat.shiftRight w 3
            let bl := lm.getBL u cIdx
            ih cIdx (Nat.shiftRight bl 6) (Nat.land bl 63) acc st1
          | false => (false, acc, st1)
      | false =>
        match Nat.beq op 4 with
        | true =>
          let t := Nat.land (Nat.shiftRight w 3) 31
          let v := Nat.land (Nat.shiftRight w 8) 7
          match Nat.ble (Nat.add t 1) cLen with
          | false => (false, acc, st1)
          | true =>
            match Nat.ble v 6 with
            | false => (false, acc, st1)
            | true =>
              match Nat.beq v u with
              | true => (false, acc, st1)
              | false =>
                let idx := Nat.add cBase t
                let sv := applySymKill symFG u v idx (s.get v)
                let k := Nat.shiftLeft (lm.getKill u v colIdx) t
                match Nat.beq (Nat.land sv k) sv with
                | true => ih colIdx cBase cLen (Nat.lor acc (Nat.shiftLeft 1 idx)) st1
                | false => (false, acc, st1)
        | false =>
          match Nat.beq op 5 with
          | true =>
            let tLo := Nat.land (Nat.shiftRight w 3) 31
            let tHi := Nat.land (Nat.shiftRight w 8) 31
            let v := Nat.land (Nat.shiftRight w 13) 7
            match Nat.ble tLo tHi with
            | false => (false, acc, st1)
            | true =>
              match Nat.ble (Nat.add tHi 1) cLen with
              | false => (false, acc, st1)
              | true =>
                match Nat.ble v 6 with
                | false => (false, acc, st1)
                | true =>
                  match Nat.beq v u with
                  | true => (false, acc, st1)
                  | false =>
                    let tCol := lm.getKill u v colIdx
                    let k := Nat.land (Nat.shiftLeft tCol tLo) (Nat.shiftLeft tCol tHi)
                    let sv := s.get v
                    match Nat.beq (Nat.land sv k) sv with
                    | true =>
                      let span := Nat.sub (Nat.add tHi 1) tLo
                      let bits := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 span) 1) (Nat.add cBase tLo)
                      ih colIdx cBase cLen (Nat.lor acc bits) st1
                    | false => (false, acc, st1)
          | false =>
            match Nat.beq op 6 with
            | true =>
              let t := Nat.land (Nat.shiftRight w 3) 31
              let targets := Nat.land (Nat.shiftRight w 8) 127
              match Nat.ble (Nat.add t 1) cLen with
              | false => (false, acc, st1)
              | true =>
                let idx := Nat.add cBase t
                let s' := narrowStateKill lm symFG u colIdx idx t targets s
                let (ok, st2) := subCheck s' st1
                match ok with
                | true => ih colIdx cBase cLen (Nat.lor acc (Nat.shiftLeft 1 idx)) st2
                | false => (false, acc, st2)
            | false =>
              let (cIdx, st2) := st1.pop
              let bl := lm.getBL u cIdx
              ih cIdx (Nat.shiftRight bl 6) (Nat.land bl 63) acc st2)
    fuel

def checkBC (lm : LevelMats) (symFG : Bool) (brFuel : Nat) (depth : Nat) :
    State7 → BCStream → Bool × BCStream :=
  Nat.rec (motive := fun _ => State7 → BCStream → Bool × BCStream)
    (fun _ st => (false, st))
    (fun _ ih s st =>
      let (w, st1) := st.pop
      let op := Nat.land w 7
      match Nat.beq op 1 with
      | true =>
        let v := Nat.land (Nat.shiftRight w 3) 7
        match Nat.ble v 6 with
        | true => (Nat.beq (s.get v) 0, st1)
        | false => (false, st1)
      | false =>
        match Nat.beq op 2 with
        | true =>
          let u := Nat.land (Nat.shiftRight w 3) 7
          match Nat.ble u 6 with
          | true =>
            let (ok, acc, st2) := checkBCBranches lm symFG ih u s brFuel 0 0 0 0 st1
            match ok with
            | true =>
              let su := s.get u
              (Nat.beq (Nat.land su acc) su, st2)
            | false => (false, st2)
          | false => (false, st1)
        | false => (false, st1))
    depth

def checkBranchChunk (lm : LevelMats) (symFG : Bool) (u : Nat) (s : State7)
    (brFuel : Nat) (chunks : List Nat) (expectedCovered : Nat) : Bool :=
  match Nat.ble u 6 with
  | false => false
  | true =>
    let (ok, acc, _) := checkBCBranches lm symFG (checkBC lm symFG brFuel 8) u s brFuel 0 0 0 0 (BCStream.init chunks)
    match ok with
    | true => Nat.beq acc expectedCovered
    | false => false

/-- 单步拆分检查：把任意超大 `OP_STEP` 分支在深度 1,2,... 递归拆成小 `BranchChunksOk` 子定理！ -/
def checkStepSplit (lm : LevelMats) (symFG : Bool) (u : Nat) (s : State7)
    (colIdx t targets u' : Nat) (s' : State7) (cov' bitCov : Nat) : Bool :=
  Nat.ble u 6 &&
  Nat.ble u' 6 &&
  Nat.ble (Nat.add colIdx 1) 65536 &&
  let bl := lm.getBL u colIdx
  let cBase := Nat.shiftRight bl 6
  let cLen := Nat.land bl 63
  Nat.ble (Nat.add t 1) cLen &&
  let idx := Nat.add cBase t
  Nat.beq (Nat.shiftLeft 1 idx) bitCov &&
  let ns := narrowStateKill lm symFG u colIdx idx t targets s
  Nat.beq ns.m0 s'.m0 && Nat.beq ns.m1 s'.m1 && Nat.beq ns.m2 s'.m2 &&
  Nat.beq ns.m3 s'.m3 && Nat.beq ns.m4 s'.m4 && Nat.beq ns.m5 s'.m5 &&
  Nat.beq ns.m6 s'.m6 &&
  let su' := s'.get u'
  Nat.beq (Nat.land su' cov') su'

/-- 多个 UNSAT 子分片的零开销组合（支持任意深度 `.step` 递归拆分，保证每条子定理极小！）。 -/
inductive BranchChunksOk (lm : LevelMats) (symFG : Bool) : Nat → State7 → Nat → Prop where
  | single {u : Nat} {s : State7} (brFuel : Nat) (chunks : List Nat) (cov : Nat)
      (h : checkBranchChunk lm symFG u s brFuel chunks cov = true) :
      BranchChunksOk lm symFG u s cov
  | union {u : Nat} {s : State7} {c1 c2 c12 : Nat}
      (h1 : BranchChunksOk lm symFG u s c1)
      (h2 : BranchChunksOk lm symFG u s c2)
      (heq : Nat.beq (Nat.lor c1 c2) c12 = true) :
      BranchChunksOk lm symFG u s c12
  | step {u : Nat} {s : State7} (colIdx t targets u' : Nat) (s' : State7) (cov' bitCov : Nat)
      (hchk : checkStepSplit lm symFG u s colIdx t targets u' s' cov' bitCov = true)
      (hsub : BranchChunksOk lm symFG u' s' cov') :
      BranchChunksOk lm symFG u s bitCov

/-! ### 6. 第 0 层覆盖、分轴/分角层间细化覆盖与终层 `Near` 检验 -/

def startArcs (k : K) : List Arc :=
  let d := if k = .b then 5 else 7
  if k = .e then [diskArc] else
    (charts k).flatMap fun q =>
      (List.range d).map fun i => ⟨q.1, q.2, i, d⟩

def checkYStrip (stepY : Nat) (curY targetY xl xh : Nat) (a : Arc) : List Col → Bool × List Col
  | [] => (Nat.ble targetY curY, [])
  | c :: rest =>
    if Nat.beq c.xl xl && Nat.beq c.xh xh &&
       Nat.beq c.arc.q a.q && (c.arc.f == a.f) && Nat.beq c.arc.i a.i && Nat.beq c.arc.d a.d then
      if Nat.ble c.yl curY && (Nat.ble (Nat.add c.yl stepY) c.yh || Nat.beq c.len 1) && Nat.ble 1 c.len then
        let nextY := Nat.add c.yh (Nat.mul (Nat.sub c.len 1) stepY)
        checkYStrip stepY (max curY nextY) targetY xl xh a rest
      else (false, c :: rest)
    else (Nat.ble targetY curY, c :: rest)

def checkXStrips (stepY : Nat) (curX targetX yl yh : Nat) (a : Arc) : Nat → List Col → Bool
  | 0, _ => Nat.ble targetX curX
  | _ + 1, [] => Nat.ble targetX curX
  | fuel + 1, c :: rest =>
    if Nat.ble targetX curX then true
    else if Nat.ble c.xl curX then
      let (okY, afterY) := checkYStrip stepY yl yh c.xl c.xh a (c :: rest)
      if okY then checkXStrips stepY (max curX c.xh) targetX yl yh a fuel afterY
      else false
    else false

def checkArcGroupCover (k : K) (stepY : Nat) (g : ArcGroup) (a : Arc) : Bool :=
  let fr := frame k a
  decide (0 ≤ fr.xl) && decide (fr.xl < fr.xh) && decide (0 ≤ fr.yl) && decide (fr.yl < fr.yh) &&
  Nat.beq g.arc.q a.q && (g.arc.f == a.f) && Nat.beq g.arc.i a.i && Nat.beq g.arc.d a.d &&
  checkXStrips stepY fr.xl.toNat fr.xh.toNat fr.yl.toNat fr.yh.toNat a (g.cols.length + 1) g.cols

def checkInitCover (k : K) (stepY : Nat) (gs : List ArcGroup) : Bool :=
  let arcs := startArcs k
  arcs.length == gs.length &&
  (arcs.zip gs).all (fun (a, g) => checkArcGroupCover k stepY g a)

structure QuadTarget where
  cIdx : Nat
  t : Nat
  deriving Repr, Inhabited

structure CellRefineCert where
  mx : Int
  my : Int
  qs : List QuadTarget

@[inline] def quadBox (b : R) (mx my : Int) (q : Nat) : R :=
  match q with
  | 0 => ⟨b.xl, min b.xh mx, b.yl, min b.yh my⟩
  | 1 => ⟨b.xl, min b.xh mx, max b.yl my, b.yh⟩
  | 2 => ⟨max b.xl mx, b.xh, b.yl, min b.yh my⟩
  | _ => ⟨max b.xl mx, b.xh, max b.yl my, b.yh⟩

@[inline] def colContainsBox (nextStepY : Nat) (c : Col) (t : Nat) (a' : Arc) (b : R) : Bool :=
  Nat.ble (Nat.add t 1) c.len &&
  Nat.beq c.arc.q a'.q && (c.arc.f == a'.f) && Nat.beq c.arc.i a'.i && Nat.beq c.arc.d a'.d &&
  let cb := c.box nextStepY t
  decide (cb.xl ≤ b.xl) && decide (b.xh ≤ cb.xh) &&
  decide (cb.yl ≤ b.yl) && decide (b.yh ≤ cb.yh)

def checkQuads (nextStepY : Nat) (nextLen : Nat) (nextColsTree : T16 Col) (b : R) (mx my : Int)
    (a' : Arc) (fr' : R) : Nat → Nat → List QuadTarget → Bool × List QuadTarget
  | 0, _, qts => (true, qts)
  | _ + 1, _, [] => (false, [])
  | rem + 1, q, qt :: rest =>
    let sub := (quadBox b mx my q).meet fr'
    let ok := if !sub.good then true
      else Nat.ble (Nat.add qt.cIdx 1) nextLen &&
           colContainsBox nextStepY (nextColsTree.get qt.cIdx) qt.t a' sub
    if ok then checkQuads nextStepY nextLen nextColsTree b mx my a' fr' rem (q + 1) rest
    else (false, rest)

def checkChildArcs (k : K) (nextStepY : Nat) (nextLen : Nat) (nextColsTree : T16 Col) (b : R) (mx my : Int) :
    List Arc → List QuadTarget → Bool
  | [], _ => true
  | a' :: as, qts =>
    let (ok, qts') := checkQuads nextStepY nextLen nextColsTree b mx my a' (frame k a') 4 0 qts
    if ok then checkChildArcs k nextStepY nextLen nextColsTree b mx my as qts'
    else false

def checkColRefine (k : K) (refAngle : Bool) (stepY nextStepY : Nat) (keepMask : Nat)
    (nextLen : Nat) (nextColsTree : T16 Col)
    (c : Col) : Nat → Nat → List CellRefineCert → Bool × List CellRefineCert
  | 0, _, certs => (true, certs)
  | rem + 1, t, certs =>
    if (keepMask.testBit (Nat.add c.base t)) then
      match certs with
      | [] => (false, [])
      | cert :: rest =>
        let b := c.box stepY t
        let chArcs := if refAngle then children k c.arc else [c.arc]
        if checkChildArcs k nextStepY nextLen nextColsTree b cert.mx cert.my chArcs cert.qs then
          checkColRefine k refAngle stepY nextStepY keepMask nextLen nextColsTree c rem (t + 1) rest
        else (false, rest)
    else
      checkColRefine k refAngle stepY nextStepY keepMask nextLen nextColsTree c rem (t + 1) certs

def checkRefineCover (k : K) (refAngle : Bool) (stepY nextStepY : Nat) (keepMask : Nat)
    (prevCols : List Col) (nextLen : Nat) (nextColsTree : T16 Col) (certs : List CellRefineCert) : Bool :=
  let rec go : List Col → List CellRefineCert → Bool
    | [], _ => true
    | c :: rest, cs =>
      let (ok, cs') := checkColRefine k refAngle stepY nextStepY keepMask nextLen nextColsTree c c.len 0 cs
      if ok then go rest cs' else false
  go prevCols certs

def checkBLTree (blTree : T16 Nat) (cs : List Col) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
    (fun c _ ih i =>
      match Nat.beq (blTree.get i) (Nat.add (Nat.shiftLeft c.base 6) c.len) with
      | true => ih (Nat.add i 1)
      | false => false)
    cs

def checkColTree (colTree : T16 Col) (cs : List Col) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
    (fun c _ ih i =>
      let d := colTree.get i
      Nat.beq d.arc.q c.arc.q && (d.arc.f == c.arc.f) && Nat.beq d.arc.i c.arc.i && Nat.beq d.arc.d c.arc.d &&
      Nat.beq d.xl c.xl && Nat.beq d.xh c.xh && Nat.beq d.yl c.yl && Nat.beq d.yh c.yh &&
      Nat.beq d.ix c.ix && Nat.beq d.iy0 c.iy0 && Nat.beq d.len c.len && Nat.beq d.base c.base &&
      ih (Nat.add i 1))
    cs

/-! ### 7. 终层 `Near` 检验 -/

def checkMaskPredCol (stepY : Nat) (mask : Nat) (pred : Arc × R → Bool) (c : Col) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, t =>
    let ok := if mask.testBit (Nat.add c.base t) then pred (c.arc, c.box stepY t) else true
    if ok then checkMaskPredCol stepY mask pred c rem (t + 1) else false

def checkMaskPred (stepY : Nat) (mask : Nat) (pred : Arc × R → Bool) (cols : List Col) : Bool :=
  cols.all (fun c => checkMaskPredCol stepY mask pred c c.len 0)

def badMaskCol (stepY : Nat) (mask : Nat) (pred : Arc × R → Bool) (c : Col) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, t, acc =>
    let bit := Nat.add c.base t
    let acc' := if mask.testBit bit && !pred (c.arc, c.box stepY t)
      then Nat.lor acc (Nat.shiftLeft 1 bit) else acc
    badMaskCol stepY mask pred c rem (t + 1) acc'

def badMaskCols (stepY : Nat) (mask : Nat) (pred : Arc × R → Bool) (cols : List Col) : Nat :=
  cols.foldl (fun acc c => badMaskCol stepY mask pred c c.len 0 acc) 0

def checkABranchCol (stepY : Nat) (maskA badC0 badC1 badG0 badG1 : Nat)
    (killAC killAT : T16 Nat) (cIdx : Nat) (c : Col) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, t =>
    let bit := Nat.add c.base t
    let ok := if !maskA.testBit bit then true else
      let kC := Nat.shiftLeft (killAC.get cIdx) t
      let kT := Nat.shiftLeft (killAT.get cIdx) t
      let ok0 := tight (goalA false) (c.arc, c.box stepY t) &&
                 Nat.beq (Nat.land badC0 kC) badC0 &&
                 Nat.beq (Nat.land badG0 kT) badG0
      let ok1 := tight (goalA true) (c.arc, c.box stepY t) &&
                 Nat.beq (Nat.land badC1 kC) badC1 &&
                 Nat.beq (Nat.land badG1 kT) badG1
      ok0 || ok1
    if ok then checkABranchCol stepY maskA badC0 badC1 badG0 badG1 killAC killAT cIdx c rem (t + 1)
    else false

def checkFinalNear (stepY : Nat)
    (colsA colsE colsD colsC colsT colsB : List Col)
    (keepA keepE keepD keepC keepF keepG keepB : Nat)
    (killAC killAT : T16 Nat) : Bool :=
  checkMaskPred stepY keepE (near goalE 500000 1000000) colsE &&
  checkMaskPred stepY keepB (near goalB 3000000 625) colsB &&
  checkMaskPred stepY keepD (tight goalD) colsD &&
  checkMaskPred stepY keepF (tight goalF) colsT &&
  let badC0 := badMaskCols stepY keepC (tight (goalC false)) colsC
  let badC1 := badMaskCols stepY keepC (tight (goalC true)) colsC
  let badG0 := badMaskCols stepY keepG (tight (goalG false)) colsT
  let badG1 := badMaskCols stepY keepG (tight (goalG true)) colsT
  let rec goA : List Col → Nat → Bool
    | [], _ => true
    | c :: rest, i =>
      if checkABranchCol stepY keepA badC0 badC1 badG0 badG1 killAC killAT i c c.len 0
      then goA rest (i + 1) else false
  goA colsA 0

end Seven
end
