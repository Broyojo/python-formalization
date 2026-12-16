import PyLean.UnicodeObj.WriterCoreDecode

/-!
# Wrong bodies the writer properties reject

Each theorem puts one wrong body in place of a real one (`{ Bodies.real with f := bad }.link`) and
shows a property of `WriterCoreProps` false for it, on a concrete script. So a property pins the
rows it lists: any of these mistakes in the source would break it. Where the mistake is visible
from Python, the difftest's run of the same script on 3.15.2 agrees with the real body.
-/

namespace PyLean.UnicodeObj.WCore.Wrong

open PyLean.UnicodeObj.WCore

/-! ## Refutation helpers -/

theorem not_sim {F : Fns} (A : Alloc) (st : Start) (ops : List CwOp) (w0 : CW)
    (h1 : st.ok = true) (h2 : ∀ op ∈ ops, op.ok = true) (h3 : F.start A st = .ok w0)
    (h : ¬ ((∀ e ∈ (F.run A w0 ops).2, e = .ok () ∨ e = .error noMem) ∧
      FinOut st ops (F.run A w0 ops) (F.finish A (F.run A w0 ops).1).2)) : ¬ CoreSim F :=
  fun hs => h (hs A st ops w0 h1 h2 h3)

theorem not_prepare {F : Fns} (A : Alloc) (ops : List CwOp) (n m : Nat)
    (h2 : ∀ op ∈ ops, op.ok = true) (hm : m ≤ maxUnicode)
    (h : ¬ PrepOut (F.run A F.init ops).1 n m (F.prepareInternal A (F.run A F.init ops).1 n m)) :
    ¬ CorePrepare F :=
  fun hs => h (hs A _ n m ⟨.init, ops, F.init, rfl, h2, rfl, rfl⟩ hm)

theorem not_pk {F : Fns} (A : Alloc) (ops : List CwOp) (k : Nat)
    (h2 : ∀ op ∈ ops, op.ok = true) (hk : k = 1 ∨ k = 2 ∨ k = 4)
    (h : ¬ PKOut (F.run A F.init ops).1 k (F.prepareKindInternal A (F.run A F.init ops).1 k)) :
    ¬ CorePrepareKind F :=
  fun hs => h (hs A _ k ⟨.init, ops, F.init, rfl, h2, rfl, rfl⟩ hk)

theorem not_init {F : Fns} (A : Alloc) (n m : Nat) (hn : 0 < n) (hm : m ≤ maxUnicode)
    (h : ¬ InitOut n m (F.prepareInternal A F.init n m)) : ¬ CoreInit F :=
  fun hs => h (hs.2.1 A n m hn hm)

theorem not_share {F : Fns} (A : Alloc) (ops : List CwOp) (s : Str)
    (h2 : ∀ op ∈ ops, op.ok = true) (hb : (F.run A F.init ops).1.buffer = none) (hs : s ≠ [])
    (hv : ∀ c ∈ s, c ≤ maxUnicode) (hl : (s.length : Int) ≤ ssizeMax)
    (h : ¬ (((F.run A F.init ops).1.overallocate = false →
        (F.writeStr A (F.run A F.init ops).1 s).2 = .ok () ∧
        (F.finish A (F.writeStr A (F.run A F.init ops).1 s).1).2 = .ok ⟨s, strMaxv s, .arg⟩ ∧
        ((prepareKindM F.prepareKindInternal A (F.writeStr A (F.run A F.init ops).1 s).1 1).2 =
            .ok () →
          (prepareKindM F.prepareKindInternal A (F.writeStr A (F.run A F.init ops).1 s).1 1).1.readonly
            = false)) ∧
      ((F.run A F.init ops).1.overallocate = true →
        (F.writeStr A (F.run A F.init ops).1 s).1.readonly = false))) : ¬ CoreShare F :=
  fun hsh => h (hsh A _ s ⟨.init, ops, F.init, rfl, h2, rfl, rfl⟩ hb hs hv hl)

/-! ## `_PyUnicodeWriter_Update` -/

/-- Forgets the readonly branch (:75-84): a shared str gets its own size and kind. -/
def updNoRO : Upd := fun w =>
  match w.buffer with
  | none => w
  | some b => { w with maxchar := b.maxv, kind := kindOf b.maxv, size := b.chars.length }

/-- Forgets :68-69, so `maxchar` is stale. -/
def updStale : Upd := fun w =>
  match w.buffer with
  | none => w
  | some b => if !w.readonly then { w with kind := kindOf b.maxv, size := b.chars.length }
    else { w with kind := 0, size := 0 }

/-- An off-by-one `size`. -/
def updSize : Upd := fun w =>
  match w.buffer with
  | none => w
  | some b =>
    let w := { w with maxchar := b.maxv }
    if !w.readonly then { w with kind := kindOf b.maxv, size := b.chars.length - 1 }
    else { w with kind := 0, size := 0 }

/-- A writer sharing `"ab"` stays readonly after `Prepare(0, 0)`, so a write would go into it. -/
theorem update_noRO_rejected : ¬ CorePrepare { Bodies.real with update := updNoRO }.link :=
  not_prepare noFail [.str [97, 98]] 0 0 (by decide +kernel) (by decide) (by decide +kernel)

theorem update_stale_rejected : ¬ CorePrepare { Bodies.real with update := updStale }.link :=
  not_prepare noFail [] 1 0 (by decide +kernel) (by decide) (by decide +kernel)

theorem update_size_rejected : ¬ CorePrepare { Bodies.real with update := updSize }.link :=
  not_prepare noFail [] 1 0 (by decide +kernel) (by decide) (by decide +kernel)

/-! ## `_PyUnicodeWriter_Init` -/

theorem init_over_rejected :
    ¬ CoreInit { Bodies.real with init := { WCore.init with overallocate := true } }.link :=
  not_init noFail 4 0 (by decide) (by decide) (by decide +kernel)

theorem init_minLength_rejected :
    ¬ CoreInit { Bodies.real with init := { WCore.init with minLength := 5 } }.link :=
  not_init noFail 1 0 (by decide) (by decide) (by decide +kernel)

theorem init_readonly_rejected :
    ¬ CoreInit { Bodies.real with init := { WCore.init with readonly := true } }.link :=
  not_init noFail 1 0 (by decide) (by decide) (by decide +kernel)

/-! ## `PyUnicodeWriter_Create` -/

/-- Forgets `overallocate = 1` (:129). -/
def createNoOver (ini : CW) (pi : PrepI) (A : Alloc) (length : Int) : Py CW :=
  if length < 0 then .error (.valueError "length must be positive")
  else if A .writer then .error noMem
  else match prepareM pi A ini length 127 with
    | (_, .error e) => .error e
    | (w, .ok ()) => .ok w

/-- Forgets the check of :107-111. -/
def createNoNeg (ini : CW) (pi : PrepI) (A : Alloc) (length : Int) : Py CW :=
  if A .writer then .error noMem
  else match prepareM pi A ini length 127 with
    | (_, .error e) => .error e
    | (w, .ok ()) => .ok { w with overallocate := true }

/-- Sets `overallocate` before the first `Prepare`, so it allocates 25% more than asked. -/
def createEarly (ini : CW) (pi : PrepI) (A : Alloc) (length : Int) : Py CW :=
  if length < 0 then .error (.valueError "length must be positive")
  else if A .writer then .error noMem
  else match prepareM pi A { ini with overallocate := true } length 127 with
    | (_, .error e) => .error e
    | (w, .ok ()) => .ok w

theorem create_noOver_rejected : ¬ CoreCreate { Bodies.real with create := createNoOver }.link :=
  fun h => absurd ((h noFail 0).2.2 (by decide)) (by decide +kernel)

theorem create_noNeg_rejected : ¬ CoreCreate { Bodies.real with create := createNoNeg }.link :=
  fun h => absurd ((h noFail (-1)).1 (by decide)) (by decide +kernel)

theorem create_early_rejected : ¬ CoreCreate { Bodies.real with create := createEarly }.link :=
  fun h => absurd ((h noFail 4).2.2 (by decide)) (by decide +kernel)

/-! ## `_PyUnicodeWriter_InitWithBuffer` -/

def iwbNoMin (upd : Upd) (b : SObj) : CW := upd { buffer := some b }

def iwbReadonly (upd : Upd) (b : SObj) : CW :=
  let w := upd { buffer := some b, readonly := true }
  { w with minLength := w.size }

def iwbSize0 (upd : Upd) (b : SObj) : CW :=
  let w := upd { buffer := some b }
  { w with minLength := w.size, size := 0 }

theorem initBuffer_noMin_rejected :
    ¬ CoreInitBuffer { Bodies.real with initWithBuffer := iwbNoMin }.link :=
  fun h => absurd (h [97] 127) (by decide +kernel)

theorem initBuffer_readonly_rejected :
    ¬ CoreInitBuffer { Bodies.real with initWithBuffer := iwbReadonly }.link :=
  fun h => absurd (h [97] 127) (by decide +kernel)

theorem initBuffer_size0_rejected :
    ¬ CoreInitBuffer { Bodies.real with initWithBuffer := iwbSize0 }.link :=
  fun h => absurd (h [97] 127) (by decide +kernel)

/-! ## `_PyUnicodeWriter_PrepareInternal` -/

/-- `prepareInternalB` with the overallocation divisor `d`, the `|| writer->readonly` of :204 and the
copies of :210-211 and :227-228 as parameters. `prepVar 4 true true` is the source. -/
def prepVar (d : Int) (roCheck copy : Bool) (upd : Upd) (A : Alloc) (w : CW) (length : Int)
    (maxchar : Nat) : CW × Py Unit :=
  let over := fun (n : Int) =>
    if w.overallocate && decide (n ≤ ssizeMax - n / d) then n + n / d else n
  if length > ssizeMax - w.pos then (w, .error noMem) else
  let newlen := w.pos + length
  let maxchar := max maxchar w.minChar
  match w.buffer with
  | none =>
    let newlen := atLeastMin w (over newlen)
    match pyNew A newlen maxchar with
    | .error e => ({ w with buffer := none }, .error e)
    | .ok b => (upd { w with buffer := some b }, .ok ())
  | some old =>
    if newlen > w.size then
      let newlen := atLeastMin w (over newlen)
      if maxchar > w.maxchar || (roCheck && w.readonly) then
        let maxchar := max maxchar w.maxchar
        match pyNew A newlen maxchar with
        | .error e => (w, .error e)
        | .ok nb =>
          match (if copy then fastCopy nb old w.pos.toNat else some nb) with
          | none => (w, .error ub)
          | some nb => (upd { w with buffer := some nb, readonly := false }, .ok ())
      else
        match resizeCompact A old newlen with
        | .error e => (w, .error e)
        | .ok nb => (upd { w with buffer := some nb }, .ok ())
    else if maxchar > w.maxchar then
      if w.readonly then (w, .error ub) else
      match pyNew A w.size maxchar with
      | .error e => (w, .error e)
      | .ok nb =>
        match (if copy then fastCopy nb old w.pos.toNat else some nb) with
        | none => (w, .error ub)
        | some nb => (upd { w with buffer := some nb }, .ok ())
    else (upd w, .ok ())

/-- Without the check of :173-176, `pos + length` wraps: the 64-bit sum is `pos + length - 2**64`. -/
def prepWrap (upd : Upd) (A : Alloc) (w : CW) (length : Int) (maxchar : Nat) : CW × Py Unit :=
  if length > ssizeMax - w.pos then prepareInternalB upd A w (length - 2 ^ 64) maxchar
  else prepareInternalB upd A w length maxchar

/-- `OverflowError` where the source raises `MemoryError` (:175). -/
def prepOverflow (upd : Upd) (A : Alloc) (w : CW) (length : Int) (maxchar : Nat) :
    CW × Py Unit :=
  if length > ssizeMax - w.pos then (w, .error (.overflowError "string is too large"))
  else prepareInternalB upd A w length maxchar

/-- Ignores `min_length` (:188-189, 201-202). -/
def prepNoMin (upd : Upd) (A : Alloc) (w : CW) (length : Int) (maxchar : Nat) : CW × Py Unit :=
  let r := prepareInternalB upd A { w with minLength := 0 } length maxchar
  ({ r.1 with minLength := w.minLength }, r.2)

theorem prepare_wrap_rejected :
    ¬ CorePrepare { Bodies.real with prepareInternal := prepWrap }.link :=
  not_prepare noFail [] (2 ^ 63) 0 (by decide +kernel) (by decide) (by decide +kernel)

theorem prepare_overflow_rejected :
    ¬ CorePrepare { Bodies.real with prepareInternal := prepOverflow }.link :=
  not_prepare noFail [] (2 ^ 63) 0 (by decide +kernel) (by decide) (by decide +kernel)

theorem prepare_factor2_rejected :
    ¬ CorePrepare { Bodies.real with prepareInternal := prepVar 2 true true }.link :=
  not_prepare noFail [.setOverallocate true] 4 0 (by decide +kernel) (by decide)
    (by decide +kernel)

theorem prepare_noReadonlyCheck_rejected :
    ¬ CorePrepare { Bodies.real with prepareInternal := prepVar 4 false true }.link :=
  not_prepare noFail [.str [97, 98]] 1 0 (by decide +kernel) (by decide) (by decide +kernel)

theorem prepare_noCopy_rejected :
    ¬ CorePrepare { Bodies.real with prepareInternal := prepVar 4 true false }.link :=
  not_prepare noFail [.char 97] 1 0x100 (by decide +kernel) (by decide) (by decide +kernel)

theorem prepare_noMin_rejected :
    ¬ CorePrepare { Bodies.real with prepareInternal := prepNoMin }.link :=
  not_prepare noFail [.setMinLength 10] 1 0 (by decide +kernel) (by decide) (by decide +kernel)

/-! ## `_PyUnicodeWriter_PrepareKindInternal` -/

def pkVar (a b c : Nat) (pi : PrepI) (A : Alloc) (w : CW) (kind : Nat) : CW × Py Unit :=
  match kind with
  | 1 => pi A w 0 a
  | 2 => pi A w 0 b
  | 4 => pi A w 0 c
  | _ => (w, .error ub)

theorem prepareKind_1_rejected :
    ¬ CorePrepareKind { Bodies.real with prepareKindInternal := pkVar 0x7f 0xffff maxUnicode }.link :=
  not_pk noFail [.char 97] 1 (by decide +kernel) (by decide) (by decide +kernel)

theorem prepareKind_2_rejected :
    ¬ CorePrepareKind { Bodies.real with prepareKindInternal := pkVar 0xff 0xff maxUnicode }.link :=
  not_pk noFail [.char 97] 2 (by decide +kernel) (by decide) (by decide +kernel)

theorem prepareKind_4_rejected :
    ¬ CorePrepareKind { Bodies.real with prepareKindInternal := pkVar 0xff 0xffff 0xffff }.link :=
  not_pk noFail [.char 97] 4 (by decide +kernel) (by decide) (by decide +kernel)

/-! ## `_PyUnicodeWriter_WriteStr` -/

/-- `writeStrB` with the `buffer == NULL` and `!overallocate` checks of :292, the advance of `pos`,
and the `maxchar` of :290 as parameters. -/
def wsVar (nullCheck overCheck advance : Bool) (mc : Option Nat) (upd : Upd) (pi : PrepI)
    (A : Alloc) (w : CW) (str : Str) : CW × Py Unit :=
  let len : Int := str.length
  if len = 0 then (w, .ok ()) else
  let maxchar := mc.getD (strMaxv str)
  let wr := fun (w : CW) =>
    let r := put w str
    if advance then r else ({ r.1 with pos := w.pos }, r.2)
  if maxchar > w.maxchar ∨ len > w.size - w.pos then
    if (!nullCheck || w.buffer.isNone) && (!overCheck || !w.overallocate) then
      let w := upd { w with readonly := true, buffer := some ⟨str, maxchar, .arg⟩ }
      ({ w with pos := w.pos + len }, .ok ())
    else
      match pi A w len maxchar with
      | (w, .error e) => (w, .error e)
      | (w, .ok ()) => wr w
  else wr w

theorem writeStr_noNullCheck_rejected :
    ¬ CoreSim { Bodies.real with writeStr := wsVar false true true none }.link :=
  not_sim noFail .init [.char 97, .str [98, 99]] _ rfl (by decide +kernel) rfl (by decide +kernel)

theorem writeStr_noOverCheck_rejected :
    ¬ CoreShare { Bodies.real with writeStr := wsVar true false true none }.link :=
  not_share noFail [.setOverallocate true] [97] (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem writeStr_noAdvance_rejected :
    ¬ CoreSim { Bodies.real with writeStr := wsVar true true false none }.link :=
  not_sim noFail .init [.char 97, .str [98]] _ rfl (by decide +kernel) rfl (by decide +kernel)

theorem writeStr_maxchar127_rejected :
    ¬ CoreSim { Bodies.real with writeStr := wsVar true true true (some 127) }.link :=
  not_sim noFail .init [.char 97, .str [233]] _ rfl (by decide +kernel) rfl (by decide +kernel)

/-! ## `_PyUnicodeWriter_WriteASCIIString` -/

/-- `writeASCIIB` with the `strlen` of :418-419, the `maxchar` 127 of :441 and the advance of
:437 as parameters. -/
def asciiVar (strlen : Bool) (mc : Nat) (advance : Bool) (upd : Upd) (pi : PrepI) (A : Alloc)
    (w : CW) (ascii : Bytes) (len : Int) : CW × Py Unit :=
  let len := if !strlen && len = -1 then 0 else len
  let bytes := if len = -1 then ascii.takeWhile (· != 0) else ascii.take len.toNat
  let len : Int := if len = -1 then bytes.length else len
  if len = 0 then (w, .ok ()) else
  if w.buffer.isNone && !w.overallocate then
    match fromASCII A bytes with
    | .error e => (w, .error e)
    | .ok str =>
      let w := upd { w with readonly := true, buffer := some str }
      ({ w with pos := if advance then w.pos + len else w.pos }, .ok ())
  else
    match prepareM pi A w len mc with
    | (w, .error e) => (w, .error e)
    | (w, .ok ()) =>
      if w.kind = 1 ∨ w.kind = 2 ∨ w.kind = 4 then put w bytes else (w, .error ub)

theorem writeASCII_strlen_rejected :
    ¬ CoreSim { Bodies.real with writeASCII := asciiVar false 127 true }.link :=
  not_sim noFail .init [.ascii [97, 98, 0] (-1)] _ rfl (by decide +kernel) rfl (by decide +kernel)

theorem writeASCII_maxchar255_rejected :
    ¬ CoreSim { Bodies.real with writeASCII := asciiVar true 255 true }.link :=
  not_sim noFail .init [.setOverallocate true, .ascii [97, 98] 2] _ rfl (by decide +kernel) rfl
    (by decide +kernel)

theorem writeASCII_noAdvance_rejected :
    ¬ CoreSim { Bodies.real with writeASCII := asciiVar true 127 false }.link :=
  not_sim noFail .init [.ascii [97, 98] 2] _ rfl (by decide +kernel) rfl (by decide +kernel)

/-! ## `_PyUnicodeWriter_WriteLatin1String` -/

def latin1Var (mc : Bytes → Nat) (short : Bool) (pi : PrepI) (A : Alloc) (w : CW) (str : Bytes)
    (len : Nat) : CW × Py Unit :=
  if len = 0 then (w, .ok ()) else
  let bytes := str.take (if short then len - 1 else len)
  match prepareM pi A w len (mc bytes) with
  | (w, .error e) => (w, .error e)
  | (w, .ok ()) =>
    if w.kind = 1 ∨ w.kind = 2 ∨ w.kind = 4 then put w bytes else (w, .error ub)

theorem writeLatin1_127_rejected :
    ¬ CoreSim { Bodies.real with writeLatin1 := latin1Var (fun _ => 127) false }.link :=
  not_sim noFail .init [.latin1 [200] 1] _ rfl (by decide +kernel) rfl (by decide +kernel)

theorem writeLatin1_255_rejected :
    ¬ CoreSim { Bodies.real with writeLatin1 := latin1Var (fun _ => 255) false }.link :=
  not_sim noFail .init [.latin1 [97, 98] 2] _ rfl (by decide +kernel) rfl (by decide +kernel)

theorem writeLatin1_short_rejected :
    ¬ CoreSim { Bodies.real with writeLatin1 := latin1Var ucs1FindMax true }.link :=
  not_sim noFail .init [.latin1 [97, 98] 2] _ rfl (by decide +kernel) rfl (by decide +kernel)

/-! ## `_PyUnicodeWriter_Finish` -/

/-- `finish` with the resize of :604-612, the `_PyUnicode_Result` of :615, and a narrowing
of the kind to what the text needs as parameters. `finVar true true false` is the source. -/
def finVar (resize result narrow : Bool) (A : Alloc) (w : CW) : CW × Py SObj :=
  let res := fun (u : SObj) =>
    let u := if result then unicodeResult u else u
    if narrow then { u with maxv := limitOf (maxCharOf u.chars) } else u
  if w.pos = 0 then ({ w with buffer := none }, .ok emptyObj) else
  match w.buffer with
  | none => (w, .error ub)
  | some str =>
    let w := { w with buffer := none }
    if w.readonly then (w, .ok str)
    else if resize && (str.chars.length : Int) ≠ w.pos then
      match resizeCompact A str w.pos with
      | .error e => (w, .error e)
      | .ok str2 => (w, .ok (res str2))
    else (w, .ok (res str))

theorem finish_noResize_rejected :
    ¬ CoreSim { Bodies.real with finish := finVar false true false }.link :=
  not_sim noFail .init [.setOverallocate true, .str [97, 98, 99, 100]] _ rfl (by decide +kernel)
    rfl (by decide +kernel)

theorem finish_noResult_rejected :
    ¬ CoreSim { Bodies.real with finish := finVar true false false }.link :=
  not_sim noFail .init [.prepare 1 255, .char 97] _ rfl (by decide +kernel) rfl (by decide +kernel)

theorem finish_narrow_rejected :
    ¬ CoreSim { Bodies.real with finish := finVar true true true }.link :=
  not_sim noFail .init [.prepare 2 0xffff, .char 97, .char 98] _ rfl (by decide +kernel) rfl
    (by decide +kernel)

/-! ## Bodies that raise `MemoryError` where nothing failed to allocate (`CoreSucceed`) -/

theorem not_succeed_step {F : Fns} (ops : List CwOp) (op : CwOp)
    (h2 : ∀ o ∈ ops, o.ok = true) (hv : op.ok = true)
    (hs : Small (F.run noFail F.init ops).1 (opLen op))
    (h : okP (F.step noFail (F.run noFail F.init ops).1 op).2 = false) : ¬ CoreSucceed F :=
  fun hc => by
    have := hc.2.2.2.1 _ op ⟨.init, ops, F.init, rfl, h2, rfl, rfl⟩ hv hs
    rw [h] at this; cases this

def prepNoMem (_ : Upd) (_ : Alloc) (w : CW) (_ : Int) (_ : Nat) : CW × Py Unit := (w, .error noMem)

def pkNoMem (_ : PrepI) (_ : Alloc) (w : CW) (_ : Nat) : CW × Py Unit := (w, .error noMem)

/-- Keeps the readonly path of :292-299 and raises `MemoryError` everywhere else. -/
def wsNoMem (upd : Upd) (pi : PrepI) (A : Alloc) (w : CW) (str : Str) : CW × Py Unit :=
  if w.buffer.isNone && !w.overallocate then writeStrB upd pi A w str else (w, .error noMem)

def asciiNoMem (_ : Upd) (_ : PrepI) (_ : Alloc) (w : CW) (_ : Bytes) (_ : Int) : CW × Py Unit :=
  (w, .error noMem)

def latin1NoMem (_ : PrepI) (_ : Alloc) (w : CW) (_ : Bytes) (_ : Nat) : CW × Py Unit :=
  (w, .error noMem)

/-- Keeps the readonly path of :599-602 and raises `MemoryError` everywhere else. -/
def finNoMem (A : Alloc) (w : CW) : CW × Py SObj :=
  if w.readonly then finish A w else ({ w with buffer := none }, .error noMem)

def createNoMem (_ : CW) (_ : PrepI) (_ : Alloc) (length : Int) : Py CW :=
  if length < 0 then .error (.valueError "length must be positive") else .error noMem

theorem prepare_noMem_rejected :
    ¬ CoreSucceed { Bodies.real with prepareInternal := prepNoMem }.link :=
  fun hc => by
    have := hc.2.1 _ 1 0 ⟨.init, [], _, rfl, by decide, rfl, rfl⟩ (by decide) (by decide)
    revert this; decide +kernel

theorem prepareKind_noMem_rejected :
    ¬ CoreSucceed { Bodies.real with prepareKindInternal := pkNoMem }.link :=
  fun hc => by
    have := hc.2.2.1 _ 2 ⟨.init, [.char 97], _, rfl, by decide +kernel, rfl, rfl⟩ (by decide)
      (by decide +kernel)
    revert this; decide +kernel

theorem writeStr_noMem_rejected :
    ¬ CoreSucceed { Bodies.real with writeStr := wsNoMem }.link :=
  not_succeed_step [.char 97] (.str [98]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem writeASCII_noMem_rejected :
    ¬ CoreSucceed { Bodies.real with writeASCII := asciiNoMem }.link :=
  not_succeed_step [] (.ascii [97, 98] 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem writeLatin1_noMem_rejected :
    ¬ CoreSucceed { Bodies.real with writeLatin1 := latin1NoMem }.link :=
  not_succeed_step [] (.latin1 [97] 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem finish_noMem_rejected :
    ¬ CoreSucceed { Bodies.real with finish := finNoMem }.link :=
  fun hc => by
    have := hc.2.2.2.2 _ ⟨.init, [.char 97], _, rfl, by decide +kernel, rfl, rfl⟩ (by decide +kernel)
    revert this; decide +kernel

theorem create_noMem_rejected :
    ¬ CoreSucceed { Bodies.real with create := createNoMem }.link :=
  fun hc => by
    have := hc.1 1 (by decide) (by decide)
    revert this; decide +kernel

/-! ## `_PyUnicodeWriter_Init`'s fields and `_PyUnicodeWriter_Update`'s kind 0 -/

/-- `memset` that leaves the buffer pointing at the empty singleton. -/
theorem init_emptyBuffer_rejected :
    ¬ CoreInit { Bodies.real with init := { WCore.init with buffer := some emptyObj } }.link :=
  fun hc => absurd hc.1 (by decide +kernel)

/-- A kind of 1 at the start, so `PrepareKind(1)` would not call the internal function. -/
theorem init_kind1_rejected :
    ¬ CoreInit { Bodies.real with init := { WCore.init with kind := 1 } }.link :=
  fun hc => absurd hc.1 (by decide +kernel)

/-- The readonly branch of `_PyUnicodeWriter_Update` without :78, `kind = 0`. -/
def updROKind : Upd := fun w =>
  match w.buffer with
  | none => w
  | some b =>
    let w := { w with maxchar := b.maxv }
    if !w.readonly then { w with kind := kindOf b.maxv, size := b.chars.length }
    else { w with kind := kindOf b.maxv, size := 0 }

/-- A writer sharing `"ab"` lets `PrepareKind(1)` through without copying: a write would go into
the caller's str. -/
theorem update_roKind_rejected : ¬ CoreShare { Bodies.real with update := updROKind }.link :=
  not_share noFail [] [97, 98] (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

/-! ## `_PyUnicodeWriter_InitWithBuffer` through `PyUnicode_DecodeASCII` -/

/-- `readonly = 1`: `Update` gives kind 0 and size 0, so the decoder's direct write is not allowed. -/
def iwbRO (upd : Upd) (b : SObj) : CW :=
  let w := upd { buffer := some b, readonly := true }
  { w with minLength := w.size }

/-- Without `_PyUnicodeWriter_Update` (:153): kind 0, no size. -/
def iwbNoUpdate (_ : Upd) (b : SObj) : CW := { buffer := some b }

/-- Size 0 and no `min_length` (:154): the widening `PrepareKind` allocates too little. -/
def iwbSize0NoMin (upd : Upd) (b : SObj) : CW :=
  let w := upd { buffer := some b }
  { w with size := 0 }

theorem initBuffer_decode_readonly_rejected :
    ¬ CoreDecodeAscii { Bodies.real with initWithBuffer := iwbRO }.link :=
  fun hc => absurd (hc.1 noFail [0x80, 65] "ignore" (by decide) (by decide) (by decide))
    (by decide +kernel)

theorem initBuffer_decode_noUpdate_rejected :
    ¬ CoreDecodeAscii { Bodies.real with initWithBuffer := iwbNoUpdate }.link :=
  fun hc => absurd (hc.1 noFail [0x80, 65] "ignore" (by decide) (by decide) (by decide))
    (by decide +kernel)

theorem initBuffer_decode_size0_rejected :
    ¬ CoreDecodeAscii { Bodies.real with initWithBuffer := iwbSize0NoMin }.link :=
  fun hc => absurd (hc.1 noFail [0x80, 0x80] "replace" (by decide) (by decide) (by decide))
    (by decide +kernel)

end PyLean.UnicodeObj.WCore.Wrong
