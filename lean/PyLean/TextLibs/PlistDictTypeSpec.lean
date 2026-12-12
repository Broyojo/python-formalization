import PyLean.TextLibs.PlistFileIO
import PyLean.TextLibs.PlistDictType

/-! `_BinaryPlistParser.__init__` (:483-485), its two fields, and where `load` and
`_read_object` read them: `self._dict_type` (:633) and `self._aware_datime` (:591). -/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

/-- `parse`'s handling of an exception `e` that reached it, with frames left: `InvalidFileException()`
for the classes of :508-509. -/
def parseExc {α : Type} (e : PyExc) : Py α :=
  if parseCatches e then .error invalidFile else .error e

/-- An exception `e` raised inside a dict's `try` (:635-639): a `TypeError` becomes
`InvalidFileException()`. -/
def inDictTry (e : PyExc) : PyExc := if isInst e "TypeError" then invalidFile else e

/-- One pair of the dict loop as a step of a fold, :636-637: read the value, read the key, then
`result[key] = value` on the object with handle `h`. -/
def dictStepG {σ : Type} (D : DictType σ) (r : Nat) (rd : Nat → GState σ → Py (GState σ)) (h : Nat)
    (st : GState σ) (ko : Nat × Nat) : Py (GState σ) := do
  let st ← rd ko.2 st
  let st ← rd ko.1 st
  let w ← D.setitem st.w r h st.objs ko.1 ko.2
  pure { st with w := w }

theorem dictLoopG_fold {σ : Type} (D : DictType σ) (r : Nat) (rd : Nat → GState σ → Py (GState σ))
    (h : Nat) : ∀ (ps : List (Nat × Nat)) (st : GState σ),
      dictLoopG D r rd h ps st = ps.foldlM (dictStepG D r rd h) st
  | [], st => rfl
  | (k, o) :: ps, st => by
    simp only [dictLoopG, List.foldlM_cons, dictStepG, bind, Except.bind]
    cases rd o st with
    | error e => rfl
    | ok st1 =>
      simp only
      cases rd k st1 with
      | error e => rfl
      | ok st2 =>
        simp only
        cases D.setitem st2.w r h st2.objs k o with
        | error e => rfl
        | ok w => exact dictLoopG_fold D r rd h ps _

/-- The bytes `dumps({'a': {}}, fmt=FMT_BINARY)` writes (checked on 3.15.2): `bplist00`, the dict
`0xD1` with key ref 1 and value ref 2 at offset 8, the string `'a'` (`0x51 0x61`) at 11, the empty
dict `0xD0` at 13, the offset table `[8, 11, 13]` at 14, and the trailer (offset and ref size 1,
three objects, top object 0, table at 14). -/
def nestedDictPlist : List Nat :=
  [98, 112, 108, 105, 115, 116, 48, 48, 0xD1, 1, 2, 0x51, 97, 0xD0, 8, 11, 13,
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14]

/-- The bytes `dumps(d, fmt=FMT_BINARY)` writes for one `datetime` whose 8-byte double is `b`:
`bplist00`, the `0x33` token and `b` at offset 8, the offset table `[8]` at 17, and the trailer
(offset and ref size 1, one object, top object 0, table at 17). -/
def oneDatePlist (b : List Nat) : List Nat :=
  [98, 112, 108, 105, 115, 116, 48, 48, 0x33] ++ b ++ [8, 0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17]

/-- `load(BytesIO(buf), fmt=FMT_BINARY, dict_type=d, aware_datetime=a)` with the binary parser of
`PlistDictType.lean`: the parser `parse` gets is rebuilt from the two fields `load` passes it, and
`dict_type`'s world starts at `w0`. `xml` is any XML parser. -/
def loadBinG {σ : Type} (xml : Nat → List Nat → Py (ResG σ)) (w0 : σ) :
    Bool → Nat → DictType σ → Bool → FP → Py (ResG σ) :=
  fun P q d a f => if P then xml q f.buf else parseG ⟨d, a⟩ q f.buf w0

/-- `_BinaryPlistParser(dict_type, aware_datetime)` (:483-485) and the two fields it stores:
1. a Python call, so `RecursionError` without a frame; otherwise `_dict_type` is `dict_type`, for
   any object, and `_aware_datime` is `aware_datetime`, `False` when left out;
2. `load(fp, fmt=FMT_BINARY, dict_type=d, aware_datetime=a)` on any file makes the parser through
   that `__init__` and calls `parse(fp)` with the two fields it stored (:912-913):
   `RecursionError` below two frames, else `parse` with `r - 1` frames, `d` and `a`;
3. `_read_object` reads every nested object (the recursive call) with the same `_dict_type`;
4. a dict token (`0xD0 + L`, for any behaviour of the recursive call `rd`) calls the stored
   `dict_type` exactly once, after reading the two ref lists and before reading any element,
   stores what it returned in the token's slot, then for each (key ref, value ref) pair in order
   reads the value, then the key, then calls `result[key] = value` on that same object with the
   two slots; a `TypeError` of the loop becomes `InvalidFileException()`, and an exception of
   `dict_type()` itself propagates unchanged;
5. for every `dict_type` (any behaviour, any world `w0`): `load` of the 49 bytes
   `dumps({'a': {}}, fmt=FMT_BINARY)` with `r + 7` frames calls `dict_type()` for the outer dict
   (`r + 4` frames left), then for the inner dict (`r + 3`), then `outer['a'] = inner` once
   (`r + 4`), and returns `[outer, 'a', inner]` with the outer object at the root; an exception of
   the first `dict_type()` reaches `parse` unchanged, one of the second or of `__setitem__`
   passes the outer dict's `try` first;
6. `_aware_datime` is what `_read_object` reads for a date (:591), whatever `dict_type` is: on a
   `BytesIO` holding a binary plist whose one object is the `0x33` token with any 8 bytes `b`
   that convert to a `datetime` (`us` microseconds from 2001-01-01), `load` returns that datetime
   with `tzinfo=UTC` exactly when `aware_datetime` is true, `dict_type` never called. -/
def BinParserInitSpec : Prop :=
  (∀ {D : Type} (r : Nat) (d : D) (aware : Option Bool),
    binParserInitR r d aware =
      if r = 0 then .error recErr else .ok ⟨d, match aware with | none => false | some a => a⟩) ∧
  (∀ {σ α D : Type} (F : RFile σ) (parse : Bool → Nat → D → Bool → σ → Py α) (r : Nat) (s : σ)
      (d : D) (aware : Bool),
    loadF F parse r s .binary d aware =
      if r < 2 then .error recErr else parse false (r - 1) d aware s) ∧
  (∀ {σ : Type} (D : DictType σ) (cfg : PCfg) (r ref : Nat) (st : GState σ),
    readObjG D cfg (r + 1) ref st =
      match st.objs[ref]? with
      | none => .error (.indexError "list index out of range")
      | some (some _) => .ok st
      | some none => do
        let fp ← st.fp.seek (cfg.offsets.getD ref 0)
        match fp.read 1 with
        | ([], _) => .error (.indexError "index out of range")
        | (token :: _, fp) => readTokenG D cfg r (readObjG D cfg r) ref st token fp) ∧
  (∀ {σ : Type} (D : DictType σ) (cfg : PCfg) (r : Nat) (rd : Nat → GState σ → Py (GState σ))
      (ref : Nat) (st : GState σ) (B : List Nat) (p L : Nat),
    L < 16 →
    readTokenG D cfg r rd ref st (0xD0 + L) ⟨B, p⟩ = do
      let (s, fp) ← getSizeR r ⟨B, p⟩ L
      let (keyRefs, fp) ← readRefsR r cfg fp s
      let (objRefs, fp) ← readRefsR r cfg fp s
      let (h, w) ← D.new st.w r
      match (keyRefs.zip objRefs).foldlM (dictStepG D r rd h)
          (⟨fp, st.objs.set ref (some (.map h)), w⟩ : GState σ) with
      | .ok st => .ok st
      | .error e => if isInst e "TypeError" then raiseInvalid r else .error e) ∧
  (∀ {σ : Type} (D : DictType σ) (w0 : σ) (xml : Nat → List Nat → Py (ResG σ)) (aware : Bool)
      (r : Nat),
    loadF bytesIOR (loadBinG xml w0) (r + 7) ⟨nestedDictPlist, 0⟩ .binary D aware =
      match D.new w0 (r + 4) with
      | .error e => parseExc e
      | .ok (h1, w1) =>
        match D.new w1 (r + 3) with
        | .error e => parseExc (inDictTry e)
        | .ok (h2, w2) =>
          match D.setitem w2 (r + 4) h1 [some (.map h1), some (.obj (.str [97])), some (.map h2)] 1 2 with
          | .error e => parseExc (inDictTry e)
          | .ok w3 => .ok ⟨[some (.map h1), some (.obj (.str [97])), some (.map h2)], 0, w3⟩) ∧
  (∀ {σ : Type} (D : DictType σ) (w0 : σ) (xml : Nat → List Nat → Py (ResG σ))
      (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (us : Int) (r : Nat) (aware : Bool),
    (deltaFromSeconds (Binary64.F64.ofBits (beVal [b0, b1, b2, b3, b4, b5, b6, b7])) >>= epochPlus)
      = .ok us →
    loadF bytesIOR (loadBinG xml w0) (r + 8) ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 0⟩
        .binary D aware =
      .ok ⟨[some (.obj (.date us aware))], 0, w0⟩)

/-- `load(fp, fmt=FMT_BINARY, dict_type=d, aware_datetime=aware)`: the parser's `__init__`, then
its `parse` with the fields it stored. -/
theorem loadF_binary {σ α D : Type} (F : RFile σ) (parse : Bool → Nat → D → Bool → σ → Py α)
    (r : Nat) (s : σ) (d : D) (aware : Bool) :
    loadF F parse r s .binary d aware =
      if r < 2 then .error recErr else parse false (r - 1) d aware s := by
  rcases r with _ | _ | r <;> rfl

theorem readObjG_succ {σ : Type} (D : DictType σ) (cfg : PCfg) (r ref : Nat) (st : GState σ) :
    readObjG D cfg (r + 1) ref st =
      (match st.objs[ref]? with
      | none => .error (.indexError "list index out of range")
      | some (some _) => .ok st
      | some none => do
        let fp ← st.fp.seek (cfg.offsets.getD ref 0)
        match fp.read 1 with
        | ([], _) => .error (.indexError "index out of range")
        | (token :: _, fp) => readTokenG D cfg r (readObjG D cfg r) ref st token fp) := by
  cases h : st.objs[ref]? with
  | none => simp only [readObjG, h]
  | some o =>
    cases o with
    | some _ => simp only [readObjG, h]
    | none =>
      simp only [readObjG, h, bind, Except.bind]
      cases st.fp.seek (cfg.offsets.getD ref 0) with
      | error e => rfl
      | ok fp =>
        simp only
        cases fp.read 1 with
        | mk tb fp' => cases tb <;> rfl

theorem readTokenG_dict {σ : Type} (D : DictType σ) (cfg : PCfg) (r : Nat)
    (rd : Nat → GState σ → Py (GState σ)) (ref : Nat) (st : GState σ) (B : List Nat) (p L : Nat)
    (hL : L < 16) :
    readTokenG D cfg r rd ref st (0xD0 + L) ⟨B, p⟩ = (do
      let (s, fp) ← getSizeR r ⟨B, p⟩ L
      let (keyRefs, fp) ← readRefsR r cfg fp s
      let (objRefs, fp) ← readRefsR r cfg fp s
      let (h, w) ← D.new st.w r
      match (keyRefs.zip objRefs).foldlM (dictStepG D r rd h)
          (⟨fp, st.objs.set ref (some (.map h)), w⟩ : GState σ) with
      | .ok st => .ok st
      | .error e => if isInst e "TypeError" then raiseInvalid r  else .error e) := by
  obtain ⟨n1, n2⟩ := nib L hL 13 (by decide)
  have e : 16 * 13 + L = 0xD0 + L := by omega
  rw [e] at n1 n2
  have h1 : ¬ (0xD0 + L = 0) ∧ ¬ (0xD0 + L = 8) ∧ ¬ (0xD0 + L = 9) ∧ ¬ (0xD0 + L = 15) ∧
    ¬ (0xD0 + L = 0x22) ∧ ¬ (0xD0 + L = 0x23) ∧ ¬ (0xD0 + L = 0x33) := by omega
  simp only [readTokenG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0xD0 : Nat) = 0x10) by decide,
    show ¬ ((0xD0 : Nat) = 0x40) by decide, show ¬ ((0xD0 : Nat) = 0x50) by decide,
    show ¬ ((0xD0 : Nat) = 0x60) by decide, show ¬ ((0xD0 : Nat) = 0x80) by decide,
    show ¬ ((0xD0 : Nat) = 0xA0) by decide]
  simp only [bind, Except.bind]
  cases getSizeR r ⟨B, p⟩ L with
  | error e => rfl
  | ok sf =>
    simp only
    cases readRefsR r cfg sf.2 sf.1 with
    | error e => rfl
    | ok kf =>
      simp only
      cases readRefsR r cfg kf.2 sf.1 with
      | error e => rfl
      | ok of =>
        simp only
        cases D.new st.w r with
        | error e => rfl
        | ok hw =>
          simp only
          rw [catchTypeErrorG.eq_def, dictLoopG_fold]
          rfl

/-- `parse`'s `try` body on `oneDatePlist b`, for any `dict_type`: the trailer, the offset table
`[8]`, then `_read_object(0)` reads the `0x33` token and stores the date with the parser's field
`aware`; `dict_type` is not called. -/
theorem parseBodyG_oneDate {σ : Type} (D : DictType σ) (w : σ) (b0 b1 b2 b3 b4 b5 b6 b7 r : Nat)
    (aware : Bool) (us : Int)
    (h : (deltaFromSeconds (Binary64.F64.ofBits (beVal [b0, b1, b2, b3, b4, b5, b6, b7])) >>= epochPlus)
      = .ok us) :
    parseBodyG D (r + 6) aware (oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7]) w =
      .ok ⟨[some (.obj (.date us aware))], 0, w⟩ := by
  have htr : FP.read (FP.seekEnd ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 0⟩ 32) 32 =
      ([0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17],
        ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 50⟩) := rfl
  have hri : readIntsR (r + 6) ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 17⟩ 1 1 =
      .ok ([8], ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 18⟩) := rfl
  have htb : Trailer.ofBytes [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 17] = ⟨1, 1, 1, 0, 17⟩ := by decide
  have hs : FP.seek ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 50⟩ 17 =
      .ok ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 17⟩ := by
    simp [FP.seek]
  simp only [parseBodyG, htr, htb, hs, hri, bind, Except.bind]
  simp only [List.length_cons, List.length_nil, ne_eq, not_true_eq_false, ite_false]
  have hro : readObjG D ⟨[8], 1, aware⟩ (r + 6) 0
      ⟨⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 18⟩, List.replicate 1 none, w⟩ =
      (deltaFromSeconds (Binary64.F64.ofBits (beVal [b0, b1, b2, b3, b4, b5, b6, b7]))) >>= fun td =>
        epochPlus td >>= fun us =>
          (.ok ⟨⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 17⟩, [some (.obj (.date us aware))], w⟩ :
            Py (GState σ)) := rfl
  rw [hro, ← bind_assoc, h]
  rfl

/-- The three steps of `_read_object` on `nestedDictPlist` (positions: the outer dict's token at
8, its two refs at 9 and 10; `'a'` at 11; the inner dict at 13). -/
theorem readObjG_nested0 {σ : Type} (D : DictType σ) (aware : Bool) (w0 : σ) (r : Nat) :
    readObjG D ⟨[8, 11, 13], 1, aware⟩ (r + 5) 0 ⟨⟨nestedDictPlist, 17⟩, List.replicate 3 none, w0⟩ =
      Except.bind (D.new w0 (r + 4)) fun hw => catchTypeErrorG (r + 4)
        (dictLoopG D (r + 4) (readObjG D ⟨[8, 11, 13], 1, aware⟩ (r + 4)) hw.1 [(1, 2)]
          ⟨⟨nestedDictPlist, 11⟩, [some (.map hw.1), none, none], hw.2⟩) := rfl

theorem readObjG_nested2 {σ : Type} (D : DictType σ) (aware : Bool) (w1 : σ) (r h1 q : Nat) :
    readObjG D ⟨[8, 11, 13], 1, aware⟩ (r + 4) 2 ⟨⟨nestedDictPlist, q⟩, [some (.map h1), none, none], w1⟩ =
      Except.bind (D.new w1 (r + 3)) fun hw =>
        .ok ⟨⟨nestedDictPlist, 14⟩, [some (.map h1), none, some (.map hw.1)], hw.2⟩ := by
  show Except.bind (D.new w1 (r + 3)) _ = _
  cases D.new w1 (r + 3) <;> rfl

theorem readObjG_nested1 {σ : Type} (D : DictType σ) (aware : Bool) (w2 : σ) (r h1 h2 q : Nat) :
    readObjG D ⟨[8, 11, 13], 1, aware⟩ (r + 4) 1
      ⟨⟨nestedDictPlist, q⟩, [some (.map h1), none, some (.map h2)], w2⟩ =
      .ok ⟨⟨nestedDictPlist, 13⟩, [some (.map h1), some (.obj (.str [97])), some (.map h2)], w2⟩ := rfl

theorem loadF_nested {σ : Type} (D : DictType σ) (w0 : σ) (xml : Nat → List Nat → Py (ResG σ))
    (aware : Bool) (r : Nat) :
    loadF bytesIOR (loadBinG xml w0) (r + 7) ⟨nestedDictPlist, 0⟩ .binary D aware =
      (match D.new w0 (r + 4) with
      | .error e => parseExc e
      | .ok (h1, w1) =>
        match D.new w1 (r + 3) with
        | .error e => parseExc (inDictTry e)
        | .ok (h2, w2) =>
          match D.setitem w2 (r + 4) h1 [some (.map h1), some (.obj (.str [97])), some (.map h2)] 1 2 with
          | .error e => parseExc (inDictTry e)
          | .ok w3 => .ok ⟨[some (.map h1), some (.obj (.str [97])), some (.map h2)], 0, w3⟩ : Py (ResG σ)) := by
  rw [loadF_binary, ite_eq_right_of_eq_false _ _ (by simp), show r + 7 - 1 = (r + 5) + 1 by omega]
  have hb : parseBodyG D (r + 5) aware nestedDictPlist w0 =
      Except.bind (readObjG D ⟨[8, 11, 13], 1, aware⟩ (r + 5) 0
        ⟨⟨nestedDictPlist, 17⟩, List.replicate 3 none, w0⟩) fun st => .ok ⟨st.objs, 0, st.w⟩ := rfl
  show (match parseBodyG D (r + 5) aware nestedDictPlist w0 with
    | .ok v => (.ok v : Py (ResG σ))
    | .error e => if parseCatches e then raiseInvalid (r + 5) else .error e) = _
  rw [hb, readObjG_nested0]
  cases hn1 : D.new w0 (r + 4) with
  | error e => simp only [Except.bind, parseExc, raiseInvalid, call]
  | ok hw1 =>
    obtain ⟨h1, w1⟩ := hw1
    simp only [Except.bind, dictLoopG, readObjG_nested2]
    cases hn2 : D.new w1 (r + 3) with
    | error e =>
      have hinv : parseCatches invalidFile = true := rfl
      simp only [catchTypeErrorG, parseExc, inDictTry, raiseInvalid, call, bind, Except.bind]
      by_cases ht : isInst e "TypeError" = true
      · simp only [ht, ↓reduceIte, hinv]
      · simp only [ht]
        cases parseCatches e <;> rfl
    | ok hw2 =>
      obtain ⟨h2, w2⟩ := hw2
      cases hs : D.setitem w2 (r + 4) h1 [some (.map h1), some (.obj (.str [97])), some (.map h2)] 1 2 with
      | error e =>
        have hinv : parseCatches invalidFile = true := rfl
        simp only [catchTypeErrorG, parseExc, inDictTry, raiseInvalid, call, bind, Except.bind,
          readObjG_nested1, hs]
        by_cases ht : isInst e "TypeError" = true
        · simp only [ht, ↓reduceIte, hinv]
        · simp only [ht]
          cases parseCatches e <;> rfl
      | ok w3 =>
        simp only [catchTypeErrorG, bind, Except.bind, readObjG_nested1, hs]

theorem binParserInitSpec_proven : BinParserInitSpec := by
  refine ⟨fun r d aware => ?_, fun F parse r s d aware => loadF_binary F parse r s d aware,
    fun D cfg r ref st => readObjG_succ D cfg r ref st,
    fun D cfg r rd ref st B p L hL => readTokenG_dict D cfg r rd ref st B p L hL,
    fun D w0 xml aware r => loadF_nested D w0 xml aware r,
    fun D w0 xml b0 b1 b2 b3 b4 b5 b6 b7 us r aware h => ?_⟩
  · rcases r with _ | r <;> cases aware <;> rfl
  · rw [loadF_binary, ite_eq_right_of_eq_false _ _ (by simp), show r + 8 - 1 = (r + 6) + 1 by omega]
    simp only [loadBinG, Bool.false_eq_true, ↓reduceIte, parseG, call,
      parseBodyG_oneDate D w0 b0 b1 b2 b3 b4 b5 b6 b7 r aware us h]

end PyLean.TextLibs.Plist
