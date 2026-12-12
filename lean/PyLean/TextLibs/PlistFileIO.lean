import PyLean.TextLibs.PlistBinFileSpec
import PyLean.TextLibs.PlistDispatch

/-!
`load(fp, ...)` (:894-913) and `dump(value, fp, ...)` (:929-939) of `Lib/plistlib.py`, CPython
3.15.2, on any file object.

`load` calls `fp.read(32)` and `fp.seek(0)` (when `fmt is None`), then hands `fp` to the parser's
`parse(fp)`. A readable file is any state `σ` with `read(n)` and `seek(pos)` (`RFile`), each given
the frames left at the call and able to raise. Scope limit: `read` returns `bytes`. The parsers
are a parameter here (`P(...).parse(fp)` for the XML parser, `true`, or the binary one, `false`,
with the frames left at the call, the `aware_datetime` field the parser's `__init__` stored, and
the file in the state `load`
left it): they are modelled on a `BytesIO` in `PlistModel.lean` (`parseR`) and `PlistXmlRead.lean`.

`dump` makes the writer and calls `write(value)`; the writers' `fp.write`/`fp.tell` calls are
`PlistXmlWrite.lean` (an event list replayed on the file) and `PlistBinFile.lean`.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs

/-- A readable, seekable file: `read(n)` and `seek(pos)`, called with the frames left at the call. -/
structure RFile (σ : Type) where
  read : σ → Nat → Nat → Py (List Nat × σ)
  seek : σ → Nat → Int → Py σ

/-- `load(fp, fmt=fmt, dict_type=dict, aware_datetime=aware)`, :894-913, with `r` frames left,
on file state `s`; `parse P r a s` is `p.parse(fp)` for `p = P(...)` (`P` true for
`_PlistParser`), `a` the `aware_datetime` field `p` stored (for the binary parser, the
`_aware_datime` that `binParserInitR`, its `__init__`, set). -/
def loadF {σ α : Type} (F : RFile σ) (parse : Bool → Nat → Bool → σ → Py α) (r : Nat) (s : σ)
    (fmt : Fmt) (aware : Bool) : Py α :=
  call r fun r => do
    let (P, s) ← match fmt with
      | .none => do
        -- header = fp.read(32); fp.seek(0)
        let (header, s) ← F.read s r 32
        let s ← F.seek s r 0
        -- for info in _FORMATS.values(): if info['detect'](header): ... else: raise
        let isXml ← call r fun _ => .ok (isFmtXml header)
        if isXml then .ok (true, s)
        else
          let isBin ← call r fun _ => .ok (isFmtBinary header)
          if isBin then .ok (false, s) else raiseInvalid r
      -- _FORMATS[fmt]['parser']: hashing a PlistFormat runs Enum.__hash__
      | .xml => call r fun _ => .ok (true, s)
      | .binary => call r fun _ => .ok (false, s)
      | .other rp => .error (.keyError rp)
      | .badHash ty e => .error (frozendictKeyErr ty e)
    -- p = P(dict_type=dict_type, aware_datetime=aware_datetime): __init__ is one frame; the
    -- parser's stored aware field is what its parse reads
    let aw ← if P then do call r fun _ => .ok (); pure aware
      else do
        let p ← binParserInitR r (some aware)
        pure p.awareDatime
    parse P r aw s

/-- The XML writer's run in `dump`: `_PlistWriter(fp, sort_keys=..., skipkeys=...,
aware_datetime=...)` (defaults `indent_level=0`, `indent=b"\t"`, `writeHeader=1`, :344-346), then
`writer.write(value)`, each with `r` frames left. -/
def xmlDumpT (cfg : WCfg) (H : WHeap) (r root : Nat) : TW Unit := do
  plistWriterInitT r true 0 (.bytes [9])
  plistWriteT cfg H true r root

/-- `dump(value, fp, fmt=fmt, sort_keys=..., skipkeys=..., aware_datetime=...)`, :929-939, with
`r` frames left, on file state `s`: the file's final state. -/
def dumpF {σ : Type} (F : WFile σ) (r : Nat) (H : WHeap) (root : Nat) (fmt : Fmt) (cfg : WCfg)
    (s : σ) : Py σ :=
  call r fun r => do
    -- if fmt not in _FORMATS: hashing a PlistFormat runs Enum.__hash__
    match fmt with
    | .xml | .binary => call r fun _ => .ok ()
    | .none => .error (.valueError "Unsupported format: None")
    | .other rp => .error (.valueError s!"Unsupported format: {rp}")
    | .badHash ty e => .error (frozendictKeyErr ty e)
    -- writer = _FORMATS[fmt]["writer"](fp, ...): Enum.__hash__ again, then the writer's __init__
    call r fun _ => .ok ()
    if fmt = .binary then
      let w ← binWriterInitR r s cfg.sortKeys cfg.skipkeys (some cfg.awareDatetime)
      binaryWriteF F r H (w.cfg cfg.localToUtc) root w.fp
    else
      let t := xmlDumpT cfg H r root ⟨0, [], .str []⟩
      match replay F.write s t.1 t.2 with
      | (s', .ok _) => .ok s'
      | (_, .error e) => .error e

/-! ## `load` -/

/-- `load(fp, fmt=fmt, aware_datetime=aware)` (:894-913) with `r` frames, on any file in state
`s`. With `fmt=None`: `fp.read(32)` is called first, then `fp.seek(0)` on the state the read
left (each one's exception propagates); the header picks the XML parser when `_is_fmt_xml`
holds, else the binary one when `_is_fmt_binary` holds, else `InvalidFileException()`; the parser
gets the file in the state `seek(0)` left. With `FMT_XML`/`FMT_BINARY` the file is not touched
before `parse`. Any other hashable `fmt` is `KeyError(fmt)`, an unhashable one the frozendict's
`TypeError` (or its hash's other exception), both before touching the file. -/
def LoadCallsSpec : Prop :=
  ∀ {σ α : Type} (F : RFile σ) (parse : Bool → Nat → Bool → σ → Py α) (r : Nat) (s : σ)
    (fmt : Fmt) (aware : Bool),
    loadF F parse r s fmt aware =
      match fmt with
      | .none =>
        match r with
        | 0 => .error recErr
        | q + 1 =>
          match F.read s q 32 with
          | .error e => .error e
          | .ok (header, s1) =>
            match F.seek s1 q 0 with
            | .error e => .error e
            | .ok s2 =>
              if q = 0 then .error recErr
              else if isFmtXml header then parse true q aware s2
              else if isFmtBinary header then parse false q aware s2
              else .error (.named "InvalidFileException" "Invalid file")
      | .xml => if r < 2 then .error recErr else parse true (r - 1) aware s
      | .binary => if r < 2 then .error recErr else parse false (r - 1) aware s
      | .other rp => if r = 0 then .error recErr else .error (.keyError rp)
      | .badHash ty e =>
        if r = 0 then .error recErr
        else .error (if e.className = "TypeError"
          then .typeError s!"cannot use '{ty}' as a frozendict key ({e.message})" else e)

theorem loadCallsSpec_proven : LoadCallsSpec := by
  intro σ α F parse r s fmt aware
  rcases r with _ | _ | r
  · cases fmt <;> rfl
  · cases fmt with
    | none =>
      simp only [loadF, call, bind, Except.bind]
      cases F.read s 0 32 with
      | error e => rfl
      | ok hs =>
        obtain ⟨h, s1⟩ := hs
        simp only
        cases F.seek s1 0 0 <;> rfl
    | _ => rfl
  · cases fmt with
    | none =>
      simp only [loadF, call, bind, Except.bind]
      cases F.read s (r + 1) 32 with
      | error e => rfl
      | ok hs =>
        obtain ⟨h, s1⟩ := hs
        simp only
        cases F.seek s1 (r + 1) 0 with
        | error e => rfl
        | ok s2 =>
          simp only [show r + 1 ≠ 0 by omega, if_false]
          cases isFmtXml h <;> cases isFmtBinary h <;> rfl
    | _ => rfl

/-- `BytesIO(buf)` at position `p`: `read(n)` and `seek(pos)` of `PlistModel.lean`. -/
def bytesIOR : RFile FP where
  read f _ n := .ok (f.read n)
  seek f _ p := if p < 0 then .error (.valueError s!"negative seek value {p}") else f.seek p.toNat

/-- On a `BytesIO` at position 0 and the binary parser of `PlistModel.lean` (which seeks to the
trailer itself), `loadF` is the `loadR` the round-trip and totality theorems are about. -/
theorem loadF_bytesIO (xml : Nat → Bool → List Nat → Py Res) (r : Nat) (buf : List Nat)
    (fmt : Fmt) (aware : Bool) :
    loadF bytesIOR (fun P r a f => if P then xml r a f.buf else parseR r a f.buf) r ⟨buf, 0⟩ fmt aware =
      loadR xml r buf fmt aware := by
  rcases r with _ | _ | r
  · cases fmt <;> rfl
  · cases fmt <;> rfl
  · cases fmt with
    | none =>
      simp only [loadF, loadR, call, bind, Except.bind, bytesIOR]
      simp [FP.seek]
      cases isFmtXml (FP.read ⟨buf, 0⟩ 32).1 <;> cases isFmtBinary (FP.read ⟨buf, 0⟩ 32).1 <;> rfl
    | _ => rfl

/-! ## `dump` -/

/-- `_BinaryPlistWriter.write(value)` (:668-711) with `r + 2` frames on any file in state `s`:
`_flatten` (its exception propagates, before touching the file); `fp.write(b'bplist00')`; each
object of `_objlist` in order through `_write_object` (`writeAllF`, `WriteObjectCallsSpec`);
`_getrefnum(value)`; `fp.tell()`, whose value `t` is the table's offset; `fp.write` of the offsets
(each in `_count_to_size(t)` big-endian bytes; `struct.error` when one does not fit); `fp.write`
of the 32-byte trailer (`struct.error` when the object count, the top object or `t` does not fit
8 bytes). Each call's exception propagates and ends the run. -/
def BinaryWriteCallsSpec : Prop :=
  ∀ {σ : Type} (F : WFile σ) (r : Nat) (H : WHeap) (cfg : WCfg) (root : Nat) (s : σ),
    binaryWriteF F (r + 2) H cfg root s =
      match flattenR H cfg (r + 1) root WState.init with
      | .error e => .error e
      | .ok st =>
        let n := st.objlist.length
        let refSize := countToSize n
        match F.write s (r + 1) (.bytes [98, 112, 108, 105, 115, 116, 48, 48]) with
        | .error e => .error e
        | .ok s1 =>
          match writeAllF F (r + 1) H cfg refSize st st.objlist (List.replicate n 0) s1 with
          | .error e => .error e
          | .ok (offs, s2) =>
            match getrefnumR (r + 1) H st root with
            | .error e => .error e
            | .ok top =>
              match F.tell s2 (r + 1) with
              | .error e => .error e
              | .ok (t, s3) =>
                let osz := countToSize t
                if offs.any (fun x => decide (256 ^ osz ≤ x)) then
                  .error (.named "error" (packRangeMsg osz))
                else
                  match F.write s3 (r + 1) (.bytes (offs.flatMap fun x => beBytes x osz)) with
                  | .error e => .error e
                  | .ok s4 =>
                    if 2 ^ 64 ≤ n ∨ 2 ^ 64 ≤ top ∨ 2 ^ 64 ≤ t then
                      .error (.named "error" "'Q' format requires 0 <= number <= 18446744073709551615")
                    else
                      F.write s4 (r + 1) (.bytes ([0, 0, 0, 0, 0, 0, osz, refSize] ++
                        beBytes n 8 ++ beBytes top 8 ++ beBytes t 8))

/-- `writeAllF`, the loop of :695-696: `_write_object` on each object in order, the offsets and
file threaded through, the first exception ending it. -/
def WriteAllSpec : Prop :=
  ∀ {σ : Type} (F : WFile σ) (r : Nat) (H : WHeap) (cfg : WCfg) (refSize : Nat) (st : WState)
    (offs : List Nat) (s : σ),
    writeAllF F r H cfg refSize st [] offs s = .ok (offs, s) ∧
    ∀ c cs, writeAllF F r H cfg refSize st (c :: cs) offs s =
      match writeObjectF F r H cfg refSize st c offs s with
      | .error e => .error e
      | .ok (offs', s') => writeAllF F r H cfg refSize st cs offs' s'

theorem writeAllSpec_proven : WriteAllSpec := by
  intro σ F r H cfg refSize st offs s
  refine ⟨rfl, fun c cs => ?_⟩
  simp only [writeAllF, bind, Except.bind]
  cases writeObjectF F r H cfg refSize st c offs s <;> rfl

theorem packChecked_eq (size : Nat) (xs : List Nat) : packChecked size xs =
    if xs.any (fun x => decide (256 ^ size ≤ x)) then .error (structErr (packRangeMsg size))
    else .ok (xs.flatMap fun x => beBytes x size) := rfl

theorem binaryWriteCallsSpec_proven : BinaryWriteCallsSpec := by
  intro σ F r H cfg root s
  simp only [binaryWriteF, call, bind, Except.bind]
  cases flattenR H cfg (r + 1) root WState.init with
  | error e => rfl
  | ok st =>
    simp only [countToSizeR, call]
    rw [show bplistHeader = [98, 112, 108, 105, 115, 116, 48, 48] from rfl]
    cases F.write s (r + 1) (.bytes [98, 112, 108, 105, 115, 116, 48, 48]) with
    | error e => rfl
    | ok s1 =>
      simp only
      cases writeAllF F (r + 1) H cfg (countToSize st.objlist.length) st st.objlist
          (List.replicate st.objlist.length 0) s1 with
      | error e => rfl
      | ok os =>
        obtain ⟨offs, s2⟩ := os
        simp only
        cases getrefnumR (r + 1) H st root with
        | error e => rfl
        | ok top =>
          simp only
          cases F.tell s2 (r + 1) with
          | error e => rfl
          | ok ts =>
            obtain ⟨t, s3⟩ := ts
            simp only
            rw [packChecked_eq, packChecked_eq]
            by_cases ho : offs.any (fun x => decide (256 ^ countToSize t ≤ x)) = true
            · rw [if_pos ho, if_pos ho]; rfl
            · rw [if_neg ho, if_neg ho]
              simp only
              cases F.write s3 (r + 1) _ with
              | error e => rfl
              | ok s4 =>
                simp only
                by_cases hq : 2 ^ 64 ≤ st.objlist.length ∨ 2 ^ 64 ≤ top ∨ 2 ^ 64 ≤ t
                · rw [if_pos hq]
                  have h1 : ([st.objlist.length, top, t].any fun x => decide (256 ^ 8 ≤ x)) = true := by
                    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                      decide_eq_true_eq]; omega
                  rw [if_pos h1]; rfl
                · rw [if_neg hq]
                  have h1 : ¬ ([st.objlist.length, top, t].any fun x => decide (256 ^ 8 ≤ x)) = true := by
                    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                      decide_eq_true_eq]; omega
                  rw [if_neg h1]
                  simp [packRefs, beBytes]

/-- `dump(value, fp, fmt=fmt, ...)` (:929-939) with `r` frames, on any file in state `s`:
`fmt not in _FORMATS` is `ValueError('Unsupported format: %r' % (fmt,))` for `None` and any
other hashable object, the frozendict's `TypeError` (or the hash's other exception) for an
unhashable one, all before touching the file; `FMT_XML` runs `_PlistWriter.__init__` and
`write(value)` and the file receives exactly their `fp.write` calls in order (`replay`: the
first that raises ends `dump` with its exception, `PlistXmlWriteProps.lean` gives the calls);
`FMT_BINARY` makes `_BinaryPlistWriter(fp, sort_keys, skipkeys, aware_datetime)` and runs its
`write(value)` on the same file (`BinaryWriteCallsSpec`). -/
def DumpCallsSpec : Prop :=
  ∀ {σ : Type} (F : WFile σ) (r : Nat) (H : WHeap) (root : Nat) (fmt : Fmt) (cfg : WCfg) (s : σ),
    dumpF F r H root fmt cfg s =
      match fmt with
      | .none => if r = 0 then .error recErr else .error (.valueError "Unsupported format: None")
      | .other rp => if r = 0 then .error recErr else .error (.valueError ("Unsupported format: " ++ rp))
      | .badHash ty e =>
        if r = 0 then .error recErr
        else .error (if e.className = "TypeError"
          then .typeError s!"cannot use '{ty}' as a frozendict key ({e.message})" else e)
      | .xml =>
        if r < 2 then .error recErr
        else
          let t := (do plistWriterInitT (r - 1) true 0 (.bytes [9]); plistWriteT cfg H true (r - 1) root :
            TW Unit) ⟨0, [], .str []⟩
          match replay F.write s t.1 t.2 with
          | (s', .ok _) => .ok s'
          | (_, .error e) => .error e
      | .binary =>
        if r < 2 then .error recErr
        else binaryWriteF F (r - 1) H cfg root s

theorem dumpCallsSpec_proven : DumpCallsSpec := by
  intro σ F r H root fmt cfg s
  rcases r with _ | _ | _ | r
  · cases fmt <;> rfl
  · cases fmt <;> rfl
  · cases fmt with
    | xml => rfl
    | binary => rfl
    | _ => simp [dumpF, call, bind, Except.bind, frozendictKeyErr] <;> rfl
  · cases fmt with
    | xml => rfl
    | binary =>
      simp only [dumpF, call, bind, Except.bind, binWriterInitR, BinWriter.cfg]
      rfl
    | _ => simp [dumpF, call, bind, Except.bind, frozendictKeyErr] <;> rfl

/-! ## The registry's statements -/

/-- `_write_object`: the bytes per kind (`WriteObjectSpec`), the `fp.write` calls per kind with
their frames (`ObjChunksSpec`), the order `_getrefnum`, `fp.tell()`, the branch, on any file
(`WriteObjectCallsSpec`), and the branch call by call for every exception the file's `write`
raises, the two `try` arms included (`WriteBranchSpec`). -/
def WriteObjectFull : Prop := WriteObjectSpec ∧ ObjChunksSpec ∧ WriteObjectCallsSpec ∧ WriteBranchSpec

theorem writeObjectFull_proven : WriteObjectFull :=
  ⟨writeObjectSpec_proven, objChunksSpec_proven, writeObjectCallsSpec_proven, writeBranchSpec_proven⟩

/-- `load` on any file (`LoadCallsSpec`), and on a `BytesIO` at position 0 the `loadR` of the
other plist theorems. -/
def LoadFull : Prop :=
  LoadCallsSpec ∧
  ∀ (xml : Nat → Bool → List Nat → Py Res) (r : Nat) (buf : List Nat) (fmt : Fmt) (aware : Bool),
    loadF bytesIOR (fun P r a f => if P then xml r a f.buf else parseR r a f.buf) r ⟨buf, 0⟩ fmt aware =
      loadR xml r buf fmt aware

theorem loadFull_proven : LoadFull := ⟨loadCallsSpec_proven, loadF_bytesIO⟩

/-- `dump` on any file (`DumpCallsSpec`), with the binary writer's calls (`BinaryWriteCallsSpec`,
`WriteAllSpec`). -/
def DumpFull : Prop := DumpCallsSpec ∧ BinaryWriteCallsSpec ∧ WriteAllSpec

theorem dumpFull_proven : DumpFull := ⟨dumpCallsSpec_proven, binaryWriteCallsSpec_proven, writeAllSpec_proven⟩

/-! ## `_BinaryPlistParser.__init__`, :483-485 -/

/-- The bytes `dumps(d, fmt=FMT_BINARY)` writes for one `datetime` whose 8-byte double is `b`:
`bplist00`, the `0x33` token and `b` at offset 8, the offset table `[8]` at 17, and the trailer
(offset and ref size 1, one object, top object 0, table at 17). -/
def oneDatePlist (b : List Nat) : List Nat :=
  [98, 112, 108, 105, 115, 116, 48, 48, 0x33] ++ b ++ [8, 0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17]

/-- `_BinaryPlistParser(dict_type, aware_datetime)` (:483-485):
- a Python call, so `RecursionError` without a frame; otherwise the fields `_dict_type` (scope
  limit: `dict`) and `_aware_datime` = `aware_datetime`, `False` when left out;
- `load(fp, fmt=FMT_BINARY, aware_datetime=aware)` on any file makes the parser through that
  `__init__` (`binParserInitR`) and calls `parse(fp)` with the field it stored: with `r` frames,
  `RecursionError` below two, else `parse` with `r - 1` frames and the field `aware`;
- that field is what `_read_object` reads for a date (:591): on a `BytesIO` holding a binary
  plist whose one object is the `0x33` token with any 8 bytes `b` that convert to a `datetime`
  (`us` microseconds from 2001-01-01), `load` returns that datetime with `tzinfo=UTC` exactly
  when `aware_datetime` is true. -/
def BinParserInitSpec : Prop :=
  (∀ (r : Nat) (aware : Option Bool),
    binParserInitR r aware =
      if r = 0 then .error recErr else .ok ⟨(), match aware with | none => false | some a => a⟩) ∧
  (∀ {σ α : Type} (F : RFile σ) (parse : Bool → Nat → Bool → σ → Py α) (r : Nat) (s : σ)
      (aware : Bool),
    loadF F parse r s .binary aware =
      if r < 2 then .error recErr else parse false (r - 1) aware s) ∧
  (∀ (xml : Nat → Bool → List Nat → Py Res) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (us : Int) (r : Nat)
      (aware : Bool),
    (deltaFromSeconds (Binary64.F64.ofBits (beVal [b0, b1, b2, b3, b4, b5, b6, b7])) >>= epochPlus)
      = .ok us →
    loadF bytesIOR (fun P r a f => if P then xml r a f.buf else parseR r a f.buf) (r + 8)
        ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 0⟩ .binary aware =
      .ok ⟨[some (.date us aware)], 0⟩)

/-- `load(fp, fmt=FMT_BINARY, aware_datetime=aware)`: the parser's `__init__`, then its `parse`
with the field it stored. -/
theorem loadF_binary {σ α : Type} (F : RFile σ) (parse : Bool → Nat → Bool → σ → Py α) (r : Nat)
    (s : σ) (aware : Bool) :
    loadF F parse r s .binary aware = if r < 2 then .error recErr else parse false (r - 1) aware s := by
  rcases r with _ | _ | r <;> rfl

/-- `parse`'s `try` body on `oneDatePlist b`: the trailer, the offset table `[8]`, then
`_read_object(0)` reads the `0x33` token and stores the date with the parser's field `aware`. -/
theorem parseBody_oneDate (b0 b1 b2 b3 b4 b5 b6 b7 r : Nat) (aware : Bool) (us : Int)
    (h : (deltaFromSeconds (Binary64.F64.ofBits (beVal [b0, b1, b2, b3, b4, b5, b6, b7])) >>= epochPlus)
      = .ok us) :
    parseBody (r + 6) aware (oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7]) =
      .ok ⟨[some (.date us aware)], 0⟩ := by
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
  simp only [parseBody, htr, htb, hs, hri, bind, Except.bind]
  simp only [List.length_cons, List.length_nil, ne_eq, not_true_eq_false, ite_false]
  -- _read_object(0): slot empty, seek(8), read(1) is 0x33, read(8) is the double
  have hro : readObj ⟨[8], 1, aware⟩ (r + 6) 0
      ⟨⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 18⟩, List.replicate 1 none⟩ =
      (deltaFromSeconds (Binary64.F64.ofBits (beVal [b0, b1, b2, b3, b4, b5, b6, b7]))) >>= fun td =>
        epochPlus td >>= fun us =>
          (.ok ⟨⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 17⟩, [some (.date us aware)]⟩ :
            Py PState) := rfl
  rw [hro, ← bind_assoc, h]
  rfl

theorem binParserInitSpec_proven : BinParserInitSpec := by
  refine ⟨fun r aware => ?_, fun F parse r s aware => ?_, fun xml b0 b1 b2 b3 b4 b5 b6 b7 us r aware h => ?_⟩
  · rcases r with _ | r <;> cases aware <;> rfl
  · exact loadF_binary F parse r s aware
  · have h2 := loadF_binary bytesIOR
      (fun P r a f => if P then xml r a f.buf else parseR r a f.buf) (r + 8)
      ⟨oneDatePlist [b0, b1, b2, b3, b4, b5, b6, b7], 0⟩ aware
    rw [if_neg (by omega), show r + 8 - 1 = (r + 6) + 1 by omega] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [h2]
    simp only [parseR, call, parseBody_oneDate b0 b1 b2 b3 b4 b5 b6 b7 r aware us h]

end PyLean.TextLibs.Plist
