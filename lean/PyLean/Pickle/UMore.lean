import PyLean.Pickle.UCall
import PyLean.Binary64.Dtoa
import PyLean.UnicodeObj.CodecHandlers

/-!
More `_Unpickler` handlers over a user file and user callbacks (`Lib/pickle.py`, 3.15.2):
`load_float`, `_decode_string` with `load_string`, `load_binstring` and
`load_short_binstring`, `load_bytearray8` and `load_next_buffer`. For every file, callback
and state, the exact outcome.

`self.append(f(x))` looks `self.append` up before it evaluates `f(x)`; where `f` runs user
code (a codec) the model reads `US.aid` first (`pushTo t`), as the source does.
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-! ## Models -/

/-- `float(b)` of a `bytes` object: `float_new_impl` goes through `PyNumber_Float` to
`PyFloat_FromString` (`Objects/floatobject.c:1566-1585`, :180-227); every `ValueError` it
raises on bytes is `"could not convert string to float: %R"` of the bytes object
(`Objects/floatobject.c:149-153`, :164-169, `Python/pystrtod.c:397-400`), which the
`Binary64` model leaves unrendered. -/
def floatOfBytes (b : Bytes) : Py Binary64.F64 :=
  match Binary64.PyFloat_FromString (.bytes (b.map (·.toNat))) with
  | .ok x => .ok x
  | .error (.valueError _) => .error (.valueError ("could not convert string to float: " ++ bytesRepr b))
  | .error e => .error e

/-- `load_float` (:1447-1448): `float(self.readline()[:-1])`. -/
def uLoadFloat (F : File) : UM Unit := do
  let line ← uReadline F
  let x ← liftPy (floatOfBytes line.dropLast)
  push (.float x.bits)

/-- `PyUnicode_Decode(s, size, encoding, errors)` (`Objects/unicodeobject.c`): the built-in
decoders and, for other names, the codec registry, which is user-replaceable
(`codecs.register`), so it is any action on the state. It gets the two arguments as the C
strings the argument conversion made (code points, valid there: no surrogate, no NUL). -/
abbrev Codec := List Nat → List Nat → Bytes → UM UV

/-- The code points of a literal. -/
def cps (s : String) : List Nat := s.toList.map Char.toNat

def isSurr (c : Nat) : Bool := 0xD800 ≤ c && c ≤ 0xDFFF

/-- The strict UTF-8 encoder's scan (`Objects/stringlib/codecs.h`, `utf8_encoder`) from index
`i`: the first surrogate and the end of the run of surrogates after it (the range the
`UnicodeEncodeError` reports). -/
def surrRun : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | c :: r, i => if isSurr c then some (i, i + 1 + (r.takeWhile isSurr).length) else surrRun r (i + 1)

/-- A clinic `str` argument converted to `const char *`
(`Objects/clinic/bytesobject.c.h:1134-1162`): `PyUnicode_AsUTF8AndSize` (a lone surrogate
raises `UnicodeEncodeError('utf-8', ..., 'surrogates not allowed')` for the first run), then
`strlen(s) != size` raises `ValueError('embedded null character')`. -/
def cstrArg (a : List Nat) : Py Unit :=
  match surrRun a 0 with
  | some (i, j) => .error (UnicodeObj.encodeError "utf-8" a i j "surrogates not allowed")
  | none => if 0 ∈ a then .error (.valueError "embedded null character") else .ok ()

/-- `_decode_string` (:1455-1462): `self.encoding == "bytes"` returns the bytes; else
`value.decode(self.encoding, self.errors)`: `bytes_decode`'s argument conversion, the
encoding first and then the errors (`Objects/clinic/bytesobject.c.h:1134-1162`), then
`PyUnicode_FromEncodedObject` (`Objects/unicodeobject.c:3480-3489`), which returns `''`
for empty bytes without decoding (its `unicode_check_encoding_errors` runs in development
mode only, a stated scope limit) and otherwise calls `PyUnicode_Decode`. Scope (stated):
`self.encoding` and `self.errors` are `str` objects (code points, surrogates included), as
documented. -/
def uDecodeString (codec : Codec) (enc errs : List Nat) (value : Bytes) : UM UV :=
  if enc = cps "bytes" then pure (.bytes value)
  else do
    liftPy (cstrArg enc)
    liftPy (cstrArg errs)
    if value = [] then pure (.str []) else codec enc errs value

/-- `load_string` (:1464-1471). -/
def uLoadString (F : File) (codec : Codec) (enc errs : List Nat) : UM Unit := do
  let data := (← uReadline F).dropLast
  if data.length ≥ 2 ∧ data.head? = data.getLast? ∧ (data.head? = some 0x22 ∨ data.head? = some 0x27) then
    let data := (data.drop 1).dropLast
    let t := (← get).aid
    let e ← liftPy (escapeDecode 0 data)
    let v ← uDecodeString codec enc errs e
    pushTo t v
  else throw (unpicklingError "the STRING opcode argument must be quoted")

/-- `load_binstring` (:1474-1480): `unpack('<i', ...)`, a signed count. -/
def uLoadBinstring (F : File) (codec : Codec) (enc errs : List Nat) : UM Unit := do
  let len := leInt (← uUnpack F 4)
  if len < 0 then throw (unpicklingError "BINSTRING pickle has negative byte count")
  else
    let data ← uRead F len.toNat
    let t := (← get).aid
    let v ← uDecodeString codec enc errs data
    pushTo t v

/-- `load_short_binstring` (:1552-1555). -/
def uLoadShortBinstring (F : File) (codec : Codec) (enc errs : List Nat) : UM Unit := do
  let len ← uRead1 F
  let data ← uRead F len
  let t := (← get).aid
  let v ← uDecodeString codec enc errs data
  pushTo t v

/-- `load_next_buffer` (:1534-1542). `bufs` is `self._buffers`: `none`, or the iterator's
`__next__` (any action); `isStop e` is `isinstance(e, StopIteration)`. -/
def uLoadNextBuffer (bufs : Option (UM UV)) (isStop : PyExc → Bool) : UM Unit := do
  match bufs with
  | none => throw (unpicklingError
      "pickle stream refers to out-of-band data but no *buffers* argument was given")
  | some nxt =>
    let buf ← tryCatch nxt (fun e =>
      if isStop e then throw (unpicklingError "not enough out-of-band buffers") else throw e)
    push buf

/-! ## What the reads keep -/

/-- `t` has the lists and the `self.append` target of `s`. -/
def Keep (s t : US) : Prop := t.lists = s.lists ∧ t.aid = s.aid

theorem Same.keep {s t : US} (h : Same s t) : Keep s t := ⟨h.lists, h.aid⟩

theorem Keep.trans {s t u : US} (h1 : Keep s t) (h2 : Keep t u) : Keep s u :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

def RKeep {α : Type} (s : US) : EStateM.Result PyExc US α → Prop
  | .ok _ t => Keep s t
  | .error _ t => Keep s t

theorem push_keep {s t : US} (h : Keep s t) (v : UV) : push v t = .ok () (pushed s v t) := by
  simp only [push, pushTo, run_bind, run_get, run_modify, pushed, US.list, h.1, h.2]

theorem rsame_keep {α : Type} {s : US} {r : EStateM.Result PyExc US α} (h : RSame s r) : RKeep s r := by
  cases r <;> exact Same.keep h

theorem uReadinto_keep (F : File) (s : US) : RKeep s (uReadinto F s) := by
  rw [readintoSpec_proven F s, readintoSpec]
  rcases s with ⟨log, frame, buf, lists, sid, mt, memo, fresh, cbl, aid, proto, mods, ec, ir, fx⟩
  cases frame with
  | none =>
    simp only
    have h := fileRead_same F buf.length
      { log := log, frame := none, buf := buf, lists := lists, sid := sid, metastack := mt, memo := memo,
        fresh := fresh, cblog := cbl, aid := aid, proto := proto, mods := mods, extCache := ec, invReg := ir, fix := fx }
    revert h
    rcases fileRead F _ _ with ⟨d, t⟩ | ⟨e, t⟩ <;> intro h <;> exact ⟨h.lists, h.aid⟩
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only
    split
    · have h := fileRead_same F buf.length
        { log := log, frame := none, buf := buf, lists := lists, sid := sid, metastack := mt, memo := memo,
          fresh := fresh, cblog := cbl, aid := aid, proto := proto, mods := mods, extCache := ec, invReg := ir, fix := fx }
      revert h
      rcases fileRead F _ _ with ⟨d, t⟩ | ⟨e, t⟩ <;> intro h <;> exact ⟨h.lists, h.aid⟩
    · split <;> exact ⟨rfl, rfl⟩

/-! ## `load_float` -/

/-- **`load_float`** (`Lib/pickle.py:1447-1448`): `self.readline()` (its exception
propagates), the last byte dropped whatever it is, `float()` of the rest as bytes
(`PyFloat_FromString`: spaces, underscores between digits, `inf`/`nan`, correctly rounded;
its `ValueError('could not convert string to float: ' + repr(b))` propagates), pushed by
its binary64 bits. -/
def LoadFloatSpec : Prop :=
  ∀ (F : File) (s : US), uLoadFloat F s =
    match uReadline F s with
    | .error e s1 => .error e s1
    | .ok line s1 =>
      match floatOfBytes line.dropLast with
      | .error e => .error e s1
      | .ok x => .ok () (pushed s (.float x.bits) s1)

theorem loadFloatSpec_proven : LoadFloatSpec := by
  intro F s
  unfold uLoadFloat
  rw [run_bind]
  have hs1 := uReadline_same F s
  rcases h1 : uReadline F s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    rw [run_bind]
    cases floatOfBytes d.dropLast with
    | error e => rfl
    | ok x => exact push_after hS1 _
  · rfl

/-! ## `_decode_string` and the string opcodes -/

theorem surrRun_none : ∀ (a : List Nat) (i : Nat), (∀ c ∈ a, isSurr c = false) → surrRun a i = none
  | [], _, _ => rfl
  | c :: r, i, h => by
    simp only [surrRun]
    rw [if_neg (by simp [h c (by simp)])]
    exact surrRun_none r (i + 1) (fun x hx => h x (by simp [hx]))

theorem takeWhile_run (q r : List Nat) (hq : ∀ c ∈ q, isSurr c = true)
    (hr : ∀ c ∈ r.head?, isSurr c = false) : (q ++ r).takeWhile isSurr = q := by
  induction q with
  | nil =>
    cases r with
    | nil => rfl
    | cons c t => simp [hr c (by simp)]
  | cons c t ih =>
    simp [List.takeWhile, hq c (by simp), ih (fun x hx => hq x (by simp [hx]))]

theorem surrRun_some : ∀ (p q r : List Nat) (i : Nat), (∀ c ∈ p, isSurr c = false) → q ≠ [] →
    (∀ c ∈ q, isSurr c = true) → (∀ c ∈ r.head?, isSurr c = false) →
    surrRun (p ++ q ++ r) i = some (i + p.length, i + p.length + q.length)
  | [], [], _, _, _, hq0, _, _ => absurd rfl hq0
  | [], c :: t, r, i, _, _, hq, hr => by
    simp only [List.nil_append, List.cons_append, surrRun]
    rw [if_pos (hq c (by simp)), takeWhile_run t r (fun x hx => hq x (by simp [hx])) hr]
    simp; omega
  | c :: p, q, r, i, hp, hq0, hq, hr => by
    simp only [List.cons_append, surrRun]
    rw [if_neg (by simp [hp c (by simp)])]
    rw [surrRun_some p q r (i + 1) (fun x hx => hp x (by simp [hx])) hq0 hq hr]
    simp; omega

/-- **`_Unpickler._decode_string`** (`Lib/pickle.py:1455-1462`), for every codec (any action:
raising, re-entering), encoding, errors (`str`s, surrogates included), bytes and state:
`encoding == "bytes"` gives the bytes themselves; otherwise `bytes.decode` converts the
encoding and then the errors, each raising `UnicodeEncodeError("'utf-8' codec can't encode
... : surrogates not allowed")` for the first run of surrogates, else `ValueError('embedded
null character')` for a NUL, all before it looks at the bytes, so even empty bytes raise;
only then empty bytes give `''` without the codec, and other bytes the codec's answer or
exception. The pickle `b'U\x00.'` loaded with `encoding='x\x00'` raises the `ValueError`. -/
def DecodeStringSpec : Prop :=
  (∀ (codec : Codec) (enc errs : List Nat) (value : Bytes) (s : US),
    uDecodeString codec enc errs value s =
      if enc = cps "bytes" then .ok (.bytes value) s
      else match cstrArg enc with
        | .error e => .error e s
        | .ok () => match cstrArg errs with
          | .error e => .error e s
          | .ok () => if value = [] then .ok (.str []) s else codec enc errs value s) ∧
  (∀ a : List Nat, (∀ c ∈ a, isSurr c = false) →
    cstrArg a = if 0 ∈ a then .error (.valueError "embedded null character") else .ok ()) ∧
  (∀ p q r : List Nat, (∀ c ∈ p, isSurr c = false) → q ≠ [] → (∀ c ∈ q, isSurr c = true) →
    (∀ c ∈ r.head?, isSurr c = false) →
    cstrArg (p ++ q ++ r) =
      .error (UnicodeObj.encodeError "utf-8" (p ++ q ++ r) p.length (p.length + q.length) "surrogates not allowed")) ∧
  (∀ (codec : Codec) (s : US), uDecodeString codec (cps "x\x00") (cps "strict") [] s =
    .error (.valueError "embedded null character") s)

theorem decodeString_eq (codec : Codec) (enc errs : List Nat) (value : Bytes) (s : US) :
    uDecodeString codec enc errs value s =
      if enc = cps "bytes" then .ok (.bytes value) s
      else match cstrArg enc with
        | .error e => .error e s
        | .ok () => match cstrArg errs with
          | .error e => .error e s
          | .ok () => if value = [] then .ok (.str []) s else codec enc errs value s := by
  unfold uDecodeString
  split
  · rfl
  · rw [run_bind]
    cases cstrArg enc with
    | error e => rfl
    | ok u =>
      cases u
      simp only [liftPy, run_pure]
      rw [run_bind]
      cases cstrArg errs with
      | error e => rfl
      | ok u => cases u; simp only [liftPy, run_pure]; split <;> rfl

theorem decodeStringSpec_proven : DecodeStringSpec := by
  refine ⟨decodeString_eq, ?_, ?_, ?_⟩
  · intro a h
    unfold cstrArg
    rw [surrRun_none a 0 h]
  · intro p q r hp hq0 hq hr
    unfold cstrArg
    rw [surrRun_some p q r 0 hp hq0 hq hr]
    simp
  · intro codec s
    rfl

/-- **`load_binstring`** (`Lib/pickle.py:1474-1480`) with **`_Unpickler._decode_string`**
(:1455-1462): `unpack('<i', self.read(4))` (struct.error on another length), a negative
count raises `UnpicklingError('BINSTRING pickle has negative byte count')`, then
`self.read(len)` (as it comes back); `self.append` is looked up next, then `_decode_string`
(`DecodeStringSpec`): its exception propagates, and its answer goes to the list
`self.append` was bound to before the codec ran. -/
def LoadBinstringSpec : Prop :=
  ∀ (F : File) (codec : Codec) (enc errs : List Nat) (s : US), uLoadBinstring F codec enc errs s =
    match uRead F 4 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 4 then .error (structError "unpack requires a buffer of 4 bytes") s1
      else if leInt d < 0 then .error (unpicklingError "BINSTRING pickle has negative byte count") s1
      else match uRead F (leInt d).toNat s1 with
        | .error e s2 => .error e s2
        | .ok data s2 =>
          match uDecodeString codec enc errs data s2 with
          | .error e s3 => .error e s3
          | .ok v s3 => .ok () { s3 with lists := setList s.aid (v :: s3.list s.aid) s3.lists }

theorem loadBinstringSpec_proven : LoadBinstringSpec := by
  intro F codec enc errs s
  unfold uLoadBinstring
  rw [run_bind, uUnpack_eq, unpackSpec]
  have hs1 := uRead_same F 4 s
  rcases h1 : uRead F 4 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    by_cases hl : d.length = 4
    · rw [if_pos hl, if_neg (by simpa using hl)]
      simp only
      by_cases hn : leInt d < 0
      · rw [if_pos hn, if_pos hn]; rfl
      · rw [if_neg hn, if_neg hn, run_bind]
        have hs2 := uRead_same F (leInt d).toNat s1
        rcases h2 : uRead F (leInt d).toNat s1 with ⟨data, s2⟩ | ⟨e, s2⟩
        · have hS2 := hS1.trans (ok_same hs2 h2)
          simp only [run_bind, run_get]
          rw [hS2.aid]
          try rw [run_bind]
          rcases uDecodeString codec enc errs data s2 with ⟨v, s3⟩ | ⟨e, s3⟩
          · simp only [pushTo, run_modify]
          · rfl
        · rfl
    · rw [if_neg hl, if_pos (by simpa using hl)]; rfl
  · rfl

/-- **`load_short_binstring`** (`Lib/pickle.py:1552-1555`) with `_decode_string`:
`self.read(1)[0]` (`IndexError` on an empty answer), `self.read(len)`, then as
`load_binstring`. -/
def LoadShortBinstringSpec : Prop :=
  ∀ (F : File) (codec : Codec) (enc errs : List Nat) (s : US), uLoadShortBinstring F codec enc errs s =
    match uRead F 1 s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .error (.indexError "index out of range") s1
    | .ok (b :: _) s1 =>
      match uRead F b.toNat s1 with
      | .error e s2 => .error e s2
      | .ok data s2 =>
        match uDecodeString codec enc errs data s2 with
        | .error e s3 => .error e s3
        | .ok v s3 => .ok () { s3 with lists := setList s.aid (v :: s3.list s.aid) s3.lists }

theorem loadShortBinstringSpec_proven : LoadShortBinstringSpec := by
  intro F codec enc errs s
  unfold uLoadShortBinstring
  rw [run_bind, uRead1_eq, read1Spec]
  have hs1 := uRead_same F 1 s
  rcases h1 : uRead F 1 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    cases d with
    | nil => rfl
    | cons b r =>
      simp only
      rw [run_bind]
      have hs2 := uRead_same F b.toNat s1
      rcases h2 : uRead F b.toNat s1 with ⟨data, s2⟩ | ⟨e, s2⟩
      · have hS2 := hS1.trans (ok_same hs2 h2)
        simp only [run_bind, run_get]
        rw [hS2.aid]
        try rw [run_bind]
        rcases uDecodeString codec enc errs data s2 with ⟨v, s3⟩ | ⟨e, s3⟩
        · simp only [pushTo, run_modify]
        · rfl
      · rfl
  · rfl

/-- `data` is quoted as `load_string` requires (:1466-1467): at least two bytes, the first
equal to the last and one of `"` and `'`. -/
def quotedU (data : Bytes) : Prop :=
  data.length ≥ 2 ∧ data.head? = data.getLast? ∧ (data.head? = some 0x22 ∨ data.head? = some 0x27)

instance (data : Bytes) : Decidable (quotedU data) := by unfold quotedU; exact inferInstance

/-- **`load_string`** (`Lib/pickle.py:1464-1471`) with `_decode_string`:
`self.readline()[:-1]` (the last byte dropped whatever it is); unless it is quoted,
`UnpicklingError('the STRING opcode argument must be quoted')`; the quotes stripped,
`self.append` looked up, `codecs.escape_decode` (its `ValueError` propagates), then
`_decode_string` as in `load_binstring`. -/
def LoadStringSpec : Prop :=
  ∀ (F : File) (codec : Codec) (enc errs : List Nat) (s : US), uLoadString F codec enc errs s =
    match uReadline F s with
    | .error e s1 => .error e s1
    | .ok line s1 =>
      if quotedU line.dropLast then
        match escapeDecode 0 ((line.dropLast.drop 1).dropLast) with
        | .error e => .error e s1
        | .ok data =>
          match uDecodeString codec enc errs data s1 with
          | .error e s3 => .error e s3
          | .ok v s3 => .ok () { s3 with lists := setList s.aid (v :: s3.list s.aid) s3.lists }
      else .error (unpicklingError "the STRING opcode argument must be quoted") s1

theorem loadStringSpec_proven : LoadStringSpec := by
  intro F codec enc errs s
  unfold uLoadString
  rw [run_bind]
  have hs1 := uReadline_same F s
  rcases h1 : uReadline F s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    by_cases hq : quotedU d.dropLast
    · have hq' := hq
      unfold quotedU at hq'
      rw [if_pos hq', if_pos hq, run_bind, run_get]
      simp only
      rw [run_bind, hS1.aid]
      cases escapeDecode 0 ((d.dropLast.drop 1).dropLast) with
      | error e => rfl
      | ok data =>
        simp only [liftPy, run_pure]
        rw [run_bind]
        rcases uDecodeString codec enc errs data s1 with ⟨v, s3⟩ | ⟨e, s3⟩
        · simp only [pushTo, run_modify]
        · rfl
    · have hq' := hq
      unfold quotedU at hq'
      rw [if_neg hq', if_neg hq]; rfl
  · rfl

/-! ## `load_bytearray8` -/

/-- **`load_bytearray8`** (`Lib/pickle.py:1519-1531`): `unpack('<Q', self.read(8))`; above
`sys.maxsize` `UnpicklingError`; else a new `bytearray(cursize)` with `cursize = min(size,
1 MiB)` (a fresh object), `self.readinto(b)`; only when it returns `cursize` the loop runs,
which is `growSteps` over `self.read` from its second call (`b += self.read(delta)`, the
total doubling, stopping when `len(b)` falls off the total or reaches `size`); the
bytearray is pushed with whatever it holds (short and long answers included). -/
def LoadBytearray8Spec : Prop :=
  ∀ (F : File) (s : US), uLoadBytearray8 F s =
    match uRead F 8 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 8 then .error (structError "unpack requires a buffer of 8 bytes") s1
      else if leNat d > 9223372036854775807 then
        .error (unpicklingError "BYTEARRAY8 exceeds system's maximum size of 9223372036854775807 bytes") s1
      else
        let size := leNat d
        match uReadinto F { s1 with fresh := s1.fresh + 1, buf := List.replicate (tot size 0) 0 } with
        | .error e s2 => .error e s2
        | .ok r s2 =>
          let res := if r = tot size 0 ∧ tot size 0 < size ∧ s2.buf.length = tot size 0
            then growSteps (uRead F) size 1 s2.buf s2 else .ok s2.buf s2
          match res with
          | .error e s3 => .error e s3
          | .ok b s3 => .ok () (pushed s (.bytearray s.fresh b) s3)

theorem growSteps_keep (rd : Nat → UM Bytes) (hrd : ∀ n s, RSame s (rd n s)) (size k : Nat)
    (acc : Bytes) (s : US) : RKeep s (growSteps rd size k acc s) :=
  rsame_keep (growSteps_same rd hrd size _ k acc s rfl)

theorem loadBytearray8Spec_proven : LoadBytearray8Spec := by
  intro F s
  unfold uLoadBytearray8
  rw [run_bind, uUnpack_eq, unpackSpec]
  have hs1 := uRead_same F 8 s
  rcases h1 : uRead F 8 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    by_cases hl : d.length = 8
    · rw [if_pos hl, if_neg (by simpa using hl)]
      simp only
      by_cases hm : leNat d > 9223372036854775807
      · rw [if_pos (by unfold ssizeMaxN; omega), if_pos hm]; rfl
      · rw [if_neg (by unfold ssizeMaxN; omega), if_neg hm]
        have ht : min (leNat d) minReadBufSize = tot (leNat d) 0 := by simp [tot]
        simp only [run_bind, run_get, run_set, ht]
        have hk1 : Keep s { s1 with fresh := s1.fresh + 1, buf := List.replicate (tot (leNat d) 0) 0 } :=
          hS1.keep
        have hr := uReadinto_keep F { s1 with fresh := s1.fresh + 1, buf := List.replicate (tot (leNat d) 0) 0 }
        rcases h2 : uReadinto F { s1 with fresh := s1.fresh + 1, buf := List.replicate (tot (leNat d) 0) 0 }
          with ⟨r, s2⟩ | ⟨e, s2⟩
        · rw [h2] at hr
          have hk2 : Keep s s2 := hk1.trans hr
          simp only [run_get]
          rw [hS1.fresh]
          by_cases hr0 : r = tot (leNat d) 0
          · rw [if_pos hr0]
            rw [run_bind, growLoop_eq (uRead F) (leNat d) (leNat d) 0 s2.buf s2 (by omega)]
            by_cases hc : tot (leNat d) 0 < leNat d ∧ s2.buf.length = tot (leNat d) 0
            · rw [if_pos hc, if_pos ⟨hr0, hc⟩]
              have hg := growSteps_keep (uRead F) (uRead_same F) (leNat d) 1 s2.buf s2
              rcases h3 : growSteps (uRead F) (leNat d) 1 s2.buf s2 with ⟨b, s3⟩ | ⟨e, s3⟩
              · rw [h3] at hg
                exact push_keep (hk2.trans hg) _
              · rfl
            · rw [if_neg hc, if_neg (fun h => hc h.2)]
              exact push_keep hk2 _
          · rw [if_neg hr0, if_neg (fun h => hr0 h.1)]
            exact push_keep hk2 _
        · rfl
    · rw [if_neg hl, if_pos (by simpa using hl)]; rfl
  · rfl

/-! ## `load_next_buffer` -/

/-- **`load_next_buffer`** (`Lib/pickle.py:1534-1542`): with no `buffers` argument
(`self._buffers is None`) `UnpicklingError`; else `next(self._buffers)` (any action): a
`StopIteration` (any subclass) becomes `UnpicklingError('not enough out-of-band buffers')`,
any other exception propagates, and the buffer is pushed with `self.append` looked up
after the call. -/
def LoadNextBufferSpec : Prop :=
  ∀ (bufs : Option (UM UV)) (isStop : PyExc → Bool) (s : US), uLoadNextBuffer bufs isStop s =
    match bufs with
    | none => .error (unpicklingError
        "pickle stream refers to out-of-band data but no *buffers* argument was given") s
    | some nxt =>
      match nxt s with
      | .error e s1 =>
        if isStop e then .error (unpicklingError "not enough out-of-band buffers") s1 else .error e s1
      | .ok b s1 => .ok () { s1 with lists := setList s1.aid (b :: s1.list s1.aid) s1.lists }

theorem loadNextBufferSpec_proven : LoadNextBufferSpec := by
  intro bufs isStop s
  unfold uLoadNextBuffer
  cases bufs with
  | none => rfl
  | some nxt =>
    simp only
    rw [run_bind, run_tryCatch]
    rcases nxt s with ⟨b, s1⟩ | ⟨e, s1⟩
    · simp only [push, pushTo, run_bind, run_get, run_modify]
    · simp only
      by_cases h : isStop e = true
      · simp only [h, if_true, run_throw]
      · simp only [h]; rfl

end PyLean.Pickle.U
