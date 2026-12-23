import PyLean.UnicodeObj.EncApiWords

/-!
Whole-body properties of the encode/decode entry points of `EncApi`, one per function, over every
input, every codec world and every choice of the built-in codecs; the twin of the fast path and the
registry path; and the refuted message of `PyUnicode_AsDecodedUnicode`.
-/

namespace PyLean.UnicodeObj.Codecs

open PyLean PyLean.UnicodeObj

/-! ## `_Py_normalize_encoding` -/

/-- **`_Py_normalize_encoding` writes the documented normal form, and fails only when that does
not fit.** For every C string, buffer size and `to_lower`: it returns 1 with the buffer holding
the words of the name before its first NUL (maximal runs of ASCII letters, digits and `.`),
lower-cased when `to_lower`, joined by single `_` (none at the ends), exactly when that has at most
`lower_len - 1` bytes, and 0 otherwise, however long the name itself is. (`lower_len ≥ 1` is the
caller's buffer; the C code has no meaning for 0.) -/
def NormalizeEncodingSpec : Prop :=
  ∀ (enc : List Nat) (lowerLen : Nat) (toLower : Bool),
    pyNormalizeEncoding enc lowerLen toLower =
      if (docNorm toLower enc).length ≤ lowerLen - 1 then some (docNorm toLower enc) else none

theorem normalizeEncodingSpec_proven : NormalizeEncodingSpec := by
  intro enc n t
  rw [pyNormalizeEncoding_eq, normKeep_doc]

/-! ## `unicode_check_encoding_errors` -/

/-- Whether the check runs at all, :531-553. -/
def CheckEnv.active (E : CheckEnv) : Bool := (E.debug || E.devMode) && E.fsReady && !E.finalizing

/-- **`unicode_check_encoding_errors` changes nothing on a release build without `-X dev`, and
otherwise fails exactly for an unknown name.** For every interpreter state, registry, codec world,
encoding and errors: with both `NULL`, or when the check is off (release build without dev mode,
registry not ready, finalizing), it succeeds and leaves the registry alone. When it is on, an
encoding other than the C strings `utf-8`, `utf8`, `ascii` is looked up with `_PyCodec_Lookup`
first, and its error (a `LookupError`, or what a search function raised) is the result; then an
errors name other than `strict`, `ignore`, `replace`, `surrogateescape`, `surrogatepass` must be in
the error registry, else `LookupError("unknown error handler name ...")`. -/
def CheckEncodingErrorsSpec : Prop :=
  ∀ (E : CheckEnv) (W : World) (st : Reg) (enc : Option (List Nat)) (errors : Option Str),
    ((enc = none ∧ errors = none) ∨ E.active = false →
      checkEncodingErrors E W st enc errors = (st, .ok ())) ∧
    (E.active = true →
      let r1 : Reg × Py Unit :=
        match enc with
        | some e =>
          if e = lit "utf-8" ∨ e = lit "utf8" ∨ e = lit "ascii" then (st, .ok ())
          else ((pyCodecLookup W st e).1, (pyCodecLookup W st e).2.map fun _ => ())
        | none => (st, .ok ())
      checkEncodingErrors E W st enc errors =
        match r1 with
        | (st', .error x) => (st', .error x)
        | (st', .ok ()) =>
          match errors with
          | some er =>
            if er = lit "strict" ∨ er = lit "ignore" ∨ er = lit "replace" ∨ er = lit "surrogateescape" ∨
                er = lit "surrogatepass" then (st', .ok ())
            else (st', match st'.errors.lookup (toLeanString er) with
              | some _ => .ok ()
              | none => .error (lookupErr s!"unknown error handler name '{toLeanString (trunc400 (lit (toLeanString er)))}'"))
          | none => (st', .ok ()))

theorem checkEncodingErrorsSpec_proven : CheckEncodingErrorsSpec := by
  intro E W st enc errors
  constructor
  · intro h
    unfold checkEncodingErrors
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · unfold CheckEnv.active at h
      cases hd : E.debug <;> cases hv : E.devMode <;> cases hf : E.fsReady <;>
        cases hz : E.finalizing <;> simp_all
  · intro h
    unfold CheckEnv.active at h
    have hon : (E.debug || E.devMode) = true ∧ E.fsReady = true ∧ E.finalizing = false := by
      cases hd : E.debug <;> cases hv : E.devMode <;> cases hf : E.fsReady <;>
        cases hz : E.finalizing <;> simp_all
    obtain ⟨h1, h2, h3⟩ := hon
    have h1' : (!E.debug && !E.devMode) = false := by
      cases hd : E.debug <;> cases hv : E.devMode <;> simp_all
    unfold checkEncodingErrors
    simp only [h1', h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false]
    cases enc with
    | none =>
      cases errors with
      | none => simp
      | some er =>
        simp only [Option.isNone_none, Option.isNone_some, Bool.true_and, Bool.false_eq_true, if_false]
        by_cases hs : er = lit "strict" ∨ er = lit "ignore" ∨ er = lit "replace" ∨
            er = lit "surrogateescape" ∨ er = lit "surrogatepass"
        · rw [if_pos hs]
          have : (er != lit "strict" && er != lit "ignore" && er != lit "replace" &&
              er != lit "surrogateescape" && er != lit "surrogatepass") = false := by
            rcases hs with h | h | h | h | h <;> subst h <;> decide
          rw [this]; simp
        · rw [if_neg hs]
          have : (er != lit "strict" && er != lit "ignore" && er != lit "replace" &&
              er != lit "surrogateescape" && er != lit "surrogatepass") = true := by
            simp only [not_or] at hs
            simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
          rw [if_pos this]
          simp only [lookupErrorOk, lookupError, Option.getD_some]
          cases st.errors.lookup (toLeanString er) <;> rfl
    | some e =>
      simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, if_false]
      by_cases he : e = lit "utf-8" ∨ e = lit "utf8" ∨ e = lit "ascii"
      · rw [if_pos he]
        have : (e != lit "utf-8" && e != lit "utf8" && e != lit "ascii") = false := by
          rcases he with h | h | h <;> subst h <;> decide
        rw [this]
        simp only [Bool.false_eq_true, if_false]
        cases errors with
        | none => rfl
        | some er =>
          simp only
          by_cases hs : er = lit "strict" ∨ er = lit "ignore" ∨ er = lit "replace" ∨
              er = lit "surrogateescape" ∨ er = lit "surrogatepass"
          · rw [if_pos hs]
            have : (er != lit "strict" && er != lit "ignore" && er != lit "replace" &&
                er != lit "surrogateescape" && er != lit "surrogatepass") = false := by
              rcases hs with h | h | h | h | h <;> subst h <;> decide
            rw [this]; simp
          · rw [if_neg hs]
            have : (er != lit "strict" && er != lit "ignore" && er != lit "replace" &&
                er != lit "surrogateescape" && er != lit "surrogatepass") = true := by
              simp only [not_or] at hs
              simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
            rw [if_pos this]
            simp only [lookupErrorOk, lookupError, Option.getD_some]
            cases st.errors.lookup (toLeanString er) <;> rfl
      · rw [if_neg he]
        have : (e != lit "utf-8" && e != lit "utf8" && e != lit "ascii") = true := by
          simp only [not_or] at he
          simp [he.1, he.2.1, he.2.2]
        rw [if_pos this]
        rcases hl : pyCodecLookup W st e with ⟨st', _ | v⟩
        · rfl
        · simp only [Except.map]
          cases errors with
          | none => rfl
          | some er =>
            simp only
            by_cases hs : er = lit "strict" ∨ er = lit "ignore" ∨ er = lit "replace" ∨
                er = lit "surrogateescape" ∨ er = lit "surrogatepass"
            · rw [if_pos hs]
              have : (er != lit "strict" && er != lit "ignore" && er != lit "replace" &&
                  er != lit "surrogateescape" && er != lit "surrogatepass") = false := by
                rcases hs with h | h | h | h | h <;> subst h <;> decide
              rw [this]; simp
            · rw [if_neg hs]
              have : (er != lit "strict" && er != lit "ignore" && er != lit "replace" &&
                  er != lit "surrogateescape" && er != lit "surrogatepass") = true := by
                simp only [not_or] at hs
                simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
              rw [if_pos this]
              simp only [lookupErrorOk, lookupError, Option.getD_some]
              cases st'.errors.lookup (toLeanString er) <;> rfl

/-! ## `PyUnicode_Decode` -/

/-- **`PyUnicode_Decode` takes the built-in decoder for exactly the twelve names, in any
spelling that normalizes to one of them within ten bytes, and the registry otherwise.** For every
interpreter state, codec world, registry, built-in decoders, bytes, encoding and errors: the
encoding/errors check comes first and its error is the result; empty input is `''` without any
codec; `NULL` is UTF-8; a name whose documented normal form (`docShortcut`: lower case, words joined
by one `_`, at most ten bytes) is `utf8`/`utf_8`, `utf16`/`utf_16`, `utf32`/`utf_32`,
`ascii`/`us_ascii` or `latin1`/`latin_1`/`iso_8859_1`/`iso8859_1` calls that decoder, whose result
or exception (with no note) is the result; any other name decodes a `memoryview` of the bytes with
the registry's text decoder and refuses a result that is not a `str` with
`TypeError("'<name>' decoder returned '<type>' instead of 'str'; ...")`, names cut to 400 bytes. -/
def DecodeSpec : Prop :=
  ∀ (E : CheckEnv) (F : FastDec) (W : World) (st : Reg) (view : Val) (s : Bytes)
    (encoding : Option (List Nat)) (errors : Option Str),
    pyUnicodeDecode E F W st view s encoding errors =
      match checkEncodingErrors E W st encoding errors with
      | (st', .error e) => (st', .error ⟨e, []⟩)
      | (st', .ok ()) =>
        if s = [] then (st', .ok (.str []))
        else
          match encoding with
          | none => (st', plain ((F.utf8 s).map .str))
          | some enc =>
            match docShortcut enc with
            | .utf8 => (st', plain ((F.utf8 s).map .str))
            | .utf16 => (st', plain ((F.utf16 s).map .str))
            | .utf32 => (st', plain ((F.utf32 s).map .str))
            | .ascii => (st', plain ((F.ascii s).map .str))
            | .latin1 => (st', plain ((F.latin1 s).map .str))
            | .registry =>
              match decodeText W st' view enc errors with
              | (st'', .error e) => (st'', .error e)
              | (st'', .ok v) =>
                match v with
                | .str _ => (st'', .ok v)
                | _ => (st'', .error ⟨.typeError s!"'{cFmtS (some 400) enc}' decoder returned '{v.tpCut 400}' instead of 'str'; use codecs.decode() to decode to arbitrary types", []⟩)

theorem decodeSpec_proven : DecodeSpec := by
  intro E F W st view s encoding errors
  unfold pyUnicodeDecode
  rcases checkEncodingErrors E W st encoding errors with ⟨st', _ | u⟩
  · rfl
  · cases u
    simp only
    by_cases hs : s = []
    · subst hs; rfl
    · have : s.isEmpty = false := by cases s <;> simp_all
      simp only [this, Bool.false_eq_true, if_false, if_neg hs]
      cases encoding with
      | none => rfl
      | some enc =>
        simp only
        rw [fastPick_eq F.pick rfl enc, specShortcut_doc]
        cases docShortcut enc <;> rfl

/-! ## `PyUnicode_FromEncodedObject` -/

/-- **`PyUnicode_FromEncodedObject` decodes bytes and every other buffer alike.** For every
input: `NULL` is `SystemError` (line 3475); a `str` is `TypeError("decoding str is not
supported")` and an object without a simple buffer `TypeError("decoding to str: need a
bytes-like object, <type> found")`, before any check of the names; empty bytes or an empty buffer
give `''` after the encoding/errors check alone, without a codec; otherwise the result is
`PyUnicode_Decode` of the bytes, and an object exporting a buffer gives exactly what `bytes` with
the same content gives. -/
def FromEncodedObjectSpec : Prop :=
  ∀ (E : CheckEnv) (F : FastDec) (W : World) (st : Reg) (view : Val)
    (encoding : Option (List Nat)) (errors : Option Str),
    pyUnicodeFromEncodedObject E F W st view .null encoding errors =
      (st, .error ⟨.named "SystemError" "Objects/unicodeobject.c:3475: bad argument to internal function", []⟩) ∧
    (∀ s, pyUnicodeFromEncodedObject E F W st view (.str s) encoding errors =
      (st, .error ⟨.typeError "decoding str is not supported", []⟩)) ∧
    (∀ tp, pyUnicodeFromEncodedObject E F W st view (.obj tp none) encoding errors =
      (st, .error ⟨.typeError s!"decoding to str: need a bytes-like object, {tpCutS 80 tp} found", []⟩)) ∧
    (∀ b, pyUnicodeFromEncodedObject E F W st view (.bytes b) encoding errors =
      if b = [] then
        match checkEncodingErrors E W st encoding errors with
        | (st', .error e) => (st', .error ⟨e, []⟩)
        | (st', .ok ()) => (st', .ok (.str []))
      else pyUnicodeDecode E F W st view b encoding errors) ∧
    (∀ tp b, pyUnicodeFromEncodedObject E F W st view (.obj tp (some b)) encoding errors =
      pyUnicodeFromEncodedObject E F W st view (.bytes b) encoding errors)

theorem fromEncodedObjectSpec_proven : FromEncodedObjectSpec := by
  intro E F W st view encoding errors
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun b => ?_, fun tp b => ?_⟩
  · unfold pyUnicodeFromEncodedObject
    by_cases hb : b = []
    · subst hb; rfl
    · have : ¬ b.length = 0 := by simpa using hb
      simp only [if_neg this, if_neg hb]
  · rfl

/-! ## `PyUnicode_AsEncodedString` -/

/-- **`PyUnicode_AsEncodedString` takes the built-in encoder for exactly the twelve names, and
otherwise accepts from the registry only `bytes`, or a `bytearray` after its warning.** For every
input: a non-`str` is `TypeError("bad argument type for built-in operation")`, before the names
are checked; then the encoding/errors check; `NULL` is UTF-8; a name with `docShortcut` other
than the registry calls that encoder (UTF-16 and UTF-32 with a BOM, byte order 0); any other name
calls the registry's text encoder, keeps a `bytes` result, and for a `bytearray` issues
`RuntimeWarning("encoder <name> returned bytearray instead of bytes; ...")`: when the warning
raises, its exception is the result; otherwise the result is a `bytes` of the bytearray's contents
as the warnings machinery left them (a `showwarning` or filter that resized or rewrote it changes
the result), and the registry is the one it left; anything else is
`TypeError("'<name>' encoder returned '<type>' instead of 'bytes'; ...")`. The warnings machinery
is any `WarnHook`: it may raise, change the registry, and change the bytearray. -/
def AsEncodedStringSpec : Prop :=
  ∀ (E : CheckEnv) (F : FastEnc) (W : World) (st : Reg) (warn : WarnHook) (unicode : Val)
    (encoding : Option (List Nat)) (errors : Option Str),
    pyUnicodeAsEncodedString E F W st warn unicode encoding errors =
      match unicode with
      | .str s =>
        match checkEncodingErrors E W st encoding errors with
        | (st', .error e) => (st', .error ⟨e, []⟩)
        | (st', .ok ()) =>
          match encoding with
          | none => (st', plain (F.utf8.map .bytes))
          | some enc =>
            match docShortcut enc with
            | .utf8 => (st', plain (F.utf8.map .bytes))
            | .utf16 => (st', plain (F.utf16.map .bytes))
            | .utf32 => (st', plain (F.utf32.map .bytes))
            | .ascii => (st', plain (F.ascii.map .bytes))
            | .latin1 => (st', plain (F.latin1.map .bytes))
            | .registry =>
              match encodeText W st' (.str s) enc errors with
              | (st'', .error e) => (st'', .error e)
              | (st'', .ok v) =>
                match v with
                | .bytes _ => (st'', .ok v)
                | .bytearray b =>
                  match warn s!"encoder {cFmtS none enc} returned bytearray instead of bytes; use codecs.encode() to encode to arbitrary types" st'' b with
                  | (st3, .error e) => (st3, .error ⟨e, []⟩)
                  | (st3, .ok b') => (st3, .ok (.bytes b'))
                | _ => (st'', .error ⟨.typeError s!"'{cFmtS (some 400) enc}' encoder returned '{v.tpCut 400}' instead of 'bytes'; use codecs.encode() to encode to arbitrary types", []⟩)
      | _ => (st, .error ⟨.typeError "bad argument type for built-in operation", []⟩)

theorem asEncodedStringSpec_proven : AsEncodedStringSpec := by
  intro E F W st warn unicode encoding errors
  unfold pyUnicodeAsEncodedString
  cases unicode with
  | str s =>
    simp only
    rcases checkEncodingErrors E W st encoding errors with ⟨st', _ | u⟩
    · rfl
    · cases u
      cases encoding with
      | none => rfl
      | some enc =>
        simp only
        rw [fastPick_eq F.pick rfl enc, specShortcut_doc]
        cases docShortcut enc <;> rfl
  | _ => rfl

/-! ## `str.encode` -/

/-- **`str.encode` converts its arguments in order, then is `PyUnicode_AsEncodedString`.** For
every `str`, codec world, warnings machinery and arguments: an `encoding` that is `None` is
`TypeError("encode() argument 'encoding' must be str, not None")`, one of another non-`str` type
the same message ending in its type name cut to 50 bytes of UTF-8 (`%.50s`, whole characters), one
with a surrogate the `UnicodeEncodeError` of its UTF-8, one with a NUL
`ValueError("embedded null character")`, and the same for `errors` after it; an omitted argument is
`NULL`, so `"".encode()` and `"".encode("utf-8")` both reach the UTF-8 encoder but only the second
is a name the dev-mode check sees; otherwise the result is
`PyUnicode_AsEncodedString(self, encoding, errors)`. -/
def StrEncodeSpec : Prop :=
  ∀ (E : CheckEnv) (F : FastEnc) (W : World) (st : Reg) (warn : WarnHook) (self : Str)
    (encoding errors : Option StrArg),
    strEncodeMethod E F W st warn self encoding errors =
      let rest (enc : Option (List Nat)) : Reg × NPy Val :=
        match errors with
        | some .pyNone => (st, .error ⟨.typeError "encode() argument 'errors' must be str, not None", []⟩)
        | some (.other tp) => (st, .error ⟨.typeError s!"encode() argument 'errors' must be str, not {tpCutS 50 tp}", []⟩)
        | some (.str t) =>
          match strArg t with
          | .error e => (st, .error ⟨e, []⟩)
          | .ok _ => pyUnicodeAsEncodedString E F W st warn (.str self) enc (some t)
        | none => pyUnicodeAsEncodedString E F W st warn (.str self) enc none
      match encoding with
      | some .pyNone => (st, .error ⟨.typeError "encode() argument 'encoding' must be str, not None", []⟩)
      | some (.other tp) => (st, .error ⟨.typeError s!"encode() argument 'encoding' must be str, not {tpCutS 50 tp}", []⟩)
      | some (.str u) =>
        match strArg u with
        | .error e => (st, .error ⟨e, []⟩)
        | .ok c => rest (some c)
      | none => rest none

theorem strEncodeSpec_proven : StrEncodeSpec := by
  intro E F W st warn self encoding errors
  unfold strEncodeMethod
  cases encoding with
  | none =>
    cases errors with
    | none => rfl
    | some a =>
      cases a with
      | str t => simp only; cases strArg t <;> rfl
      | pyNone => rfl
      | other tp => rfl
  | some a =>
    cases a with
    | pyNone => rfl
    | other tp => rfl
    | str u =>
      simp only [encodeArg]
      cases strArg u with
      | error e => rfl
      | ok c =>
        cases errors with
        | none => rfl
        | some b =>
          cases b with
          | str t => simp only; cases strArg t <;> rfl
          | pyNone => rfl
          | other tp => rfl

/-! ## The ABI-only functions -/

/-- **`PyUnicode_AsEncodedObject` and `PyUnicode_AsDecodedObject` are `PyCodec_Encode` and
`PyCodec_Decode` of a `str`.** For every input: a non-`str` is the `TypeError` of
`PyErr_BadArgument`; `NULL` encoding is `utf-8`; otherwise the result, of any type, and the
registry afterwards are the generic codec's, with no check that the codec is a text encoding. -/
def AsCodedObjectSpec : Prop :=
  ∀ (W : World) (st : Reg) (unicode : Val) (encoding : Option (List Nat)) (errors : Option Str),
    pyUnicodeAsEncodedObject W st unicode encoding errors =
      (match unicode with
       | .str _ => pyCodecEncode W st unicode (encoding.getD (lit "utf-8")) errors
       | _ => (st, .error ⟨.typeError "bad argument type for built-in operation", []⟩)) ∧
    pyUnicodeAsDecodedObject W st unicode encoding errors =
      (match unicode with
       | .str _ => pyCodecDecode W st unicode (encoding.getD (lit "utf-8")) errors
       | _ => (st, .error ⟨.typeError "bad argument type for built-in operation", []⟩))

theorem asCodedObjectSpec_proven : AsCodedObjectSpec := by
  intro W st unicode encoding errors
  cases unicode <;> exact ⟨rfl, rfl⟩

/-- **`PyUnicode_AsEncodedUnicode` returns only a `str`.** For every input: a non-`str` is the
`TypeError` of `PyErr_BadArgument`; `NULL` encoding is `utf-8`; `PyCodec_Encode`'s exception is the
result; a `str` result is returned, anything else is
`TypeError("'<name>' encoder returned '<type>' instead of 'str'; ...")`. -/
def AsEncodedUnicodeSpec : Prop :=
  ∀ (W : World) (st : Reg) (unicode : Val) (encoding : Option (List Nat)) (errors : Option Str),
    pyUnicodeAsEncodedUnicode W st unicode encoding errors =
      match unicode with
      | .str _ =>
        let enc := encoding.getD (lit "utf-8")
        match pyCodecEncode W st unicode enc errors with
        | (st', .error e) => (st', .error e)
        | (st', .ok (.str t)) => (st', .ok (.str t))
        | (st', .ok v) => (st', .error ⟨.typeError s!"'{cFmtS (some 400) enc}' encoder returned '{v.tpCut 400}' instead of 'str'; use codecs.encode() to encode to arbitrary types", []⟩)
      | _ => (st, .error ⟨.typeError "bad argument type for built-in operation", []⟩)

theorem asEncodedUnicodeSpec_proven : AsEncodedUnicodeSpec := by
  intro W st unicode encoding errors
  unfold pyUnicodeAsEncodedUnicode defaultEncoding
  cases unicode with
  | str s =>
    simp only
    rcases pyCodecEncode W st (.str s) (encoding.getD (lit "utf-8")) errors with ⟨st', _ | v⟩
    · rfl
    · cases v <;> rfl
  | _ => rfl

/-- **`PyUnicode_AsDecodedUnicode` returns only a `str`, and its `TypeError` names the type of
its argument.** For every input: a non-`str` is the `TypeError` of `PyErr_BadArgument`; `NULL`
encoding is `utf-8`; `PyCodec_Decode`'s exception is the result; a `str` result is returned;
anything else is `TypeError("'<name>' decoder returned 'str' instead of 'str'; ...")`: the type
printed is `%.400s` of `Py_TYPE(unicode)->tp_name`, :3700, the argument's, which is `str`. -/
def AsDecodedUnicodeSpec : Prop :=
  ∀ (W : World) (st : Reg) (unicode : Val) (encoding : Option (List Nat)) (errors : Option Str),
    pyUnicodeAsDecodedUnicode W st unicode encoding errors =
      match unicode with
      | .str _ =>
        let enc := encoding.getD (lit "utf-8")
        match pyCodecDecode W st unicode enc errors with
        | (st', .error e) => (st', .error e)
        | (st', .ok (.str t)) => (st', .ok (.str t))
        | (st', .ok _) => (st', .error ⟨.typeError s!"'{cFmtS (some 400) enc}' decoder returned '{tpCutS 400 "str"}' instead of 'str'; use codecs.decode() to decode to arbitrary types", []⟩)
      | _ => (st, .error ⟨.typeError "bad argument type for built-in operation", []⟩)

theorem asDecodedUnicodeSpec_proven : AsDecodedUnicodeSpec := by
  intro W st unicode encoding errors
  unfold pyUnicodeAsDecodedUnicode defaultEncoding
  cases unicode with
  | str s =>
    simp only
    rcases pyCodecDecode W st (.str s) (encoding.getD (lit "utf-8")) errors with ⟨st', _ | v⟩
    · rfl
    · cases v <;> rfl
  | _ => rfl

/-- `PyUnicode_AsDecodedUnicode`'s `TypeError` names the type the decoder returned, as the same
message does in `PyUnicode_Decode` (:3647) and `PyUnicode_AsEncodedUnicode` (:3951). -/
def AsDecodedUnicodeNamesResult : Prop :=
  ∀ (W : World) (st : Reg) (s : Str) (enc : List Nat) (errors : Option Str) (st' : Reg) (v : Val),
    pyCodecDecode W st (.str s) enc errors = (st', .ok v) → (∀ t, v ≠ .str t) →
    pyUnicodeAsDecodedUnicode W st (.str s) (some enc) errors =
      (st', .error ⟨.typeError s!"'{cFmtS (some 400) enc}' decoder returned '{v.tpCut 400}' instead of 'str'; use codecs.decode() to decode to arbitrary types", []⟩)

/-- A decoder returning `bytes`: the message says it returned `str`. -/
theorem asDecodedUnicodeNamesResult_refuted : ¬ AsDecodedUnicodeNamesResult := by
  intro h
  let W : World :=
    { call := fun f _ => match f with
        | .obj 0 _ => ([], .ok (.tuple 1 [.obj 2 "f", .obj 3 "f", .none, .none] true))
        | _ => ([], .ok (.tuple 4 [.bytes [98], .int 0] true))
      getattr := fun _ _ => .ok none, truth := fun _ => .ok true, callable := fun _ => true }
  let st : Reg := { path := [.obj 0 "function"], cache := [], errors := [] }
  have hd : pyCodecDecode W st (.str (lit "abc")) (lit "x") none = (_, .ok (.bytes [98])) := rfl
  have h1 := h W st (lit "abc") (lit "x") none _ _ hd (by intro t ht; cases ht)
  have h2 := congrArg (fun r : Reg × NPy Val => match r.2 with
    | .error e => some e.exc
    | .ok _ => none) h1
  revert h2
  decide

end PyLean.UnicodeObj.Codecs
