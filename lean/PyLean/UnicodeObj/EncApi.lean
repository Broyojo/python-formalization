import PyLean.UnicodeObj.CodecsModule
import PyLean.UnicodeObj.CodecDispatch
import PyLean.UnicodeObj.ConcatFill
import PyLean.UnicodeObj.ObjectUtf8
import PyLean.UnicodeObj.WideWrap
import PyLean.UnicodeObj.ObjectAscii
import PyLean.UnicodeObj.CodecUcs1
import PyLean.UnicodeObj.CodecUtf8Enc
import PyLean.UnicodeObj.CodecWideEnc

/-!
The encode/decode entry points of `Objects/unicodeobject.c` (CPython 3.15.2) that choose between
the built-in codecs and the codec registry: `unicode_check_encoding_errors` (:525-584),
`PyUnicode_FromEncodedObject` (:3467-3517), `_Py_normalize_encoding` (:3523-3567),
`PyUnicode_Decode` (:3570-3657), the ABI-only `PyUnicode_AsDecodedObject` (:3659-3674),
`PyUnicode_AsDecodedUnicode` (:3676-3708), `PyUnicode_AsEncodedObject` (:3710-3733),
`PyUnicode_AsEncodedUnicode` (:3927-3959), `PyUnicode_AsEncodedString` (:3828-3925) and
`str.encode` (`unicode_encode_impl`, :11592-11596, behind its clinic wrapper).

Scope, stated once:
* The codec registry is the model of `Python/codecs.c` in `CodecsRegistry`: search functions,
  codec objects, encoders and decoders are an arbitrary `World`, each call able to raise, return
  anything, or register and unregister search functions on its way.
* The five built-in fast-path codecs are parameters (`FastDec`, `FastEnc`): the theorems hold for
  every choice, and `realDec`/`realEnc` instantiate them with the models of
  `PyUnicode_DecodeUTF8Stateful`, `PyUnicode_DecodeUTF16`, `PyUnicode_DecodeUTF32`,
  `PyUnicode_DecodeASCII`, `PyUnicode_DecodeLatin1` and their encoders, which the difftest runs.
* An encoding name is a C string, its bytes before the NUL (`List Nat`, each below 256). An
  `errors` name is the Python `str` it was made from (every caller in CPython passes the UTF-8 of
  a `str` or an ASCII literal); `None` is `NULL`.
* `PyUnicode_Check` sees the values of `Val`: `.str` is a `str`. A `str` subclass is not a `Val`,
  so a codec returning one is out of scope (`_PyUnicode_Result` keeps such an object of length 2
  or more).
* `MemoryError` from allocation (`PyMemoryView_FromBuffer`, `PyBytes_FromStringAndSize`) is not
  modelled, nor the `MS_WINDOWS`-only `mbcs` shortcut.
-/

namespace PyLean.UnicodeObj.Codecs

open PyLean PyLean.UnicodeObj

/-! ## `%s` of a C string -/

/-- `%s` (`prec = none`) and `%.Ns` of a C string in `PyErr_Format`,
`unicode_fromformat_write_utf8` (:2622-2661): the bytes before the NUL, at most `N`; when `N`
were taken an incomplete UTF-8 sequence at the end is dropped (`pconsumed`, :2637-2643); the rest
is decoded with `replace`. -/
def cFmtS (prec : Option Nat) (cs : List Nat) : String :=
  let b := cs.takeWhile (· ≠ 0)
  toLeanString <|
    match prec with
    | none => (utf8Decode b .replace).toOption.getD []
    | some p =>
      let t := b.take p
      if t.length = p then ((utf8DecodeStateful t .replace).toOption.map (·.1)).getD []
      else (utf8Decode t .replace).toOption.getD []

/-! ## `unicode_check_encoding_errors`, :525-584 -/

/-- What the check reads of the interpreter: a `Py_DEBUG` build, `-X dev`, whether
`interp->unicode.fs_codec.encoding` is set (the registry is ready), whether the interpreter is
finalizing. A running program on a release build has `debug = false`, `fsReady = true`,
`finalizing = false`; `devMode` is `-X dev`. -/
structure CheckEnv where
  debug : Bool
  devMode : Bool
  fsReady : Bool
  finalizing : Bool

/-- `PyCodec_LookupError(errors)` for its success or failure only (:577-581 drop the handler). -/
def lookupErrorOk (st : Reg) (errors : Str) : Py Unit :=
  match lookupError st (some (toLeanString errors)) with
  | .ok _ => .ok ()
  | .error e => .error e

/-- `unicode_check_encoding_errors(encoding, errors)`, :525-584. -/
def checkEncodingErrors (E : CheckEnv) (W : World) (st : Reg) (encoding : Option (List Nat))
    (errors : Option Str) : Reg × Py Unit :=
  if encoding.isNone && errors.isNone then (st, .ok ())
  else if !E.debug && !E.devMode then (st, .ok ())
  else if !E.fsReady then (st, .ok ())
  else if E.finalizing then (st, .ok ())
  else
    let r1 : Reg × Py Unit :=
      match encoding with
      | some enc =>
        if enc != lit "utf-8" && enc != lit "utf8" && enc != lit "ascii" then
          match pyCodecLookup W st enc with
          | (st', .error e) => (st', .error e)
          | (st', .ok _) => (st', .ok ())
        else (st, .ok ())
      | none => (st, .ok ())
    match r1 with
    | (st', .error e) => (st', .error e)
    | (st', .ok ()) =>
      match errors with
      | some er =>
        if er != lit "strict" && er != lit "ignore" && er != lit "replace" &&
            er != lit "surrogateescape" && er != lit "surrogatepass" then
          (st', lookupErrorOk st' er)
        else (st', .ok ())
      | none => (st', .ok ())

/-! ## `_Py_normalize_encoding`, :3523-3567 -/

/-- The loop, :3537-3564. `room` is `l_end - l`, the places left before the one kept for the
NUL; `l` is what was written, reversed. `none` is `return 0`. -/
def normBounded (toLower : Bool) : List Nat → Bool → Nat → List Nat → Option (List Nat)
  | [], _, _, l => some l.reverse
  | c :: cs, punct, room, l =>
    if c = 0 then some l.reverse
    else if pyIsAlnum c || c == 46 then
      if punct && !l.isEmpty then
        if room = 0 then none
        else if room - 1 = 0 then none
        else normBounded toLower cs false (room - 2) ((if toLower then cLower c else c) :: 95 :: l)
      else if room = 0 then none
      else normBounded toLower cs false (room - 1) ((if toLower then cLower c else c) :: l)
    else normBounded toLower cs true room l

/-- `_Py_normalize_encoding(encoding, lower, lower_len, to_lower)`, :3523-3567: `some` the buffer
up to the NUL that :3565 writes for `return 1`, `none` for `return 0`. `lower_len ≥ 1`. -/
def pyNormalizeEncoding (encoding : List Nat) (lowerLen : Nat) (toLower : Bool) :
    Option (List Nat) :=
  normBounded toLower encoding false (lowerLen - 1) []

/-! ## The shortcuts of `PyUnicode_Decode` and `PyUnicode_AsEncodedString` -/

/-- `strcmp(lower, s) == 0` on the NUL-terminated buffer. -/
def cstrIs (lower : List Nat) (s : String) : Bool := lower.takeWhile (· ≠ 0) == lit s

/-- The tests on `buflower`, :3596-3629 and :3853-3886 (the same code): `lower` is the buffer
before its NUL, so a read past it is `0`. -/
def bufShortcut (lower : List Nat) : Shortcut :=
  if lower.getD 0 0 = 117 ∧ lower.getD 1 0 = 116 ∧ lower.getD 2 0 = 102 then
    let l := lower.drop 3
    let l := if l.getD 0 0 = 95 then l.drop 1 else l
    if l.getD 0 0 = 56 ∧ l.getD 1 0 = 0 then .utf8
    else if l.getD 0 0 = 49 ∧ l.getD 1 0 = 54 ∧ l.getD 2 0 = 0 then .utf16
    else if l.getD 0 0 = 51 ∧ l.getD 1 0 = 50 ∧ l.getD 2 0 = 0 then .utf32
    else .registry
  else if cstrIs lower "ascii" || cstrIs lower "us_ascii" then .ascii
  else if cstrIs lower "latin1" || cstrIs lower "latin_1" || cstrIs lower "iso_8859_1" ||
      cstrIs lower "iso8859_1" then .latin1
  else .registry

/-- `_Py_normalize_encoding(encoding, buflower, sizeof(buflower), 1)` with `char buflower[11]`,
then the tests; a name that does not fit goes to the registry. -/
def fastShortcut (enc : List Nat) : Shortcut :=
  match pyNormalizeEncoding enc 11 true with
  | some lower => bufShortcut lower
  | none => .registry

/-- The fast path of :3592-3630 and :3849-3887: `_Py_normalize_encoding` into the 11-byte
`buflower`, then the tests, giving the codec `pick` chooses (`none`: the registry). -/
def fastPick {α : Type} (pick : Shortcut → Option α) (enc : List Nat) : Option α :=
  match pyNormalizeEncoding enc 11 true with
  | some lower => pick (bufShortcut lower)
  | none => none

/-! ## `PyUnicode_Decode`, :3570-3657 -/

/-- The built-in decoders, each applied to `errors`: `PyUnicode_DecodeUTF8Stateful(s, size,
errors, NULL)`, `PyUnicode_DecodeUTF16(s, size, errors, 0)`, `PyUnicode_DecodeUTF32(s, size,
errors, 0)`, `PyUnicode_DecodeASCII`, `PyUnicode_DecodeLatin1`. -/
structure FastDec where
  utf8 : Bytes → Py Str
  utf16 : Bytes → Py Str
  utf32 : Bytes → Py Str
  ascii : Bytes → Py Str
  latin1 : Bytes → Py Str

/-- The decoder a shortcut calls. -/
def FastDec.pick (F : FastDec) : Shortcut → Option (Bytes → Py Str)
  | .utf8 => some F.utf8
  | .utf16 => some F.utf16
  | .utf32 => some F.utf32
  | .ascii => some F.ascii
  | .latin1 => some F.latin1
  | .registry => none

/-- The `TypeError` of :3643-3647. -/
def decoderTypeErr (enc : List Nat) (v : Val) : PyExc :=
  .typeError s!"'{cFmtS (some 400) enc}' decoder returned '{v.tpCut 400}' instead of 'str'; use codecs.decode() to decode to arbitrary types"

/-- :3632-3656: `_PyCodec_DecodeText` on the `memoryview` `view` over the bytes, then the
`PyUnicode_Check`; `unicode_result` keeps the value of a `str`. -/
def decodeViaRegistry (W : World) (st : Reg) (view : Val) (enc : List Nat) (errors : Option Str) :
    Reg × NPy Val :=
  match decodeText W st view enc errors with
  | (st', .error e) => (st', .error e)
  | (st', .ok v) =>
    match v with
    | .str _ => (st', .ok v)
    | _ => (st', .error ⟨decoderTypeErr enc v, []⟩)

/-- `PyUnicode_Decode(s, size, encoding, errors)`, :3570-3657. `view` is the `memoryview` that
:3636 creates over `s`. -/
def pyUnicodeDecode (E : CheckEnv) (F : FastDec) (W : World) (st : Reg) (view : Val) (s : Bytes)
    (encoding : Option (List Nat)) (errors : Option Str) : Reg × NPy Val :=
  match checkEncodingErrors E W st encoding errors with
  | (st, .error e) => (st, .error ⟨e, []⟩)
  | (st, .ok ()) =>
    if s.isEmpty then (st, .ok (.str []))
    else
      match encoding with
      | none => (st, plain ((F.utf8 s).map .str))
      | some enc =>
        match fastPick F.pick enc with
        | some dec => (st, plain ((dec s).map .str))
        | none => decodeViaRegistry W st view enc errors

/-! ## `PyUnicode_FromEncodedObject`, :3467-3517 -/

/-- The object handed to `PyUnicode_FromEncodedObject`: `NULL`, a `bytes` (`PyBytes_Check`), a
`str` (`PyUnicode_Check`), or anything else with its type name and what
`PyObject_GetBuffer(obj, &buffer, PyBUF_SIMPLE)` gives (`none`: it fails). -/
inductive EncSrc where
  | null
  | bytes (b : Bytes)
  | str (s : Str)
  | obj (tp : String) (buf : Option Bytes)

/-- `PyUnicode_FromEncodedObject(obj, encoding, errors)`, :3467-3517. -/
def pyUnicodeFromEncodedObject (E : CheckEnv) (F : FastDec) (W : World) (st : Reg) (view : Val)
    (obj : EncSrc) (encoding : Option (List Nat)) (errors : Option Str) : Reg × NPy Val :=
  match obj with
  | .null => (st, .error ⟨CatFill.badCall 3475, []⟩)
  | .bytes b =>
    if b.length = 0 then
      match checkEncodingErrors E W st encoding errors with
      | (st', .error e) => (st', .error ⟨e, []⟩)
      | (st', .ok ()) => (st', .ok (.str []))
    else pyUnicodeDecode E F W st view b encoding errors
  | .str _ => (st, .error ⟨.typeError "decoding str is not supported", []⟩)
  | .obj tp none =>
    (st, .error ⟨.typeError s!"decoding to str: need a bytes-like object, {tpCutS 80 tp} found", []⟩)
  | .obj _ (some b) =>
    if b.length = 0 then
      match checkEncodingErrors E W st encoding errors with
      | (st', .error e) => (st', .error ⟨e, []⟩)
      | (st', .ok ()) => (st', .ok (.str []))
    else pyUnicodeDecode E F W st view b encoding errors

/-! ## `PyUnicode_AsEncodedString`, :3828-3925 -/

/-- The built-in encoders applied to the `str` and `errors`: `_PyUnicode_AsUTF8String`,
`_PyUnicode_EncodeUTF16(unicode, errors, 0)`, `_PyUnicode_EncodeUTF32(unicode, errors, 0)`,
`_PyUnicode_AsASCIIString`, `_PyUnicode_AsLatin1String`. -/
structure FastEnc where
  utf8 : Py Bytes
  utf16 : Py Bytes
  utf32 : Py Bytes
  ascii : Py Bytes
  latin1 : Py Bytes

def FastEnc.pick (F : FastEnc) : Shortcut → Option (Py Bytes)
  | .utf8 => some F.utf8
  | .utf16 => some F.utf16
  | .utf32 => some F.utf32
  | .ascii => some F.ascii
  | .latin1 => some F.latin1
  | .registry => none

/-- The `RuntimeWarning` text of :3903-3906 (`%s`, no precision). -/
def bytearrayWarning (enc : List Nat) : String :=
  s!"encoder {cFmtS none enc} returned bytearray instead of bytes; use codecs.encode() to encode to arbitrary types"

/-- The `TypeError` of :3918-3922. -/
def encoderTypeErr (enc : List Nat) (v : Val) : PyExc :=
  .typeError s!"'{cFmtS (some 400) enc}' encoder returned '{v.tpCut 400}' instead of 'bytes'; use codecs.encode() to encode to arbitrary types"

/-- `PyErr_WarnFormat(PyExc_RuntimeWarning, 1, ...)` of :3903-3906, which runs the warnings
machinery: its filters, `warnings.showwarning` and whatever they call are arbitrary Python. Given
the message, the registry and the contents of the encoder's `bytearray` `v` at the call, it gives
the registry afterwards (Python code may register or unregister search functions, or fill the
cache through a lookup) and either its exception (`error` non-zero, :3907-3910) or the contents of
`v` afterwards: the encoder may keep a reference to `v`, and Python code holding one may resize,
rewrite or clear it before :3912-3913 read `PyByteArray_AS_STRING(v)` and `PyByteArray_GET_SIZE(v)`
again. A filter that ignores the warning is `fun _ st b => (st, .ok b)`; an error filter raises. -/
abbrev WarnHook := String → Reg → Bytes → Reg × Py Bytes

/-- :3889-3924: `_PyCodec_EncodeText` (:3890-3892), then bytes as they are (:3895-3896), a
`bytearray` (:3899-3916) copied to `bytes` after the warning (`warn`), from its contents as the
warning left them, anything else the `TypeError` of :3918-3922. -/
def encodeViaRegistry (W : World) (st : Reg) (warn : WarnHook) (s : Str) (enc : List Nat)
    (errors : Option Str) : Reg × NPy Val :=
  match encodeText W st (.str s) enc errors with
  | (st', .error e) => (st', .error e)
  | (st', .ok v) =>
    match v with
    | .bytes _ => (st', .ok v)
    | .bytearray b =>
      match warn (bytearrayWarning enc) st' b with
      | (st'', .error e) => (st'', .error ⟨e, []⟩)
      | (st'', .ok b') => (st'', .ok (.bytes b'))
    | _ => (st', .error ⟨encoderTypeErr enc v, []⟩)

/-- `PyUnicode_AsEncodedString(unicode, encoding, errors)`, :3828-3925. -/
def pyUnicodeAsEncodedString (E : CheckEnv) (F : FastEnc) (W : World) (st : Reg)
    (warn : WarnHook) (unicode : Val) (encoding : Option (List Nat)) (errors : Option Str) :
    Reg × NPy Val :=
  match unicode with
  | .str s =>
    match checkEncodingErrors E W st encoding errors with
    | (st, .error e) => (st, .error ⟨e, []⟩)
    | (st, .ok ()) =>
      match encoding with
      | none => (st, plain (F.utf8.map .bytes))
      | some enc =>
        match fastPick F.pick enc with
        | some r => (st, plain (r.map .bytes))
        | none => encodeViaRegistry W st warn s enc errors
  | _ => (st, .error ⟨badArgument, []⟩)

/-! ## `str.encode`, `unicode_encode_impl` (:11592-11596) behind `unicode_encode`
(Objects/clinic/unicodeobject.c.h:217-297) -/

/-- An argument of `str.encode`: a `str` (`PyUnicode_Check`), `None`, or an object of another
type with its `tp_name`. -/
inductive StrArg where
  | str (t : Str)
  | pyNone
  | other (tp : String)

/-- `_PyArg_BadArgument("encode", "argument '<which>'", "str", arg)`, Python/getargs.c:663-670:
`"%.200s() %.200s must be %.50s, not %.50s"` with `"None"` for `None` and otherwise `%.50s` of
`Py_TYPE(arg)->tp_name` (`tpCutS 50`; "encode", the display name and "str" are under their cuts). -/
def encodeBadArg (which : String) (a : StrArg) : PyExc :=
  .typeError s!"encode() argument '{which}' must be str, not {match a with | .pyNone => "None" | .other tp => tpCutS 50 tp | .str _ => "str"}"

/-- The clinic `str` converter of `unicode_encode`, clinic/unicodeobject.c.h:261-278 and
:279-291: `_PyArg_BadArgument` for a non-`str` (:262-265, :279-282), `PyUnicode_AsUTF8AndSize`
(which refuses a surrogate), "embedded null character" when `strlen` stops short. The C string
is the UTF-8. -/
def encodeArg (which : String) : StrArg → Py (List Nat)
  | .str t => strArg t
  | a => .error (encodeBadArg which a)

/-- `str.encode(encoding, errors)` on `self`: the arguments converted in order (an omitted one is
`NULL`), then `unicode_encode_impl`, which is `PyUnicode_AsEncodedString(self, encoding, errors)`.
The `errors` C string is the UTF-8 of its `str`, so the `str` is passed on. -/
def strEncodeMethod (E : CheckEnv) (F : FastEnc) (W : World) (st : Reg) (warn : WarnHook)
    (self : Str) (encoding errors : Option StrArg) : Reg × NPy Val :=
  let encR : Py (Option (List Nat)) :=
    match encoding with
    | none => .ok none
    | some a => (encodeArg "encoding" a).map some
  match encR with
  | .error e => (st, .error ⟨e, []⟩)
  | .ok enc =>
    let errR : Py (Option Str) :=
      match errors with
      | none => .ok none
      | some (.str t) => (strArg t).map (fun _ => some t)
      | some a => (encodeArg "errors" a).map (fun _ => none)
    match errR with
    | .error e => (st, .error ⟨e, []⟩)
    | .ok err => pyUnicodeAsEncodedString E F W st warn (.str self) enc err

/-! ## The ABI-only functions removed from the headers in 3.15 -/

/-- `PyUnicode_GetDefaultEncoding()`, :4273-4276. -/
def defaultEncoding : List Nat := lit "utf-8"

/-- `PyUnicode_AsDecodedObject(unicode, encoding, errors)`, :3659-3674. -/
def pyUnicodeAsDecodedObject (W : World) (st : Reg) (unicode : Val) (encoding : Option (List Nat))
    (errors : Option Str) : Reg × NPy Val :=
  match unicode with
  | .str _ => pyCodecDecode W st unicode (encoding.getD defaultEncoding) errors
  | _ => (st, .error ⟨badArgument, []⟩)

/-- `PyUnicode_AsDecodedUnicode(unicode, encoding, errors)`, :3676-3708. The `TypeError` of
:3696-3700 formats `Py_TYPE(unicode)->tp_name` (:3700), the argument's type. -/
def pyUnicodeAsDecodedUnicode (W : World) (st : Reg) (unicode : Val) (encoding : Option (List Nat))
    (errors : Option Str) : Reg × NPy Val :=
  match unicode with
  | .str _ =>
    let enc := encoding.getD defaultEncoding
    match pyCodecDecode W st unicode enc errors with
    | (st', .error e) => (st', .error e)
    | (st', .ok v) =>
      match v with
      | .str _ => (st', .ok v)
      | _ => (st', .error ⟨.typeError s!"'{cFmtS (some 400) enc}' decoder returned '{unicode.tpCut 400}' instead of 'str'; use codecs.decode() to decode to arbitrary types", []⟩)
  | _ => (st, .error ⟨badArgument, []⟩)

/-- `PyUnicode_AsEncodedObject(unicode, encoding, errors)`, :3710-3733. -/
def pyUnicodeAsEncodedObject (W : World) (st : Reg) (unicode : Val) (encoding : Option (List Nat))
    (errors : Option Str) : Reg × NPy Val :=
  match unicode with
  | .str _ => pyCodecEncode W st unicode (encoding.getD defaultEncoding) errors
  | _ => (st, .error ⟨badArgument, []⟩)

/-- `PyUnicode_AsEncodedUnicode(unicode, encoding, errors)`, :3927-3959. -/
def pyUnicodeAsEncodedUnicode (W : World) (st : Reg) (unicode : Val) (encoding : Option (List Nat))
    (errors : Option Str) : Reg × NPy Val :=
  match unicode with
  | .str _ =>
    let enc := encoding.getD defaultEncoding
    match pyCodecEncode W st unicode enc errors with
    | (st', .error e) => (st', .error e)
    | (st', .ok v) =>
      match v with
      | .str _ => (st', .ok v)
      | _ => (st', .error ⟨.typeError s!"'{cFmtS (some 400) enc}' encoder returned '{v.tpCut 400}' instead of 'str'; use codecs.encode() to encode to arbitrary types", []⟩)
  | _ => (st, .error ⟨badArgument, []⟩)

/-! ## The real fast-path codecs -/

/-- The decoders of the five shortcuts, with handler `H` (what `errors` names) and `strict`
(`errors == NULL`, which `unicode_decode_utf8` reads). -/
def realDec (H : DH) (strict : Bool) (fuel : Nat) : FastDec where
  utf8 b := (unicodeDecodeUtf8 b H strict false fuel).map (·.1.1)
  utf16 b := (pyUnicodeDecodeUTF16 b none H fuel).1
  utf32 b := (pyUnicodeDecodeUTF32 b none H fuel).1
  ascii b := (asciiDecodeC b H fuel).map (·.1)
  latin1 b := (latin1DecodeC b H).map (·.1)

/-- The encoders of the five shortcuts on the `str` `s`. -/
def realEnc (s : Str) (filled : Bool) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) : FastEnc where
  utf8 := asUtf8StringErr (.str s filled) H nameOf fuel
  utf16 := utf16EncodeArg (.str s) 0 H nameOf fuel
  utf32 := utf32EncodeArg (.str s) 0 H nameOf fuel
  ascii := asAsciiStringErr (.str s) H nameOf fuel
  latin1 := asLatin1StringErr (.str s) H nameOf fuel

end PyLean.UnicodeObj.Codecs
