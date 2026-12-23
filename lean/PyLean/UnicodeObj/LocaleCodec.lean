import PyLean.UnicodeObj.CapiWide
import PyLean.UnicodeObj.FastErr
import PyLean.UnicodeObj.CodecUtf8Spec

/-!
The current-locale codec of Objects/unicodeobject.c (CPython 3.15.2): `unicode_encode_locale`
(:3735-3784), `PyUnicode_EncodeLocale` (:3786-3791), `unicode_decode_locale` (:3961-4000),
`PyUnicode_DecodeLocaleAndSize` (:4002-4008) and `PyUnicode_DecodeLocale` (:4010-4016).

With `current_locale = 1` they reach `_Py_EncodeLocaleEx` / `_Py_DecodeLocaleEx`
(Python/fileutils.c:902-909 with `encode_locale_ex` :813-826, and :622-662), which on Linux (no
`_Py_FORCE_UTF8_LOCALE`, which is macOS and Android) are `encode_current_locale` (:702-793) and
`decode_current_locale` (:483-597), mirrored
here. Those call the C library under the current `LC_CTYPE`, which is not modelled: a `Locale` is any
choice of the three conversions they use, as functions of their input (the locale does not change
during a call):

* `wctomb c`: what `wcstombs` writes for the two-unit buffer `{c, 0}` (fileutils.c:740-746), `none`
  for `(size_t)-1`;
* `mbstowcs b`: what `mbstowcs` converts the C string `b` to (:508, :519), `none` for `(size_t)-1`;
* `mbrtowc st b`: one call on the remaining bytes `b` (the NUL included) in shift state `st`
  (:549), with the C standard's guarantees as the hypothesis `MbrSane`: the zero byte is the null
  character in every shift state, and a character is at least one byte and contains no zero byte.

`wchar_t` is 32 bits, so a wide character is a code point and an index into the wide string is a
character index. `_Py_mbstowcs` and `_Py_mbrtowc` (fileutils.c:171-184, :188-199) refuse a surrogate or a
value above U+10FFFF (`is_valid_wide_char`, :145-168). Allocations succeed as their oracles say; the
`PyObject_CallFunction` that builds the Unicode error succeeds as `excOk` says (else
`MemoryError`). The `size` arithmetic of `encode_current_locale` cannot overflow `size_t` for a
string that fits in memory and is not modelled.

Concrete locales for the difftest (glibc on the test platform): `asciiLoc` (the C locale),
`utf8Loc` (C.utf8) and `latin1Loc` (`localedef -i en_US -f ISO-8859-1`).
-/

namespace PyLean.UnicodeObj.LocaleCodec

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew PyLean.UnicodeObj.CapiWide
open PyLean.UnicodeObj.FastErr (ErrH getErrorHandlerC)

/-! ## The C library -/

/-- What one `mbrtowc` call returns: 0 (the null character), `(size_t)-1`, `(size_t)-2`, or a
character and the number of bytes it took. -/
inductive MbR where
  | nul | err | incomplete
  | char (wc n : Nat)
  deriving Repr, DecidableEq

structure Locale (σ : Type) where
  wctomb : Nat → Option Bytes
  mbstowcs : Bytes → Option (List Nat)
  init : σ
  mbrtowc : σ → Bytes → MbR × σ

/-- The C standard's contract of `mbrtowc` (C11 5.2.1.2 and 7.29.6.3.2): a zero byte is the null
character in any shift state, and a character takes at least one byte and contains no zero byte. -/
def MbrSane {σ : Type} (L : Locale σ) : Prop :=
  (∀ st rest, (L.mbrtowc st (0 :: rest)).1 = .nul) ∧
  (∀ st b wc n, (L.mbrtowc st b).1 = .char wc n → 1 ≤ n ∧ n ≤ (b.takeWhile (· ≠ 0)).length) ∧
  (∀ st b, (L.mbrtowc st b).1 = .nul → b.headD 0 = 0)

/-! ## `Python/fileutils.c` -/

/-- `is_valid_wide_char(ch)`, fileutils.c:145-168, with a four-byte `wchar_t`. -/
def isValidWide (c : Nat) : Bool := !isSurrogate c && decide (c ≤ maxUnicode)

/-- `get_surrogateescape(errors, &surrogateescape)`, fileutils.c:61-75. -/
def getSurrogateescape : ErrH → Option Bool
  | .strict => some false
  | .surrogateescape => some true
  | _ => none

/-- The result of `decode_current_locale` / `encode_current_locale`: 0 and the string, -1, -2 and
the position, -3. -/
inductive CRes (α : Type) where
  | ok (v : α)
  | mem
  | bad (pos : Nat)
  | unsup
  deriving Repr, DecidableEq

/-- The `mbrtowc` loop, fileutils.c:545-590. `arg` is the whole argument (for the position),
`rem` the bytes from `in` on (the NUL included), `out` what is written. -/
def mbrLoop {σ : Type} (L : Locale σ) (se : Bool) (arg : Bytes) :
    Nat → σ → Bytes → List Nat → CRes (List Nat)
  | 0, _, _, _ => .mem
  | fuel + 1, st, rem, out =>
    match rem with
    | [] => .ok out                                                     -- :548 argsize == 0
    | b :: rest =>
      let res := L.mbrtowc st rem                                       -- :549
      match res.1 with
      | .nul => .ok out                                                 -- :550-553
      | .char wc n =>
        if isValidWide wc then mbrLoop L se arg fuel res.2 (rem.drop n) (out ++ [wc])  -- :571-574
        else                                                            -- _Py_mbrtowc: DECODE_ERROR
          if !se then .bad (arg.length + 1 - rem.length)                -- :556-558, :582-590
          else mbrLoop L se arg fuel L.init rest (out ++ [0xdc00 + b])  -- :562-565
      | _ =>                                                            -- :555
        if !se then .bad (arg.length + 1 - rem.length)                  -- :556-558, :582-590
        else mbrLoop L se arg fuel L.init rest (out ++ [0xdc00 + b])    -- :562-565

/-- `decode_current_locale(arg, &wstr, &wlen, &reason, errors)`, fileutils.c:483-597, Linux
(`HAVE_MBRTOWC`, no `HAVE_BROKEN_MBSTOWCS`). `arg` is the bytes before the NUL; `m1`, `m2` are the
two `PyMem_RawMalloc` calls (:514, :540). -/
def decodeCurrentLocale {σ : Type} (L : Locale σ) (arg : Bytes) (errors : ErrH) (m1 m2 : Bool) :
    CRes (List Nat) :=
  match getSurrogateescape errors with                                  -- :497-500
  | none => .unsup
  | some se =>
    let fallback : CRes (List Nat) :=
      if ((arg.length + 1 : Nat) : Int) > ssizeMax / 4 then .mem        -- :536-539
      else if !m2 then .mem                                             -- :540-543
      else mbrLoop L se arg (arg.length + 2) L.init (arg ++ [0]) []     -- :545-590
    match L.mbstowcs arg with                                           -- :508
    | none => fallback                                                  -- :510
    | some ws =>
      if (ws.length : Int) > ssizeMax / 4 - 1 then .mem                 -- :511-513
      else if !m1 then .mem                                             -- :514-517
      else if ws.all isValidWide then .ok ws                            -- :519-525 (_Py_mbstowcs)
      else fallback                                                     -- :527

/-- Pass 1 of `encode_current_locale`, fileutils.c:720-758 with `bytes == NULL`: the size, or the
index of the first character that cannot be encoded. -/
def encSize {σ : Type} (L : Locale σ) (se : Bool) : List Nat → Nat → Nat → Except Nat Nat
  | [], _, size => .ok size
  | c :: cs, i, size =>
    if 0xdc80 ≤ c ∧ c ≤ 0xdcff then                                     -- :725
      if !se then .error i else encSize L se cs (i + 1) (size + 1)      -- :726-728, :734-737
    else
      match L.wctomb c with                                             -- :740-746
      | none => .error i                                                -- :747-749
      | some b => encSize L se cs (i + 1) (size + b.length)             -- :754-756

/-- Pass 2, with the buffer (:722-761 with `bytes != NULL`): the same decisions, so no error. -/
def encBytes {σ : Type} (L : Locale σ) : List Nat → Bytes
  | [] => []
  | c :: cs =>
    (if 0xdc80 ≤ c ∧ c ≤ 0xdcff then [c - 0xdc00]                       -- :730-733
     else (L.wctomb c).getD []) ++ encBytes L cs                        -- :740-753

/-- `encode_current_locale(text, &str, &error_pos, &reason, 1, errors)`, fileutils.c:702-793. -/
def encodeCurrentLocale {σ : Type} (L : Locale σ) (text : List Nat) (errors : ErrH) (mallocOk : Bool) :
    CRes Bytes :=
  match getSurrogateescape errors with                                  -- :712-715
  | none => .unsup
  | some se =>
    match encSize L se text 0 0 with
    | .error i => .bad i                                                -- :779-792
    | .ok _ =>
      if !mallocOk then .mem                                            -- :764-773
      else .ok (encBytes L text ++ [0])                                 -- :759-761, :776-777

/-! ## Objects/unicodeobject.c -/

/-- `PyBytes_FromString(str)`, Objects/bytesobject.c:151-183, on the buffer: the bytes before the
first NUL; `OverflowError` past `PY_SSIZE_T_MAX - PyBytesObject_SIZE` (33); no allocation for 0 or 1
byte (the static objects), else `MemoryError` when the allocation fails. -/
def bytesFromString (buf : Bytes) (allocOk : Bool) : Py Bytes :=
  let b := buf.takeWhile (· ≠ 0)                                        -- :158
  if (b.length : Int) > ssizeMax - 33 then                              -- :159-163
    .error (.overflowError "byte string is too long")
  else if b.length ≤ 1 then .ok b                                       -- :165-172
  else if !allocOk then .error memoryError                              -- :175-178
  else .ok b

/-- The oracles of one call. -/
structure Oracles where
  /-- `PyUnicode_AsWideCharString`'s buffer / `PyUnicode_FromWideChar`'s object. -/
  wide : Bool := true
  /-- The first and second `PyMem_RawMalloc`. -/
  m1 : Bool := true
  m2 : Bool := true
  /-- `PyObject_CallFunction` building the Unicode error. -/
  exc : Bool := true
  /-- `PyBytes_FromString`'s object. -/
  bytes : Bool := true

/-- `unicode_encode_locale(unicode, error_handler, 1)`, :3735-3784. -/
def unicodeEncodeLocale {σ : Type} (L : Locale σ) (a : Option CArg) (errors : ErrH) (O : Oracles) :
    Py Bytes :=
  match asWideCharString a true O.wide with                             -- :3740-3743
  | .error e => .error e
  | .ok (buffer, wlen) =>
    let wstr := buffer.takeWhile (· ≠ 0)
    if wlen.getD 0 ≠ wstr.length then                                   -- :3745-3749
      .error (.valueError "embedded null character")
    else
      match encodeCurrentLocale L wstr errors O.m1 with                 -- :3754-3755
      | .bad pos =>                                                     -- :3759-3768
        if !O.exc then .error memoryError
        else
          let units := match a with
            | some (.str o) => o.units
            | _ => []
          .error (encodeError "locale" units pos (pos + 1) "encoding error")
      | .unsup => .error (.valueError "unsupported error handler")      -- :3770-3772
      | .mem => .error memoryError                                      -- :3773-3775
      | .ok str => bytesFromString str O.bytes                          -- :3780-3782

/-- `PyUnicode_EncodeLocale(unicode, errors)`, :3786-3791. -/
def pyEncodeLocale {σ : Type} (L : Locale σ) (a : Option CArg) (errors : Option (List Nat))
    (O : Oracles) : Py Bytes :=
  unicodeEncodeLocale L a (getErrorHandlerC errors) O

/-- `unicode_decode_locale(str, len, errors, 1)`, :3961-4000. `buf` is the memory at `str`, at least
`len + 1` bytes. -/
def unicodeDecodeLocale {σ : Type} (L : Locale σ) (buf : Bytes) (len : Nat) (errors : ErrH)
    (O : Oracles) : Py Str :=
  if buf.getD len 0 ≠ 0 ∨ (buf.takeWhile (· ≠ 0)).length ≠ len then    -- :3964-3967
    .error (.valueError "embedded null byte")
  else
    let arg := buf.take len
    match decodeCurrentLocale L arg errors O.m1 O.m2 with               -- :3972-3973
    | .bad pos =>                                                       -- :3975-3984
      if !O.exc then .error memoryError
      else .error (decodeError "locale" arg pos (pos + 1) "decoding error")
    | .unsup => .error (.valueError "unsupported error handler")        -- :3986-3988
    | .mem => .error memoryError                                        -- :3989-3991
    | .ok ws =>
      match fromWideChar (some ws) ws.length O.wide with                -- :3996
      | .error e => .error e
      | .ok (t, _) => .ok t

/-- `PyUnicode_DecodeLocaleAndSize(str, len, errors)`, :4002-4008. -/
def pyDecodeLocaleAndSize {σ : Type} (L : Locale σ) (buf : Bytes) (len : Nat)
    (errors : Option (List Nat)) (O : Oracles) : Py Str :=
  unicodeDecodeLocale L buf len (getErrorHandlerC errors) O

/-- `PyUnicode_DecodeLocale(str, errors)`, :4010-4016. -/
def pyDecodeLocale {σ : Type} (L : Locale σ) (buf : Bytes) (errors : Option (List Nat))
    (O : Oracles) : Py Str :=
  let size := (buf.takeWhile (· ≠ 0)).length                            -- :4013 strlen
  unicodeDecodeLocale L buf size (getErrorHandlerC errors) O

/-! ## The glibc locales of the test platform -/

/-- The C locale: ASCII. -/
def asciiLoc : Locale Unit where
  wctomb c := if c < 128 then some [c] else none
  mbstowcs b := if b.all (· < 128) then some b else none
  init := ()
  mbrtowc _ b := match b with
    | [] => (.incomplete, ())
    | 0 :: _ => (.nul, ())
    | x :: _ => (if x < 128 then .char x 1 else .err, ())

/-- An ISO-8859-1 locale. -/
def latin1Loc : Locale Unit where
  wctomb c := if c < 256 then some [c] else none
  mbstowcs b := some b
  init := ()
  mbrtowc _ b := match b with
    | [] => (.incomplete, ())
    | 0 :: _ => (.nul, ())
    | x :: _ => (.char x 1, ())

/-- Strict UTF-8 over a whole string (RFC 3629, no surrogates). -/
def utf8All : Nat → Bytes → Option (List Nat)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, b =>
    match utf8Step b with
    | .char c n => (utf8All f (b.drop n)).map (c :: ·)
    | _ => none

/-- C.utf8. -/
def utf8Loc : Locale Unit where
  wctomb c := if isSurrogate c || decide (c > maxUnicode) then none else some (specUtf8 c)
  mbstowcs b := utf8All (b.length + 1) b
  init := ()
  mbrtowc _ b := match b with
    | [] => (.incomplete, ())
    | 0 :: _ => (.nul, ())
    | _ => (match utf8Step b with
        | .char c n => .char c n
        | .stop => .incomplete
        | .err _ => .err, ())

end PyLean.UnicodeObj.LocaleCodec
