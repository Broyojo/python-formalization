import PyLean.UnicodeObj.CodecsErr

/-!
The built-in error-handler fast paths of Objects/unicodeobject.c (CPython 3.15.2):

* `_Py_GetErrorHandler` (:468-493) and `get_error_handler_wide` (:496-521), which turn an error
  handler's name into the `_Py_error_handler` the encoders and decoders switch on;
* `backslashreplace` (:762-825) and `xmlcharrefreplace` (:829-891), the in-place handlers the
  8-bit encoders (`unicode_encode_ucs1` :7315-7333, `STRINGLIB(utf8_encoder)` codecs.h:352-370)
  call instead of the registered handlers `codecs.backslashreplace_errors` and
  `codecs.xmlcharrefreplace_errors` (Python/codecs.c, modelled in `CodecsErr.lean`).

A C string is modelled as `Option (List Nat)`: `none` for NULL, otherwise the units before its
terminating NUL (bytes for `char *`, wide characters for `wchar_t *`). `strcmp(a, b) == 0` and
`wcscmp(a, b) == 0` hold exactly when the units before the NULs are the same.

The writer: `PyBytesWriter_GrowAndUpdatePointer` (Objects/bytesobject.c:4026-4035) calls
`PyBytesWriter_Grow` (:3993-4023), whose check `grow > PY_SSIZE_T_MAX - writer->size` is written
out, then `byteswriter_resize` (:3730-3798) with its own steps: nothing when the buffer is already
big enough, the 25% overallocation when the writer asks for it and it fits, then the bytes
object's size check `size > PY_SSIZE_T_MAX - PyBytesObject_SIZE`, which raises
`OverflowError('byte string is too large')` (`_PyBytes_FromSize` :101-105, `bytes_resize_inplace`
:3371-3375), and only then the allocation, whose refusal (`MemoryError`) is the oracle `refuse`
(a parameter of every theorem, not assumed away).
-/

namespace PyLean.UnicodeObj.FastErr

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-! ## Handler names -/

/-- `_Py_error_handler`, Include/internal/pycore_interp_structs.h:676-686 (the members these functions
return; `_Py_ERROR_UNKNOWN` is never returned by them). -/
inductive ErrH where
  | strict | surrogateescape | replace | ignore | backslashreplace | surrogatepass
  | xmlcharrefreplace | other
  deriving Repr, DecidableEq

/-- `strcmp(a, b) == 0` / `wcscmp(a, b) == 0` for a C string `a` (its units before the NUL) and
a literal `b`. -/
def cStrEq (a : List Nat) (b : String) : Bool := a == lit b

/-- `_Py_GetErrorHandler`, unicodeobject.c:468-493: the NULL / `"strict"` test (:471-473), then
the six other names in source order (:474-491), else `_Py_ERROR_OTHER` (:492). -/
def getErrorHandlerC (errors : Option (List Nat)) : ErrH :=
  if errors.isNone || cStrEq (errors.getD []) "strict" then .strict
  else
    let e := errors.getD []
    if cStrEq e "surrogateescape" then .surrogateescape
    else if cStrEq e "replace" then .replace
    else if cStrEq e "ignore" then .ignore
    else if cStrEq e "backslashreplace" then .backslashreplace
    else if cStrEq e "surrogatepass" then .surrogatepass
    else if cStrEq e "xmlcharrefreplace" then .xmlcharrefreplace
    else .other

/-- `get_error_handler_wide`, unicodeobject.c:496-521: the same tests with `wcscmp` against
`L"..."` literals (:499-519), else `_Py_ERROR_OTHER` (:520). -/
def getErrorHandlerWide (errors : Option (List Nat)) : ErrH :=
  if errors.isNone || cStrEq (errors.getD []) "strict" then .strict
  else
    let e := errors.getD []
    if cStrEq e "surrogateescape" then .surrogateescape
    else if cStrEq e "replace" then .replace
    else if cStrEq e "ignore" then .ignore
    else if cStrEq e "backslashreplace" then .backslashreplace
    else if cStrEq e "surrogatepass" then .surrogatepass
    else if cStrEq e "xmlcharrefreplace" then .xmlcharrefreplace
    else .other

/-- The seven standard handlers that have a fast path, by name (Doc/library/codecs.rst, "Error
Handlers"; `namereplace` is the eighth standard handler and has none). -/
def fastNames : List (String × ErrH) :=
  [("strict", .strict), ("surrogateescape", .surrogateescape), ("replace", .replace),
   ("ignore", .ignore), ("backslashreplace", .backslashreplace),
   ("surrogatepass", .surrogatepass), ("xmlcharrefreplace", .xmlcharrefreplace)]

/-- What a name means: NULL is the default `strict`; a name is its fast handler when it is
exactly (case and all) one of the seven names, and `_Py_ERROR_OTHER` otherwise, so the codec looks
it up in the registry. -/
def nameSpec (errors : Option (List Nat)) : ErrH :=
  match errors with
  | none => .strict
  | some e => ((fastNames.find? fun p => lit p.1 == e).map (·.2)).getD .other

/-- `_Py_GetErrorHandler` and `get_error_handler_wide` both classify every C string (NULL
included) by `nameSpec`: the exact name of one of the seven handlers, case-sensitive and whole
(no prefix, no trailing text), else `_Py_ERROR_OTHER`; and the two agree. -/
def ErrorHandlerExact : Prop :=
  ∀ errors : Option (List Nat),
    getErrorHandlerC errors = nameSpec errors ∧ getErrorHandlerWide errors = nameSpec errors

theorem getErrorHandler_spec (errors : Option (List Nat)) : getErrorHandlerC errors = nameSpec errors := by
  cases errors with
  | none => rfl
  | some e =>
    simp only [getErrorHandlerC, nameSpec, fastNames, cStrEq, Option.isNone_some, Option.getD_some,
      Bool.false_or, List.find?_cons, List.find?_nil]
    by_cases h1 : lit "strict" = e
    · subst h1; decide
    by_cases h2 : lit "surrogateescape" = e
    · subst h2; decide
    by_cases h3 : lit "replace" = e
    · subst h3; decide
    by_cases h4 : lit "ignore" = e
    · subst h4; decide
    by_cases h5 : lit "backslashreplace" = e
    · subst h5; decide
    by_cases h6 : lit "surrogatepass" = e
    · subst h6; decide
    by_cases h7 : lit "xmlcharrefreplace" = e
    · subst h7; decide
    have n1 : (e == lit "strict") = false := beq_eq_false_iff_ne.mpr (Ne.symm h1)
    have n2 : (e == lit "surrogateescape") = false := beq_eq_false_iff_ne.mpr (Ne.symm h2)
    have n3 : (e == lit "replace") = false := beq_eq_false_iff_ne.mpr (Ne.symm h3)
    have n4 : (e == lit "ignore") = false := beq_eq_false_iff_ne.mpr (Ne.symm h4)
    have n5 : (e == lit "backslashreplace") = false := beq_eq_false_iff_ne.mpr (Ne.symm h5)
    have n6 : (e == lit "surrogatepass") = false := beq_eq_false_iff_ne.mpr (Ne.symm h6)
    have n7 : (e == lit "xmlcharrefreplace") = false := beq_eq_false_iff_ne.mpr (Ne.symm h7)
    have m1 : (lit "strict" == e) = false := beq_eq_false_iff_ne.mpr h1
    have m2 : (lit "surrogateescape" == e) = false := beq_eq_false_iff_ne.mpr h2
    have m3 : (lit "replace" == e) = false := beq_eq_false_iff_ne.mpr h3
    have m4 : (lit "ignore" == e) = false := beq_eq_false_iff_ne.mpr h4
    have m5 : (lit "backslashreplace" == e) = false := beq_eq_false_iff_ne.mpr h5
    have m6 : (lit "surrogatepass" == e) = false := beq_eq_false_iff_ne.mpr h6
    have m7 : (lit "xmlcharrefreplace" == e) = false := beq_eq_false_iff_ne.mpr h7
    simp [n1, n2, n3, n4, n5, n6, n7, m1, m2, m3, m4, m5, m6, m7]

theorem getErrorHandlerWide_eq (errors : Option (List Nat)) :
    getErrorHandlerWide errors = getErrorHandlerC errors := rfl

theorem errorHandlerExact_proven : ErrorHandlerExact := fun e =>
  ⟨getErrorHandler_spec e, (getErrorHandlerWide_eq e).trans (getErrorHandler_spec e)⟩

/-- Wrong functions the statement rejects (each checked on 3.15.2 through the encoders, see the
`fe_name` difftest): a case-insensitive compare (`"Strict"` is `other`), a prefix compare
(`"strictly"` is `other`), NULL as `other`, `namereplace` given a fast path. -/
theorem errorHandler_wrong :
    nameSpec (some (lit "Strict")) = .other ∧ nameSpec (some (lit "strictly")) = .other ∧
    nameSpec none = .strict ∧ nameSpec (some (lit "namereplace")) = .other ∧
    nameSpec (some (lit "surrogatepass")) = .surrogatepass := by decide

/-! ## The bytes writer -/

/-- The part of a `PyBytesWriter` (Include/internal/pycore_bytesobject.h:96-102, bytes mode:
`use_bytearray` is 0 for both encoders, `PyBytesWriter_Create` at unicodeobject.c:7269 and
codecs.h:289) these helpers see: `writer->size`, the bytes before the write pointer `str`, the
buffer (`obj`: `none` for the 256-byte `small_buffer`, `some n` for the writer's bytes object of
`n` bytes) and `writer->overallocate`, which the caller sets before the call (unicodeobject.c:7296,
codecs.h:330). -/
structure BW where
  size : Nat
  out : List Nat
  obj : Option Nat := none
  overallocate : Bool := false
  deriving Repr, DecidableEq

/-- `byteswriter_allocated(writer)`, bytesobject.c:3680-3692 (bytes mode): `sizeof(small_buffer)`,
256, without an object, else the object's size. -/
def BW.alloc (w : BW) : Nat := w.obj.getD 256

def memoryErr : PyExc := .named "MemoryError" ""

/-- `PyBytesObject_SIZE`, `offsetof(PyBytesObject, ob_sval) + 1` (bytesobject.c:30;
`bytes.__basicsize__` is 33 on 3.15.2). -/
def bytesHeader : Int := 33

/-- The `OverflowError` of `_PyBytes_FromSize` (bytesobject.c:101-105) and `bytes_resize_inplace`
(:3371-3375). -/
def bytesTooLargeErr : PyExc := .overflowError "byte string is too large"

/-- The size `byteswriter_resize` asks for with `resize` set (:3741-3745): a quarter more
(`OVERALLOCATE_FACTOR` 4, :3722-3728, not Windows) when `writer->overallocate` is set and
`size <= PY_SSIZE_T_MAX - size / 4`, else `size`. -/
def overalloc (oa : Bool) (size : Nat) : Nat :=
  if oa = true ∧ (size : Int) ≤ ssizeMax - (size / 4 : Nat) then size + size / 4 else size

/-- `byteswriter_resize(writer, size, 1)`, bytesobject.c:3730-3798, bytes mode: nothing when
`size <= byteswriter_allocated(writer)` (:3735-3739); the overallocation (:3741-3745); then with an
object `_PyBytes_ResizeKeepOnError(&writer->obj, size)` (:3756-3760, :3417-3471), and without one
`PyBytes_FromStringAndSize(NULL, size)` (:3776-3780, :123-149). Every branch either path can take
here goes through the same two steps: the size check `size > PY_SSIZE_T_MAX - PyBytesObject_SIZE`
(`OverflowError`, `bytes_resize_inplace` :3358-3401, check :3371-3375, for the writer's own uniquely referenced,
never hashed object, else `_PyBytes_FromSize` :101-105), then `PyObject_Realloc` (:3382) or
`PyObject_Malloc` (:111), which the oracle `refuse realloc n` may refuse (`MemoryError`; `realloc` says
whether the writer had an object). The early exits of `_PyBytes_ResizeKeepOnError` (same size
:3428-3434, empty object :3436-3444, size 0 :3446-3450) and of `PyBytes_FromStringAndSize` (size
0 or 1, :132-139) are not reached: the new size exceeds the old allocation, which is at least
256. -/
def bwResize (refuse : Bool → Nat → Bool) (w : BW) (size : Nat) : Py BW :=
  if size ≤ w.alloc then .ok w
  else
    let size := overalloc w.overallocate size
    if (size : Int) > ssizeMax - bytesHeader then .error bytesTooLargeErr
    else if refuse w.obj.isSome size then .error memoryErr
    else .ok { w with obj := some size }

/-- `PyBytesWriter_GrowAndUpdatePointer(writer, size, str)` (bytesobject.c:4026-4035) for a
`size >= 0`: `PyBytesWriter_Grow` (:3993-4023): nothing for 0 (:3998-4001), `PyErr_NoMemory()`
when `grow > PY_SSIZE_T_MAX - writer->size` (:4003-4008), then `byteswriter_resize(writer, size,
1)` (:4017-4019) and `writer->size = size` (:4020). -/
def bwGrow (refuse : Bool → Nat → Bool) (w : BW) (grow : Nat) : Py BW :=
  if grow = 0 then .ok w
  else if (grow : Int) > ssizeMax - w.size then .error memoryErr
  else
    match bwResize refuse w (w.size + grow) with
    | .error e => .error e
    | .ok w' => .ok { w' with size := w.size + grow }

/-- `Py_hexdigits[(ch >> k) & 0xf]`, Python/codecs.c:28 (`Py_hexdigits` is `"0123456789abcdef"`). -/
def hexd (ch k : Nat) : Nat := hexLower ((ch >>> k) &&& 0xf)

/-- `"encoded result is too long for a Python string"` (:789-790, :864-865). -/
def tooLong : PyExc := .overflowError "encoded result is too long for a Python string"

/-! ## backslashreplace -/

/-- `incr` of :779-787. -/
def bsIncrC (ch : Nat) : Nat := if ch < 0x100 then 2 + 2 else if ch < 0x10000 then 2 + 4 else 2 + 8

/-- The `determine replacement size` loop, :776-794: the overflow check before each addition. -/
def bsSize : List Nat → Nat → Py Nat
  | [], size => .ok size
  | ch :: t, size =>
    if (size : Int) > ssizeMax - bsIncrC ch then .error tooLong
    else bsSize t (size + bsIncrC ch)

/-- The bytes the `generate replacement` loop writes for one character, :803-823. -/
def bsGen (ch : Nat) : List Nat :=
  [92] ++
  (if ch ≥ 0x00010000 then [85, hexd ch 28, hexd ch 24, hexd ch 20, hexd ch 16, hexd ch 12, hexd ch 8]
   else if ch ≥ 0x100 then [117, hexd ch 12, hexd ch 8]
   else [120]) ++
  [hexd ch 4, hexd ch 0]

/-- `backslashreplace(writer, str, unicode, collstart, collend)`, unicodeobject.c:762-825: the size
loop (:776-794), the grow (:796-799), then the bytes of `unicode[collstart:collend]` appended at
`str` (:802-823). -/
def backslashreplaceC (refuse : Bool → Nat → Bool) (input : Str) (collstart collend : Nat) (w : BW) :
    Py BW := do
  let run := (input.drop collstart).take (collend - collstart)
  let size ← bsSize run 0
  let w ← bwGrow refuse w size
  pure { w with out := w.out ++ run.flatMap bsGen }

/-! ## xmlcharrefreplace -/

/-- `incr` of :846-862. -/
def xmlIncrC (ch : Nat) : Nat :=
  if ch < 10 then 2 + 1 + 1 else if ch < 100 then 2 + 2 + 1 else if ch < 1000 then 2 + 3 + 1
  else if ch < 10000 then 2 + 4 + 1 else if ch < 100000 then 2 + 5 + 1
  else if ch < 1000000 then 2 + 6 + 1 else 2 + 7 + 1

/-- The size loop, :843-869. -/
def xmlSize : List Nat → Nat → Py Nat
  | [], size => .ok size
  | ch :: t, size =>
    if (size : Int) > ssizeMax - xmlIncrC ch then .error tooLong
    else xmlSize t (size + xmlIncrC ch)

/-- `%d` of a non-negative `int`: its decimal digits, most significant first, no leading zero
(`"0"` for 0). `acc` holds the digits already produced. -/
def cDec : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := (48 + n % 10) :: acc
    if n / 10 = 0 then acc' else cDec fuel (n / 10) acc'

/-- `snprintf(buffer, sizeof(buffer), "&#%d;", ch)` copied to the writer, :883-888 (the buffer
holds 11 bytes and a `str` character needs at most 10 with the NUL, so nothing is cut). -/
def xmlGen (ch : Nat) : List Nat := [38, 35] ++ cDec (ch + 1) ch [] ++ [59]

/-- `xmlcharrefreplace(writer, str, unicode, collstart, collend)`, unicodeobject.c:829-891: the
size loop (:843-869), the grow (:871-874), then `&#%d;` per character (:877-889). -/
def xmlcharrefreplaceC (refuse : Bool → Nat → Bool) (input : Str) (collstart collend : Nat) (w : BW) :
    Py BW := do
  let run := (input.drop collstart).take (collend - collstart)
  let size ← xmlSize run 0
  let w ← bwGrow refuse w size
  pure { w with out := w.out ++ run.flatMap xmlGen }

/-! ## Properties -/

/-- The run the helpers replace. -/
def runOf (input : Str) (collstart collend : Nat) : Str :=
  (input.drop collstart).take (collend - collstart)

/-- The UnicodeEncodeError object an encoder would hand the registered handler for the same run:
`object` is the string, `start`/`end` the run (`make_encode_exception`, :7145-7168). -/
def encExc (cls : String) (input : Str) (collstart collend : Nat) : ExcObj :=
  { cls := cls, tpName := cls, clsRepr := cls, encoding := .str (lit "ascii"), object := .str input,
    start := collstart, stop := collend }

/-- Shared shape of the two results, written out: with `n` the replacement's size and `total =
writer->size + n`, `OverflowError('encoded result is too long ...')` when `n` exceeds
`PY_SSIZE_T_MAX`; nothing to grow for `n = 0`; `MemoryError` when `n > PY_SSIZE_T_MAX -
writer->size`; no allocation when `total` fits the buffer; otherwise, with `req` the overallocated
`total`, `OverflowError('byte string is too large')` when `req > PY_SSIZE_T_MAX - 33`, else
`MemoryError` when the allocator refuses `req` bytes, else the writer owns a `req`-byte object. In
every success the writer's size is `total` and the bytes are appended. -/
def helperSpec (refuse : Bool → Nat → Bool) (n : Nat) (bytes : List Nat) (w : BW) : Py BW :=
  let total := w.size + n
  let req := overalloc w.overallocate total
  if (n : Int) > ssizeMax then .error tooLong
  else if n = 0 then .ok { w with out := w.out ++ bytes }
  else if (n : Int) > ssizeMax - w.size then .error memoryErr
  else if total ≤ w.obj.getD 256 then .ok { w with size := total, out := w.out ++ bytes }
  else if (req : Int) > ssizeMax - 33 then .error bytesTooLargeErr
  else if refuse w.obj.isSome req then .error memoryErr
  else .ok { w with size := total, out := w.out ++ bytes, obj := some req }

/-- `backslashreplace`, for every allocator, string, writer and run `collstart < collend <=
len(unicode)` (what both callers pass: the run of unencodable characters, :7288-7293 and
codecs.h:323-327): with `n` the replacement's size summed over the run, `OverflowError` when `n`
exceeds `PY_SSIZE_T_MAX` (the per-character check fires exactly then), else the writer grows by `n`
as `helperSpec` writes out (`MemoryError` past `PY_SSIZE_T_MAX - writer->size`; past the buffer,
`OverflowError('byte string is too large')` when the overallocated size exceeds `PY_SSIZE_T_MAX -
33`, else `MemoryError` when the allocator refuses it), and exactly `n` bytes are written: `\xhh`, `\uhhhh` or `\Uhhhhhhhh` per character. Twin: for every run of at
most `PY_SSIZE_T_MAX / 10` characters (where `codecs.backslashreplace_errors` does not cut the
range, codecs.c:982-986), the registered handler, given the `UnicodeEncodeError` of that run (any
subclass), returns the same characters as a `str` and resumes at `collend`. -/
def BackslashreplaceExact : Prop :=
  ∀ (refuse : Bool → Nat → Bool) (input : Str) (collstart collend : Nat) (w : BW),
    collstart < collend → collend ≤ input.length →
    let run := runOf input collstart collend
    let n := (run.map bsIncrC).sum
    backslashreplaceC refuse input collstart collend w = helperSpec refuse n (run.flatMap bsGen) w ∧
    (run.flatMap bsGen).length = n ∧
    run.flatMap bsGen = run.flatMap writeUnicodeHex ∧
    ∀ (H : Hier) (cls : String), H.isEnc cls = true → collend - collstart ≤ ssizeMaxN / 10 →
      (backslashReplaceErrors H (encExc cls input collstart collend)).map Body.result =
        .ok (.str (run.flatMap bsGen), collend)

/-- `xmlcharrefreplace`, for every allocator, string of code points up to U+10FFFF (the `str`
invariant), writer and run as above: `OverflowError` when the summed size `n` exceeds
`PY_SSIZE_T_MAX`, else the grow by `n` of `helperSpec` (with its `MemoryError`s and the bytes
object's `OverflowError('byte string is too large')`) and exactly `n` bytes written: `&#` and the decimal code
point and `;` per character. Twin: for every run of at most `PY_SSIZE_T_MAX / 10` characters
(codecs.c:915-919), `codecs.xmlcharrefreplace_errors` on the same `UnicodeEncodeError` returns the
same characters and resumes at `collend`. -/
def XmlcharrefreplaceExact : Prop :=
  ∀ (refuse : Bool → Nat → Bool) (input : Str) (collstart collend : Nat) (w : BW),
    Str.Valid input → collstart < collend → collend ≤ input.length →
    let run := runOf input collstart collend
    let n := (run.map xmlIncrC).sum
    xmlcharrefreplaceC refuse input collstart collend w = helperSpec refuse n (run.flatMap xmlGen) w ∧
    (run.flatMap xmlGen).length = n ∧
    run.flatMap xmlGen = run.flatMap xmlBlock ∧
    ∀ (H : Hier) (cls : String), H.isEnc cls = true → collend - collstart ≤ ssizeMaxN / 10 →
      (xmlCharRefReplaceErrors H (encExc cls input collstart collend)).map Body.result =
        .ok (.str (run.flatMap xmlGen), collend)

/-! ### Proofs -/

/-- A size loop with per-character increment `f` raises exactly when the total exceeds
`PY_SSIZE_T_MAX`. -/
theorem sizeLoop_eq (f : Nat → Nat) (loop : List Nat → Nat → Py Nat)
    (hnil : ∀ s, loop [] s = .ok s)
    (hcons : ∀ ch t s, loop (ch :: t) s =
      if (s : Int) > ssizeMax - f ch then .error tooLong else loop t (s + f ch)) :
    ∀ (run : List Nat) (s : Nat), (s : Int) ≤ ssizeMax →
      loop run s = if ((s + (run.map f).sum : Nat) : Int) > ssizeMax then .error tooLong
        else .ok (s + (run.map f).sum) := by
  intro run
  induction run with
  | nil => intro s hs; simp [hnil]; omega
  | cons ch t ih =>
    intro s hs
    rw [hcons]
    simp only [List.map_cons, List.sum_cons]
    by_cases h : (s : Int) > ssizeMax - f ch
    · simp only [h, ite_true]
      have : ((s + (f ch + (t.map f).sum) : Nat) : Int) > ssizeMax := by push_cast; omega
      rw [if_pos this]
    · simp only [h, ite_false]
      rw [ih (s + f ch) (by push_cast; omega)]
      have e : s + f ch + (t.map f).sum = s + (f ch + (t.map f).sum) := by omega
      rw [e]

theorem bsSize_eq (run : List Nat) :
    bsSize run 0 = if (((run.map bsIncrC).sum : Nat) : Int) > ssizeMax then .error tooLong
      else .ok (run.map bsIncrC).sum := by
  have := sizeLoop_eq bsIncrC bsSize (fun _ => rfl) (fun _ _ _ => rfl) run 0 (by decide)
  simpa using this

theorem xmlSize_eq (run : List Nat) :
    xmlSize run 0 = if (((run.map xmlIncrC).sum : Nat) : Int) > ssizeMax then .error tooLong
      else .ok (run.map xmlIncrC).sum := by
  have := sizeLoop_eq xmlIncrC xmlSize (fun _ => rfl) (fun _ _ _ => rfl) run 0 (by decide)
  simpa using this

theorem helper_eq (refuse : Bool → Nat → Bool) (run : List Nat) (f : Nat → Nat) (gen : Nat → List Nat)
    (size : Py Nat) (w : BW)
    (hs : size = if (((run.map f).sum : Nat) : Int) > ssizeMax then .error tooLong
      else .ok (run.map f).sum) :
    (do let size ← size; let w ← bwGrow refuse w size; pure { w with out := w.out ++ run.flatMap gen }
      : Py BW) = helperSpec refuse (run.map f).sum (run.flatMap gen) w := by
  subst hs
  unfold helperSpec bwGrow bwResize BW.alloc bytesHeader
  dsimp only
  generalize (run.map f).sum = n
  by_cases h : ((n : Nat) : Int) > ssizeMax
  · simp only [h, ite_true, bind, Except.bind]
  · simp only [h, ite_false, bind, Except.bind]
    by_cases h0 : n = 0
    · simp only [h0, ite_true, pure, Except.pure]
    · simp only [h0, ite_false]
      by_cases h1 : ((n : Nat) : Int) > ssizeMax - w.size
      · simp only [h1, ite_true]
      · simp only [h1, ite_false]
        by_cases h2 : w.size + n ≤ w.obj.getD 256
        · simp only [h2, ite_true, pure, Except.pure]
        · simp only [h2, ite_false]
          by_cases h3 : ((overalloc w.overallocate (w.size + n) : Nat) : Int) > ssizeMax - 33
          · simp only [h3, ite_true]
          · simp only [h3, ite_false]
            by_cases h4 : refuse w.obj.isSome (overalloc w.overallocate (w.size + n)) = true
            · simp only [h4, ite_true]
            · simp only [h4, Bool.false_eq_true, ite_false, pure, Except.pure]

theorem bsGen_length (ch : Nat) : (bsGen ch).length = bsIncrC ch := by
  unfold bsGen bsIncrC
  by_cases h1 : ch < 0x100
  · have : ¬ ch ≥ 0x10000 := by omega
    have : ¬ ch ≥ 0x100 := by omega
    simp [*]
  · by_cases h2 : ch < 0x10000
    · have : ¬ ch ≥ 0x10000 := by omega
      have : ch ≥ 0x100 := by omega
      simp [*]
    · have : ch ≥ 0x10000 := by omega
      simp [*]

theorem flatMap_length (gen : Nat → List Nat) (f : Nat → Nat) (h : ∀ c, (gen c).length = f c) :
    ∀ run : List Nat, (run.flatMap gen).length = (run.map f).sum := by
  intro run
  induction run with
  | nil => rfl
  | cons c t ih => simp [List.flatMap_cons, h, ih]

theorem bsGen_eq (ch : Nat) : bsGen ch = writeUnicodeHex ch := by
  unfold bsGen writeUnicodeHex hexd hexAt
  rfl

/-- `getParams` on a run inside the string reads the run as it is. -/
theorem getParams_run (input : Str) (collstart collend : Nat) (cls : String)
    (h1 : collstart < collend) (h2 : collend ≤ input.length) :
    getParams (encExc cls input collstart collend) false =
      .ok ⟨input, input.length, collstart, collend, collend - collstart⟩ := by
  simp only [getParams, encExc, asAttr, bind, Except.bind, pure, Except.pure]
  unfold adjustStart adjustEnd adjustLen
  have a1 : ¬ ((collstart : Int) < 0) := by omega
  have a2 : ¬ ((collstart : Int) ≥ (input.length : Int)) := by omega
  have a3 : ¬ ((collend : Int) < 1) := by omega
  have a4 : ¬ ((collend : Int) > (input.length : Int)) := by omega
  have a5 : ¬ ((collend : Int) - collstart < 0) := by omega
  simp only [a1, a2, a3, a4, a5, ite_false]
  congr 2 <;> omega

theorem guard_ok (input : Str) (collstart collend : Nat) (h : collend - collstart ≤ ssizeMaxN / 10) :
    guardRange (1 + 1 + 8) ⟨input, input.length, collstart, collend, collend - collstart⟩ =
      (collend, collend - collstart) := by
  unfold guardRange
  have : ¬ (collend - collstart > ssizeMaxN / (1 + 1 + 8)) := by simpa using h
  simp [this]

theorem backslashreplaceExact_proven : BackslashreplaceExact := by
  intro refuse input collstart collend w h1 h2
  refine ⟨?_, flatMap_length bsGen bsIncrC bsGen_length _, ?_, ?_⟩
  · exact helper_eq refuse _ bsIncrC bsGen _ w (bsSize_eq _)
  · exact congrArg (fun g => List.flatMap g _) (funext bsGen_eq)
  · intro H cls hE hg
    have hf : (fun c => bsGen c) = writeUnicodeHex := funext bsGen_eq
    simp only [backslashReplaceErrors, encExc] at *
    simp only [hE, ite_true, backslashEncode]
    have hp := getParams_run input collstart collend cls h1 h2
    simp only [encExc] at hp
    rw [hp]
    simp only [bind, Except.bind, pure, Except.pure, guard_ok input collstart collend hg,
      Except.map, Body.result, slice, runOf, hf]

/-! ### `%d` -/

theorem cDec_decFill : ∀ (k n : Nat) (acc : List Nat) (fuel : Nat), 1 ≤ k → k ≤ fuel →
    n < 10 ^ k → (k = 1 ∨ 10 ^ (k - 1) ≤ n) → cDec fuel n acc = decFill k n acc := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro n acc fuel _ hf hlt hge
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [cDec, decFill]
    by_cases hk : k = 0
    · subst hk
      have : n / 10 = 0 := by simp at hlt; omega
      simp only [this, ite_true]
      rfl
    · have hk1 : 10 ^ k ≤ n := by
        rcases hge with h | h
        · omega
        · simpa using h
      have hpos : 10 ^ (k - 1) * 10 = 10 ^ k := by
        rw [← Nat.pow_succ]; congr 1; omega
      have hd : n / 10 ≠ 0 := by
        have : 1 ≤ 10 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      simp only [hd, ite_false]
      apply ih (n / 10) _ fuel (by omega) (by omega)
      · rw [Nat.pow_succ] at hlt; omega
      · right; omega

theorem decFill_length : ∀ (k n : Nat) (acc : List Nat), (decFill k n acc).length = k + acc.length := by
  intro k
  induction k with
  | zero => intro n acc; simp [decFill]
  | succ k ih => intro n acc; simp only [decFill, ih]; simp; omega

theorem xmlGen_eq (ch : Nat) (h : ch ≤ maxUnicode) : xmlGen ch = xmlBlock ch ∧ (xmlGen ch).length = xmlIncrC ch := by
  have key : cDec (ch + 1) ch [] = decFill (nDecimalDigits ch) ch [] ∧ nDecimalDigits ch + 2 + 1 = xmlIncrC ch := by
    unfold nDecimalDigits xmlIncrC maxUnicode at *
    by_cases a1 : ch < 10
    · simp only [a1, ite_true]; exact ⟨cDec_decFill 1 ch [] _ (by omega) (by omega) (by simpa using a1) (by simp), by first | rfl | trivial⟩
    by_cases a2 : ch < 100
    · simp only [a1, a2, ite_true, ite_false]
      exact ⟨cDec_decFill 2 ch [] _ (by omega) (by omega) (by simpa using a2) (by right; simp; omega), by first | rfl | trivial⟩
    by_cases a3 : ch < 1000
    · simp only [a1, a2, a3, ite_true, ite_false]
      exact ⟨cDec_decFill 3 ch [] _ (by omega) (by omega) (by simpa using a3) (by right; simp; omega), by first | rfl | trivial⟩
    by_cases a4 : ch < 10000
    · simp only [a1, a2, a3, a4, ite_true, ite_false]
      exact ⟨cDec_decFill 4 ch [] _ (by omega) (by omega) (by simpa using a4) (by right; simp; omega), by first | rfl | trivial⟩
    by_cases a5 : ch < 100000
    · simp only [a1, a2, a3, a4, a5, ite_true, ite_false]
      exact ⟨cDec_decFill 5 ch [] _ (by omega) (by omega) (by simpa using a5) (by right; simp; omega), by first | rfl | trivial⟩
    by_cases a6 : ch < 1000000
    · simp only [a1, a2, a3, a4, a5, a6, ite_true, ite_false]
      exact ⟨cDec_decFill 6 ch [] _ (by omega) (by omega) (by simpa using a6) (by right; simp; omega), by first | rfl | trivial⟩
    · have a7 : ch < 10000000 := by omega
      simp only [a1, a2, a3, a4, a5, a6, a7, ite_true, ite_false]
      exact ⟨cDec_decFill 7 ch [] _ (by omega) (by omega) (by simpa using a7) (by right; simp; omega), by first | rfl | trivial⟩
  refine ⟨?_, ?_⟩
  · unfold xmlGen xmlBlock; rw [key.1]
  · unfold xmlGen; rw [key.1]; simp [decFill_length]; omega

theorem xmlcharrefreplaceExact_proven : XmlcharrefreplaceExact := by
  intro refuse input collstart collend w hv h1 h2
  have hrun : ∀ c ∈ runOf input collstart collend, c ≤ maxUnicode := fun c hc =>
    hv c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  have hmap : ∀ (l : List Nat), (∀ c ∈ l, c ≤ maxUnicode) → l.flatMap xmlGen = l.flatMap xmlBlock := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c t ih =>
      simp only [List.flatMap_cons]
      rw [(xmlGen_eq c (hl c List.mem_cons_self)).1, ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))]
  have hlen : ∀ (l : List Nat), (∀ c ∈ l, c ≤ maxUnicode) → (l.flatMap xmlGen).length = (l.map xmlIncrC).sum := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c t ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      rw [(xmlGen_eq c (hl c List.mem_cons_self)).2, ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))]
  refine ⟨?_, hlen _ hrun, hmap _ hrun, ?_⟩
  · exact helper_eq refuse _ xmlIncrC xmlGen _ w (xmlSize_eq _)
  · intro H cls hE hg
    simp only [xmlCharRefReplaceErrors, encExc] at *
    simp only [hE, Bool.not_true, Bool.false_eq_true, ite_false]
    have hp := getParams_run input collstart collend cls h1 h2
    simp only [encExc] at hp
    rw [hp]
    have hg' : guardRange (2 + 7 + 1) ⟨input, input.length, collstart, collend, collend - collstart⟩ =
        (collend, collend - collstart) := guard_ok input collstart collend hg
    simp only [bind, Except.bind, pure, Except.pure, hg', Except.map, Body.result, slice]
    rw [hmap _ hrun]
    rfl

/-- Wrong functions the statements reject, on 3.15.2 values (`fe_bs`, `fe_xml` difftest):
`\x` for every character below 0x10000 (`'\u20ac'.encode('ascii', 'backslashreplace')` is
`b'\\u20ac'`), upper-case hex (`'\xe9'` gives `b'\\xe9'`), the size of `\U` taken as 2+4 (the
written length would exceed the reservation: `bsGen 0x10000` has 10 bytes), a fixed width for
`&#%d;` (`'\xe9'.encode('ascii', 'xmlcharrefreplace')` is `b'&#233;'`, no zero padding), and the
check with `>=` (the size check fires only above `PY_SSIZE_T_MAX`). -/
theorem fastErr_wrong :
    bsGen 0x20ac = lit "\\u20ac" ∧ bsGen 0xe9 = lit "\\xe9" ∧ (bsGen 0x10000).length = 10 ∧
    bsGen 0x10ffff = lit "\\U0010ffff" ∧ xmlGen 0xe9 = lit "&#233;" ∧ xmlGen 0 = lit "&#0;" ∧
    xmlGen 0x10ffff = lit "&#1114111;" ∧ (xmlGen 0x10ffff).length = xmlIncrC 0x10ffff := by
  decide

/-- The bytes object's size check is reached (each value checked on 3.15.2 through
`_testcapi.PyBytesWriter(k).grow(g)`, the same `PyBytesWriter_Grow`; difftest `ctor_bw`), so a
writer that knows only `MemoryError` is rejected: a run whose replacement needs `PY_SSIZE_T_MAX - 20`
bytes in a fresh writer without overallocation raises `OverflowError('byte string is too large')`;
`PyBytesWriter(0).grow(7378697629483820620)` (overallocating, the quarter pushes it past
`PY_SSIZE_T_MAX - 33`) raises it too, while `grow(7378697629483820647)` (too big to overallocate,
below the check) goes to the allocator; `PyBytesWriter(1).grow(PY_SSIZE_T_MAX)` is `MemoryError`
from `PyBytesWriter_Grow`'s own check. -/
theorem bw_overflow_witness :
    helperSpec (fun _ _ => false) (9223372036854775807 - 20) [] { size := 0, out := [] } =
      .error bytesTooLargeErr ∧
    bwGrow (fun _ _ => false) { size := 0, out := [], overallocate := true } 7378697629483820620 =
      .error bytesTooLargeErr ∧
    bwGrow (fun _ _ => true) { size := 0, out := [], overallocate := true } 7378697629483820647 =
      .error memoryErr ∧
    bwGrow (fun _ _ => false) { size := 1, out := [], overallocate := true } 9223372036854775807 =
      .error memoryErr := by
  decide

end PyLean.UnicodeObj.FastErr
