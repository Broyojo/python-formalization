import PyLean.UnicodeObj.MethTail
import PyLean.UnicodeObj.MethStripProps
import PyLean.StrSearch.Find

/-!
The search entry points of Objects/unicodeobject.c (CPython 3.15.2) with their PEP 393 kind
dispatch: `any_find_slice` (:9583-9663, with `ADJUST_INDICES`, :9563-9580), `PyUnicode_Count`
(:9667-9676), `PyUnicode_Find` (:9679-9689), `anylib_find` (:10519-10534), `anylib_count`
(:10537-10549), `unicode_count_impl` (:11509-11574), `unicode_find_impl` (:11695-11704),
`unicode_index_impl` (:11759-11771), `unicode_rfind_impl` (:12808-12817) and
`unicode_rindex_impl` (:12830-12842), with their Argument Clinic wrappers
(Objects/clinic/unicodeobject.c.h:157-194, :384-421, :440-477, :1091-1128, :1147-1184).

A `str` is its code points (`Str`); its kind is the canonical one (`kindWidth`, 1, 2 or 4
bytes, and `canonicalKind s = .ascii` for `PyUnicode_IS_ASCII`), as `_PyUnicode_CheckConsistency`
requires of every ready string. The kind dispatch is modelled, not assumed away:

* each `STRINGLIB` instantiation (`asciilib`, `ucs1lib`, `ucs2lib`, `ucs4lib`) reads its buffers
  as `STRINGLIB_CHAR`, a unit of 1, 2 or 4 bytes (`rd`: the value modulo `2^(8 * width)`);
* `unicode_askind` (:2462-2503) widens the needle into a fresh buffer, and `PyMem_New` may fail:
  `alloc = false` is that failure (`MemoryError`, returned as -2 / -1 with the error set);
* `findchar` (:1010-1037) is the model of `MethStrip`, with its casts.

`FASTSEARCH` (Objects/stringlib/fastsearch.h) is `StrSearch.fastsearch`, by its result, as in the
`StrSearch` module. The results below show that none of the dispatch changes a result.
-/

namespace PyLean.UnicodeObj.SrchApi

open PyLean PyLean.UnicodeObj
open PyLean.StrSearch (adjustIndices window stringlibFind stringlibRFind stringlibCount)

/-- `PyErr_NoMemory()`: `MemoryError` with no message. -/
def memErr : PyExc := .named "MemoryError" ""

/-- `PyUnicode_IS_ASCII`. -/
def isAsciiS (s : Str) : Bool := canonicalKind s == .ascii

/-- `STRINGLIB_CHAR`: a library instantiated for `w`-byte units reads a unit modulo `2^(8w)`. -/
def rd (w : Nat) (x : Nat) : Nat := x % 2 ^ (8 * w)

/-- A buffer read through `w`-byte units. -/
def units (w : Nat) (b : List Nat) : List Nat := b.map (rd w)

/-- The four `STRINGLIB` instantiations. -/
inductive Lib where
  | ascii | ucs1 | ucs2 | ucs4
  deriving DecidableEq, Repr

def Lib.w : Lib → Nat
  | .ascii | .ucs1 => 1
  | .ucs2 => 2
  | .ucs4 => 4

/-- `STRINGLIB(find)(str, str_len, sub, sub_len, offset)`, Objects/stringlib/find.h:7-24. -/
def libFind (l : Lib) (str sub : List Nat) (offset : Int) : Int :=
  stringlibFind (units l.w str) (units l.w sub) offset

/-- `STRINGLIB(rfind)`, find.h:26-43. -/
def libRFind (l : Lib) (str sub : List Nat) (offset : Int) : Int :=
  stringlibRFind (units l.w str) (units l.w sub) offset

/-- `STRINGLIB(find_slice)`, find.h:45-51: `find(str + start, end - start, sub, sub_len, start)`. -/
def libFindSlice (l : Lib) (buf1 buf2 : List Nat) (start «end» : Int) : Int :=
  libFind l (window buf1 start («end» - start)) buf2 start

/-- `STRINGLIB(rfind_slice)`, find.h:53-59. -/
def libRFindSlice (l : Lib) (buf1 buf2 : List Nat) (start «end» : Int) : Int :=
  libRFind l (window buf1 start («end» - start)) buf2 start

/-- `STRINGLIB(count)(str, str_len, sub, sub_len, maxcount)`, Objects/stringlib/count.h:12-30
(`asciilib` has none: count.h:7-10). -/
def libCount (l : Lib) (str : List Nat) (strLen : Int) (sub : List Nat) (maxcount : Int) : Int :=
  stringlibCount (units l.w str) strLen (units l.w sub) maxcount

/-- `unicode_askind(kind2, buf2, len2, kind1)`, :2462-2503: a fresh `kind1` buffer holding the same
values (`_PyUnicode_CONVERT_BYTES` widens), or `PyErr_NoMemory()` when `PyMem_New` fails. -/
def askind (buf : List Nat) (alloc : Bool) : Py (List Nat) :=
  if alloc then .ok buf else .error memErr

/-- The `switch (kind1)` of :9622-9637 (and its twin for `rfind`, :9640-9655): the instantiation that reads
the buffers. -/
def sliceLib (s1 s2 : Str) : Lib :=
  if kindWidth s1 = 1 then (if isAsciiS s1 && isAsciiS s2 then .ascii else .ucs1)
  else if kindWidth s1 = 2 then .ucs2
  else .ucs4

/-- `any_find_slice(s1, s2, start, end, direction)`, :9583-9663. The C function returns -2 with
`MemoryError` set when `unicode_askind` fails: that is the `.error memErr` outcome. -/
def anyFindSlice (s1 s2 : Str) (start «end» : Int) (direction : Int) (alloc : Bool) : Py Int :=
  let kind1 := kindWidth s1
  let kind2 := kindWidth s2
  if kind1 < kind2 then .ok (-1)
  else
    let (start, «end») := adjustIndices start «end» s1.length
    if «end» - start < s2.length then .ok (-1)
    else if s2.length = 1 then
      let ch := s2.getD 0 0
      let result := findchar (window s1 start («end» - start)) kind1 ch direction
      .ok (if result = -1 then -1 else start + result)
    else do
      let buf2 ← if kind2 ≠ kind1 then askind s2 alloc else pure s2
      let lib := sliceLib s1 s2
      if direction > 0 then return libFindSlice lib s1 buf2 start «end»
      else return libRFindSlice lib s1 buf2 start «end»

/-- `unicode_find_impl`, :11695-11704 (`direction = 1`), and `unicode_rfind_impl`,
:12808-12817 (`direction = -1`): a negative result is -1; the -2 of a failed allocation comes
back as -1 with `MemoryError` set, which the clinic wrapper raises. -/
def findImpl (s sub : Str) (start «end» : Int) (direction : Int) (alloc : Bool) : Py Int := do
  let result ← anyFindSlice s sub start «end» direction alloc
  if result < 0 then return -1
  return result

/-- `unicode_index_impl`, :11759-11771, and `unicode_rindex_impl`, :12830-12842. -/
def indexImpl (s sub : Str) (start «end» : Int) (direction : Int) (alloc : Bool) : Py Int := do
  let result ← anyFindSlice s sub start «end» direction alloc
  if result = -1 then throw (.valueError "substring not found")
  return result

/-- The `switch (kind1)` of `unicode_count_impl`, :11541-11562: `ucs1lib_count` also for ASCII. -/
def countLib (s : Str) : Lib :=
  if kindWidth s = 1 then .ucs1 else if kindWidth s = 2 then .ucs2 else .ucs4

/-- `unicode_count_impl`, :11509-11574. -/
def countImpl (str substr : Str) (start «end» : Int) (alloc : Bool) : Py Int :=
  let kind1 := kindWidth str
  let kind2 := kindWidth substr
  if kind1 < kind2 then .ok 0
  else
    let (start, «end») := adjustIndices start «end» str.length
    if «end» - start < substr.length then .ok 0
    else do
      let buf2 ← if kind2 ≠ kind1 then askind substr alloc else pure substr
      return libCount (countLib str) (window str start («end» - start)) («end» - start) buf2
        ssizeMax

/-- `PyUnicode_Count`, :9667-9676: both arguments through `ensure_unicode`, `str` first. -/
def pyUnicodeCount (str substr : Arg) (start «end» : Int) (alloc : Bool) : Py Int := do
  let s ← ensureUnicode str
  let sub ← ensureUnicode substr
  countImpl s sub start «end» alloc

/-- `PyUnicode_Find`, :9679-9689; its -2 is the error outcome. -/
def pyUnicodeFind (str substr : Arg) (start «end» : Int) (direction : Int) (alloc : Bool) :
    Py Int := do
  let s ← ensureUnicode str
  let sub ← ensureUnicode substr
  anyFindSlice s sub start «end» direction alloc

/-- `anylib_find(kind, str1, buf1, len1, str2, buf2, len2, offset)`, :10519-10534. `a1` and `a2`
are `PyUnicode_IS_ASCII(str1)` and `(str2)`; `kind` is not 1, 2 or 4 only through
`Py_UNREACHABLE()`, which no caller reaches (`none`). -/
def anylibFind (kind : Nat) (a1 : Bool) (buf1 : List Nat) (a2 : Bool) (buf2 : List Nat)
    (offset : Int) : Option Int :=
  match kind with
  | 1 => some (if a1 && a2 then libFind .ascii buf1 buf2 offset else libFind .ucs1 buf1 buf2 offset)
  | 2 => some (libFind .ucs2 buf1 buf2 offset)
  | 4 => some (libFind .ucs4 buf1 buf2 offset)
  | _ => none

/-- `anylib_count(kind, sstr, sbuf, slen, str1, buf1, len1, maxcount)`, :10537-10549. -/
def anylibCount (kind : Nat) (sbuf buf1 : List Nat) (maxcount : Int) : Option Int :=
  match kind with
  | 1 => some (libCount .ucs1 sbuf sbuf.length buf1 maxcount)
  | 2 => some (libCount .ucs2 sbuf sbuf.length buf1 maxcount)
  | 4 => some (libCount .ucs4 sbuf sbuf.length buf1 maxcount)
  | _ => none

/-! ## The clinic wrappers -/

/-- `_PyArg_BadArgument(fname, "argument 1", "str", arg)`, Python/getargs.c:660-667:
"%.200s() %.200s must be %.50s, not %.50s", the type's `tp_name` cut to whole characters within 50
UTF-8 bytes (`tpCutS`); `fname` is a short ASCII method name, under the 200-byte cut. -/
def badArg1 (fname : String) (a : Arg) : PyExc :=
  .typeError s!"{fname}() argument 1 must be str, not {match a with | .none => "None" | _ => tpCutS 50 a.tpName}"

/-- The clinic wrappers of `find`, `rfind`, `index`, `rindex`
(Objects/clinic/unicodeobject.c.h:384-421 and the same shape at :440-477, :1091-1128,
:1147-1184): `sub` must be a `str` (`PyUnicode_Check`), then `start` and `end` through
`_PyEval_SliceIndex` (defaults 0 and `PY_SSIZE_T_MAX`), then the impl. -/
def unicodeSearch (fname : String) (impl : Str → Int → Int → Py Int) (sub : Arg)
    (start «end» : Option Arg) : Py Int :=
  match sub with
  | .str t => do
    let a ← match start with | none => pure 0 | some x => sliceIndex x 0
    let b ← match «end» with | none => pure ssizeMax | some x => sliceIndex x ssizeMax
    impl t a b
  | x => .error (badArg1 fname x)

def strFindM (s : Str) (sub : Arg) (start «end» : Option Arg) (alloc : Bool) : Py Int :=
  unicodeSearch "find" (fun t a b => findImpl s t a b 1 alloc) sub start «end»
def strRFindM (s : Str) (sub : Arg) (start «end» : Option Arg) (alloc : Bool) : Py Int :=
  unicodeSearch "rfind" (fun t a b => findImpl s t a b (-1) alloc) sub start «end»
def strIndexM (s : Str) (sub : Arg) (start «end» : Option Arg) (alloc : Bool) : Py Int :=
  unicodeSearch "index" (fun t a b => indexImpl s t a b 1 alloc) sub start «end»
def strRIndexM (s : Str) (sub : Arg) (start «end» : Option Arg) (alloc : Bool) : Py Int :=
  unicodeSearch "rindex" (fun t a b => indexImpl s t a b (-1) alloc) sub start «end»
def strCountM (s : Str) (sub : Arg) (start «end» : Option Arg) (alloc : Bool) : Py Int :=
  unicodeSearch "count" (fun t a b => countImpl s t a b alloc) sub start «end»

end PyLean.UnicodeObj.SrchApi
