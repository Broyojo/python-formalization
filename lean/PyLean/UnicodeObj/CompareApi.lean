import PyLean.UnicodeObj.SearchApi
import PyLean.UnicodeObj.ObjectKinds
import PyLean.UnicodeObj.ObjectJoin
import PyLean.UnicodeObj.CodecUtf8

/-!
The comparison functions of Objects/unicodeobject.c (CPython 3.15.2): `unicode_compare`
(:10960-11073), `_PyUnicode_Equal` (:11077-11085), `PyUnicode_Equal` (:11089-11103),
`PyUnicode_Compare` (:11107-11121), `PyUnicode_CompareWithASCIIString` (:11124-11166),
`PyUnicode_EqualToUTF8` (:11169-11172), `PyUnicode_EqualToUTF8AndSize` (:11175-11242),
`_PyUnicode_EqualToASCIIString` (:11245-11260), `PyUnicode_RichCompare` (:11263-11295) and
`PyUnicode_Contains` (:11298-11354), with `unicode_eq` (Objects/stringlib/eq.h:6-22) as a callee.

The string data is modelled at the byte level where the C code reads bytes: a string's buffer is
its units in little-endian order (`dataBytes`, x86-64 and every platform CPython's tests run on;
the results below hold for any fixed byte order), `memcmp` compares unsigned bytes, `wmemcmp`
compares `wchar_t`, a signed 32-bit integer on glibc (`HAVE_WMEMCMP && SIZEOF_WCHAR_T == 4`), and
`PyUnicode_READ` past the last character reads the terminating NUL every compact string has
(`s.getD i 0`). A C string is a list of bytes: `strlen` stops at its first 0, reads past the end
see the terminator.

Objects are modelled by identity (`id`) and type; `str` subclasses pass `PyUnicode_Check` and
their `__eq__`/`__lt__` overrides are never called here. Two objects with the same `id` are the
same object (`IdsUnique`), a type invariant of identities.
-/

namespace PyLean.UnicodeObj.CmpApi

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.SrchApi

/-! ## Bytes and C comparisons -/

/-- The `n` little-endian bytes of a unit. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 256 :: leBytes n (x / 256)

/-- `PyUnicode_DATA(s)` as bytes: each unit in `PyUnicode_KIND(s)` bytes. -/
def dataBytes (s : Str) : List Nat := s.flatMap (leBytes (kindWidth s))

/-- The sign of the first difference of two sequences, or `none` when one is a prefix of the
other (the loop of `memcmp`, `wmemcmp`, `COMPARE`). -/
def cmpZ : List Int → List Int → Option Int
  | a :: as, b :: bs => if a = b then cmpZ as bs else some (if a < b then -1 else 1)
  | _, _ => none

/-- `memcmp(a, b, n)` normalised to -1, 0, 1: unsigned bytes. -/
def memcmp (a b : List Nat) (n : Nat) : Int :=
  match cmpZ ((a.take n).map Int.ofNat) ((b.take n).map Int.ofNat) with
  | some c => c
  | none => 0

/-- A 32-bit unit read as `wchar_t` (signed `int` on glibc). -/
def toWchar (x : Nat) : Int := if x < 2 ^ 31 then x else (x : Int) - 2 ^ 32

/-! ## `unicode_compare` and `unicode_eq` -/

/-- The `switch (kind1) { switch (kind2) ... }` of `unicode_compare`, :10989-11062, over the
first `len = min(len1, len2)` characters: `memcmp` of the bytes for two 1-byte strings,
`wmemcmp` for two 4-byte strings, `COMPARE(TYPE1, TYPE2)` (the loop of :10962-10975, reading
both as `Py_UCS4`) for the seven mixed pairs. `none`: no difference found. -/
def compareKinds (s1 s2 : Str) (len : Nat) : Option Int :=
  match kindWidth s1, kindWidth s2 with
  | 1, 1 =>
    let cmp := memcmp (dataBytes s1) (dataBytes s2) len
    if cmp < 0 then some (-1) else if cmp > 0 then some 1 else none
  | 4, 4 =>
    match cmpZ ((s1.take len).map toWchar) ((s2.take len).map toWchar) with
    | some c => if c < 0 then some (-1) else if c > 0 then some 1 else none
    | none => none
  | _, _ => cmpZ ((s1.take len).map Int.ofNat) ((s2.take len).map Int.ofNat)

/-- `unicode_compare(str1, str2)`, :10960-11073. -/
def unicodeCompareK (s1 s2 : Str) : Int :=
  let len := min s1.length s2.length
  match compareKinds s1 s2 len with
  | some c => c
  | none => if s1.length = s2.length then 0 else if s1.length < s2.length then -1 else 1

/-- `unicode_eq(str1, str2)`, Objects/stringlib/eq.h:6-22. -/
def unicodeEq (s1 s2 : Str) : Bool :=
  let len := s1.length
  if s2.length ≠ len then false
  else
    let kind := kindWidth s1
    if kindWidth s2 ≠ kind then false
    else memcmp (dataBytes s1) (dataBytes s2) (len * kind) = 0

/-! ## Objects -/

/-- An object handed to the comparison functions. -/
inductive CObj where
  /-- A `str`, or an instance of a `str` subclass named `tp` (`str` for `str` itself). -/
  | str (id : Nat) (tp : String) (s : Str)
  /-- Any other object: `tp` is `Py_TYPE(o)->tp_name`, `fq` its fully qualified name (what `%T`
  prints: the qualified name, prefixed by the module unless it is `builtins` or `__main__`). -/
  | other (id : Nat) (tp fq : String)

def CObj.id : CObj → Nat
  | .str i _ _ => i
  | .other i _ _ => i

def CObj.tpName : CObj → String
  | .str _ tp _ => tp
  | .other _ tp _ => tp

/-- `%T`. A `str` subclass is not needed here: `%T` only prints objects that are not `str`. -/
def CObj.fqName : CObj → String
  | .str _ tp _ => tp
  | .other _ _ fq => fq

/-- The identity invariant: one `id`, one object. -/
def IdsUnique (a b : CObj) : Prop := a.id = b.id → a = b

/-- `%.100s` of a type name. -/
def tp100 (n : String) : String := String.ofList (truncUtf8 100 n.toList)

/-- `_PyUnicode_Equal(str1, str2)`, :11077-11085: identity first, then `unicode_eq`. Both are
strings (asserted). -/
def pyUnicodeEqualPriv (i1 : Nat) (s1 : Str) (i2 : Nat) (s2 : Str) : Bool :=
  if i1 = i2 then true else unicodeEq s1 s2

/-- `PyUnicode_Equal(str1, str2)`, :11089-11103. -/
def pyUnicodeEqual (a b : CObj) : Py Bool :=
  match a with
  | .other _ _ fq => .error (.typeError s!"first argument must be str, not {fq}")
  | .str i1 _ s1 =>
    match b with
    | .other _ _ fq => .error (.typeError s!"second argument must be str, not {fq}")
    | .str i2 _ s2 => .ok (pyUnicodeEqualPriv i1 s1 i2 s2)

/-- `PyUnicode_Compare(left, right)`, :11107-11121. -/
def pyUnicodeCompare (a b : CObj) : Py Int :=
  match a, b with
  | .str i1 _ s1, .str i2 _ s2 => if i1 = i2 then .ok 0 else .ok (unicodeCompareK s1 s2)
  | _, _ => .error (.typeError s!"Can't compare {tp100 a.tpName} and {tp100 b.tpName}")

/-! ## Comparisons with C strings -/

/-- `str[i]` of a C string given as its bytes: the terminating NUL past the end. -/
def cAt (cs : List Nat) (i : Nat) : Nat := cs.getD i 0

/-- `strlen(str)`. -/
def strlen (cs : List Nat) : Nat := (cs.takeWhile (· ≠ 0)).length

/-- The loop of the general branch of `PyUnicode_CompareWithASCIIString`, :11155-11157:
`for (i = 0; (chr = PyUnicode_READ(kind, data, i)) && str[i]; i++)`. `.inl r`: returned `r`
inside the loop; `.inr (i, chr)`: left it. -/
def cwaLoop (s : Str) (cs : List Nat) (i : Nat) : Int ⊕ (Nat × Nat) :=
  let chr := s.getD i 0
  if h : chr ≠ 0 ∧ cAt cs i ≠ 0 then
    if chr ≠ cAt cs i then .inl (if chr < cAt cs i then -1 else 1)
    else cwaLoop s cs (i + 1)
  else .inr (i, chr)
termination_by s.length - i
decreasing_by
  have : i < s.length := by
    rcases Nat.lt_or_ge i s.length with hi | hi
    · exact hi
    · exact absurd (by simp [List.getD, hi] : s.getD i 0 = 0) h.1
  omega

/-- `PyUnicode_CompareWithASCIIString(uni, str)`, :11124-11166. -/
def compareWithAscii (s : Str) (cs : List Nat) : Int :=
  if kindWidth s = 1 then
    let len1 := s.length
    let len2 := strlen cs
    let len := min len1 len2
    let cmp := memcmp (dataBytes s) cs len
    if cmp ≠ 0 then (if cmp < 0 then -1 else 1)
    else if len1 > len2 then 1
    else if len1 < len2 then -1
    else 0
  else
    match cwaLoop s cs 0 with
    | .inl r => r
    | .inr (i, chr) =>
      if s.length ≠ i ∨ chr ≠ 0 then 1
      else if cAt cs i ≠ 0 then -1
      else 0

/-- `Py_UNICODE_IS_SURROGATE`. -/
def isSurrogate (ch : Nat) : Bool := 0xD800 ≤ ch && ch ≤ 0xDFFF

/-- The comparison loop of `PyUnicode_EqualToUTF8AndSize`, :11200-11241, on the characters left
and the bytes left before `ends`, with the bit operations of the source. -/
def eqUtf8Loop : Str → List Nat → Bool
  | [], rest => rest.isEmpty
  | ch :: cs, rest =>
    if ch < 0x80 then
      match rest with
      | b :: r => if b ≠ ch then false else eqUtf8Loop cs r
      | [] => false
    else if ch < 0x800 then
      if rest.length < 2 ∨ rest.getD 0 0 ≠ (0xc0 ||| (ch >>> 6)) ∨
          rest.getD 1 0 ≠ (0x80 ||| (ch &&& 0x3f)) then false
      else eqUtf8Loop cs (rest.drop 2)
    else if ch < 0x10000 then
      if isSurrogate ch ∨ rest.length < 3 ∨ rest.getD 0 0 ≠ (0xe0 ||| (ch >>> 12)) ∨
          rest.getD 1 0 ≠ (0x80 ||| ((ch >>> 6) &&& 0x3f)) ∨
          rest.getD 2 0 ≠ (0x80 ||| (ch &&& 0x3f)) then false
      else eqUtf8Loop cs (rest.drop 3)
    else
      if rest.length < 4 ∨ rest.getD 0 0 ≠ (0xf0 ||| (ch >>> 18)) ∨
          rest.getD 1 0 ≠ (0x80 ||| ((ch >>> 12) &&& 0x3f)) ∨
          rest.getD 2 0 ≠ (0x80 ||| ((ch >>> 6) &&& 0x3f)) ∨
          rest.getD 3 0 ≠ (0x80 ||| (ch &&& 0x3f)) then false
      else eqUtf8Loop cs (rest.drop 4)

/-- `(size_t)x`. -/
def toSizeT (x : Int) : Nat := (x % 2 ^ 64).toNat

/-- `PyUnicode_EqualToUTF8AndSize(unicode, str, size)`, :11175-11242. `utf8` is the cached UTF-8
form (`PyUnicode_UTF8(unicode)`, NULL until something asks for it); `str` holds at least `size`
bytes when `size ≥ 0` (the caller's promise). -/
def equalToUtf8AndSize (s : Str) (utf8 : Option (List Nat)) (str : List Nat) (size : Int) : Bool :=
  if isAsciiS s then
    let len := s.length
    size = len && memcmp (dataBytes s) str len = 0
  else match utf8 with
  | some u =>
    let len := u.length
    size = len && memcmp u str len = 0
  | none =>
    let len := s.length
    if len ≥ toSizeT size ∨ len < toSizeT size / 4 then false
    else eqUtf8Loop s (str.take (toSizeT size))

/-- `PyUnicode_EqualToUTF8(unicode, str)`, :11169-11172. -/
def equalToUtf8 (s : Str) (utf8 : Option (List Nat)) (cs : List Nat) : Bool :=
  equalToUtf8AndSize s utf8 cs (strlen cs)

/-- `_PyUnicode_EqualToASCIIString(unicode, str)`, :11245-11260. -/
def equalToAsciiString (s : Str) (cs : List Nat) : Bool :=
  if !isAsciiS s then false
  else
    let len := s.length
    strlen cs = len && memcmp (dataBytes s) cs len = 0

/-! ## `PyUnicode_RichCompare` and `PyUnicode_Contains` -/

/-- What `PyUnicode_RichCompare` returns. -/
inductive RC where
  | bool (b : Bool)
  | notImplemented
  deriving DecidableEq, Repr

/-- `Py_RETURN_RICHCOMPARE(val1, val2, op)`, Include/object.h:673-685; `none` is its
`Py_UNREACHABLE()` for an `op` outside `Py_LT..Py_GE`. -/
def returnRichcompare (v1 v2 : Int) (op : Int) : Option Bool :=
  if op = 2 then some (v1 = v2)
  else if op = 3 then some (v1 ≠ v2)
  else if op = 0 then some (v1 < v2)
  else if op = 4 then some (v1 > v2)
  else if op = 1 then some (v1 ≤ v2)
  else if op = 5 then some (v1 ≥ v2)
  else none

/-- `PyUnicode_RichCompare(left, right, op)`, :11263-11295. `none`: `Py_UNREACHABLE()`. -/
def richCompare (a b : CObj) (op : Int) : Option (Py RC) :=
  match a, b with
  | .str i1 _ s1, .str i2 _ s2 =>
    if i1 = i2 then
      if op = 2 ∨ op = 1 ∨ op = 5 then some (.ok (.bool true))
      else if op = 3 ∨ op = 0 ∨ op = 4 then some (.ok (.bool false))
      else some (.error (.typeError "bad argument type for built-in operation"))
    else if op = 2 ∨ op = 3 then
      let result := unicodeEq s1 s2
      some (.ok (.bool (result ^^ (op = 3))))
    else
      let result := unicodeCompareK s1 s2
      (returnRichcompare result 0 op).map fun r => .ok (.bool r)
  | _, _ => some (.ok .notImplemented)

/-- `PyUnicode_Contains(str, substr)`, :11298-11354. -/
def pyUnicodeContains (a b : CObj) (alloc : Bool) : Py Bool :=
  match b with
  | .other _ tp _ =>
    .error (.typeError s!"'in <string>' requires string as left operand, not {tp100 tp}")
  | .str _ _ sub =>
    match a with
    | .other _ _ fq => .error (.typeError s!"must be str, not {fq}")
    | .str _ _ s =>
      let kind1 := kindWidth s
      let kind2 := kindWidth sub
      if kind1 < kind2 then .ok false
      else
        let len1 := s.length
        let len2 := sub.length
        if len1 < len2 then .ok false
        else if len2 = 1 then
          let ch := sub.getD 0 0
          .ok (findchar s kind1 ch 1 ≠ -1)
        else do
          let buf2 ← if kind2 ≠ kind1 then askind sub alloc else pure sub
          return libFind (countLib s) s buf2 0 ≠ -1

end PyLean.UnicodeObj.CmpApi
