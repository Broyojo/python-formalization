import PyLean.UnicodeObj.ConcatFill
import PyLean.UnicodeObj.TextCase

/-!
`str` methods of Objects/unicodeobject.c (CPython 3.15.2) that build a new string or report on
the object: `unicode_repeat` (:12561-12612) with `_PyBytes_Repeat` (Objects/bytesobject.c:3646-3666),
`unicode_expandtabs_impl` (:11609-11682), `unicode_str` (:13115-13118), `unicode_getnewargs`
(:13557-13563) and `unicode_sizeof_impl` (:13528-13554), with `unicode_result_unchanged`
(:750-758), `_PyUnicode_Copy` (:2435-2455) and `_PyUnicode_Result` (:718-746).

A `str` argument is its identity, its type name (`"str"` for an exact `str`) and its code points.
The type invariant `_PyUnicode_CheckConsistency` makes its kind the canonical kind of its code
points (`PyUnicode_KIND`, `PyUnicode_MAX_CHAR_VALUE`). `PyObject_Malloc` succeeds or fails as the
oracle `mallocOk` says (`newObj` of `ConcatFill`, which also has `PyUnicode_New`'s size checks).
-/

namespace PyLean.UnicodeObj.RepTab

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill

/-- What a call returns: the argument itself (a new reference, `Py_NewRef`), the empty-string
singleton (`_PyUnicode_GetEmpty`, also what `PyUnicode_New(0, ·)` returns, :1281-1283), the
cached one-character singleton `LATIN1(c)` (`_Py_LATIN1_CHR`), or a new exact `str` of kind `k`
holding the units `s`. -/
inductive TRes where
  | same (id : Nat)
  | empty
  | latin1 (c : Nat)
  | fresh (k : Kind) (s : Str)
  deriving DecidableEq, Repr

/-- The object `PyUnicode_New(size, ·)` returned, filled with `units`: the singleton for size 0,
else the new object of kind `k`. -/
def newRes (k : Kind) (units : Str) : TRes :=
  if units = [] then .empty else .fresh k units

/-- `_PyUnicode_Copy(unicode)`, :2435-2455, of a `str` (its `PyUnicode_Check` holds): a new
object from `PyUnicode_New(length, PyUnicode_MAX_CHAR_VALUE(unicode))` (:2445-2448), then the
`memcpy` of `length * kind` bytes (:2451-2452), the same kind on both sides. -/
def unicodeCopyT (s : Str) (mallocOk : Bool) : Py TRes := do
  let k ← newObj s.length (maxCharValue s) mallocOk                     -- :2446-2448
  return newRes k s                                                     -- :2451-2454

/-- `unicode_result_unchanged(unicode)`, :750-758. -/
def resultUnchanged (id : Nat) (tp : String) (s : Str) (mallocOk : Bool) : Py TRes :=
  if tp = "str" then .ok (.same id)                                     -- :752-753
  else unicodeCopyT s mallocOk                                          -- :756-757

/-- `_PyUnicode_Result(unicode)`, :718-746, of a new object of kind `k` holding `units`: the
empty singleton for length 0 (:722-729), `LATIN1(ch)` for one character of the one-byte kind
(:731-742), the object otherwise (:744-745). -/
def unicodeResult (k : Kind) (units : Str) : TRes :=
  match units with
  | [] => .empty
  | [c] => if k.width = 1 then .latin1 c else .fresh k units
  | _ => .fresh k units

/-! ## `unicode_repeat` -/

/-- The doubling loop of `_PyBytes_Repeat`, bytesobject.c:3659-3664, on the `copied` bytes
already in `dest` (`d`): `memcpy(dest + copied, dest, Py_MIN(copied, len_dest - copied))`.
Fuel bounds the iterations; each one copies at least one byte when `d` is not empty. -/
def repeatLoop {α : Type} (lenDest : Nat) : Nat → List α → List α
  | 0, d => d
  | fuel + 1, d =>
    if d.length < lenDest then                                          -- :3660
      let n := min d.length (lenDest - d.length)                       -- :3661
      repeatLoop lenDest fuel (d ++ d.take n)                           -- :3662-3663
    else d

/-- `_PyBytes_Repeat(dest, len_dest, src, len_src)`, bytesobject.c:3646-3666, over any unit of
copy (bytes here): what `dest[0:len_dest]` holds afterwards. -/
def bytesRepeat {α : Type} (lenDest : Nat) (src : List α) : List α :=
  if lenDest = 0 then []                                                -- :3649-3651
  else match src with
    | [b] => List.replicate lenDest b                                   -- :3652-3653 memset
    | _ => repeatLoop lenDest lenDest src                               -- :3656-3664

/-- The `w` little-endian bytes of a unit (`w` is the kind's width; this build is
little-endian). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, c => c % 256 :: leBytes w (c / 256)

/-- The bytes of a string's data in its kind (`PyUnicode_DATA`, `w` bytes a unit). -/
def toLE (w : Nat) (s : Str) : List Nat := s.flatMap (leBytes w)

/-- The value of little-endian bytes. -/
def leVal : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leVal bs

/-- The units of kind width `w` that a byte buffer holds. -/
def fromLE (w : Nat) (b : List Nat) : Str :=
  (List.range (b.length / w)).map fun i => leVal ((b.drop (i * w)).take w)

/-- `unicode_repeat(str, len)`, :12561-12612. The kind of `str` is its canonical kind. -/
def unicodeRepeat (id : Nat) (tp : String) (s : Str) (len : Int) (mallocOk : Bool) : Py TRes := do
  if len < 1 then return .empty                                         -- :12566-12567
  if len = 1 then return ← resultUnchanged id tp s mallocOk             -- :12570-12571
  if (s.length : Int) > ssizeMax / len then                             -- :12573-12577
    throw (.overflowError "repeated string is too long")
  let nchars : Int := len * s.length                                    -- :12578
  let k ← newObj nchars.toNat (maxCharValue s) mallocOk                 -- :12580-12582
  let kind := (canonicalKind s).width                                   -- PyUnicode_KIND(str)
  let units : Str :=
    if s.length = 1 then                                                -- :12585
      let fillChar := s.getD 0 0                                        -- :12587
      if kind = 1 then List.replicate len.toNat (fillChar % 256)        -- :12588-12591 memset
      else if kind = 2 then List.replicate len.toNat (fillChar % 65536) -- :12592-12596
      else List.replicate len.toNat fillChar                            -- :12597-12602
    else                                                                -- :12604-12608
      fromLE kind (bytesRepeat (nchars.toNat * kind) (toLE kind s))
  return newRes k units                                                 -- :12611

/-- An argument of `s * n` (`PyNumber_Multiply`, Objects/abstract.c:1176-1192): an int, an
object whose `__index__` answers or raises, or an object without `__index__`. -/
def sequenceRepeat (id : Nat) (tp : String) (s : Str) (n : Arg) (mallocOk : Bool) : Py TRes :=
  if n.hasIndex then do                                                 -- abstract.c:1160
    let v ← numberIndex n                                               -- PyNumber_AsSsize_t
    if v < ssizeMin ∨ v > ssizeMax then                                 -- abstract.c:1468-1513
      throw (.overflowError s!"cannot fit '{tp200 n.tpName}' into an index-sized integer")
    unicodeRepeat id tp s v mallocOk                                    -- abstract.c:1170
  else .error (.typeError
    s!"can't multiply sequence by non-int of type '{tp200 n.tpName}'")  -- abstract.c:1167-1168

/-! ## `unicode_expandtabs_impl` -/

def etOverflow : PyExc := .overflowError "new string is too long"

/-- The first pass, :11620-11646: `found`, `j`, `line_pos` carried through the characters. `C`'s
`line_pos % tabsize` with `line_pos ≥ 0` and `tabsize > 0` is Lean's `%`. -/
def etPass1 (tabsize : Int) : List Nat → Bool → Int → Int → Py (Bool × Int)
  | [], found, j, _ => .ok (found, j)
  | ch :: cs, found, j, linePos =>
    if ch = 9 then                                                      -- :11628
      if tabsize > 0 then                                               -- :11630
        let incr := tabsize - linePos % tabsize                         -- :11631
        if j > ssizeMax - incr then .error etOverflow                   -- :11632-11633
        else etPass1 tabsize cs true (j + incr) (linePos + incr)        -- :11629, :11634-11635
      else etPass1 tabsize cs true j linePos                            -- :11629
    else
      if j > ssizeMax - 1 then .error etOverflow                        -- :11639-11640
      else etPass1 tabsize cs found (j + 1)                             -- :11641-11642
        (if ch = 10 ∨ ch = 13 then 0 else linePos + 1)                  -- :11643-11644

/-- The second pass, :11656-11675: the units written left to right from `j = 0`, the spaces by
`_PyUnicode_Fill(kind, dest_data, ' ', j, incr)` and the other characters by `PyUnicode_WRITE`, in
the kind of `self` (which is the new object's kind). -/
def etPass2 (tabsize : Int) : List Nat → Int → Str
  | [], _ => []
  | ch :: cs, linePos =>
    if ch = 9 then                                                      -- :11660
      if tabsize > 0 then                                               -- :11661
        let incr := tabsize - linePos % tabsize                         -- :11662
        List.replicate incr.toNat 32 ++ etPass2 tabsize cs (linePos + incr)  -- :11663-11665
      else etPass2 tabsize cs linePos
    else
      ch :: etPass2 tabsize cs (if ch = 10 ∨ ch = 13 then 0 else linePos + 1)  -- :11669-11673

/-- `unicode_expandtabs_impl(self, tabsize)`, :11609-11682. -/
def expandtabsImpl (id : Nat) (tp : String) (s : Str) (tabsize : Int) (mallocOk : Bool) :
    Py TRes := do
  let (found, j) ← etPass1 tabsize s false 0 0                          -- :11620-11646, :11679-11681
  if !found then return ← resultUnchanged id tp s mallocOk              -- :11647-11648
  let k ← newObj j.toNat (maxCharValue s) mallocOk                      -- :11651-11653
  return unicodeResult k (etPass2 tabsize s 0)                          -- :11656-11675, :11677

/-- `PyLong_AsInt`, Objects/longobject.c:690-702, through `_PyNumber_Index`. -/
def asCInt (a : Arg) : Py Int := do
  let v ← numberIndex a
  if v < -(2 ^ 31) ∨ v > 2 ^ 31 - 1 then
    throw (.overflowError "Python int too large to convert to C int")
  return v

/-- The clinic wrapper `unicode_expandtabs`, Objects/clinic/unicodeobject.c.h:313-365: `tabsize`
defaults to 8, else `PyLong_AsInt`. -/
def unicodeExpandtabs (id : Nat) (tp : String) (s : Str) (tabsize : Option Arg) (mallocOk : Bool) :
    Py TRes := do
  let t ← match tabsize with | none => pure 8 | some a => asCInt a
  expandtabsImpl id tp s t mallocOk

/-! ## `unicode_str`, `unicode_getnewargs` -/

/-- `unicode_str(self)`, :13115-13118 (`str.__str__`). -/
def unicodeStr (id : Nat) (tp : String) (s : Str) (mallocOk : Bool) : Py TRes :=
  resultUnchanged id tp s mallocOk

/-- `unicode_getnewargs(v)`, :13557-13563: the copy, then `Py_BuildValue("(N)", copy)`, whose
tuple allocation succeeds or fails as `tupleOk` says (`MemoryError`); the item of the 1-tuple. -/
def unicodeGetnewargs (s : Str) (mallocOk tupleOk : Bool) : Py TRes := do
  let copy ← unicodeCopyT s mallocOk                                    -- :13559-13561
  if !tupleOk then throw memoryError                                    -- :13562
  return copy

/-! ## `unicode_sizeof_impl` -/

/-- `sizeof(PyUnicodeObject)` on a 64-bit build: `PyCompactUnicodeObject` and the `data` pointer
(`str` subclass instances: `sys.getsizeof(S('')) - 1 == 64`). -/
def legacyStructSize : Int := 64

/-- The state `unicode_sizeof_impl` reads: `PyUnicode_IS_COMPACT_ASCII`, `PyUnicode_IS_COMPACT`,
`PyUnicode_KIND`, the length, whether `data.any` is set (a non-compact object), and the UTF-8
pointer: `none` for `NULL`, else its length and whether it is the character data itself. -/
structure SzObj where
  compactAscii : Bool
  compact : Bool
  width : Nat
  len : Nat
  dataAny : Bool
  utf8 : Option (Nat × Bool)

/-- `_PyUnicode_HAS_UTF8_MEMORY(op)`, :176-181. -/
def hasUtf8Memory (o : SzObj) : Bool :=
  !o.compactAscii && match o.utf8 with
    | none => false
    | some (_, isData) => !isData

/-- `unicode_sizeof_impl(self)`, :13528-13554. -/
def unicodeSizeof (o : SzObj) : Int :=
  let size : Int :=
    if o.compactAscii then asciiStructSize + o.len + 1                  -- :13535-13537
    else if o.compact then compactStructSize + (o.len + 1) * o.width    -- :13538-13541
    else                                                                -- :13542-13549
      legacyStructSize + (if o.dataAny then (o.len + 1) * o.width else 0)
  if hasUtf8Memory o then size + ((o.utf8.map (·.1)).getD 0) + 1 else size  -- :13550-13551

/-- Whether every code point is ASCII (the `ascii` state bit of a canonical string). -/
def allAscii (s : Str) : Bool := s.all (· < 128)

/-- The UTF-8 bytes of a string, `none` if it has a lone surrogate (`PyUnicode_AsUTF8` then fails
and caches nothing). -/
def utf8Bytes (s : Str) : Option (List Nat) :=
  if s.any (fun c => 0xD800 ≤ c ∧ c ≤ 0xDFFF) then none else some (s.flatMap utf8EncodeChar)

/-- An exact `str` (always compact, 3.12+) holding `s`, after `PyUnicode_AsUTF8` was called on it
(`asked`) or not: a compact ASCII string's UTF-8 is its data; another caches the UTF-8 in its own
block (`unicode_fill_utf8`, :5785-5833) when the encoding succeeds. -/
def exactObj (s : Str) (asked : Bool) : SzObj :=
  { compactAscii := allAscii s, compact := true, width := (canonicalKind s).width, len := s.length,
    dataAny := false
    utf8 := if allAscii s then some (s.length, true)
      else if asked then (utf8Bytes s).map fun b => (b.length, false) else none }

/-- An instance of a `str` subclass holding `s`, as `unicode_subtype_new` (:13975-14049) leaves it
(non-compact, with a data block; the UTF-8 shares the data when the string is ASCII,
:14008-14013, :14033-14037), then after `PyUnicode_AsUTF8` (`asked`) or not. -/
def subObj (s : Str) (asked : Bool) : SzObj :=
  { compactAscii := false, compact := false, width := (canonicalKind s).width, len := s.length,
    dataAny := true
    utf8 := if allAscii s then some (s.length, true)
      else if asked then (utf8Bytes s).map fun b => (b.length, false) else none }

end PyLean.UnicodeObj.RepTab
