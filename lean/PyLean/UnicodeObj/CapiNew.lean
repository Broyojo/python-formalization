import PyLean.UnicodeObj.ObjectUtf8Writer
import PyLean.UnicodeObj.CodecUcs1
import PyLean.UnicodeObj.ObjectIter

/-!
The constructors, copies and resizes of the `str` C API in Objects/unicodeobject.c (CPython
3.15.2): `PyUnicode_New` (:1278-1371), `PyUnicode_FromStringAndSize` (:2024-2040, with the head of
`unicode_decode_utf8`, :5310-5334, as `decodeUtf8Sized`),
`PyUnicode_FromString` (:2043-2051), `_PyUnicode_FromASCII` (:2138-2154), `_PyUnicode_FromUCS2`
(:2195-2218), `_PyUnicode_FromUCS4` (:2221-2267), `PyUnicode_FromKindAndData` (:2334-2351),
`_PyUnicode_Copy` (:2435-2455), `PyUnicode_FromObject` (:3448-3464), `_copy_characters`
(:1385-1525), `_PyUnicode_FastCopyCharacters` (:1528-1533), `PyUnicode_CopyCharacters`
(:1536-1584) with `unicode_kind_name` (:1192-1226), `as_ucs4` (:2506-2551), `PyUnicode_AsUCS4`
(:2554-2562), `PyUnicode_AsUCS4Copy` (:2565-2568), `resize_copy` (:1059-1071),
`_PyUnicode_ResizeCompact` (:1074-1133), `unicode_resize` (:1769-1807) and `PyUnicode_Resize`
(:1810-1824).

A string object is modelled by what C reads of it (`UObj`): the kind it is stored in
(`PyUnicode_KIND` with the `ascii` flag), its code units, whether its type is exactly `str`, and
whether `_PyUnicode_IsModifiable` (:1748-1766) holds for it (exact type, one reference, hash not
computed, not interned). The kind is not assumed canonical: `_PyUnicode_FromASCII` and
`PyUnicode_CopyCharacters` can store characters the kind's flag denies.

Scope limits. Object identity of a string resized in place is not modelled (`PyObject_Realloc`
may move it; its only reference is `*p_unicode`). An exact `str` is always compact (3.12+ creates no
other) and a subclass instance never is (`unicode_subtype_new`); a subclass instance is never
modifiable, so `resize_inplace` (:1806) is not reached. The characters a new string holds before they are written (`PyUnicode_New` leaves them
uninitialized in a release build, :1366-1368) are not modelled: a result records how many there
are, and only the characters the function writes. `PyObject_Malloc`, `PyObject_Realloc` and
`PyMem_Malloc` succeed or fail as the oracle `mallocOk` says; `_PyUnicode_FromUCS1/2/4` (as the
existing `fromUCS1`) do not model that failure.
-/

namespace PyLean.UnicodeObj.CapiNew

open PyLean PyLean.UnicodeObj

/-! ## Objects -/

/-- A `str` object as C reads it. -/
structure UObj where
  kind : Kind
  units : Str
  exact : Bool := true
  modifiable : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A `PyObject *` argument: a `str` (or subclass instance), or another object with its
`tp_name`. -/
inductive CArg where
  | str (o : UObj)
  | other (tp : String)
  deriving Repr, DecidableEq

/-- What a constructor returns: the empty-string singleton, the `LATIN1(c)` singleton, a new
reference to the argument, or a new exact `str` of kind `k` holding the units `u`. -/
inductive ORes where
  | empty
  | latin1 (c : Nat)
  | same (o : UObj)
  | fresh (k : Kind) (u : Str)
  deriving Repr, DecidableEq

/-- `PyErr_BadInternalCall()` at `line` of Objects/unicodeobject.c. -/
def badCallAt (line : Nat) : PyExc :=
  .named "SystemError" s!"Objects/unicodeobject.c:{line}: bad argument to internal function"

/-- `struct_size` for a kind: `sizeof(PyASCIIObject)` for the ASCII kind, else
`sizeof(PyCompactUnicodeObject)` (:1294-1299, :1095-1098). -/
def structSizeOf : Kind → Int
  | .ascii => asciiStructSize
  | _ => compactStructSize

/-- Whether a compact string of kind `k` and `size` characters (with its NUL) fits in
`Py_ssize_t` bytes: `struct_size + (size + 1) * char_size <= PY_SSIZE_T_MAX`. -/
def fits (k : Kind) (size : Int) : Bool :=
  decide (structSizeOf k + (size + 1) * (k.width : Int) ≤ ssizeMax)

/-! ## `PyUnicode_New` -/

/-- What `PyUnicode_New` returns: the empty singleton, or a new exact `str` of kind `k` and `len`
characters, uninitialized except for the NUL it writes after them (:1350-1365). -/
inductive NewR where
  | empty
  | alloc (k : Kind) (len : Nat)
  deriving Repr, DecidableEq

def invalidMaxErr : PyExc := .named "SystemError" "invalid maximum character passed to PyUnicode_New"
def negSizeErr : PyExc := .named "SystemError" "Negative size passed to PyUnicode_New"

/-- The kind, `char_size` and `struct_size` chosen from `maxchar`, :1293-1317, with the refusal of
a `maxchar` above `MAX_UNICODE` (:1310-1314). -/
def newKindSizes (maxchar : Nat) : Py (Kind × Int × Int) :=
  if maxchar < 128 then .ok (.ascii, 1, asciiStructSize)                -- :1295-1300
  else if maxchar < 256 then .ok (.ucs1, 1, compactStructSize)         -- :1301-1304
  else if maxchar < 65536 then .ok (.ucs2, 2, compactStructSize)       -- :1305-1308
  else if maxchar > maxUnicode then .error invalidMaxErr                -- :1310-1314
  else .ok (.ucs4, 4, compactStructSize)                                -- :1315-1316

/-- `PyUnicode_New(size, maxchar)`, :1278-1371. `maxchar` is a `Py_UCS4`, `size` a
`Py_ssize_t`. -/
def pyNew (size : Int) (maxchar : Nat) (mallocOk : Bool) : Py NewR :=
  if size = 0 then .ok .empty                                           -- :1281-1283
  else match newKindSizes maxchar with
    | .error e => .error e
    | .ok (k, charSize, structSize) =>
      if size < 0 then .error negSizeErr                                -- :1320-1324
      else if size > (ssizeMax - structSize) / charSize - 1 then        -- :1325-1326
        .error memoryError
      else if mallocOk = false then .error memoryError                  -- :1332-1335
      else .ok (.alloc k size.toNat)                                    -- :1336-1370

/-! ## Decoding constructors -/

/-- `PyUnicode_DecodeUTF8Stateful(s, size, NULL, NULL)`: `unicode_decode_utf8` with
`_Py_ERROR_STRICT` and no `consumed` (:5310-5399). -/
def strictDecode (b : Bytes) (fuel : Nat) : Py (Str × Kind) :=
  match unicodeDecodeUtf8 b (.std .strict) true false fuel with
  | .ok (r, _) => .ok r
  | .error e => .error e

/-- `unicode_decode_utf8(s, size, _Py_ERROR_STRICT, NULL, NULL)` (:5310-5399), reached through
`PyUnicode_DecodeUTF8Stateful(s, size, NULL, NULL)` (:5445-5453), with `size` (`>= 0`) kept apart
from the bytes `s` points at: the empty singleton for size 0 (:5314-5319), the `get_latin1_char`
singleton for one ASCII byte (:5322-5327), then `MemoryError` when
`PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject) < (size_t)size` (:5331-5334), before any byte is
read; otherwise the decoder runs over exactly the first `size` bytes (`strictDecode`, the model of
:5336-5398).

Scope limit: past :5334 the decoder calls `PyUnicode_New(size, 127)` (:5341) or
`PyUnicode_New(maxsize, maxchr)` (:5378), whose own
size limit (`(PY_SSIZE_T_MAX - 56) / 4 - 1` code points for UCS-4) and allocation failures are not
modelled here; a readable buffer that large exceeds every 64-bit address space. -/
def decodeUtf8Sized (s : Bytes) (size : Int) (fuel : Nat) : Py (Str × Kind) :=
  if size = 0 then .ok ([], .ascii)                                     -- :5314-5319
  else if size = 1 ∧ s.getD 0 0 < 128 then .ok ([s.getD 0 0], .ascii)   -- :5322-5327
  else if ssizeMax - compactStructSize < size then .error memoryError   -- :5331-5334
  else strictDecode (s.take size.toNat) fuel                            -- :5336-5398

/-- `PyUnicode_FromStringAndSize(u, size)`, :2024-2040. `u` is `NULL` or the bytes it points at;
the decoder reads `size` of them unless it refuses `size` first (`decodeUtf8Sized`). -/
def fromStringAndSize (u : Option Bytes) (size : Int) (fuel : Nat) : Py (Str × Kind) :=
  if size < 0 then                                                      -- :2026-2030
    .error (.named "SystemError" "Negative size passed to PyUnicode_FromStringAndSize")
  else match u with
    | some b => decodeUtf8Sized b size fuel                             -- :2031-2033
    | none =>
      if size > 0 then                                                  -- :2034-2038
        .error (.named "SystemError"
          "NULL string with positive size with NULL passed to PyUnicode_FromStringAndSize")
      else .ok ([], .ascii)                                             -- :2039

/-- `PyUnicode_FromString(u)`, :2043-2051. `buf` is the memory `u` points at. -/
def fromString (buf : Bytes) (fuel : Nat) : Py (Str × Kind) :=
  let size := (buf.takeWhile (· ≠ 0)).length                            -- :2045 strlen
  if (size : Int) > ssizeMax then .error (.overflowError "input too long")  -- :2046-2049
  else decodeUtf8Sized buf size fuel                                    -- :2050

/-! ## From an array of units -/

/-- `ucs1lib/ucs2lib/ucs4lib_find_max_char`, Objects/stringlib/find_max_char.h:20-44, 59-123: the
largest value of the narrowest kind that holds every unit (127, 255, 0xffff or 0x10ffff; the
UCS-4 scan returns 0x10ffff at the first unit of 0x10000 or more, valid or not). -/
def findMaxLimit (u : Str) : Nat := capOf (kindOfMax (maxCharOf u))

/-- `_PyUnicode_FromASCII(buffer, size)`, :2138-2154: no check of the bytes. -/
def fromASCII (buf : Bytes) (size : Int) (mallocOk : Bool) : Py ORes :=
  if size = 1 then .ok (.latin1 (buf.getD 0 0))                         -- :2142-2147
  else match pyNew size 127 mallocOk with                               -- :2148-2150
    | .error e => .error e
    | .ok .empty => .ok .empty
    | .ok (.alloc k n) => .ok (.fresh k (buf.take n))                   -- :2151 memcpy

/-- `_PyUnicode_FromUCS2(u, size)`, :2195-2218. -/
def fromUCS2 (u : Str) : Py (Str × Kind) :=
  if u.length = 0 then .ok ([], .ascii)                                 -- :2200-2201
  else if u.length = 1 then unicodeCharChecked (u.getD 0 0)             -- :2203-2204
  else
    let maxChar := findMaxLimit u                                       -- :2206
    match pyUnicodeNew u.length maxChar with                            -- :2207-2209
    | .error e => .error e
    | .ok () =>
      if maxChar ≥ 256 then .ok (u, kindOfMax maxChar)                  -- :2210-2211 memcpy
      else .ok (u.map (· % 256), kindOfMax maxChar)                     -- :2212-2215

/-- `_PyUnicode_FromUCS4(u, size)`, :2221-2267, release build (the `Py_DEBUG` scan of
:2234-2246 is not compiled): one unit goes through `unicode_char` (which refuses an invalid one),
more go through `ucs4lib_find_max_char` and are copied as they are (gh-158445). -/
def fromUCS4 (u : Str) : Py (Str × Kind) :=
  if u.length = 0 then .ok ([], .ascii)                                 -- :2225-2226
  else if u.length = 1 then unicodeCharChecked (u.getD 0 0)             -- :2229-2232
  else
    let maxChar := findMaxLimit u                                       -- :2251
    match pyUnicodeNew u.length maxChar with                            -- :2254-2256
    | .error e => .error e
    | .ok () =>
      if maxChar < 256 then .ok (u.map (· % 256), kindOfMax maxChar)    -- :2257-2259
      else if maxChar < 0x10000 then .ok (u.map (· % 65536), kindOfMax maxChar)  -- :2260-2262
      else .ok (u, kindOfMax maxChar)                                   -- :2263-2264 memcpy

/-- `PyUnicode_FromKindAndData(kind, buffer, size)`, :2334-2351. `buf` holds the units the buffer
points at (at least `size`). -/
def fromKindAndData (kind : Int) (buf : Str) (size : Int) : Py (Str × Kind) :=
  if size < 0 then .error (.valueError "size must be positive")         -- :2336-2339
  else
    let u := buf.take size.toNat
    if kind = 1 then fromUCS1 u                                         -- :2341-2342
    else if kind = 2 then fromUCS2 u                                    -- :2343-2344
    else if kind = 4 then fromUCS4 u                                    -- :2345-2346
    else .error (.named "SystemError" "invalid kind")                   -- :2347-2349

/-! ## Copies -/

/-- `_PyUnicode_Copy(unicode)`, :2435-2455. -/
def unicodeCopy (a : CArg) (mallocOk : Bool) : Py ORes :=
  match a with
  | .other _ => .error (badCallAt 2441)                                 -- :2440-2443
  | .str o =>
    match pyNew o.units.length o.kind.maxChar mallocOk with             -- :2445-2448
    | .error e => .error e
    | .ok .empty => .ok .empty
    | .ok (.alloc k _) => .ok (.fresh k o.units)                        -- :2449-2454 (same kind, memcpy)

/-- `PyUnicode_FromObject(obj)`, :3448-3464. -/
def fromObject (a : CArg) (mallocOk : Bool) : Py ORes :=
  match a with
  | .str o =>
    if o.exact then .ok (.same o)                                       -- :3452-3454
    else unicodeCopy (.str o) mallocOk                                  -- :3455-3459
  | .other tp =>                                                        -- :3460-3463
    .error (.typeError s!"Can't convert '{tpCutS 100 tp}' object to str implicitly")

/-! ## Copying characters -/

/-- `unicode_kind_name(unicode)`, :1192-1226. A `str` subclass instance is not compact
(`unicode_subtype_new`, :13975-14049, clears `compact`), an exact `str` is. -/
def kindName (o : UObj) : String :=
  if o.exact = false then                                               -- :1196-1212
    match o.kind with
    | .ascii => "legacy ascii"
    | .ucs1 => "legacy latin1"
    | .ucs2 => "legacy UCS2"
    | .ucs4 => "legacy UCS4"
  else
    match o.kind with                                                   -- :1213-1225
    | .ascii => "ascii"
    | .ucs1 => "latin1"
    | .ucs2 => "UCS2"
    | .ucs4 => "UCS4"

/-- The units of `dst` with the ones from index `at` replaced by `vals`. -/
def writeAt (dst : Str) (at_ : Nat) (vals : Str) : Str :=
  dst.take at_ ++ vals ++ dst.drop (at_ + vals.length)

/-- The checked loop of :1512-1521: each unit is written until the first one above `maxc`, which
stops the copy (`false`); the ones before it stay written. -/
def checkedLoop (maxc : Nat) : Str → Str × Bool
  | [] => ([], true)
  | c :: cs =>
    if c > maxc then ([], false)
    else let r := checkedLoop maxc cs; (c :: r.1, r.2)

/-- `_copy_characters(to, to_start, from, from_start, how_many, check_maxchar)`, :1385-1525:
`to`'s units afterwards and whether it returned 0. The asserts of :1393-1406 are its
preconditions. -/
def copyChars (to : UObj) (toStart : Nat) (frm : UObj) (fromStart howMany : Nat)
    (check : Bool) : Str × Bool :=
  if howMany = 0 then (to.units, true)                                  -- :1401-1403
  else
    let src := (frm.units.drop fromStart).take howMany
    if frm.kind.width = to.kind.width then                              -- :1427
      if check && frm.kind != .ascii && to.kind == .ascii               -- :1428-1429
          && (frm.units.take howMany).any (· ≥ 128) then                -- :1434-1437 (from_data, not + from_start)
        (to.units, false)
      else (writeAt to.units toStart src, true)                         -- :1439-1441 memcpy
    else if frm.kind.width < to.kind.width then                         -- :1443-1472 widening
      (writeAt to.units toStart src, true)
    else if check = false then                                          -- :1476-1510 narrowing casts
      (writeAt to.units toStart (src.map (· % 2 ^ (8 * to.kind.width))), true)
    else                                                                -- :1511-1522
      let r := checkedLoop to.kind.maxChar src
      (writeAt to.units toStart r.1, r.2)

/-- `_PyUnicode_FastCopyCharacters`, :1528-1533: `_copy_characters` with `check_maxchar = 0`, its
result dropped. -/
def fastCopy (to : UObj) (toStart : Nat) (frm : UObj) (fromStart howMany : Nat) : Str :=
  (copyChars to toStart frm fromStart howMany false).1

/-- `(size_t)x` for a `Py_ssize_t`. -/
def sizeT (x : Int) : Nat := (x % 2 ^ 64).toNat

/-- `PyUnicode_CopyCharacters(to, to_start, from, from_start, how_many)`, :1536-1584: the result
and `to`'s units afterwards (`[]` when `to` is not a `str`). -/
def pyCopyCharacters (to : CArg) (toStart : Int) (frm : CArg) (fromStart howMany : Int) :
    Py Int × Str :=
  match frm, to with
  | .str f, .str t =>
    let flen : Int := f.units.length
    let tlen : Int := t.units.length
    if (sizeT fromStart : Int) > flen then                              -- :1547-1550
      (.error (.indexError "string index out of range"), t.units)
    else if (sizeT toStart : Int) > tlen then                           -- :1551-1554
      (.error (.indexError "string index out of range"), t.units)
    else if howMany < 0 then                                            -- :1555-1558
      (.error (.named "SystemError" "how_many cannot be negative"), t.units)
    else
      let hm := min (flen - fromStart) howMany                          -- :1559
      if toStart + hm > tlen then                                       -- :1560-1566
        (.error (.named "SystemError"
          s!"Cannot write {hm} characters at {toStart} in a string of {tlen} characters"), t.units)
      else if hm = 0 then (.ok 0, t.units)                              -- :1568-1569
      else if t.modifiable = false then                                 -- :1571-1572 (:1374-1382)
        (.error (.named "SystemError" "Cannot modify a string currently used"), t.units)
      else
        let r := copyChars t toStart.toNat f fromStart.toNat hm.toNat true  -- :1574
        if r.2 = false then                                             -- :1575-1582
          (.error (.named "SystemError"
            s!"Cannot copy {kindName f} characters into a string of {kindName t} characters"),
            r.1)
        else (.ok hm, r.1)                                              -- :1583
  | _, .str t => (.error (badCallAt 1543), t.units)                     -- :1542-1545
  | _, .other _ => (.error (badCallAt 1543), [])

/-! ## UCS-4 export -/

/-- The result of `as_ucs4`: success (the buffer pointer) or the exception, and the buffer's
contents afterwards (the caller's buffer, or the new one). -/
structure UcsOut where
  r : Py Unit
  buf : List Nat
  deriving Repr, DecidableEq

/-- The copy of :2534-2549 into `b`: each unit widened to `Py_UCS4`, then the NUL. -/
def ucs4Fill (s : UObj) (copyNull : Bool) (b : List Nat) : List Nat :=
  let b' := s.units ++ b.drop s.units.length
  if copyNull then b'.set s.units.length 0 else b'

/-- `as_ucs4(string, target, targetsize, copy_null)`, :2506-2551. `target` is `NULL` or the
caller's buffer (at least `targetsize` units). -/
def asUcs4 (s : UObj) (target : Option (List Nat)) (targetsize : Int) (copyNull : Bool)
    (mallocOk : Bool) : UcsOut :=
  let len : Int := s.units.length                                       -- :2512-2514
  let targetlen : Int := if copyNull then len + 1 else len              -- :2515-2517
  match target with
  | none =>                                                             -- :2518-2524 PyMem_New
    if targetlen > ssizeMax / 4 ∨ mallocOk = false then ⟨.error memoryError, []⟩
    else ⟨.ok (), ucs4Fill s copyNull (List.replicate targetlen.toNat 0)⟩
  | some b =>
    if targetsize < targetlen then                                      -- :2526-2532
      ⟨.error (.named "SystemError" "string is longer than the buffer"),
        if copyNull ∧ 0 < targetsize then b.set 0 0 else b⟩
    else ⟨.ok (), ucs4Fill s copyNull b⟩                                -- :2534-2550

/-- `PyUnicode_AsUCS4(string, target, targetsize, copy_null)`, :2554-2562. -/
def pyAsUcs4 (s : UObj) (target : Option (List Nat)) (targetsize : Int) (copyNull : Bool) :
    UcsOut :=
  if target.isNone ∨ targetsize < 0 then ⟨.error (badCallAt 2558), target.getD []⟩  -- :2557-2560
  else asUcs4 s target targetsize copyNull true                         -- :2561

/-- `PyUnicode_AsUCS4Copy(string)`, :2565-2568. -/
def pyAsUcs4Copy (s : UObj) (mallocOk : Bool) : UcsOut := asUcs4 s none 0 true mallocOk

/-! ## Resizing -/

/-- What `*p_unicode` is after a successful resize: unchanged, the empty singleton, a new
object (the old one untouched), or the old object resized in place. A resized string has kind
`k`, `len` characters, of which the first are `pre` and the rest uninitialized, and a NUL after
them. -/
inductive RzOut where
  | same
  | empty
  | copy (k : Kind) (pre : Str) (len : Nat)
  | grown (k : Kind) (pre : Str) (len : Nat)
  deriving Repr, DecidableEq

/-- `resize_copy(unicode, length)`, :1059-1071. -/
def resizeCopy (u : UObj) (length : Int) (mallocOk : Bool) : Py RzOut :=
  match pyNew length u.kind.maxChar mallocOk with                       -- :1064-1066
  | .error e => .error e
  | .ok .empty => .ok .empty
  | .ok (.alloc k n) =>
    let m := min n u.units.length                                       -- :1068
    let dst : UObj := { kind := k, units := List.replicate n 0 }
    .ok (.copy k ((fastCopy dst 0 u 0 m).take m) n)                     -- :1069

/-- `_PyUnicode_ResizeCompact(unicode, length)`, :1074-1133. -/
def resizeCompact (u : UObj) (length : Int) (mallocOk : Bool) : Py RzOut :=
  if u.modifiable = false then resizeCopy u length mallocOk             -- :1084-1091
  else
    let charSize : Int := u.kind.width                                  -- :1094
    let structSize := structSizeOf u.kind                               -- :1095-1098
    if length > (ssizeMax - structSize) / charSize - 1 then .error memoryError  -- :1100-1103
    else if mallocOk = false then .error memoryError                    -- :1116-1121
    else .ok (.grown u.kind (u.units.take length.toNat) length.toNat)   -- :1122-1132

/-- `unicode_resize(p_unicode, length)`, :1769-1807, for a `str` and `0 <= length` (asserted,
:1777-1779). -/
def unicodeResize (u : UObj) (length : Int) (mallocOk : Bool) : Py RzOut :=
  if (u.units.length : Int) = length then .ok .same                     -- :1781-1783
  else if length = 0 then .ok .empty                                    -- :1785-1789
  else if u.modifiable = false then resizeCopy u length mallocOk        -- :1791-1797
  else resizeCompact u length mallocOk                                  -- :1799-1805

/-- `PyUnicode_Resize(p_unicode, length)`, :1810-1824. `p` is `NULL` (`none`) or points at
`NULL` (`some none`) or an object. On error `*p_unicode` is left as it was. -/
def pyResize (p : Option (Option CArg)) (length : Int) (mallocOk : Bool) : Py RzOut :=
  match p with
  | none => .error (badCallAt 1814)                                     -- :1813-1816
  | some none => .error (badCallAt 1820)                                -- :1818-1822
  | some (some (.other _)) => .error (badCallAt 1820)
  | some (some (.str u)) =>
    if length < 0 then .error (badCallAt 1820)
    else unicodeResize u length mallocOk                                -- :1823

end PyLean.UnicodeObj.CapiNew
