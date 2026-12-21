import PyLean.LongObj.AsByteArrayProof
import PyLean.LongObj.Conv2
import PyLean.MathInt.FromBytes

/-!
`PyLong_AsNativeBytes`, `_resolve_endianness`, `PyLong_FromNativeBytes`,
`PyLong_FromUnsignedNativeBytes` and the fixed-width `PyLong_AsInt32`, `PyLong_AsInt64`,
`PyLong_AsUInt32`, `PyLong_AsUInt64` (`Objects/longobject.c`, CPython 3.15.2), with the
caller's buffer.

Scope: a little-endian build (`PY_LITTLE_ENDIAN` = 1, the `#if PY_LITTLE_ENDIAN` arms), with
`Py_ssize_t` of 64 bits. A buffer of `n` bytes is a list of `n` byte values, `bytes[0]` first.
The argument is an int (anything `PyLong_Check` accepts: `int`, `bool`, a subclass), given by
its value, whose object is the canonical one (the type invariant), or another object given by
its type names and what its `__index__` does when called (`_PyNumber_Index`, which may raise,
return a non-int, or return an int subclass and warn). `MemoryError` is not modelled.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt PyLean.Registry

/-! ## Arguments and `_PyNumber_Index` -/

/-- The longest prefix of whole characters whose UTF-8 fits in `n` bytes (`%.200s`). -/
def cutUtf8N : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: cutUtf8N (n - c.utf8Size) cs else []

/-- What a call of `__index__` gives back: an int (`exact` false for a strict subclass of
int), with `%T` of it, or another object, by `%T`. -/
inductive IdxRet where
  | int (a : Int) (exact : Bool) (fq : String)
  | other (fq : String)

/-- An object that is not an int: its `tp_name`, its `%T` (fully qualified name), and its
`nb_index` slot, if any, as the outcome of calling it. -/
structure NonInt where
  tp : String
  fq : String
  nbIndex : Option (Py IdxRet)

/-- An argument of the C API. -/
inductive CArg where
  | int (a : Int)
  | other (o : NonInt)

/-- `_PyNumber_Index(item)`, Objects/abstract.c:1410-1449, for an item that is not an int.
`warnErr` is whether the `DeprecationWarning` of :1440-1447 is raised as an exception. -/
def numberIndex (warnErr : Bool) (o : NonInt) : Py Int :=
  match o.nbIndex with
  | none => .error (.typeError
      s!"'{String.ofList (cutUtf8N 200 o.tp.toList)}' object cannot be interpreted as an integer")
  | some (.error e) => .error e
  | some (.ok (.int a exact rfq)) =>
    if exact then .ok a
    else if warnErr then .error (.named "DeprecationWarning"
      s!"{o.fq}.__index__() must return an int, not {rfq}.  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python.")
    else .ok a
  | some (.ok (.other rfq)) =>
    .error (.typeError s!"{o.fq}.__index__() must return an int, not {rfq}")

/-- `PyErr_BadInternalCall()` at `Objects/longobject.c:line`. -/
def badInternalCall (line : Nat) : PyExc :=
  .named "SystemError" s!"Objects/longobject.c:{line}: bad argument to internal function"

/-! ## Flags -/

/-- Bit `k` of the C `int` `flags`, two's complement. -/
def flagBit (flags : Int) (k : Nat) : Bool := ((flags % 2 ^ 32).toNat).testBit k

/-- `_resolve_endianness(&endianness)`, longobject.c:1270-1279, on a little-endian build:
`true` for little endian. -/
def resolveEndian (flags : Int) : Bool :=
  if flags = -1 ∨ flagBit flags 1 = true then true else flagBit flags 0

/-- `flags == -1 || (flags & Py_ASNATIVEBYTES_UNSIGNED_BUFFER)`, :1364 and :1448. -/
def ubufOf (flags : Int) : Bool := decide (flags = -1) || flagBit flags 2

/-- `flags != -1 && (flags & Py_ASNATIVEBYTES_REJECT_NEGATIVE)`, :1317. -/
def rejectNegOf (flags : Int) : Bool := decide (flags ≠ -1) && flagBit flags 3

/-- `flags != -1 && (flags & Py_ASNATIVEBYTES_ALLOW_INDEX)`, :1305. -/
def allowIndexOf (flags : Int) : Bool := decide (flags ≠ -1) && flagBit flags 4

/-! ## `PyLong_AsNativeBytes` -/

/-- The `is_edge_case` test of each byte, longobject.c:1430-1436. -/
def edgeByte (little : Bool) (n i : Nat) : Nat :=
  if i = 0 then (if little then 0 else 0x80)
  else if i < n - 1 then 0 else (if little then 0x80 else 0)

/-- The `is_edge_case` loop, longobject.c:1427-1437, from `b[i]` on; it stops at the first
byte that fails. -/
def edgeLoop (little : Bool) (n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, b :: bs => if b == edgeByte little n i then edgeLoop little n (i + 1) bs else false

/-- The conversion of a non-NULL argument, longobject.c:1302-1315: an int as it is (:1302-1304),
another object through `_PyNumber_Index` when `ALLOW_INDEX` is set (:1305-1311), else
`TypeError` (:1312-1315). -/
def convArg (warnErr : Bool) (vv : CArg) (flags : Int) : Py Int :=
  match vv with
  | .int a => .ok a
  | .other o =>
    if allowIndexOf flags then numberIndex warnErr o
    else .error (.typeError s!"expect int, got {o.fq}")

/-- `PyLong_AsNativeBytes(vv, buffer, n, flags)`, longobject.c:1282-1463: the return value
(`.error` for -1 with the exception set) and the buffer afterwards. `vv` is `none` for NULL. -/
def asNativeBytes (warnErr : Bool) (vv : Option CArg) (buffer : List Nat) (n flags : Int) :
    Py Int × List Nat :=
  match vv with
  | none => (.error (badInternalCall 1293), buffer)                          -- :1292-1295
  | some vv =>
  if n < 0 then (.error (badInternalCall 1293), buffer)                      -- :1292-1295
  else
  let little := resolveEndian flags                                         -- :1297-1300
  match convArg warnErr vv flags with
  | .error e => (.error e, buffer)
  | .ok a =>
    let v := Long.ofInt a
    if rejectNegOf flags ∧ v.neg then                                        -- :1317-1324
      (.error (.valueError "Cannot convert negative int"), buffer)
    else
    let nn := n.toNat
    if v.isCompact then                                                      -- :1326-1403
      let cv := v.medium
      let cb := lowBytes (cv % 2 ^ 64).toNat 8
      if nn = 0 then (.ok 8, buffer)
      else if nn ≤ 8 then
        let buf := if little then cb.take nn else (cb.take nn).reverse
        let res : Nat :=
          if fitsNBits cv (nn * 8) then nn
          else if cv > 0 ∧ fitsNBits cv (nn * 8 + 1) then (if ubufOf flags then nn else nn + 1)
          else 8
        (.ok res, buf)
      else
        let fill := if cv < 0 then 0xFF else 0x00
        let buf := if little then cb ++ List.replicate (nn - 8) fill
          else List.replicate (nn - 8) fill ++ cb.reverse
        (.ok 8, buf)
    else                                                                     -- :1404-1456
      let buf := if nn > 0 then (asByteArrayBuf v buffer little true false).2 else buffer
      let nb := numBits v
      let res := nb / 8 + 1
      if nn > 0 ∧ res = nn + 1 ∧ nb % 8 = 0 then
        if v.neg then (.ok (if edgeLoop little nn 0 buf then nn else res), buf)
        else
          (.ok (if buf.getD (if little then nn - 1 else 0) 0 &&& 0x80 ≠ 0 then
              (if ubufOf flags then nn else nn + 1) else res), buf)
      else (.ok res, buf)

/-! ## `PyLong_FromNativeBytes`, `PyLong_FromUnsignedNativeBytes` -/

/-- `PyLong_FromNativeBytes(buffer, n, flags)`, longobject.c:1467-1485; `none` is NULL. -/
def fromNativeBytesC (buffer : Option (List Nat)) (flags : Int) : Py Int :=
  match buffer with
  | none => .error (badInternalCall 1470)
  | some bs =>
    let little := resolveEndian flags
    .ok (fromByteArray (if little then bs else bs.reverse) (decide (flags = -1) || !flagBit flags 2))

/-- `PyLong_FromUnsignedNativeBytes(buffer, n, flags)`, longobject.c:1489-1502. -/
def fromUnsignedNativeBytesC (buffer : Option (List Nat)) (flags : Int) : Py Int :=
  match buffer with
  | none => .error (badInternalCall 1492)
  | some bs =>
    let little := resolveEndian flags
    .ok (fromByteArray (if little then bs else bs.reverse) false)

/-! ## `PyLong_AsInt32` and its siblings -/

/-- `LONG_TO_INT` (longobject.c:6808-6824) and `LONG_TO_UINT` (:6836-6854) with a `size`-byte
`type`: the return value and `*result` afterwards. `junk` is the uninitialized local
`value`; `*result` is written only on success (:6822, :6852). `obj` is not NULL here (a NULL
`obj` is the SystemError of `asNativeBytes none`, :1292-1295). -/
def asFixedC (warnErr : Bool) (vv : CArg) (size : Nat) (unsigned : Bool) (ty : String)
    (junk : List Nat) (result : Int) : Py Unit × Int :=
  let flags : Int := if unsigned then ((3 ||| 4 ||| 8 ||| 16 : Nat) : Int) else ((3 ||| 16 : Nat) : Int)
  match asNativeBytes warnErr (some vv) junk size flags with
  | (.error e, _) => (.error e, result)
  | (.ok bytes, buf) =>
    if bytes > size then (.error (.overflowError s!"Python int too large to convert to C {ty}"), result)
    else (.ok (), bytesSigned buf (!unsigned))

/-- `PyLong_AsInt32`, :6826-6829. -/
def asInt32C (w : Bool) (vv : CArg) (junk : List Nat) (r : Int) := asFixedC w vv 4 false "int32_t" junk r
/-- `PyLong_AsInt64`, :6831-6834. -/
def asInt64C (w : Bool) (vv : CArg) (junk : List Nat) (r : Int) := asFixedC w vv 8 false "int64_t" junk r
/-- `PyLong_AsUInt32`, :6856-6859. -/
def asUInt32C (w : Bool) (vv : CArg) (junk : List Nat) (r : Int) := asFixedC w vv 4 true "uint32_t" junk r
/-- `PyLong_AsUInt64`, :6861-6864. -/
def asUInt64C (w : Bool) (vv : CArg) (junk : List Nat) (r : Int) := asFixedC w vv 8 true "uint64_t" junk r

end PyLean.LongObj
