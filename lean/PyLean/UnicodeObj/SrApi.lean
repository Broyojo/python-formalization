import PyLean.UnicodeObj.SrRepr
import PyLean.UnicodeObj.RepTab

/-!
Objects/unicodeobject.c (CPython 3.15.2): `PyUnicode_FromOrdinal` (:3435-3445) with
`unicode_char` (:1833-1855), `PyUnicode_GetLength` (:4221-4229), `PyUnicode_ReadChar`
(:4231-4248), `PyUnicode_WriteChar` (:4250-4270) with `unicode_check_modifiable` (:1373-1382)
and `_PyUnicode_IsModifiable` (:1747-1766), and `unicode_hash` (:11727-11746).

A `str` object is seen as the C API sees it (`UObj`): its kind (`PyUnicode_KIND`, the kind
`PyUnicode_New` gave it: the canonical kind of its characters for every string Python code can
reach, possibly wider for a buffer being filled with `PyUnicode_WriteChar`), its code units,
`PyUnicode_CheckExact`, `PyUnicode_IS_COMPACT` (every exact `str`; an instance of a `str`
subclass is a legacy, non-compact object, `unicode_subtype_new`), its reference count, its cached
hash (`-1` for none, `PyUnicode_HASH`) and `PyUnicode_CHECK_INTERNED`. Scope: the reference count
and the interned flag are inputs (no heap model); free-threaded builds are out of scope (there
`_PyObject_IsUniquelyReferenced` also depends on the calling thread, :1753-1754).
`Py_HashBuffer` (Python/pyhash.c:148-...) is SipHash keyed by a per-process secret: it is the
oracle `hb`, a function of the bytes, which never answers -1.
-/

namespace PyLean.UnicodeObj.SubRepr

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill PyLean.UnicodeObj.RepTab

/-- A `str` object, as above. -/
structure UObj where
  exact : Bool
  compact : Bool
  kind : Kind
  units : Str
  refcnt : Nat
  hash : Int
  interned : Bool
  deriving DecidableEq, Repr

/-- Type invariant: every unit fits the kind (`_PyUnicode_CheckConsistency`). -/
def UObj.Inv (o : UObj) : Prop := ∀ c ∈ o.units, c ≤ o.kind.maxChar

/-- An argument of the C API: a `str` (exact or subclass instance) or any other object. -/
inductive CArg where
  | str (o : UObj)
  | other
  deriving DecidableEq, Repr

/-- `PyErr_BadArgument()`, Python/errors.c:803-810. -/
def badArgument : PyExc := .typeError "bad argument type for built-in operation"

def strIndexError : PyExc := .indexError "string index out of range"

/-! ## `unicode_char` and `PyUnicode_FromOrdinal` -/

/-- `unicode_char(ch)`, :1833-1855: the `LATIN1(ch)` singleton below 256 (:1836-1838), else
`PyUnicode_New(1, ch)` (:1840-1844; its `SystemError` above `MAX_UNICODE`) and the one unit
written in its kind (:1846-1852). -/
def unicodeCharT (ch : Nat) : Py TRes :=
  if ch < 256 then .ok (.latin1 ch)
  else match newObj 1 ch true with
    | .error e => .error e
    | .ok k => .ok (.fresh k (copyUnits k [ch]))

/-- `PyUnicode_FromOrdinal(ordinal)`, :3435-3445, for a C `int`. -/
def fromOrdinal (ordinal : Int) : Py TRes :=
  if ordinal < 0 ∨ ordinal > maxUnicode then                                  -- :3438
    .error (.valueError "chr() arg not in range(0x110000)")                    -- :3439-3441
  else unicodeCharT ordinal.toNat                                              -- :3444

/-! ## `PyUnicode_GetLength`, `PyUnicode_ReadChar`, `PyUnicode_WriteChar` -/

/-- `PyUnicode_GetLength(unicode)`, :4221-4229. -/
def getLength : CArg → Py Int
  | .other => .error badArgument                                               -- :4224-4227
  | .str o => .ok o.units.length                                               -- :4228

/-- `PyUnicode_ReadChar(unicode, index)`, :4231-4248, `index` a `Py_ssize_t`. -/
def readChar (u : CArg) (index : Int) : Py Nat :=
  match u with
  | .other => .error badArgument                                               -- :4237-4240
  | .str o =>
    if index < 0 ∨ index ≥ o.units.length then .error strIndexError            -- :4241-4244
    else .ok (o.units.getD index.toNat 0)                                      -- :4245-4247

/-- `_PyUnicode_IsModifiable(unicode)`, :1747-1766 (default build). -/
def isModifiable (o : UObj) : Bool :=
  if !o.exact then false                                                       -- :1751-1752
  else if o.refcnt ≠ 1 then false                                              -- :1755-1756
  else if o.hash ≠ -1 then false                                               -- :1757-1758
  else if o.interned then false                                                -- :1759-1760
  else true                                                                    -- :1765

/-- `PyUnicode_WriteChar(unicode, index, ch)`, :4250-4270: the object afterwards. `ch` is a
`Py_UCS4`; `PyUnicode_WRITE` stores it cast to the unit of the kind. -/
def writeChar (u : CArg) (index : Int) (ch : Nat) : Py UObj :=
  match u with
  | .other => .error badArgument                                               -- :4253-4256
  | .str o =>
    if !o.compact then .error badArgument                                      -- :4253-4256
    else if index < 0 ∨ index ≥ o.units.length then .error strIndexError       -- :4257-4260
    else if !isModifiable o then                                               -- :4261-4262
      .error (.named "SystemError" "Cannot modify a string currently used")    -- :1376-1379
    else if ch > o.kind.maxChar then                                           -- :4263
      .error (.valueError "character out of range")                            -- :4264-4265
    else .ok { o with units := o.units.set index.toNat (ch % 2 ^ (8 * o.kind.width)) }  -- :4267-4269

/-! ## `unicode_hash` -/

/-- `unicode_hash(self)`, :11727-11746: the hash and the object afterwards. The buffer is
`PyUnicode_GET_LENGTH * PyUnicode_KIND` bytes of the data, little-endian units on the pod. -/
def unicodeHash (hb : List Nat → Int) (o : UObj) : Int × UObj :=
  if o.hash ≠ -1 then (o.hash, o)                                              -- :11737-11740
  else
    let x := hb (toLE o.kind.width o.units)                                    -- :11741-11742
    (x, { o with hash := x })                                                  -- :11744-11745

/-- `bytes_hash(self)`, Objects/bytesobject.c:1713-1724, of a `bytes` object with the cached
hash `cached`: the twin the comment above `unicode_hash` (:11727-11728) compares with. -/
def bytesHash (hb : List Nat → Int) (b : List Nat) (cached : Int) : Int :=
  if cached = -1 then hb b else cached

end PyLean.UnicodeObj.SubRepr
