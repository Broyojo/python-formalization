import PyLean.UnicodeObj.CtorNew
import PyLean.TypeObj.DictTable
import PyLean.TypeObj.ExcCore

/-!
`str(...)` with keywords, Objects/unicodeobject.c (CPython 3.15.2): `unicode_vectorcall`
(:13927-13972), whose keyword branch (:13934-13948) builds the positional tuple
(`PyTuple_FromArray`) and the keyword dict (`_PyStack_AsDict`, Objects/call.c:986-995, over
`_PyDict_FromItems`, Objects/dictobject.c:2341-2377) and calls the Argument Clinic wrapper
`unicode_new` (Objects/clinic/unicodeobject.c.h:1829-1918), which matches the dict against the
keywords `object`, `encoding`, `errors` (`_PyArg_UnpackKeywords`, Python/getargs.c:2518-2695, and
`error_unexpected_keyword_arg`, :1575-1636). `str.__new__(str, ...)` goes through
`tp_new_wrapper` (Objects/typeobject.c:10512-10589), which does the same two allocations and calls
the same wrapper; `tpNewWrapperStr` mirrors it for the twin. `kwnames` is an `Option`: `none` for
`NULL`, `some kw` for a tuple, possibly empty. The two functions treat an empty tuple differently:
`unicode_vectorcall` tests its size (:13934) and takes the positional path, `tp_new_wrapper` tests
only `kwnames != NULL` (typeobject.c:10578) and builds an empty dict, an allocation that can be
refused (`dict_new_presized(0)` -> `PyDict_New` -> `new_dict`, dictobject.c:2357-2360, :2315-2317,
:1053-1057, :936-946). Python code never passes an empty non-NULL `kwnames` (`f(**{})` goes
through `CALL_FUNCTION_EX` -> `PyObject_Call` -> `_PyVectorcall_Call`, which passes `NULL` for an
empty dict, Objects/call.c:271-274); a C caller can (`_testcapi.pyobject_vectorcall(f, args, ())`,
Modules/_testcapi/vectorcall.c:75-101, which passes a tuple `kwnames` on as it is).

Keyword names. A name is an exact `str` or an instance of a `str` subclass (`_PyStack_UnpackDict`
only requires `Py_TPFLAGS_UNICODE_SUBCLASS`, call.c:1059-1077, so `str(**{S('object'): b'x'})`
gets here with an `S` name). A subclass instance carries its class (`KCls`: names, the `str`
subclasses of its MRO, and which of `tp_hash`, `tp_richcompare`, `tp_str` are Python-level slots)
and an object id. Every Python-level slot call is an event of the history (`Ev`), and its outcome is
an arbitrary function of the history before it (`Oracle`): a `__hash__`, `__eq__` (with the truth
test of what it returns) or `__str__` that raises, returns anything, keeps state or re-enters
`str()` is covered. The dicts these functions build are not reachable from Python code (only
through `gc.get_referrers`, outside the project's heap scope), so a callback cannot mutate them and
the "dict was mutated, restart" branches of the lookup (dictobject.c:1142-1148, :1198-1204) are not
taken (`recheck` mirrors them; they always pass). The values are only stored until the conversions at the end, so each value is described as
it is when `unicode_new` reads it.

Scope: the recursion guard of `PyObject_RichCompare` (object.c:1111-1113), `PyErr_CheckSignals`,
and allocation failures while an exception message is formatted are not modelled; classes are
modelled by identity (`KCls`), as a stated scope limit.
-/

namespace PyLean.UnicodeObj.CtorKw

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CtorNew

/-! ## Names, events and callbacks -/

/-- A `str` subclass, by identity: its `tp_name` and `%T` name (`ty`), the fully qualified names
of the `str` subclasses in its MRO, itself first (`PyType_IsSubtype`), and whether `tp_hash`,
`tp_richcompare` and `tp_str` are Python-level slots (`slot_tp_hash` or
`PyObject_HashNotImplemented`, `slot_tp_richcompare`, `slot_tp_str`); otherwise the class inherits
`unicode_hash`, `PyUnicode_RichCompare` and `unicode_str` (unicodeobject.c:14101, :14113, :14103). -/
structure KCls where
  ty : Ty
  mro : List String
  hash : Bool
  cmp : Bool
  str : Bool
  deriving Repr, DecidableEq

/-- A keyword name: an exact `str`, or a subclass instance (text, class, object id). -/
inductive KName where
  | exact (s : Str)
  | sub (s : Str) (c : KCls) (oid : Nat)
  deriving Repr, DecidableEq

def KName.text : KName → Str
  | .exact s => s
  | .sub s _ _ => s

def KName.cls : KName → Option KCls
  | .exact _ => none
  | .sub _ c _ => some c

def KName.isExact : KName → Bool
  | .exact _ => true
  | .sub _ _ _ => false

/-- An operand of a comparison: the `i`-th keyword name, or one of the interned exact `str`
keywords of the parser (`&_Py_ID(object)` and so on, clinic :1836-1847). -/
inductive Opnd where
  | name (i : Nat)
  | lit (s : Str)
  deriving Repr, DecidableEq

/-- A call into Python code: `tp_hash` of name `i` (its `__hash__`); `tp_richcompare` of name `i`'s
class called as `(name i, other, Py_EQ)` (its `__eq__`, then the truth test of the result in
`PyObject_RichCompareBool`, object.c:1139-1146); `tp_str` of name `i` (its `__str__`). -/
inductive Ev where
  | hash (i : Nat)
  | cmp (i : Nat) (other : Opnd)
  | str (i : Nat)
  deriving Repr, DecidableEq

/-- What the callbacks do, each a function of the history of calls before it. `cmp` gives `none`
for `NotImplemented`, else the truth value of the result (an exception from `__bool__` included);
`str` gives what `__str__` returned: a `str` of any class (its text) or another object. -/
structure Oracle where
  hash : List Ev → Nat → Py Int
  cmp : List Ev → Nat → Opnd → Py (Option Bool)
  str : List Ev → Nat → Py StrRet

/-- A computation that makes callbacks: the history goes in and comes out, also on failure. -/
def KM (α : Type) : Type := List Ev → Py α × List Ev

instance : Monad KM where
  pure a := fun h => (.ok a, h)
  bind x f := fun h =>
    match x h with
    | (.ok a, h') => f a h'
    | (.error e, h') => (.error e, h')

def KM.throw {α : Type} (e : PyExc) : KM α := fun h => (.error e, h)

def KM.lift {α : Type} (r : Py α) : KM α := fun h => (r, h)

theorem KM.bind_def {α β : Type} (x : KM α) (f : α → KM β) (h : List Ev) :
    (x >>= f) h = match x h with
      | (.ok a, h') => f a h'
      | (.error e, h') => (.error e, h') := rfl

theorem KM.pure_def {α : Type} (a : α) (h : List Ev) : (pure a : KM α) h = (.ok a, h) := rfl

/-- Run the callback of `ev`; the outcome is the oracle's on the history so far. -/
def call {α : Type} (out : List Ev → Py α) (ev : Ev) : KM α := fun h => (out h, h ++ [ev])

/-- The memory refusals of the keyword path, as explicit inputs (`MemoryError`): `base` is the
allocator of `CtorNew` (the positional tuple and the dict object); `dictKeys i` refuses the keys
table allocated while name `i` is inserted, if one is (`insert_to_emptydict`'s `new_keys_object`,
dictobject.c:2061-2066, or `insertion_resize` in `insert_combined_dict`, :1873-1884); `list`
refuses `PySequence_List(kwtuple)` (getargs.c:1601-1604); `sug` refuses an allocation of
`_Py_CalculateSuggestions` (the name's UTF-8 cache, Python/suggestions.c:142-145, or its row buffer,
:146-149), after which no suggestion is made (the error is cleared by `PyErr_Format`,
Python/errors.c:1224-1226). -/
structure KAlloc where
  base : Alloc
  dictKeys : Nat → Bool
  list : Bool
  sug : Bool

/-! ## Hashing and comparing names -/

/-- `_PyObject_HashFast(key)` (Include/internal/pycore_object.h) for name `i`: an exact `str`'s
cached or computed hash, `unicode_hash` for a class that inherits it (the hash of the text, `sh`,
randomized by `PYTHONHASHSEED`), else `PyObject_Hash`, the Python-level slot. -/
def nameHash (H : Oracle) (sh : Str → Int) (ks : List KName) (i : Nat) : KM Int :=
  match ks[i]? with
  | some (.sub s c _) => if c.hash then call (fun h => H.hash h i) (.hash i) else pure (sh s)
  | some (.exact s) => pure (sh s)
  | none => pure (sh [])

def opText (ks : List KName) : Opnd → Str
  | .name i => (ks[i]?.map KName.text).getD []
  | .lit s => s

def opCls (ks : List KName) : Opnd → Option KCls
  | .name i => (ks[i]?).bind KName.cls
  | .lit _ => none

/-- The object id of an operand that is a subclass instance (identity matters only for those: an
exact name and an equal keyword constant compare equal by text, with no call, whether or not they
are one object). -/
def opOid (ks : List KName) : Opnd → Option Nat
  | .name i => match ks[i]? with | some (.sub _ _ o) => some o | _ => none
  | .lit _ => none

/-- `x`'s `tp_richcompare` called as `(x, y, Py_EQ)`: `PyUnicode_RichCompare` (unicodeobject.c:
11263-11295: both are `str` instances, so the text equality of :11286-11289, or `True` for one
object, :11270-11276) for an exact `str` or a class that inherits it; otherwise the Python-level
slot, an event. -/
def richSlot (H : Oracle) (ks : List KName) (x y : Opnd) : KM (Option Bool) :=
  match x, opCls ks x with
  | .name i, some c =>
    if c.cmp then call (fun h => H.cmp h i y) (.cmp i y)
    else pure (some (opText ks x == opText ks y))
  | _, _ => pure (some (opText ks x == opText ks y))

/-- `Py_IS_TYPE(v, Py_TYPE(w))` and `PyType_IsSubtype(Py_TYPE(w), Py_TYPE(v))`. -/
def sameType (a b : Option KCls) : Bool := a == b

def isSubtype (w v : Option KCls) : Bool :=
  match w, v with
  | _, none => true
  | none, some _ => false
  | some cw, some cv => cw.mro.contains cv.ty.fq

/-- `PyObject_RichCompareBool(v, w, Py_EQ)`, object.c:1122-1148: one object is equal to itself
(:1129-1134); otherwise `do_richcompare` (:1049-1094): the reflected slot first when `w`'s type is
a proper subtype of `v`'s (:1055-1063), then `v`'s (:1064-1069), then `w`'s if not tried
(:1070-1075; `_Py_SwappedOp[Py_EQ]` is `Py_EQ`), then identity (:1080), each `NotImplemented`
passing on. -/
def richEq (H : Oracle) (ks : List KName) (v w : Opnd) : KM Bool := do
  let same : Bool := match opOid ks v, opOid ks w with
    | some a, some b => a == b
    | _, _ => false
  if same then pure true
  else
    let tv := opCls ks v
    let tw := opCls ks w
    let checked := !sameType tv tw && isSubtype tw tv
    let r1 ← if checked then richSlot H ks w v else pure none
    match r1 with
    | some b => pure b
    | none =>
      let r2 ← richSlot H ks v w
      match r2 with
      | some b => pure b
      | none =>
        let r3 ← if !checked then richSlot H ks w v else pure none
        match r3 with
        | some b => pure b
        | none => pure false

/-! ## The keyword dict -/

/-- A combined dict with no deletion: its index table and its entries in order (the name index of
the key, the stored hash, the value). -/
structure KDict where
  t : TypeObj.DictKeys
  ents : List (Nat × Int × CObj)

/-- What one `check_lookup` call answers in `do_lookup`: 1 (found), 0 (probe on), or
`DKIX_KEY_CHANGED` (the dict was mutated during the comparison: restart). An error is the `KM`
exception (`DKIX_ERROR`). -/
inductive Chk where
  | found
  | miss
  | changed
  deriving Repr, DecidableEq

/-- `ep->me_key == key` for a stored name and the probe. Only subclass instances carry an object
id; two exact `str` that are one object have equal text and equal hash, so each comparison
function below gives the same answer, with no call, whether or not they are one object. -/
def identical (ks : List KName) (a b : Opnd) : Bool :=
  match opOid ks a, opOid ks b with
  | some x, some y => x == y
  | _, _ => false

/-- `PyUnicode_CheckExact(key)` of the probe. -/
def opExact (ks : List KName) : Opnd → Bool
  | .name i => (ks[i]?.map KName.isExact).getD true
  | .lit _ => true

/-- The re-check after `PyObject_RichCompareBool` in `compare_unicode_generic` (dictobject.c:
1142-1148) and `compare_generic` (:1198-1204): `dk == mp->ma_keys && ep->me_key == startkey`, read
after the call: its answer `cmp` if so, else `DKIX_KEY_CHANGED`. The table and entry read are the
dict's after the callback; no callback can reach these dicts (module docstring), so they are the
ones read before it and the re-check passes. -/
def recheck (d : KDict) (ix k : Nat) (cmp : Bool) : Chk :=
  if (d.ents[ix]?).map (·.1) = some k then (if cmp then .found else .miss) else .changed

/-- The `check_lookup` that `_Py_dict_lookup` (dictobject.c:1327-1391) hands to `do_lookup`, for
the stored entry `ix` (name `k`, stored hash `kh`) and the probe:

* a unicode (non-general) table and an exact `str` probe (:1340-1351): `compare_unicode_unicode`
  (:1160-1173): found when `ep_key == key` or the cached hash is `hash` and `unicode_eq` holds,
  with no call;
* a unicode table and any other probe (:1352-1363): `compare_unicode_generic` (:1125-1151): the
  cached hash first (:1134), then `PyObject_RichCompareBool(startkey, key, Py_EQ)` (:1137), its
  error passed on (:1139-1141), then the re-check (:1142-1148);
* a general table (:1377-1381): `compare_generic` (:1181-1207): identity first (:1187-1189:
  found, with no hash comparison and no call), then the stored hash (:1190), then
  `PyObject_RichCompareBool` (:1193), its error passed on (:1195-1197), then the re-check
  (:1198-1204). -/
def checkLookup (H : Oracle) (ks : List KName) (d : KDict) (ix k : Nat) (kh : Int) (probe : Opnd)
    (hash : Int) : KM Chk :=
  if d.t.unicode then
    if opExact ks probe then
      pure (if identical ks (.name k) probe ||
          (decide (kh = hash) && opText ks (.name k) == opText ks probe) then .found else .miss)
    else if kh = hash then do
      let c ← richEq H ks (.name k) probe
      pure (recheck d ix k c)
    else pure .miss
  else
    if identical ks (.name k) probe then pure .found
    else if kh = hash then do
      let c ← richEq H ks (.name k) probe
      pure (recheck d ix k c)
    else pure .miss

/-- What `do_lookup` returns: an entry index, `DKIX_EMPTY`, or `DKIX_KEY_CHANGED`. -/
inductive LRes where
  | ix (n : Nat)
  | empty
  | changed
  deriving Repr, DecidableEq

/-- `do_lookup` (dictobject.c:1081-1123) along the probe sequence of `hash`: an index `ix >= 0`
goes to `checkLookup` (an error returned, 1 gives `ix`, `DKIX_KEY_CHANGED` returned, 0 probes on,
:1092-1099), `DKIX_EMPTY` ends the search (:1100-1102), a dummy probes on (:1103-1104). -/
def lookup (H : Oracle) (ks : List KName) (d : KDict) (probe : Opnd) (hash : Int) :
    Nat → Nat → Nat → KM LRes
  | 0, _, _ => KM.throw .modelFuel
  | fuel + 1, i, perturb => do
    let ix := d.t.slot i
    let next := TypeObj.probeNext d.t.log2 i perturb
    if ix ≥ 0 then
      match d.ents[ix.toNat]? with
      | some (k, kh, _) =>
        match ← checkLookup H ks d ix.toNat k kh probe hash with
        | .found => pure (.ix ix.toNat)
        | .changed => pure .changed
        | .miss => lookup H ks d probe hash fuel next.1 next.2
      | none => lookup H ks d probe hash fuel next.1 next.2
    else if ix = -1 then pure .empty
    else lookup H ks d probe hash fuel next.1 next.2

/-- `_Py_dict_lookup(mp, key, hash, &value)` (dictobject.c:1327-1391): `do_lookup` from slot
`hash & mask` with `perturb = hash`, and `goto start` on `DKIX_KEY_CHANGED` (:1360-1362,
:1379-1381; `restarts` bounds these, which no callback can cause here). The entry index found. -/
def dictLookupR (H : Oracle) (ks : List KName) (d : KDict) (probe : Opnd) (hash : Int) :
    Nat → KM (Option Nat)
  | 0 => KM.throw .modelFuel
  | restarts + 1 => do
    match ← lookup H ks d probe hash (TypeObj.slotFuel d.t) (TypeObj.hashBits hash % d.t.size)
        (TypeObj.hashBits hash) with
    | .ix n => pure (some n)
    | .empty => pure none
    | .changed => dictLookupR H ks d probe hash restarts

def dictLookup (H : Oracle) (ks : List KName) (d : KDict) (probe : Opnd) (hash : Int) :
    KM (Option Nat) :=
  dictLookupR H ks d probe hash 2

/-- `dict_unhashable_type(op, key)`, dictobject.c:2441-2460: an exact `TypeError` from the hash is
replaced by `TypeError("cannot use '%T' as a dict key (%S)")`; any other exception stays. -/
def unhashable (k : Option KName) : PyExc → PyExc
  | .typeError m =>
    let fq := match k with | some (.sub _ c _) => c.ty.fq | _ => "str"
    .typeError s!"cannot use '{fq}' as a dict key ({m})"
  | e => e

def withUnhashable {α : Type} (k : Option KName) (x : KM α) : KM α := fun h =>
  match x h with
  | (.error e, h') => (.error (unhashable k e), h')
  | r => r

/-- One `setitem_lock_held(dict, key, value)` (dictobject.c:2818-2825, through
`setitem_take2_lock_held` :2748-2760 and `setitem_take2_lock_held_known_hash` :2733-2746): the hash
(its failure through `dict_unhashable_type`); for `Py_EMPTY_KEYS`, `insert_to_emptydict` (:2053-2095:
its keys table, no lookup); else `insertdict` (:2000-2049): the lookup, then `replace_value` for a
key found (:1966-1992: the key stays, the value is replaced) or `insert_combined_dict`
(:1867-1909: its resizes, then the new entry). -/
def setItem (A : KAlloc) (H : Oracle) (sh : Str → Int) (ks : List KName) (d : KDict) (i : Nat)
    (v : CObj) : KM KDict := do
  let h ← withUnhashable ks[i]? (nameHash H sh ks i)
  let isStr := (ks[i]?.map KName.isExact).getD true
  if d.t.isEmptyKeys then
    if A.dictKeys i then KM.throw memoryErr
    else pure ⟨d.t.insertToEmpty (TypeObj.hashBits h) isStr, [(i, h, v)]⟩
  else
    match ← dictLookup H ks d (.name i) h with
    | some ix => pure ⟨d.t, d.ents.modify ix (fun e => (e.1, e.2.1, v))⟩
    | none =>
      let hs := d.ents.map fun e => TypeObj.hashBits e.2.1
      let resizes := (d.t.unicode && !isStr) || decide (d.t.usable ≤ 0)
      if resizes && A.dictKeys i then KM.throw memoryErr
      else pure ⟨d.t.insertCombined hs (TypeObj.hashBits h) isStr, d.ents ++ [(i, h, v)]⟩

def setItems (A : KAlloc) (H : Oracle) (sh : Str → Int) (ks : List KName) :
    KDict → Nat → List CObj → KM KDict
  | d, _, [] => pure d
  | d, i, v :: vs => do
    let d ← setItem A H sh ks d i v
    setItems A H sh ks d (i + 1) vs

/-- `_PyStack_AsDict(values, kwnames)` (call.c:986-995) = `_PyDict_FromItems` (dictobject.c:
2341-2377): the scan for `PyUnicode_CheckExact` (:2346-2355), `dict_new_presized` (:2357-2360,
:2307-2333; refused as `A.base.dict n`), then `setitem_lock_held` per name in order
(:2365-2374), stopping at the first failure. -/
def stackAsDict (A : KAlloc) (H : Oracle) (sh : Str → Int) (ks : List KName) (vs : List CObj) :
    KM KDict :=
  let unicode := ks.all KName.isExact
  if A.base.dict ks.length then KM.throw memoryErr
  else setItems A H sh ks ⟨TypeObj.presizedTable ks.length unicode, []⟩ 0 vs

/-! ## The clinic wrapper with a keyword dict -/

def kwObject : Str := lit "object"
def kwEncoding : Str := lit "encoding"
def kwErrors : Str := lit "errors"

/-- `kwtuple`, clinic :1836-1847. -/
def kwtuple : List Str := [kwObject, kwEncoding, kwErrors]

/-- `PyDict_GetItemRef(kwargs, keyword)`, dictobject.c:2564-2581, for an interned keyword: its
hash (an exact `str`, no call), then the lookup; the value found. -/
def getItemRef (H : Oracle) (sh : Str → Int) (ks : List KName) (d : KDict) (kw : Str) :
    KM (Option CObj) := do
  match ← dictLookup H ks d (.lit kw) (sh kw) with
  | some ix => pure ((d.ents[ix]?).map fun e => e.2.2)
  | none => pure none

/-- `tuple_contains(kwtuple, keyword)` (tupleobject.c:423-432) through `PySequence_Contains`:
`PyObject_RichCompareBool(item, keyword, Py_EQ)` for each keyword in order while the result is 0. -/
def contains (H : Oracle) (ks : List KName) (k : Nat) : List Str → KM Bool
  | [] => pure false
  | c :: cs => do
    if ← richEq H ks (.lit c) (.name k) then pure true else contains H ks k cs

def hasSurrogate (s : Str) : Bool := s.any fun c => decide (0xD800 ≤ c) && decide (c ≤ 0xDFFF)

/-- `_Py_CalculateSuggestions(kwlist, keyword)` (Python/suggestions.c:127-178, modelled by
`TypeObj.calcSuggestion`): no suggestion when the name has no UTF-8 form (a surrogate,
`PyUnicode_AsUTF8AndSize` fails, :142-145) or an allocation is refused. -/
def suggestion (A : KAlloc) (name : Str) : Option String :=
  if hasSurrogate name || A.sug then none
  else TypeObj.calcSuggestion (kwtuple.map toLeanString) (toLeanString name)

/-- `%S` of name `k` in `PyUnicode_FromFormat` (unicodeobject.c:3001-3015): `PyObject_Str`
(object.c:801-841): an exact `str` itself, `unicode_str`'s copy for a class that inherits it,
else the slot, whose non-`str` result is refused (:833-838). -/
def nameStr (H : Oracle) (ks : List KName) (k : Nat) : KM Str :=
  match ks[k]? with
  | some (.sub s c _) =>
    if c.str then do
      match ← call (fun h => H.str h k) (.str k) with
      | .str t _ _ => pure t
      | .nonStr t => KM.throw (.typeError s!"{c.ty.fq}.__str__() must return a str, not {t.fq}")
    else pure s
  | some (.exact s) => pure s
  | none => pure []

/-- `error_unexpected_keyword_arg(kwargs, NULL, kwtuple, "str")`, getargs.c:1575-1636: for each
key in dict order, `PyUnicode_Check` (always true for a name), then `PySequence_Contains(kwtuple,
key)`: its exception passed on; 0 gives `PySequence_List(kwtuple)`, the suggestion and
`"%.200s%s got an unexpected keyword argument '%S'"` (with `". Did you mean '%S'?"`), the failure
of `%S` passed on (`_PyErr_FormatV` sets nothing then, errors.c:1219-1233); if every key is a
keyword, `"invalid keyword argument for %.200s%s"` (:1632-1635). Always an exception. -/
def unexpected (A : KAlloc) (H : Oracle) (ks : List KName) : List (Nat × Int × CObj) → KM Unit
  | [] => KM.throw (.typeError "invalid keyword argument for str()")
  | (k, _, _) :: rest => do
    if ← contains H ks k kwtuple then unexpected A H ks rest
    else if A.list then KM.throw memoryErr
    else
      let sug := suggestion A ((ks[k]?.map KName.text).getD [])
      let s ← nameStr H ks k
      let head := s!"str() got an unexpected keyword argument '{toLeanString s}'"
      KM.throw (.typeError (match sug with
        | some g => head ++ s!". Did you mean '{g}'?"
        | none => head))

/-- The keyword loop of `_PyArg_UnpackKeywords` (getargs.c:2625-2662) from parameter `i`: while
keywords remain, `PyDict_GetItemRef` of the keyword (its failure returned); when none remain the
loop stops (`i >= reqlimit`, :2639-2641). `buf` is what has been written so far. -/
def kwLoop (H : Oracle) (sh : Str → Int) (ks : List KName) (d : KDict) :
    Nat → List Str → List (Option CObj) → KM (Nat × List (Option CObj))
  | n, [], buf => pure (n, buf)
  | n, kw :: rest, buf =>
    if n = 0 then pure (0, buf)
    else do
      let cur ← getItemRef H sh ks d kw
      kwLoop H sh ks d (if cur.isSome then n - 1 else n) rest (buf ++ [cur])

/-- The "given by name and position" check, getargs.c:2665-2688. -/
def posCheck (H : Oracle) (sh : Str → Int) (ks : List KName) (d : KDict) :
    Nat → List Str → KM Unit
  | _, [] => pure ()
  | i, kw :: rest => do
    if (← getItemRef H sh ks d kw).isSome then
      KM.throw (.typeError s!"argument for str() given by name ('{toLeanString kw}') and position ({i + 1})")
    else posCheck H sh ks d (i + 1) rest

/-- `_PyArg_UnpackKeywords(args, nargs, kwargs, NULL, &_parser, 0, 3, 0, 0, argsbuf)` (getargs.c:
2518-2695) for `str` (no positional-only parameter, `maxargs` 3, `reqlimit` 0): the fast path for
no keyword (:2568-2571), `"%.200s%s takes at most %d %sargument%s (%zd given)"` (:2572-2584), the
positional bound (:2585-2603), the copies (:2621-2623), the keyword loop, and with keywords left
the name-and-position check and `error_unexpected_keyword_arg` (:2664-2692). The buffer: one entry
per parameter written, `none` for `NULL`. -/
def unpackKw (A : KAlloc) (H : Oracle) (sh : Str → Int) (ks : List KName) (args : List CObj)
    (d : KDict) : KM (List (Option CObj)) := do
  let nargs := args.length
  let nkwargs := d.ents.length
  if nkwargs = 0 ∧ nargs ≤ 3 then pure (args.map some)
  else if nargs + nkwargs > 3 then
    KM.throw (.typeError s!"str() takes at most 3 {if nargs = 0 then "keyword " else ""}arguments ({nargs + nkwargs} given)")
  else if nargs > 3 then
    KM.throw (.typeError s!"str() takes at most 3 positional arguments ({nargs} given)")
  else
    let (left, buf) ← kwLoop H sh ks d nkwargs (kwtuple.drop nargs) (args.map some)
    if left > 0 then do
      posCheck H sh ks d 0 (kwtuple.take nargs)
      unexpected A H ks d.ents
      pure buf
    else pure buf

/-- `unicode_new(&PyUnicode_Type, args, kwargs)` with a keyword dict, clinic :1829-1918: `noptargs`
(:1863), `_PyArg_UnpackKeywords`, then `object` (:1876-1881), `encoding` (:1882-1899) and `errors`
(:1900-1912) in order, each counted down from `noptargs` (`errors` is read only when it is the last
argument given, so it is present there; the `none` case is unreachable), then
`unicode_new_impl`. -/
def unicodeNewKw (A : KAlloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (H : Oracle) (sh : Str → Int) (ks : List KName) (args : List CObj) (d : KDict) : KM RObj := do
  let noptargs := args.length + d.ents.length
  let buf ← unpackKw A H sh ks args d
  let get (i : Nat) : Option CObj := (buf[i]?).getD none
  let impl (x : Option CObj) (e r : Option Bytes) : KM RObj :=
    KM.lift (unicodeNewImpl A.base fromEnc none x e r)
  if noptargs = 0 then impl none none none
  else
    let n1 := if (get 0).isSome then noptargs - 1 else noptargs
    if (get 0).isSome ∧ n1 = 0 then impl (get 0) none none
    else
      match get 1 with
      | some e => do
        let enc ← KM.lift (clinicStr "argument 'encoding'" e)
        if n1 - 1 = 0 then impl (get 0) (some enc) none
        else
          match get 2 with
          | some r => do
            let err ← KM.lift (clinicStr "argument 'errors'" r)
            impl (get 0) (some enc) (some err)
          | none => KM.throw .modelFuel
      | none =>
        match get 2 with
        | some r => do
          let err ← KM.lift (clinicStr "argument 'errors'" r)
          impl (get 0) none (some err)
        | none => KM.throw .modelFuel

/-! ## `unicode_vectorcall` and `tp_new_wrapper` -/

/-- The keyword branch of `unicode_vectorcall` (:13934-13948) and of `tp_new_wrapper`
(typeobject.c:10573-10585): `PyTuple_FromArray` (its failure returned), `_PyStack_AsDict` (its
failure returned), then `unicode_new`. -/
def kwBranch (A : KAlloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj) (H : Oracle)
    (sh : Str → Int) (args : List CObj) (kw : List (KName × CObj)) : KM RObj :=
  match tupleFromArray A.base args.length with
  | .error e => KM.throw e
  | .ok () => do
    let ks := kw.map (·.1)
    let d ← stackAsDict A H sh ks (kw.map (·.2))
    unicodeNewKw A fromEnc H sh ks args d

/-- The positional path of `unicode_vectorcall` (:13950-13971): `_PyArg_CheckPositional("str",
nargs, 0, 3)` (getargs.c:2835-2877), then 0, 1, 2 or 3 arguments. -/
def vecPos (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj) (args : List CObj) : Py RObj :=
  if args.length > 3 then
    .error (.typeError s!"str expected at most 3 arguments, got {args.length}")
  else
    match args with
    | [] => .ok emptyObj
    | [x] => pyObjectStr x
    | [x, e] => do
      let enc ← argAsUtf8 e "encoding"
      fromEnc x (some enc) Option.none
    | x :: e :: r :: _ => do
      let enc ← argAsUtf8 e "encoding"
      let err ← argAsUtf8 r "errors"
      fromEnc x (some enc) (some err)

/-- `unicode_vectorcall(type, args, nargsf, kwnames)` for `type == &PyUnicode_Type` (the assert of
:13931); `kw` is `kwnames` with the values after the positional arguments: `none` for `NULL`,
`some kw` for a tuple (possibly empty). With `kwnames != NULL && PyTuple_GET_SIZE(kwnames) != 0`
(:13934) the keyword branch, otherwise (`NULL` or the empty tuple) the positional path. -/
def unicodeVectorcall (A : KAlloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (H : Oracle) (sh : Str → Int) (args : List CObj) (kw : Option (List (KName × CObj))) :
    KM RObj :=
  match kw with
  | some kw => if kw.length ≠ 0 then kwBranch A fromEnc H sh args kw else KM.lift (vecPos fromEnc args)
  | none => KM.lift (vecPos fromEnc args)

/-- `tp_new_wrapper(str, (str,) + args, kwnames)` (typeobject.c:10512-10589), the `str.__new__`
method, after its checks of `self` and `args[0]` pass (`str.__new__(str, ...)`, :10518-10571): the
tuple of the other arguments (:10573-10576); the keyword dict whenever `kwnames != NULL`
(:10577-10584), an empty tuple included (`_PyStack_AsDict` of no name: `dict_new_presized(0)`,
refusable as `A.base.dict 0`); then `type->tp_new` (:10585), `unicode_new`: with no dict the clinic
fast path (`unicodeNewPos`), with a dict `unicodeNewKw`. -/
def tpNewWrapperStr (A : KAlloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (H : Oracle) (sh : Str → Int) (args : List CObj) (kw : Option (List (KName × CObj))) :
    KM RObj :=
  match tupleFromArray A.base args.length with
  | .error e => KM.throw e
  | .ok () =>
    match kw with
    | some kw => do
      let ks := kw.map (·.1)
      let d ← stackAsDict A H sh ks (kw.map (·.2))
      unicodeNewKw A fromEnc H sh ks args d
    | none => KM.lift (unicodeNewPos A.base fromEnc Option.none args)

/-! ## Properties -/

/-- The twin, as one might expect it: `str(*args)` through `unicode_vectorcall` gives what
`unicode_new(str, args, NULL)` gives, exception text included, for every positional argument
list. -/
def VectorcallMatchesNew : Prop :=
  ∀ (A : KAlloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj) (H : Oracle)
    (sh : Str → Int) (args : List CObj) (h : List Ev),
    unicodeVectorcall A fromEnc H sh args none h = (unicodeNewPos A.base fromEnc Option.none args, h)

def noAlloc : Alloc := ⟨fun _ => false, fun _ => false, false, fun _ => false⟩
def noKAlloc : KAlloc := ⟨noAlloc, fun _ => false, false, false⟩
def noOracle : Oracle := ⟨fun _ _ => .ok 0, fun _ _ _ => .ok none, fun _ _ => .ok (.nonStr noneTy)⟩

/-- `str(b'x', None)` raises `"str() argument 'encoding' must be str, not NoneType"` through the
vectorcall and `"... not None"` through `str.__new__`; and four arguments give
`"str expected at most 3 arguments, got 4"` against `"str() takes at most 3 arguments (4 given)"`. -/
theorem vectorcallMatchesNew_refuted : ¬ VectorcallMatchesNew := by
  intro hm
  have := hm noKAlloc (fun _ _ _ => .ok emptyObj) noOracle (fun _ => 0)
    [.other ⟨"bytes", "bytes"⟩ (.ok (.str (lit "b'x'") Option.none .new)) (some (lit "x")), .none] []
  simp [unicodeVectorcall, vecPos, KM.lift, unicodeNewPos, argAsUtf8, clinicStr,
    CObj.asStr, CObj.ty, noneTy, bind, Except.bind] at this
  exact absurd this (by decide)

/-- Same outcome class. -/
def sameUpToTypeErrorText : Py RObj → Py RObj → Prop
  | .ok a, .ok b => a = b
  | .error (.typeError _), .error (.typeError _) => True
  | .error e, .error f => e = f
  | _, _ => False

/-- The twin, narrowed to what holds. For every allocator, decoder, callbacks, string hash,
history and positional argument list (any objects, any `tp_str` outcome):

* `kwnames == NULL`: `unicode_vectorcall` calls nothing back, and when the args tuple of
  `str.__new__` (`tp_new_wrapper`) is not refused, both return the same object (text, class and
  identity) or raise the same exception, except that where one raises `TypeError` so does the
  other, with possibly different text (the arity message, and `%T` against `tp_name`/`None` for a
  non-`str` encoding or errors); when that tuple is refused, `str.__new__` raises `MemoryError`,
  which the vectorcall, allocating no tuple, does not;
* `kwnames` an empty tuple (only a C caller passes one): `unicode_vectorcall` does exactly what it
  does for `NULL`; `tp_new_wrapper` does what it does for `NULL` unless the empty keyword dict it
  builds is refused (`A.base.dict 0`), and then raises `MemoryError` (the stated exception to the
  twin: the vectorcall builds no dict; the unnarrowed version is `VectorcallTwinEmptyKw`, false);
* with keyword names (exact `str` or subclass instances, any callbacks): `str(*args, **kw)` and
  `str.__new__(str, *args, **kw)` make the same callbacks in the same order and give the same result,
  and that is: `MemoryError` when there are positional arguments and `PyTuple_FromArray` refuses
  them (the allocator, or more than `(PY_SSIZE_T_MAX - 32) / 8` items), else `_PyStack_AsDict`
  (`stackAsDict`: hashes and equality callbacks, their exceptions passed on) and `unicode_new` on that
  dict (`unicodeNewKw`), each failure returned as it is; with no positional argument the tuple is the
  empty singleton and is never refused. -/
def VectorcallTwin : Prop :=
  ∀ (A : KAlloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj) (H : Oracle)
    (sh : Str → Int) (h : List Ev) (args : List CObj),
    ((unicodeVectorcall A fromEnc H sh args none h).2 = h ∧
     (tupleFromArray A.base args.length = .ok () →
       sameUpToTypeErrorText (unicodeVectorcall A fromEnc H sh args none h).1
         (tpNewWrapperStr A fromEnc H sh args none h).1) ∧
     (tupleFromArray A.base args.length ≠ .ok () →
       tpNewWrapperStr A fromEnc H sh args none h = (.error memoryErr, h))) ∧
    (unicodeVectorcall A fromEnc H sh args (some []) h = unicodeVectorcall A fromEnc H sh args none h ∧
     tpNewWrapperStr A fromEnc H sh args (some []) h =
       (if A.base.dict 0 = true then (.error memoryErr, h)
        else tpNewWrapperStr A fromEnc H sh args none h)) ∧
    ∀ kw : List (KName × CObj), kw ≠ [] →
      unicodeVectorcall A fromEnc H sh args (some kw) h = tpNewWrapperStr A fromEnc H sh args (some kw) h ∧
      unicodeVectorcall A fromEnc H sh args (some kw) h =
        (if args ≠ [] ∧ ((args.length : Int) > (ssizeMax - 32) / 8 ∨ A.base.tuple args.length = true)
         then (.error memoryErr, h)
         else (stackAsDict A H sh (kw.map (·.1)) (kw.map (·.2)) >>=
                unicodeNewKw A fromEnc H sh (kw.map (·.1)) args) h)

/-- The twin with an empty `kwnames` tuple and no exception for the dict: whenever the args tuple
is not refused, `unicode_vectorcall` and `tp_new_wrapper` give the same outcome class. False: with
the empty dict refused, `str()` is `''` and `str.__new__(str)` raises `MemoryError`
(`emptyKwDictRefusalDiffers_proven`). -/
def VectorcallTwinEmptyKw : Prop :=
  ∀ (A : KAlloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj) (H : Oracle)
    (sh : Str → Int) (h : List Ev) (args : List CObj),
    tupleFromArray A.base args.length = .ok () →
      sameUpToTypeErrorText (unicodeVectorcall A fromEnc H sh args (some []) h).1
        (tpNewWrapperStr A fromEnc H sh args (some []) h).1

/-- On record (not a bug report: reachable only from C with an empty `kwnames` tuple, and
observable only when the allocator refuses a dict): `VectorcallTwinEmptyKw` is false. -/
def EmptyKwDictRefusalDiffers : Prop := ¬ VectorcallTwinEmptyKw

theorem same_refl (r : Py RObj) : sameUpToTypeErrorText r r := by
  rcases r with e | a
  · cases e <;> simp [sameUpToTypeErrorText]
  · rfl

theorem conv_same (o : CObj) (n d : String) (k : Bytes → Py RObj) :
    sameUpToTypeErrorText (argAsUtf8 o n >>= k) (clinicStr d o >>= k) := by
  unfold argAsUtf8 clinicStr
  cases o.asStr with
  | none => simp [bind, Except.bind, sameUpToTypeErrorText, CtorNew.badArgument]
  | some s => exact same_refl _

theorem conv2_same (o p : CObj) (k : Bytes → Bytes → Py RObj) :
    sameUpToTypeErrorText (argAsUtf8 o "encoding" >>= fun a => argAsUtf8 p "errors" >>= fun b => k a b)
      (clinicStr "argument 'encoding'" o >>= fun a => clinicStr "argument 'errors'" p >>= fun b => k a b) := by
  unfold argAsUtf8 clinicStr
  cases ho : o.asStr with
  | none => simp [bind, Except.bind, sameUpToTypeErrorText, CtorNew.badArgument]
  | some s =>
    simp only [bind, Except.bind]
    cases hn : noNul s with
    | error e => exact same_refl _
    | ok a =>
      simp only
      cases hp : p.asStr with
      | none => simp [sameUpToTypeErrorText, CtorNew.badArgument]
      | some t => exact same_refl _

theorem pos_same (A : Alloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (args : List CObj) :
    sameUpToTypeErrorText (vecPos fromEnc args) (unicodeNewPos A fromEnc Option.none args) := by
  unfold vecPos unicodeNewPos
  by_cases h3 : args.length > 3
  · simp [h3, sameUpToTypeErrorText]
  · simp only [h3, ite_false]
    match args with
    | [] => exact same_refl _
    | [x] =>
      simp only [unicodeNewImpl, Option.isNone_none, Bool.and_self, ite_true, newFinish_none]
      exact same_refl _
    | [x, e] =>
      have := conv_same e "encoding" "argument 'encoding'" (fun enc => fromEnc x (some enc) Option.none)
      simpa [unicodeNewImpl] using this
    | x :: e :: r :: rest =>
      have := conv2_same e r (fun enc err => fromEnc x (some enc) (some err))
      simpa [unicodeNewImpl] using this

theorem tupleFromArray_err {A : Alloc} {n : Nat} {e : PyExc} (h : tupleFromArray A n = .error e) :
    e = memoryErr := by
  unfold tupleFromArray at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

/-- `unicode_new` on an empty keyword dict is the clinic fast path (getargs.c:2568-2571 with
`nkwargs == 0`; the refusal above 3 arguments, :2572-2584, has the same text). -/
theorem unicodeNewKw_empty (A : KAlloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (H : Oracle) (sh : Str → Int) (ks : List KName) (args : List CObj) (t : TypeObj.DictKeys)
    (h : List Ev) :
    unicodeNewKw A fromEnc H sh ks args ⟨t, []⟩ h = (unicodeNewPos A.base fromEnc Option.none args, h) := by
  unfold unicodeNewKw unpackKw unicodeNewPos
  by_cases h3 : args.length > 3
  · have h0 : args.length ≠ 0 := by omega
    have hn : ¬ args.length ≤ 3 := by omega
    simp [h3, hn, h0, KM.bind_def, KM.throw]
    first | rfl | decide
  · match args, h3 with
    | [], _ => simp [KM.bind_def, KM.pure_def, KM.lift]
    | [x], _ => simp [KM.bind_def, KM.pure_def, KM.lift]
    | [x, e], _ =>
      cases hc : clinicStr "argument 'encoding'" e <;>
        simp [KM.pure_def, KM.lift, hc, bind, Except.bind]
    | [x, e, r], _ =>
      cases hc : clinicStr "argument 'encoding'" e <;>
      cases hr : clinicStr "argument 'errors'" r <;>
        simp [KM.pure_def, KM.lift, hc, hr, bind, Except.bind]
    | _ :: _ :: _ :: _ :: _, h3 => simp at h3

theorem vectorcallTwin_proven : VectorcallTwin := by
  intro A fromEnc H sh h args
  refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · intro ht
    simp only [unicodeVectorcall, tpNewWrapperStr, ht, KM.lift]
    exact pos_same A.base fromEnc args
  · intro ht
    simp only [tpNewWrapperStr]
    cases hT : tupleFromArray A.base args.length with
    | ok u => cases u; exact absurd hT ht
    | error e => rw [tupleFromArray_err hT]; rfl
  · simp only [tpNewWrapperStr]
    cases hT : tupleFromArray A.base args.length with
    | error e =>
      rw [tupleFromArray_err hT]
      by_cases hd : A.base.dict 0 = true <;> simp [hd, KM.throw]
    | ok u =>
      cases u
      by_cases hd : A.base.dict 0 = true
      · simp [hd, stackAsDict, KM.bind_def, KM.throw]
      · simp [hd, stackAsDict, setItems, KM.bind_def, KM.pure_def, KM.lift, unicodeNewKw_empty]
  · intro kw hkw
    have hk : kw.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hkw
    refine ⟨?_, ?_⟩
    · simp only [unicodeVectorcall, hk, ne_eq, not_false_eq_true, ite_true]
      rfl
    · simp only [unicodeVectorcall, hk, ne_eq, not_false_eq_true, ite_true, kwBranch,
        tupleFromArray, tupleHeader]
      by_cases h0 : args = []
      · subst h0
        simp
      · have hl : args.length ≠ 0 := by simpa [List.length_eq_zero_iff] using h0
        simp only [hl, ite_false, h0, not_false_eq_true, true_and]
        by_cases h1 : (args.length : Int) > (ssizeMax - 32) / 8
        · simp [h1, KM.throw]
        · cases ht : A.base.tuple args.length <;> simp [h1, KM.throw]

/-- With an empty `kwnames` tuple and the empty dict refused, `str()` (`unicode_vectorcall`) is
`''` and `str.__new__(str)` (`tp_new_wrapper`) raises `MemoryError`. -/
theorem emptyKwDictRefusalDiffers_proven : EmptyKwDictRefusalDiffers := by
  intro hb
  have := hb ⟨⟨fun _ => false, fun _ => true, false, fun _ => false⟩, fun _ => false, false, false⟩
    (fun _ _ _ => .ok emptyObj) noOracle (fun _ => 0) [] [] rfl
  have e1 : (unicodeVectorcall ⟨⟨fun _ => false, fun _ => true, false, fun _ => false⟩, fun _ => false,
      false, false⟩ (fun _ _ _ => .ok emptyObj) noOracle (fun _ => 0) [] (some []) []).1 = .ok emptyObj := rfl
  have e2 : (tpNewWrapperStr ⟨⟨fun _ => false, fun _ => true, false, fun _ => false⟩, fun _ => false,
      false, false⟩ (fun _ _ _ => .ok emptyObj) noOracle (fun _ => 0) [] (some []) []).1 =
      .error memoryErr := rfl
  rw [e1, e2] at this
  exact this

/-! ## Wrong functions the statement and the model reject -/

/-- A class with a Python-level `__hash__` and `__eq__`, and a `__str__` when `str` is set. -/
def clsS (str : Bool := false) : KCls :=
  { ty := ⟨"S", "S"⟩, mro := ["S"], hash := true, cmp := true, str := str }

def bytesX : CObj := .other ⟨"bytes", "bytes"⟩ (.ok (.str (lit "b'x'") Option.none .new)) (some (lit "x"))

/-- An oracle from three fixed answers (no state). -/
def fixedOracle (hs : Nat → Py Int) (cs : Nat → Opnd → Py (Option Bool)) (ss : Nat → Py StrRet) :
    Oracle := ⟨fun _ => hs, fun _ => cs, fun _ => ss⟩

/-- Instances, each checked on 3.15.2 by the `ctor_kw` difftest (`S` a `str` subclass with
`__hash__` and `__eq__`; the string hash `sh` is any one, here 1 for `'object'` and 2 otherwise, so
each lookup visits the one entry at most once):

* `str(**{S('object'): b'x'})` with `S.__hash__` raising `KeyError` raises it (not `MemoryError`,
  as a model where every dict failure is an allocation would say), and only the hash ran;
* with `S.__hash__` raising `TypeError('t')` it is `TypeError("cannot use 'S' as a dict key (t)")`;
* with `S.__eq__` raising `KeyError` on `'object'` that exception comes out after the hash and the
  one comparison `S('object').__eq__('object')` (a model that matched names by text alone would
  return `"b'x'"`);
* with `S.__eq__` returning `NotImplemented`, `str`'s own comparison decides and the result is
  `"b'x'"`, after the same two calls;
* with `S.__eq__` returning `False` the keyword is unknown: the lookup's comparison, then
  `S('object').__eq__(k)` for each keyword `k` in `tuple_contains` (the reflected slot runs first,
  `S` being a subclass of `str`), then `"str() got an unexpected keyword argument 'object'"` with no
  suggestion (`_Py_CalculateSuggestions` skips a candidate of equal text). -/
theorem vectorcallKw_wrong :
    let sh : Str → Int := fun s => if s = kwObject then 1 else 2
    let k : List (KName × CObj) := [(.sub kwObject (clsS) 1, bytesX)]
    let decode : CObj → Option Bytes → Option Bytes → Py RObj := fun _ _ _ => .error .modelFuel
    unicodeVectorcall noKAlloc decode
        (fixedOracle (fun _ => .error (.keyError "boom")) (fun _ _ => .ok (some true)) (fun _ => .ok (.nonStr noneTy)))
        sh [] (some k) [] = (.error (.keyError "boom"), [.hash 0]) ∧
    unicodeVectorcall noKAlloc decode
        (fixedOracle (fun _ => .error (.typeError "t")) (fun _ _ => .ok (some true)) (fun _ => .ok (.nonStr noneTy)))
        sh [] (some k) [] = (.error (.typeError "cannot use 'S' as a dict key (t)"), [.hash 0]) ∧
    unicodeVectorcall noKAlloc decode
        (fixedOracle (fun _ => .ok (sh kwObject)) (fun _ _ => .error (.keyError "eq")) (fun _ => .ok (.nonStr noneTy)))
        sh [] (some k) [] = (.error (.keyError "eq"), [.hash 0, .cmp 0 (.lit kwObject)]) ∧
    unicodeVectorcall noKAlloc decode
        (fixedOracle (fun _ => .ok (sh kwObject)) (fun _ _ => .ok none) (fun _ => .ok (.nonStr noneTy)))
        sh [] (some k) [] = (.ok ⟨lit "b'x'", none, .new⟩, [.hash 0, .cmp 0 (.lit kwObject)]) ∧
    unicodeVectorcall noKAlloc decode
        (fixedOracle (fun _ => .ok (sh kwObject)) (fun _ _ => .ok (some false)) (fun _ => .ok (.nonStr noneTy)))
        sh [] (some k) [] =
      (.error (.typeError "str() got an unexpected keyword argument 'object'"),
        [.hash 0, .cmp 0 (.lit kwObject), .cmp 0 (.lit kwObject), .cmp 0 (.lit kwEncoding),
         .cmp 0 (.lit kwErrors)]) := by
  decide

def bytesY : CObj := .other ⟨"bytes", "bytes"⟩ (.ok (.str (lit "b'y'") Option.none .new)) (some (lit "y"))

/-- Identity before the stored hash in `compare_generic` (dictobject.c:1187-1190), checked on
3.15.2 by the `ctor_kw` difftest: one `S` instance `o` with text `'object'` passed twice as a
keyword name, its `__hash__` returning `h` and then `h + 8` (`h` the hash of `'object'`, here 1, so
both land in slot 1 of the 8-slot table): the second insertion finds the first entry by identity,
with no hash comparison and no `__eq__`, and replaces its value, so `str()` sees one keyword and
returns `str(v2)` after the two hashes and the one comparison of `PyDict_GetItemRef('object')`. A
lookup that compared the stored hash first (the model before this one) would insert a second entry
and raise `TypeError('invalid keyword argument for str()')`; one that kept the first value would
return `str(v1)`. With the second hash in another slot, `o` is stored twice and that `TypeError`
is CPython's answer, after `tuple_contains` compared each of the two entries with `'object'`
(`S.__eq__` on the reflected side, `S` being a subclass of `str`). `S.__eq__` is `str`'s answer
(every name has the text `'object'`); the string hash is 1 for `'object'` and 5 otherwise. -/
theorem vectorcallKw_identity :
    let sh : Str → Int := fun s => if s = kwObject then 1 else 5
    let o : KName := .sub kwObject (clsS) 1
    let cmpT : Nat → Opnd → Py (Option Bool) := fun _ op =>
      .ok (some (op != .lit kwEncoding && op != .lit kwErrors))
    let decode : CObj → Option Bytes → Option Bytes → Py RObj := fun _ _ _ => .error .modelFuel
    unicodeVectorcall noKAlloc decode
        ⟨fun h _ => .ok (if h = [] then 1 else 9), fun _ => cmpT, fun _ _ => .ok (.nonStr noneTy)⟩
        sh [] (some [(o, bytesX), (o, bytesY)]) [] =
      (.ok ⟨lit "b'y'", none, .new⟩, [.hash 0, .hash 1, .cmp 0 (.lit kwObject)]) ∧
    unicodeVectorcall noKAlloc decode
        ⟨fun h _ => .ok (if h = [] then 1 else 2), fun _ => cmpT, fun _ _ => .ok (.nonStr noneTy)⟩
        sh [] (some [(o, bytesX), (o, bytesY)]) [] =
      (.error (.typeError "invalid keyword argument for str()"),
        [.hash 0, .hash 1, .cmp 0 (.lit kwObject), .cmp 0 (.lit kwObject), .cmp 1 (.lit kwObject)]) := by
  decide

/-- The allocator that refuses every dict object and nothing else. -/
def dictRefused : KAlloc := ⟨⟨fun _ => false, fun _ => true, false, fun _ => false⟩, fun _ => false, false, false⟩

/-- `NULL` against an empty `kwnames` tuple. Wrong functions these instances (and the twin) reject:
a `tp_new_wrapper` that treats `()` like `NULL` and builds no dict (it would return `''` with the
dict refused); a `unicode_vectorcall` that treats `()` like a keyword call (`kwnames != NULL` alone:
`MemoryError` with the dict refused, and with no refusal four arguments would give the clinic's
`"str() takes at most 3 arguments (4 given)"`, not `"str expected at most 3 arguments, got 4"`,
which the `ctor_call` difftest's `vec0` path checks on 3.15.2 through
`_testcapi.pyobject_vectorcall(str, args, ())`); a `tp_new_wrapper` that raises for every empty
tuple (with no refusal `str.__new__(str, b'x')` with `kwnames=()` is `"b'x'"`, the `new0` path). -/
theorem vectorcallEmptyKw_wrong :
    let decode : CObj → Option Bytes → Option Bytes → Py RObj := fun _ _ _ => .error .modelFuel
    let four : List CObj := [bytesX, bytesX, bytesX, bytesX]
    unicodeVectorcall dictRefused decode noOracle (fun _ => 0) [] (some []) [] = (.ok emptyObj, []) ∧
    tpNewWrapperStr dictRefused decode noOracle (fun _ => 0) [] (some []) [] = (.error memoryErr, []) ∧
    tpNewWrapperStr dictRefused decode noOracle (fun _ => 0) [] none [] = (.ok emptyObj, []) ∧
    unicodeVectorcall noKAlloc decode noOracle (fun _ => 0) four (some []) [] =
      (.error (.typeError "str expected at most 3 arguments, got 4"), []) ∧
    tpNewWrapperStr noKAlloc decode noOracle (fun _ => 0) four (some []) [] =
      (.error (.typeError "str() takes at most 3 arguments (4 given)"), []) ∧
    tpNewWrapperStr noKAlloc decode noOracle (fun _ => 0) [bytesX] (some []) [] =
      (.ok ⟨lit "b'x'", none, .new⟩, []) := by
  decide

end PyLean.UnicodeObj.CtorKw
