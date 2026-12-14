import PyLean.CoreLibs.EnumDC.DcSlots
import PyLean.CoreLibs.EnumDC.Dataclass

/-!
`make_dataclass` of `Lib/dataclasses.py` (CPython 3.15.2, :1649-1773), as phases composed in the order of the body by
`makeDataclassS`, with the bodies of its two inner functions, `annotate_method` (:1715-1740, with `get_any`,
:1716-1732) and `exec_body_callback` (:1743-1745). Conventions are those of `DcHelpers.lean` (callbacks in `PyS σ`,
objects of an abstract `O`, `DcEnv`) and `DcSlots.lean` (allocators, `DcKw`), and their scope applies.

Scope, stated once for the file:
- The three local containers `seen = set()`, `annotations = {}` and `defaults = {}` (:1684-1686) are held as their
  entries in insertion order: (key object, the hash stored with it[, value]). A store or a membership test hashes the
  key with `hash()` (`DcEnv.hash`: Python code for a key that is not an exact `str`; `PyObject_Hash` is called again on
  every operation, an exact `str` using its cached hash; an exact `TypeError` from it is replaced by the dict's or the
  set's own message, `hashIn`) and then looks for a stored entry that is the key itself or has
  the same hash and compares equal (`stored == key`, `MkEnv.eqB`, Python code), in insertion order; the first match is
  the key's entry (`set_lookkey`, Objects/setobject.c; `unicodekeys_lookup_generic`/`dictkeys_generic_lookup`,
  Objects/dictobject.c). Visiting entries of equal hash in insertion order is what the probe sequence does in a table
  without deletions; a key whose hash equals that of two or more stored keys after a resize that reordered a
  wrapped-around probe chain is out of scope. No other code can reach these containers (frame and closure-cell
  introspection, `__closure__[i].cell_contents`, are out of scope), so `annotations` is a value from the end of the loop
  on, and `defaults` is allocated as a new exact `dict` object holding its items when `exec_body_callback` is made
  (:1743), the first point at which other code can be handed it (`ns.update(defaults)`); the allocation order of
  objects nobody can see is not observable.
- `keyword.iskeyword` is `frozenset(kwlist).__contains__` (Lib/keyword.py:63): the same lookup over the exact `str`s of
  `kwlist` (`kwList`), each stored with its hash (`MkEnv.strHash`).
- The cell of `value_blocked` is an object in the state (`MkEnv.newCell`, `cellGet`, `cellSet`): the `annotate_method`
  stored as `cls.__annotate__` reads it whenever it is called, during the decorator or after `make_dataclass` returned;
  the body stores `False` in it only after the decorator returned (:1772).
- `types.new_class` (Lib/types.py:86-94, its own rows) is a callback given the name, the bases, the new `{}` and the
  function `exec_body_callback`; `annotate_method` and `exec_body_callback` are new function objects (`MkEnv.newAnnotate`,
  `MkEnv.newExecBody`, allocators over their cells) whose call runs `annotateMethodBody`/`execBodyBody` below.
- Module globals of dataclasses.py (`sys`, `types`, `keyword`, `annotationlib`, `_ANY_MARKER`, `dataclass`) are the
  objects this module defines; rebinding them is out of scope. Attribute lookups on them (`sys._getframemodulename`,
  `sys.modules`, `annotationlib.Format`, ...) are `DcEnv.getattr`, Python code.
- Binding the call's arguments (the interpreter's `TypeError`s) happens before the body and is out of scope; an
  argument not passed is `none` and takes its default (`DcKw.bound` for the ten flags).
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- The cells of `annotate_method`: `annotations` (its items, key object and value, in order) and the cell of
`value_blocked`. -/
structure AnnMCells (O : Type) where
  anns : List (O × O)
  blocked : O

/-- The cells of `exec_body_callback`: `namespace` and `defaults`. -/
structure ExecCells (O : Type) where
  nsArg : O
  defaults : O

/-- What `make_dataclass` reads and runs besides `DcEnv`. -/
structure MkEnv (σ O : Type) where
  /-- `bool(a == b)`: the rich comparison and the truth of its result, Python code. -/
  eqB : O → O → PyS σ Bool
  /-- `len(o)` (`PyObject_Size`, Objects/abstract.c): Python code (`__len__`), with its `TypeError` for an object
  without a length, and the `ValueError`/`OverflowError` of a bad `__len__` result. -/
  lenO : O → PyS σ Int
  /-- `Py_TYPE(v)->tp_iter == NULL && !PySequence_Check(v)` (Python/ceval.c:2372-2373). -/
  noIterSeq : O → Bool
  /-- The size of an exact `list`, `tuple` or `dict` in this state (`Py_SIZE`, `PyDict_Size`); `none` for any other
  object. -/
  exactLen : σ → O → Option Int
  /-- `f(*args, **kwargs)`, the keywords in order: Python code. -/
  callKw : O → List O → List (List Char × O) → PyS σ O
  /-- `%T` of an object: `_PyType_GetFullyQualifiedName(type(o), '.')`. -/
  typeFQ : O → List Char
  /-- The hash of an exact `str` with this text in this process. -/
  strHash : List Char → Int
  /-- A new exact `dict` holding these items (key object, value) in this order. -/
  mkDict : List (O × O) → σ → O × σ
  /-- A new cell holding `True` or `False`, its contents in a state, and a store into it. -/
  newCell : Bool → σ → O × σ
  cellGet : σ → O → Bool
  cellSet : σ → O → Bool → σ
  /-- `MAKE_FUNCTION` of `annotate_method` (:1715) over its cells: calling it runs `annotateMethodBody` with them. -/
  newAnnotate : AnnMCells O → σ → O × σ
  /-- `MAKE_FUNCTION` of `exec_body_callback` (:1743) over its cells: calling it runs `execBodyBody` with them. -/
  newExecBody : ExecCells O → σ → O × σ
  /-- `types.new_class(name, bases, kwds, exec_body)`, Lib/types.py:86-94 (its own rows). -/
  newClass : O → O → O → O → PyS σ O
  /-- `from typing import Any` (`IMPORT_NAME` with the from-list, then `IMPORT_FROM`): Python code. -/
  importFrom : List Char → List Char → PyS σ O
  /-- The objects `_ANY_MARKER`, the modules `annotationlib` and `sys`, the `int` `1`, the default `()` of `bases`
  and the function `dataclass` (the default of `decorator`). -/
  anyMarker : O
  annlib : O
  sysO : O
  oneO : O
  emptyTuple : O
  dataclassO : O

/-! ### The local hash containers -/

/-- The lookup of `k` (hash `h`) among stored entries (key, hash), in insertion order: the index of the first that is
`k` itself, or has hash `h` and `stored == k` is true; the comparisons run in that order and their exceptions go out. -/
def hFind (E : DcEnv σ O) (M : MkEnv σ O) (k : O) (h : Int) : List (O × Int) → Nat → PyS σ (Option Nat)
  | [], _ => pure none
  | (k', h') :: rest, i =>
    if E.same k' k then pure (some i)
    else if h' == h then do
      if ← M.eqB k' k then pure (some i) else hFind E M k h rest (i + 1)
    else hFind E M k h rest (i + 1)

/-- `_PyObject_HashFast(k)` as a dict or a set calls it: `hash(k)`, an exception of exactly the class `TypeError`
replaced by `TypeError("cannot use '<%T of k>' as a <what> (<str of it>)")` (`dict_unhashable_type`,
Objects/dictobject.c:2441-2459, `what` = `dict key`; `set_unhashable_type`, Objects/setobject.c:345-358, `what` =
`set element`); any other exception goes out as it is. -/
def hashIn (E : DcEnv σ O) (M : MkEnv σ O) (what : String) (k : O) : PyS σ Int :=
  tryCatch (E.hash k) fun e =>
    if e.className == "TypeError" then
      throw (.typeError (String.ofList ("cannot use '".toList ++ M.typeFQ k ++ s!"' as a {what} (".toList ++
        e.message.toList ++ ")".toList)))
    else throw e

/-- `d[k] = v` on a local dict (`setitem_take2_lock_held`, Objects/dictobject.c:2747-2759): the hash, the lookup,
then the value replaced in the entry found (its key object and hash kept) or a new entry appended. -/
def hPut (E : DcEnv σ O) (M : MkEnv σ O) (d : List (O × Int × O)) (k v : O) : PyS σ (List (O × Int × O)) := do
  let h ← hashIn E M "dict key" k
  match ← hFind E M k h (d.map fun e => (e.1, e.2.1)) 0 with
  | some i => pure (d.modify i fun e => (e.1, e.2.1, v))
  | none => pure (d ++ [(k, h, v)])

/-- `k in s` on a local set (`set_contains_key`, Objects/setobject.c:611-620): the hash, then the lookup. -/
def hHas (E : DcEnv σ O) (M : MkEnv σ O) (s : List (O × Int)) (k : O) : PyS σ Bool := do
  let h ← hashIn E M "set element" k
  let r ← hFind E M k h s 0
  pure r.isSome

/-- `s.add(k)` on a local set (`set_add_key`, Objects/setobject.c:600-609): the hash, the lookup, and a new entry when
none matched. -/
def hAdd (E : DcEnv σ O) (M : MkEnv σ O) (s : List (O × Int)) (k : O) : PyS σ (List (O × Int)) := do
  let h ← hashIn E M "set element" k
  match ← hFind E M k h s 0 with
  | some _ => pure s
  | none => pure (s ++ [(k, h)])

/-- The entries of `frozenset(kwlist)` (Lib/keyword.py:63). -/
def kwEntries (E : DcEnv σ O) (M : MkEnv σ O) : List (O × Int) :=
  kwList.map fun t => (E.ofStr t.toList, M.strHash t.toList)

/-- `keyword.iskeyword(name)` (:1701): `frozenset(kwlist).__contains__(name)`. -/
def isKeywordS (E : DcEnv σ O) (M : MkEnv σ O) (name : O) : PyS σ Bool := hHas E M (kwEntries E M) name

/-! ### The loop over `fields`, :1687-1707 -/

/-- The items `n` calls of `next(it)` give for an unpacking (Python/ceval.c:2384-2405): the end before `n` items is
`ValueError('not enough values to unpack (expected n, got i)')`; an exception from `next` goes out. -/
def unpackItems (E : DcEnv σ O) (it : O) (n : Nat) : Nat → List O → PyS σ (List O)
  | 0, acc => pure acc
  | k + 1, acc => do
    match ← E.next it with
    | none => throw (.valueError s!"not enough values to unpack (expected {n}, got {acc.length})")
    | some x => unpackItems E it n k (acc ++ [x])

/-- `a, b, = v` / `a, b, c = v` (`UNPACK_SEQUENCE`, `_PyEval_UnpackIterableStackRef`, Python/ceval.c:2358-2425 with
`argcntafter = -1`): `iter(v)`, whose `TypeError` (or subclass) for a type with neither `tp_iter` nor the sequence
protocol becomes `TypeError('cannot unpack non-iterable <tp_name> object')` (:2369-2378); `n` items; one more `next`,
which must end the iterator, else `ValueError('too many values to unpack (expected n, got size)')` for an exact
`list`, `tuple` or `dict` larger than `n`, `ValueError('too many values to unpack (expected n)')` otherwise
(:2407-2425). The specialized forms of `UNPACK_SEQUENCE` run only for an exact `tuple`/`list` of exactly `n` items,
where they give the same items. -/
def unpackN (E : DcEnv σ O) (M : MkEnv σ O) (v : O) (n : Nat) : PyS σ (List O) := do
  let it ← tryCatch (E.iter v) fun e =>
    if E.catches e "TypeError" && M.noIterSeq v then
      throw (.typeError (String.ofList ("cannot unpack non-iterable ".toList ++ (E.tpName v).take 200 ++
        " object".toList)))
    else throw e
  let xs ← unpackItems E it n n []
  match ← E.next it with
  | none => pure xs
  | some _ => do
    let s ← get
    match M.exactLen s v with
    | some ll =>
      if ll > n then throw (.valueError s!"too many values to unpack (expected {n}, got {ll})")
      else throw (.valueError s!"too many values to unpack (expected {n})")
    | none => throw (.valueError s!"too many values to unpack (expected {n})")

/-- The local state of the loop: `seen`, `annotations` and `defaults`. -/
structure MkAcc (O : Type) where
  seen : List (O × Int) := []
  anns : List (O × Int × O) := []
  dflts : List (O × Int × O) := []

/-- :1688-1697: the name, the type and the containers after the item is split; `len(item)` is called a second time
when the first call did not give `2`; `defaults[name] = spec` runs before any check of `name`. -/
def splitItem (E : DcEnv σ O) (M : MkEnv σ O) (acc : MkAcc O) (item : O) : PyS σ (O × O × MkAcc O) := do
  if ← E.isStrInst item then pure (item, M.anyMarker, acc)
  else
    let n1 ← M.lenO item
    if n1 == 2 then
      match ← unpackN E M item 2 with
      | [name, tp] => pure (name, tp, acc)
      | _ => throw .modelFuel
    else
      let n2 ← M.lenO item
      if n2 == 3 then
        match ← unpackN E M item 3 with
        | [name, tp, spec] =>
          let d ← hPut E M acc.dflts name spec
          pure (name, tp, { acc with dflts := d })
        | _ => throw .modelFuel
      else
        let r ← E.repr item
        throw (.typeError (String.ofList ("Invalid field: ".toList ++ r)))

/-- :1699-1707: `not isinstance(name, str) or not name.isidentifier()` (the method looked up and called, the truth of
its result), `keyword.iskeyword(name)`, `name in seen`, each refusal the `TypeError` with `repr(name)`; then
`seen.add(name)` and `annotations[name] = tp`. -/
def checkName (E : DcEnv σ O) (M : MkEnv σ O) (acc : MkAcc O) (name tp : O) : PyS σ (MkAcc O) := do
  let ident ← if ← E.isStrInst name then do
      let m ← E.getattr name "isidentifier".toList
      let r ← E.call m []
      truthOf E r
    else pure false
  if !ident then
    let r ← E.repr name
    throw (.typeError (String.ofList ("Field names must be valid identifiers: ".toList ++ r)))
  if ← isKeywordS E M name then
    let r ← E.repr name
    throw (.typeError (String.ofList ("Field names must not be keywords: ".toList ++ r)))
  if ← hHas E M acc.seen name then
    let r ← E.repr name
    throw (.typeError (String.ofList ("Field name duplicated: ".toList ++ r)))
  let seen ← hAdd E M acc.seen name
  let anns ← hPut E M acc.anns name tp
  pure { acc with seen := seen, anns := anns }

/-- One item of the loop. -/
def fieldItem (E : DcEnv σ O) (M : MkEnv σ O) (acc : MkAcc O) (item : O) : PyS σ (MkAcc O) := do
  let (name, tp, acc1) ← splitItem E M acc item
  checkName E M acc1 name tp

/-- The fuel of the loop over `fields`: an iterator that never ends while every item is accepted, which CPython runs
until memory runs out, is `modelFuel` after `2 ^ 64` items. -/
def mkFuel : Nat := 2 ^ 64

/-- `for item in fields:` (:1687) over the iterator `it`, `next` per step; an iterator that never ends while every
item is accepted is `modelFuel` after `fuel` items. -/
def fieldLoop (E : DcEnv σ O) (M : MkEnv σ O) (it : O) : Nat → MkAcc O → PyS σ (MkAcc O)
  | 0, _ => throw .modelFuel
  | fuel + 1, acc => do
    match ← E.next it with
    | none => pure acc
    | some item => do
      let acc' ← fieldItem E M acc item
      fieldLoop E M it fuel acc'

/-! ### `annotate_method`, :1715-1740 -/

/-- The `NotImplementedError` raised by `raise NotImplementedError` (the class, no arguments). -/
def notImpl : PyExc := .named "NotImplementedError" ""

/-- `get_any()`, :1716-1732: the `match format:` with its value patterns, each `annotationlib.Format.X` looked up
again and compared `format == X` (`COMPARE_OP` and the truth of its result) in the order STRING, FORWARDREF, VALUE;
FORWARDREF reads `sys.modules.get("typing")`, VALUE reads the `value_blocked` cell from the state. -/
def getAny (E : DcEnv σ O) (M : MkEnv σ O) (c : AnnMCells O) (format : O) : PyS σ O := do
  let fc ← E.getattr M.annlib "Format".toList
  let st ← E.getattr fc "STRING".toList
  if ← M.eqB format st then pure (E.ofStr "typing.Any".toList)
  else
  let fc ← E.getattr M.annlib "Format".toList
  let fr ← E.getattr fc "FORWARDREF".toList
  if ← M.eqB format fr then
    let mods ← E.getattr M.sysO "modules".toList
    let g ← E.getattr mods "get".toList
    let typing ← E.call g [E.ofStr "typing".toList]
    if E.isNone typing then
      let fref ← E.getattr M.annlib "ForwardRef".toList
      M.callKw fref [E.ofStr "Any".toList] [("module".toList, E.ofStr "typing".toList)]
    else E.getattr typing "Any".toList
  else
  let fc ← E.getattr M.annlib "Format".toList
  let va ← E.getattr fc "VALUE".toList
  if ← M.eqB format va then
    if M.cellGet (← get) c.blocked then throw notImpl
    M.importFrom "typing".toList "Any".toList
  else throw notImpl

/-- The dict comprehension of :1733-1736 over `annotations.items()`: per item, `get_any()` when the type is
`_ANY_MARKER` (identity), else the type; then the store into the new dict (`MAP_ADD`, hashing the key). -/
def annosLoop (E : DcEnv σ O) (M : MkEnv σ O) (c : AnnMCells O) (format : O) :
    List (O × O) → List (O × Int × O) → PyS σ (List (O × Int × O))
  | [], acc => pure acc
  | (k, t) :: rest, acc => do
    let v ← if E.same t M.anyMarker then getAny E M c format else pure t
    let acc' ← hPut E M acc k v
    annosLoop E M c format rest acc'

/-- The body of `annotate_method(format)`, :1715-1740: the comprehension, the new dict (allocated when it is handed
on), then `format == annotationlib.Format.STRING` (looked up again): `annotationlib.annotations_to_string(annos)`, or
the dict itself. -/
def annotateMethodBody (E : DcEnv σ O) (M : MkEnv σ O) (c : AnnMCells O) (format : O) : PyS σ O := do
  let items ← annosLoop E M c format c.anns []
  let d ← allocS (M.mkDict (items.map fun e => (e.1, e.2.2)))
  let fc ← E.getattr M.annlib "Format".toList
  let st ← E.getattr fc "STRING".toList
  if ← M.eqB format st then
    let f ← E.getattr M.annlib "annotations_to_string".toList
    E.call f [d]
  else pure d

/-! ### `exec_body_callback`, :1743-1745 -/

/-- The body of `exec_body_callback(ns)`: `ns.update(namespace)` then `ns.update(defaults)`, each the method looked up
on `ns` (whatever mapping the metaclass's `__prepare__` returned) and called; `None`. -/
def execBodyBody (E : DcEnv σ O) (c : ExecCells O) (ns : O) : PyS σ O := do
  let u ← E.getattr ns "update".toList
  let _ ← E.call u [c.nsArg]
  let u2 ← E.getattr ns "update".toList
  let _ ← E.call u2 [c.defaults]
  pure E.noneO

/-! ### `__module__`, :1755-1764 -/

/-- :1755-1762: a `module` that is not `None` is kept; otherwise the `try` of :1756-1757 (`sys._getframemodulename`
looked up, called with `1`, and `x or '__main__'`, the truth test inside the `try` too); an `AttributeError` (or
subclass) goes to the `try` of :1759-1760 (`sys._getframe(1).f_globals.get('__name__', '__main__')`), whose
`AttributeError` or `ValueError` (or subclass) leaves `module` `None`; any other exception goes out. -/
def moduleOf (E : DcEnv σ O) (M : MkEnv σ O) (module : O) : PyS σ O :=
  if !E.isNone module then pure module
  else
    tryCatch (do
        let f ← E.getattr M.sysO "_getframemodulename".toList
        let r ← E.call f [M.oneO]
        if ← truthOf E r then pure r else pure (E.ofStr "__main__".toList))
      fun e =>
        if E.catches e "AttributeError" then
          tryCatch (do
              let g ← E.getattr M.sysO "_getframe".toList
              let fr ← E.call g [M.oneO]
              let gl ← E.getattr fr "f_globals".toList
              let get ← E.getattr gl "get".toList
              E.call get [E.ofStr "__name__".toList, E.ofStr "__main__".toList])
            fun e2 =>
              if E.catches e2 "AttributeError" || E.catches e2 "ValueError" then pure module
              else throw e2
        else throw e

/-! ### The body -/

/-- The keyword arguments of the decorator call (:1767-1770), in that order. -/
def decoKw (vals : List O) : List (List Char × O) :=
  (["init", "repr", "eq", "order", "unsafe_hash", "frozen", "match_args", "kw_only", "slots", "weakref_slot"].map
    String.toList).zip vals

/-- `make_dataclass(cls_name, fields, *, bases=(), namespace=None, ..., module=None, decorator=dataclass)`,
Lib/dataclasses.py:1649-1773, the phases in the order of the body. -/
def makeDataclassS (E : DcEnv σ O) (M : MkEnv σ O) (boolO : Bool → O) (clsName fields : O)
    (bases nsOpt : Option O) (k : DcKw O) (module decorator : Option O) : PyS σ O := do
  let bases := bases.getD M.emptyTuple
  let nsArg := nsOpt.getD E.noneO
  let module := module.getD E.noneO
  let decorator := decorator.getD M.dataclassO
  -- :1680-1681
  let ns ← if E.isNone nsArg then allocS (M.mkDict []) else pure nsArg
  -- :1684-1707
  let it ← E.iter fields
  let acc ← fieldLoop E M it mkFuel {}
  -- :1713-1740
  let cell ← allocS (M.newCell true)
  let am ← allocS (M.newAnnotate ⟨acc.anns.map (fun e => (e.1, e.2.2)), cell⟩)
  -- :1743-1745
  let dd ← allocS (M.mkDict (acc.dflts.map fun e => (e.1, e.2.2)))
  let eb ← allocS (M.newExecBody ⟨ns, dd⟩)
  -- :1749
  let kwds ← allocS (M.mkDict [])
  let cls ← M.newClass clsName bases kwds eb
  -- :1751
  E.setattr cls "__annotate__".toList am
  -- :1755-1764
  let mod ← moduleOf E M module
  if !E.isNone mod then E.setattr cls "__module__".toList mod
  -- :1767-1770
  let cls' ← M.callKw decorator [cls] (decoKw (k.bound boolO))
  -- :1772-1773
  modify fun s => M.cellSet s cell false
  pure cls'

end PyLean.CoreLibs.EnumDC
