import PyLean.CoreLibs.EnumDC.DcSlots
import PyLean.CoreLibs.EnumDC.DcHashTab
import PyLean.CoreLibs.EnumDC.Dataclass
import PyLean.UnicodeObj.FormatSpec

/-!
`make_dataclass` of `Lib/dataclasses.py` (CPython 3.15.2, :1649-1773), as phases composed in the order of the body by
`makeDataclassS`, with the bodies of its two inner functions, `annotate_method` (:1715-1740, with `get_any`,
:1716-1732) and `exec_body_callback` (:1743-1745). Conventions are those of `DcHelpers.lean` (callbacks in `PyS σ`,
objects of an abstract `O`, `DcEnv`) and `DcSlots.lean` (allocators, `DcKw`), and their scope applies.

Scope, stated once for the file:
- The three local containers `seen = set()`, `annotations = {}` and `defaults = {}` (:1684-1686) are CPython's tables
  with their layout (`DcHashTab.lean`): a set's slots, a dict's index array and entries. Every store or membership test
  hashes the key with `hash()` (`DcEnv.hash`: Python code for a key that is not an exact `str`, called again on every
  operation; an exact `TypeError` from it becomes the dict's or the set's own message, `hashIn`; a membership test
  given a `set` key whose hash raised a `TypeError` or subclass uses `frozenset_hash_impl` of the key instead,
  `setKeyHash`), then walks the probe
  sequence of that hash, comparing each entry by the container's own rule: the set compares the stored hash first and
  only then identity, the `str` shortcut and `stored == key` (`MkEnv.eqB`, Python code); the dict tests identity first
  (general table), or the stored hash then `stored == key` (unicode table, a key that is not an exact `str`). No other
  code can reach these containers (frame and closure-cell introspection, `__closure__[i].cell_contents`,
  `gc.get_referrers`, are out of scope), so `annotations` is a value from the end of the loop on, and `defaults` is
  allocated as a new exact `dict` object holding its table when `exec_body_callback` is made (:1743), the first point
  at which other code can be handed it (`ns.update(defaults)`); the allocation order of objects nobody can see is not
  observable.
- `keyword.iskeyword` is `frozenset(kwlist).__contains__` (Lib/keyword.py:64): `frozenset.__contains__` over the table
  of the exact `str`s of `kwlist` (`kwList`), each stored with its cached hash (`MkEnv.strHash`), built at import
  (`kwTab`).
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
  /-- `Py_TYPE(v)->tp_iter == NULL && !PySequence_Check(v)` (Python/ceval.c:2371). -/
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
  /-- `PySet_Check(o)` (the real type: `set` or a subclass, whatever `__class__` says) and then the object's table in
  this state (`DictSet.SetObj`), which `frozenset_hash_impl` reads; `none` for any other object. -/
  setOf : σ → O → Option (DictSet.SetObj O)
  /-- A new exact `dict` object whose keys object is this table (`Py_EMPTY_KEYS` for `none`). -/
  mkDict : HDict O → σ → O × σ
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

/-! ### The local hash containers (`DcHashTab.lean`) -/

/-- The operations the tables run on keys: `hash()`, `stored == key`, identity, exact `str`, `%T`, the `TypeError`
match of an exception (`E.catches`, subclasses included) and `PySet_Check` with the key's table. -/
def hops (E : DcEnv σ O) (M : MkEnv σ O) : HOps σ O :=
  ⟨E.hash, M.eqB, E.same, E.asStr, M.typeFQ, fun e => E.catches e "TypeError", M.setOf⟩

/-- `frozenset(kwlist)` (Lib/keyword.py:64), the table `set_update_iterable_lock_held` (Objects/setobject.c:1222-1244)
built at import with `set_add_key` per item of `kwlist`, in order: these are distinct exact `str`s, each stored with
its cached hash (`MkEnv.strHash`), so every compare on an add's walk is false (`unicode_eq` of two different texts) and
each key goes to the first empty slot of its walk (`setInsertNew`). -/
def kwTab (E : DcEnv σ O) (M : MkEnv σ O) : Option (STab O) :=
  kwList.foldl (fun acc w => acc.bind fun t => setInsertNew t (E.ofStr w.toList) (M.strHash w.toList)) (some {})

/-- `keyword.iskeyword(name)` (:1701): `frozenset(kwlist).__contains__(name)` (`frozenContains`). -/
def isKeywordS (E : DcEnv σ O) (M : MkEnv σ O) (name : O) : PyS σ Bool :=
  match kwTab E M with
  | some t => frozenContains (hops E M) t name
  | none => throw .modelFuel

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
protocol becomes `TypeError('cannot unpack non-iterable <tp_name> object')` (:2369-2378), `%.200s` of `tp_name`:
`unicode_fromformat_write_utf8` (Objects/unicodeobject.c:2623-2661) reads at most 200 bytes and drops a UTF-8 sequence
cut at byte 200, so the name is the longest prefix of whole characters whose UTF-8 fits in 200 bytes
(`UnicodeObj.takeUtf8 200`); `n` items; one more `next`,
which must end the iterator, else `ValueError('too many values to unpack (expected n, got size)')` for an exact
`list`, `tuple` or `dict` larger than `n`, `ValueError('too many values to unpack (expected n)')` otherwise
(:2407-2425). The specialized forms of `UNPACK_SEQUENCE` run only for an exact `tuple`/`list` of exactly `n` items,
where they give the same items. -/
def unpackN (E : DcEnv σ O) (M : MkEnv σ O) (v : O) (n : Nat) : PyS σ (List O) := do
  let it ← tryCatch (E.iter v) fun e =>
    if E.catches e "TypeError" && M.noIterSeq v then
      throw (.typeError (String.ofList ("cannot unpack non-iterable ".toList ++ UnicodeObj.takeUtf8 200 (E.tpName v) ++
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
  seen : STab O := {}
  anns : HDict O := none
  dflts : HDict O := none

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
          let d ← dictSetItem (hops E M) acc.dflts name spec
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
  if ← setContains (hops E M) acc.seen name then
    let r ← E.repr name
    throw (.typeError (String.ofList ("Field name duplicated: ".toList ++ r)))
  let seen ← tabSetAdd (hops E M) acc.seen name
  let anns ← dictSetItem (hops E M) acc.anns name tp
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
    List (O × O) → HDict O → PyS σ (HDict O)
  | [], acc => pure acc
  | (k, t) :: rest, acc => do
    let v ← if E.same t M.anyMarker then getAny E M c format else pure t
    let acc' ← dictSetItem (hops E M) acc k v
    annosLoop E M c format rest acc'

/-- The body of `annotate_method(format)`, :1715-1740: the comprehension, the new dict (allocated when it is handed
on), then `format == annotationlib.Format.STRING` (looked up again): `annotationlib.annotations_to_string(annos)`, or
the dict itself. -/
def annotateMethodBody (E : DcEnv σ O) (M : MkEnv σ O) (c : AnnMCells O) (format : O) : PyS σ O := do
  let items ← annosLoop E M c format c.anns none
  let d ← allocS (M.mkDict items)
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
  let ns ← if E.isNone nsArg then allocS (M.mkDict none) else pure nsArg
  -- :1684-1707
  let it ← E.iter fields
  let acc ← fieldLoop E M it mkFuel {}
  -- :1713-1740
  let cell ← allocS (M.newCell true)
  let am ← allocS (M.newAnnotate ⟨acc.anns.items, cell⟩)
  -- :1743-1745
  let dd ← allocS (M.mkDict acc.dflts)
  let eb ← allocS (M.newExecBody ⟨ns, dd⟩)
  -- :1749
  let kwds ← allocS (M.mkDict none)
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
