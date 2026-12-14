import PyLean.CoreLibs.EnumDC.DcHelpers

/-!
More of `Lib/dataclasses.py` (CPython 3.15.2): `InitVar.__class_getitem__`, the `dataclass` decorator,
`_update_func_cell_for__class__`, `_make_annotate_function` (and the `__annotate__` function it makes) and
`_create_slots`. Conventions are those of `DcHelpers.lean` (callbacks in `PyS σ`, objects of an abstract `O`, `DcEnv`),
and its scope applies.

Object allocation: an allocator is a function `σ → O × σ` giving the new object and the state that holds it. `Heap.live
s o` says the object `o` exists in `s`; `Heap.Allocates H mk` (a type invariant of a lawful allocator) says the object
`mk s` makes did not exist in `s`, exists after, and nothing else came or went. Out of memory is out of scope.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- Which objects exist in a state. -/
structure Heap (σ O : Type) where
  live : σ → O → Prop

/-- `mk` allocates: its object is new, and it is the only object added. -/
def Heap.Allocates (H : Heap σ O) (mk : σ → O × σ) : Prop :=
  ∀ s, ¬ H.live s (mk s).1 ∧ ∀ o, H.live (mk s).2 o ↔ (H.live s o ∨ o = (mk s).1)

/-- Running an allocator. -/
def allocS (mk : σ → O × σ) : PyS σ O := fun s => .ok (mk s).1 (mk s).2

/-! ### `InitVar.__class_getitem__`, Lib/dataclasses.py:259-260 -/

/-- The `InitVar` objects in a state. `newIV` is `object.__new__(InitVar)` as `type_call` runs it for `InitVar(type)`
(`object_new`, Objects/typeobject.c: `InitVar` overrides `__init__` and not `__new__`, so the extra argument is
accepted): a new `InitVar` with its `type` slot unset. `slot s o` is the `type` slot of `o`, `setSlot` writes it
(`member_set`). -/
structure IVHeap (σ O : Type) where
  newIV : σ → O × σ
  slot : σ → O → Option O
  setSlot : σ → O → Option O → σ

/-- `InitVar.__class_getitem__(cls, type)`, Lib/dataclasses.py:259-260: `return InitVar(type)`. The global `InitVar` is
the class this module defines (scope of `DcHelpers.lean`), whatever `cls` is (a subclass included); `type_call` makes
the object and then runs `InitVar.__init__` on it (`initVarInit`, :248-249; an exact `InitVar` has no descriptor of its
own named `type`, so the store goes to the slot), whose `None` result `slot_tp_init` accepts. -/
def initVarClassGetitem (X : IVHeap σ O) (_cls t : O) : PyS σ O := do
  let o ← allocS X.newIV
  initVarInit (fun s v => X.setSlot s o v) none t
  pure o

/-! ### `dataclass`, Lib/dataclasses.py:1434-1462 -/

/-- The keyword arguments of a call of `dataclass`, each `none` when it was not passed. Binding the call's arguments
(the interpreter's `TypeError`s for an unknown keyword or a second positional argument) happens before the body and is
out of scope. -/
structure DcKw (O : Type) where
  init : Option O := none
  repr : Option O := none
  eq : Option O := none
  order : Option O := none
  unsafeHash : Option O := none
  frozen : Option O := none
  matchArgs : Option O := none
  kwOnly : Option O := none
  slots : Option O := none
  weakrefSlot : Option O := none

/-- The ten parameters after binding, in the order of the signature (:1434-1436), a missing one taking its default
(`True` for `init`, `repr`, `eq`, `match_args`; `False` for the others). `boolO b` is the object `True`/`False`. -/
def DcKw.bound (boolO : Bool → O) (k : DcKw O) : List O :=
  [k.init.getD (boolO true), k.repr.getD (boolO true), k.eq.getD (boolO true), k.order.getD (boolO false),
   k.unsafeHash.getD (boolO false), k.frozen.getD (boolO false), k.matchArgs.getD (boolO true),
   k.kwOnly.getD (boolO false), k.slots.getD (boolO false), k.weakrefSlot.getD (boolO false)]

/-- `wrap(cls)`, Lib/dataclasses.py:1452-1455: `_process_class(cls, init, repr, eq, order, unsafe_hash, frozen,
match_args, kw_only, slots, weakref_slot)`, the ten values from the closure's cells in that order. `pc c args` is the
call of `_process_class` (the global this module defines) with `c` and the positional arguments `args`. -/
def dataclassWrap (pc : O → List O → PyS σ O) (args : List O) (c : O) : PyS σ O := pc c args

/-- `dataclass(cls=None, /, *, ...)`, Lib/dataclasses.py:1434-1462. `cls` is `none` when not passed (its default is
`None`). `def wrap` makes a new function each call (`newWrap args`: `MAKE_FUNCTION` with the cells of the ten
parameters; calling it runs `dataclassWrap pc args`), before the test of :1458. -/
def dataclassDeco (E : DcEnv σ O) (boolO : Bool → O) (newWrap : List O → σ → O × σ) (pc : O → List O → PyS σ O)
    (cls : Option O) (k : DcKw O) : PyS σ O := do
  let args := k.bound boolO
  let w ← allocS (newWrap args)
  match cls with
  | none => pure w
  | some c => if E.isNone c then pure w else dataclassWrap pc args c

/-! ### `_update_func_cell_for__class__`, Lib/dataclasses.py:1291-1317 -/

/-- `except ValueError:` around `x`: `none` for a `ValueError` (or subclass), any other exception goes out. -/
def exceptValue (E : DcEnv σ O) {α : Type} (x : PyS σ α) : PyS σ (Option α) :=
  tryCatch (some <$> x) fun e => if E.catches e "ValueError" then pure none else throw e

/-- `f.__code__.co_freevars.index("__class__")`, Lib/dataclasses.py:1298: two attribute lookups, the lookup of the
method `index` and its call. -/
def classFreevarIndex (E : DcEnv σ O) (f : O) : PyS σ O := do
  let code ← E.getattr f "__code__".toList
  let fv ← E.getattr code "co_freevars".toList
  let m ← E.getattr fv "index".toList
  E.call m [E.ofStr "__class__".toList]

/-- `_update_func_cell_for__class__(f, oldcls, newcls)`, Lib/dataclasses.py:1291-1317. A function object's `__code__`,
`co_freevars`, `__closure__` and a cell's `cell_contents` are read through `getattr` (an object that is not a function
has its own, or the `AttributeError`, which is not caught); the `ValueError` of `tuple.index` (:1299) and of reading an
empty cell (:1308) give `False`. `closure.cell_contents = newcls` is `setattr`. -/
def updateFuncCell (E : DcEnv σ O) (f oldcls newcls : O) : PyS σ Bool := do
  if E.isNone f then return false
  match ← exceptValue E (classFreevarIndex E f) with
  | none => return false
  | some idx =>
    let cl ← E.getattr f "__closure__".toList
    let closure ← E.getitem cl idx
    match ← exceptValue E (E.getattr closure "cell_contents".toList) with
    | none => return false
    | some contents =>
      if E.same contents oldcls then do
        E.setattr closure "cell_contents".toList newcls
        return true
      else return false

/-! ### `_create_slots`, Lib/dataclasses.py:1320-1342 -/

/-- What `_create_slots` returns: the new `dict` (slot name to docstring) or the new `tuple` of slot names. -/
inductive SlotsOut (O : Type) where
  | dict (items : IDict O)
  | tuple (names : List (List Char))

/-- `d.get(k)` for an exact `str` `k` (Lib/dataclasses.py:1333): on an exact `dict`, the value of the item whose key is
the `str` `k` in the dict as the state holds it now, else `None` (its keys are exact `str`s, so the lookup runs no code;
a key that is not an exact `str` is out of scope); on any other object `get` is looked up and called. -/
def dictGetS (E : DcEnv σ O) (d : O) (k : List Char) : PyS σ O := do
  let s ← get
  match E.dictItems s d with
  | some its => pure (((its.find? (fun p => E.asStr p.1 == some k)).map (·.2)).getD E.noneO)
  | none => do
    let m ← E.getattr d "get".toList
    E.call m [E.ofStr k]

/-- The loop of Lib/dataclasses.py:1325-1336 over the slot names `chain` gives, `filterfalse` dropping those
`inh` (`inherited_slots.__contains__`, Python code: the set compares by `==`) answers true for. `df` is the object
`defined_fields`, read by `.get` (`dictGetS`) at each name, as the state then holds it: the code run before (the
`__contains__` tests, the `doc` lookups) may have changed it; `getattr(x, 'doc', None)` defaults on an
`AttributeError` (the `None` of a name `df` lacks has no `doc`). The state carries `seen_docs` and `slots`. -/
def createSlotsLoop (E : DcEnv σ O) (inh : List Char → PyS σ Bool) (df : O) :
    List (List Char) → Bool → IDict O → PyS σ (Bool × IDict O)
  | [], seen, slots => pure (seen, slots)
  | n :: rest, seen, slots => do
    if ← inh n then createSlotsLoop E inh df rest seen slots
    else
      let v ← dictGetS E df n
      let doc ← dcGetattrDflt E v "doc".toList
      let d := doc.getD E.noneO
      let seen' := if E.isNone d then seen else true
      createSlotsLoop E inh df rest seen' (dictPut slots n d)

/-- `_create_slots(defined_fields, inherited_slots, field_names, weakref_slot)`, Lib/dataclasses.py:1320-1342.
`fieldNames` are the field names, exact `str`s (the tuple `_add_slots` builds; a `str` subclass name is out of scope).
The conditional expression of :1330 tests `weakref_slot` before the loop starts. -/
def createSlots (E : DcEnv σ O) (df : O) (inh : List Char → PyS σ Bool) (fieldNames : List (List Char))
    (weakrefSlot : O) : PyS σ (SlotsOut O) := do
  let w ← truthOf E weakrefSlot
  let names := fieldNames ++ (if w then ["__weakref__".toList] else [])
  let (seen, slots) ← createSlotsLoop E inh df names false []
  if seen then pure (.dict slots) else pure (.tuple (slots.map (·.1)))

/-! ### `_make_annotate_function`, Lib/dataclasses.py:529-569 -/

/-- What `_make_annotate_function` and its `__annotate__` run besides `DcEnv`. -/
structure AnnEnv (σ O : Type) where
  /-- The module `annotationlib` (the global of :5). -/
  annlib : O
  /-- `bool(a == b)`: the rich comparison and the truth of its result, Python code. -/
  eqB : O → O → PyS σ Bool
  /-- `cls.__mro__` of a class: its MRO (classes by identity; a metaclass that overrides `__mro__` is out of scope). -/
  mro : O → List O
  /-- `annotationlib.get_annotations(base, format=format)`: Python code; it "always returns a freshly-created dict"
  (Lib/annotationlib.py:975), here its items (a non-`str` key is out of scope). -/
  getAnn : O → O → PyS σ (IDict O)
  /-- `annotationlib.type_repr(o)`, Python code. -/
  typeRepr : O → PyS σ O
  /-- `Cls(o)`: an exception of class `Cls` whose one argument is `o` (raising it formats nothing). -/
  argExc : String → O → PyExc
  /-- The object `True`. -/
  trueO : O

/-- What the new `__annotate__` function holds: the cells of `__class__`, `annotation_fields` (the names, a list of
`str`, as `_init_fn` builds it at :683) and `return_type`. -/
structure AnnCells (O : Type) where
  cls : O
  fields : List (List Char)
  ret : O

/-- The functions in a state: `newFn c` is `MAKE_FUNCTION` of the inner `__annotate__` over the cells `c` (calling it
runs `annotateBody` with them); `fnSet s f k v` stores `f.k = v` for a function: `func_set_qualname` for
`__qualname__` (a `str` is always accepted), the function's `__dict__` for any other name. -/
structure FnHeap (σ O : Type) where
  newFn : AnnCells O → σ → O × σ
  fnSet : σ → O → List Char → O → σ

/-- The or-pattern `case Format.VALUE | Format.FORWARDREF | Format.STRING:` (:536): each alternative looks up its
member of `Format` and compares, in order, until one matches. -/
def formatMatches (E : DcEnv σ O) (A : AnnEnv σ O) (fmtCls format : O) : List (List Char) → PyS σ Bool
  | [] => pure false
  | m :: rest => do
    let v ← E.getattr fmtCls m
    if ← A.eqB format v then pure true else formatMatches E A fmtCls format rest

/-- The loop of :538-541: `cls_annotations.update(get_annotations(base, format=format))` for each base, last base of
the MRO first. -/
def annMroLoop (A : AnnEnv σ O) (format : O) : List O → IDict O → PyS σ (IDict O)
  | [], acc => pure acc
  | b :: rest, acc => do
    let d ← A.getAnn b format
    annMroLoop A format rest (dcDictUpdate acc d)

/-- The loop of :544-550: each name in `annotation_fields` that `cls_annotations` has, in order (`KeyError` skips). -/
def annPick (clsAnn : IDict O) : List (List Char) → IDict O → IDict O
  | [], acc => acc
  | k :: rest, acc =>
    match clsAnn.find? (·.1 == k) with
    | some p => annPick clsAnn rest (dictPut acc k p.2)
    | none => annPick clsAnn rest acc

/-- The body of the inner `__annotate__(format, /)`, Lib/dataclasses.py:534-563: the items of the new `dict` it returns
(nothing else holds it). `missing` is the module's `MISSING`. -/
def annotateBody (E : DcEnv σ O) (A : AnnEnv σ O) (missing : O) (c : AnnCells O) (format : O) : PyS σ (IDict O) := do
  let fmtCls ← E.getattr A.annlib "Format".toList
  if ← formatMatches E A fmtCls format ["VALUE".toList, "FORWARDREF".toList, "STRING".toList] then
    let clsAnn ← annMroLoop A format (A.mro c.cls).reverse []
    let newAnn := annPick clsAnn c.fields []
    if E.same c.ret missing then pure newAnn
    else
      let st ← E.getattr fmtCls "STRING".toList
      if ← A.eqB format st then
        let r ← A.typeRepr c.ret
        pure (dictPut newAnn "return".toList r)
      else pure (dictPut newAnn "return".toList c.ret)
  else throw (A.argExc "NotImplementedError" format)

/-- `_make_annotate_function(__class__, method_name, annotation_fields, return_type)`, Lib/dataclasses.py:529-569: the
new function, its `__generated_by_dataclasses__` set to `True` (:566), then its `__qualname__` (:567: the f-string is
built first, `__class__.__qualname__` read and each field formatted, left to right). -/
def makeAnnotateFunction (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (cls methodName : O)
    (fields : List (List Char)) (ret : O) : PyS σ O := do
  let f ← allocS (F.newFn ⟨cls, fields, ret⟩)
  modify fun s => F.fnSet s f "__generated_by_dataclasses__".toList A.trueO
  let q ← E.getattr cls "__qualname__".toList
  let qs ← fmtS E q
  let ms ← fmtS E methodName
  let qual := qs ++ ['.'] ++ ms ++ ".__annotate__".toList
  modify fun s => F.fnSet s f "__qualname__".toList (E.ofStr qual)
  pure f

/-! ### `_add_slots`, Lib/dataclasses.py:1345-1431 -/

/-- What `_add_slots` reads and runs besides `DcEnv` and `AnnEnv`. Scope: classes by identity, so `cls.__dict__` is the
class namespace held in the state (`clsTab`) and `__mro__` is `AnnEnv.mro`; field names and slot names are exact `str`s
(`keyOf` is the text: `type_new` requires `__slots__` items to be `str`, and field names are the keys of the
annotations), so building `inherited_slots` and testing membership in it runs no code; `import inspect` finds the
module. The class namespace is a dict in the state (`clsTab`, keyed by the text of its exact-`str` keys), read where
the body reads it: the loop of :1395-1409 iterates it live (`DictIter.lean`). -/
structure SlotsEnv (σ O : Type) where
  /-- `cls.__dict__` of a class in this state: the class namespace (a combined dict). -/
  clsTab : σ → O → DictSet.PyDict (List Char) O
  keyOf : O → List Char
  /-- A new `dict` holding these items. -/
  mkDict : IDict O → σ → O × σ
  /-- The new `dict` or `tuple` `_create_slots` returns. -/
  mkSlots : SlotsOut O → σ → O × σ
  /-- `isinstance(member, types.FunctionType)`, `isinstance(member, property)`: Python code (`__class__` lookups). -/
  isFunc : O → PyS σ Bool
  isProp : O → PyS σ Bool
  /-- `inspect.unwrap(member)`, Python code. -/
  unwrap : O → PyS σ O
  /-- `d[k]` (`_PyDict_Subscript`, Objects/dictobject.c:3786-3794 and :3756-3783) on the exact `dict` of exact-`str`
  keys that `get_annotations` returned, for a key `k` that is not an exact `str` (a `str` subclass included): `hash(k)`
  (the type's `__hash__`; an unhashable key is the `TypeError` of `dict_unhashable_type`), then `k.__eq__` reflected
  against each stored key of equal hash: Python code, which may raise anything; a missing key is the `KeyError`. The
  dict is local to `_add_slots` (no code run here can reach it), so its items are a value. -/
  annGetO : IDict O → O → PyS σ O
  /-- The module functions `_dataclass_getstate`, `_dataclass_setstate`, and the marker `_FIELD`. -/
  getstateO : O
  setstateO : O
  fieldMark : O

/-- The items of the class namespace in this state, in order. -/
def SlotsEnv.clsDict (X : SlotsEnv σ O) (s : σ) (c : O) : IDict O := DictSet.dictItemsList (X.clsTab s c)

/-- A new iterator over `cls.__dict__` in this state (`cls.__dict__.values()`/`.items()` and `iter()`, no code). -/
def SlotsEnv.clsIter (X : SlotsEnv σ O) (s : σ) (c : O) : DictSet.DictIter := dictIterOf (X.clsTab s c)

/-- The class namespace of `c` as each step of an iterator reads it. -/
def SlotsEnv.clsTabO (X : SlotsEnv σ O) (c : O) : σ → Option (DictSet.PyDict (List Char) O) := fun s => some (X.clsTab s c)

/-- `d.pop(k, None)` on a dict with `str` keys, the value discarded. -/
def dictErase (d : IDict O) (k : List Char) : IDict O := d.filter (fun p => p.1 != k)

/-- :1351-1352: `'__slots__' in cls.__dict__` and the `TypeError`, `cls.__name__` read and formatted. -/
def addSlotsCheck (E : DcEnv σ O) (X : SlotsEnv σ O) (cls : O) : PyS σ Unit := do
  if (X.clsDict (← get) cls).any (·.1 == "__slots__".toList) then
    let n ← E.getattr cls "__name__".toList
    let t ← fmtS E n
    throw (.typeError (String.ofList (t ++ " already specifies __slots__".toList)))

/-- `tuple(f.name for f in fields(cls))` after `fields` (:1356): each `name` read in order. -/
def fieldNamesOf (E : DcEnv σ O) : List O → PyS σ (List O)
  | [] => pure []
  | f :: rest => do
    let n ← E.getattr f "name".toList
    let r ← fieldNamesOf E rest
    pure (n :: r)

/-- `itertools.chain.from_iterable(map(_get_slots, bases))` collected (:1358-1360), base by base. -/
def inheritedSlots (E : DcEnv σ O) (X : SlotsEnv σ O) : List O → PyS σ (List (List Char))
  | [] => pure []
  | b :: rest => do
    let l ← getSlots E b
    let r ← inheritedSlots E X rest
    pure (l.map X.keyOf ++ r)

/-- :1355-1374: the copy of `cls.__dict__` (taken first), `fields(cls)`, the names, the inherited slots of
`cls.__mro__[1:-1]`, `__slots__` from `_create_slots` (a new object), then the pops. -/
def addSlotsDict (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) (cls weakrefSlot df : O) :
    PyS σ (IDict O) := do
  let d0 := X.clsDict (← get) cls
  let fs ← dcFields E X.fieldMark cls
  let names ← fieldNamesOf E fs
  let inh ← inheritedSlots E X ((A.mro cls).drop 1).dropLast
  let so ← createSlots E df (fun n => pure (inh.contains n)) (names.map X.keyOf) weakrefSlot
  let soO ← allocS (X.mkSlots so)
  let d1 := dictPut d0 "__slots__".toList soO
  let d2 := (names.map X.keyOf).foldl dictErase d1
  pure (dictErase (dictErase d2 "__dict__".toList) "__weakref__".toList)

/-- :1377-1380: `getattr(cls, '__qualname__', None)`, then `type(cls)(cls.__name__, cls.__bases__, cls_dict)` (the
dict object made from `d`), then `newcls.__qualname__ = qualname` unless it is `None`. -/
def addSlotsNew (E : DcEnv σ O) (X : SlotsEnv σ O) (cls : O) (d : IDict O) : PyS σ O := do
  let q ← dcGetattrDflt E cls "__qualname__".toList
  let mcls := E.typeOf cls
  let nm ← E.getattr cls "__name__".toList
  let bases ← E.getattr cls "__bases__".toList
  let dO ← allocS (X.mkDict d)
  let newcls ← E.call mcls [nm, bases, dO]
  let qo := q.getD E.noneO
  if !E.isNone qo then E.setattr newcls "__qualname__".toList qo
  pure newcls

/-- :1382-1387: for a frozen class, the pickling helpers that `cls_dict` lacks. -/
def addSlotsFrozen (E : DcEnv σ O) (X : SlotsEnv σ O) (newcls isFrozen : O) (d : IDict O) : PyS σ Unit := do
  if ← truthOf E isFrozen then
    if !d.any (·.1 == "__getstate__".toList) then E.setattr newcls "__getstate__".toList X.getstateO
    if !d.any (·.1 == "__setstate__".toList) then E.setattr newcls "__setstate__".toList X.setstateO

/-- :1398-1400: a member that is not a class and has `__wrapped__` is unwrapped. -/
def unwrapMember (E : DcEnv σ O) (X : SlotsEnv σ O) (m : O) : PyS σ O := do
  if ← E.isType m then pure m
  else if ← hasattrS E.toEnv (E.getattr m "__wrapped__".toList) then X.unwrap m
  else pure m

/-- The loop of :1395-1409 over `newcls.__dict__.values()`, stopping at the first cell updated: per step `next()` of
the iterator over the class namespace as the state then holds it (`hasattr(member, '__wrapped__')`, `inspect.unwrap`,
the `isinstance` tests and the cell lookups are Python code that may have changed it: a key added or removed makes the
next step the `RuntimeError`), then the member's tests. `fuel` is what the iterator's `len` allows; it never runs out. -/
def cellLoop (E : DcEnv σ O) (X : SlotsEnv σ O) (cls newcls : O) : Nat → DictSet.DictIter → PyS σ Unit
  | 0, it => do
    match ← dictNextS (X.clsTabO newcls) it with
    | none => pure ()
    | some _ => throw .modelFuel
  | n + 1, it => do
    match ← dictNextS (X.clsTabO newcls) it with
    | none => pure ()
    | some ((_, m0), it') => do
      let m ← unwrapMember E X m0
      if ← X.isFunc m then
        if ← updateFuncCell E m cls newcls then pure () else cellLoop E X cls newcls n it'
      else if ← X.isProp m then
        let g ← E.getattr m "fget".toList
        if ← updateFuncCell E g cls newcls then pure () else
        let st ← E.getattr m "fset".toList
        if ← updateFuncCell E st cls newcls then pure () else
        let dl ← E.getattr m "fdel".toList
        if ← updateFuncCell E dl cls newcls then pure () else cellLoop E X cls newcls n it'
      else cellLoop E X cls newcls n it'

/-- `newcls_ann[k]`, Lib/dataclasses.py:1419 (`BINARY_OP` subscript of an exact `dict`, `_PyDict_Subscript`,
Objects/dictobject.c:3786-3794): an exact `str` key in a dict whose keys are exact `str`s is looked up by its text
without running code (`unicode_get_hash`, `unicodekeys_lookup_unicode`), the `KeyError` (`_PyErr_SetKeyError`,
:3779) when it is missing (an exact `dict` has no `__missing__`, :3766); any other key goes through `annGetO`. -/
def annSubscript (E : DcEnv σ O) (X : SlotsEnv σ O) (ann : IDict O) (k : O) : PyS σ O :=
  match E.asStr k with
  | some t =>
    match ann.find? (·.1 == t) with
    | some p => pure p.2
    | none => throw (.named "KeyError" (String.ofList ("~'".toList ++ t ++ "'".toList)))
  | none => X.annGetO ann k

/-- The `try` of Lib/dataclasses.py:1418-1421: `ann = newcls_ann[f.name]` with `except KeyError: pass`. Its body is
the lookup of `f.name` (a `name` property of a `Field` subclass is Python code and may raise anything) and the
subscript (`annSubscript`, the key's `__hash__`/`__eq__` included); a `KeyError` or an instance of a subclass of it
(`E.catches`: the `except` clause tests `isinstance`) raised by either gives `none`, with the state the raise left;
any other exception goes out. -/
def annTry (E : DcEnv σ O) (X : SlotsEnv σ O) (ann : IDict O) (f : O) : PyS σ (Option O) :=
  tryCatch (do
      let nm ← E.getattr f "name".toList
      let a ← annSubscript E X ann nm
      pure (some a))
    fun e => if E.catches e "KeyError" then pure none else throw e

/-- The loop of :1417-1423 over `getattr(newcls, _FIELDS).values()`: per step `next()` (for a dict: the dict as the
state then holds it; `f.name`, the subscript and the `f.type` store are Python code that may have changed it), then the
`try` (`annTry`), and in its `else` (outside the `try`, so whatever it raises goes out) `f.type = ann`. -/
def fieldTypeLoop (E : DcEnv σ O) (X : SlotsEnv σ O) (ann : IDict O) : Nat → VSrc σ O O → PyS σ Unit
  | 0, src => do
    match ← src.next with
    | none => pure ()
    | some _ => throw .modelFuel
  | n + 1, src => do
    match ← src.next with
    | none => pure ()
    | some (f, src') => do
      match ← annTry E X ann f with
      | some a => do E.setattr f "type".toList a; fieldTypeLoop E X ann n src'
      | none => fieldTypeLoop E X ann n src'

/-- :1413-1423: `get_annotations(newcls, format=Format.FORWARDREF)`, then `getattr(newcls, _FIELDS).values()` iterated
(`valuesSrc`: an exact `dict` live, any other object's `values()` collected first) by the loop. -/
def addSlotsAnn (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) (newcls : O) : PyS σ Unit := do
  let fc ← E.getattr A.annlib "Format".toList
  let fr ← E.getattr fc "FORWARDREF".toList
  let ann ← A.getAnn newcls fr
  let d ← E.getattr newcls "__dataclass_fields__".toList
  let src ← valuesSrc E d
  fieldTypeLoop E X ann src.fuel src

/-- :1426-1429: the `__annotate__` of `newcls.__init__`, if true and flagged `__generated_by_dataclasses__`, gets its
`__class__` cell fixed (the answer discarded). -/
def addSlotsInit (E : DcEnv σ O) (cls newcls : O) : PyS σ Unit := do
  let init ← E.getattr newcls "__init__".toList
  let ia := (← dcGetattrDflt E init "__annotate__".toList).getD E.noneO
  if ← truthOf E ia then
    let g ← dcGetattrDflt E ia "__generated_by_dataclasses__".toList
    let gb ← match g with
      | none => pure false
      | some o => truthOf E o
    if gb then
      let _ ← updateFuncCell E ia cls newcls

/-- `_add_slots(cls, is_frozen, weakref_slot, defined_fields)`, Lib/dataclasses.py:1345-1431, the phases above in
order; the loop of :1395 iterates `newcls.__dict__` from the state after the frozen helpers. `df` is the object
`defined_fields` (the `fields` dict of `_process_class`, which is also `cls.__dataclass_fields__`), read where
`_create_slots` reads it. -/
def addSlots (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) (cls isFrozen weakrefSlot df : O) :
    PyS σ O := do
  addSlotsCheck E X cls
  let d ← addSlotsDict E A X cls weakrefSlot df
  let newcls ← addSlotsNew E X cls d
  addSlotsFrozen E X newcls isFrozen d
  let it := X.clsIter (← get) newcls
  cellLoop E X cls newcls (dictFuel it) it
  addSlotsAnn E A X newcls
  addSlotsInit E cls newcls
  pure newcls

end PyLean.CoreLibs.EnumDC
