import PyLean.CoreLibs.EnumDC.DcSlots
import PyLean.CoreLibs.EnumDC.Model

/-!
`_process_class` of `Lib/dataclasses.py` (CPython 3.15.2, :1002-1250), as phases, each a Lean function, composed in the
order of the body by `processClassS`; with it the helpers it runs inline: `_fields_in_init_order` (:408-414),
`_set_new_attribute` (:915-921), `_frozen_set_del_attr` (:721-741), `_hash_add` (:936-942), the `_hash_action` table
(:958-973, `hashAction`) and `_FuncBuilder.add_fns_to_class` (:471-526). Conventions are those of `DcHelpers.lean`
(callbacks in `PyS σ`, objects of an abstract `O`, `DcEnv`) and `DcSlots.lean` (`AnnEnv`, `SlotsEnv`, `FnHeap`,
allocators), and their scope applies.

Scope, stated once for the file:
- Classes by identity (`DcHelpers.lean`): `cls.__mro__` is `AnnEnv.mro`, `cls.__dict__` is the class namespace held in
  the state (`SlotsEnv.clsDict`); a metaclass that overrides `__mro__` or `__dict__` is out of scope. Attribute stores
  and deletions on the class go through `DcEnv.setattr` and `PcEnv.delattr`, so a metaclass `__setattr__` is in scope.
- Field names, annotation names and class-namespace keys are exact `str`s (`SlotsEnv.keyOf` is the text): hashing them
  and testing membership in a `dict` runs no code.
- `base_fields.values()` (:1040) and `fields.values()` (:1142, :1171) are iterated by `valuesSrc` (`DcHelpers.lean`): an
  exact `dict` through a dict iterator, each step reading the dict as the state then holds it (`DictIter.lean`), any
  other object's `values()` iterated to its end before the loop body runs. `cls.__dict__.items()` (:1105) is a dict
  iterator over the class namespace, read the same way.
- The dict `fields` (:1008) and the dict `globals = {}` (:1018) are allocated when they are first handed to other code
  (`setattr(cls, _FIELDS, fields)`, `_FuncBuilder(globals)`), holding their items then: no code sees them earlier.
- From :1123 on, `fields` is that one dict object `fd` in the state, read through `DcEnv.dictItems` where the body
  reads it: `fields.values()` at :1142 and at :1171, `'self' in fields` at :1162 (after `hasattr(cls,
  '__post_init__')`), and `_add_slots(cls, frozen, weakref_slot, fields)` at :1246, which gets the object and reads it
  where `_create_slots` does. Every callback before a read (the metaclass `__setattr__` that receives `fd` at :1123,
  every later store or deletion on `cls`, `__bool__` of the arguments, `_init_fn`, the attribute lookups) runs on the
  state and may change the dict (it is `cls.__dataclass_fields__`); the read sees what the state then holds. Keys put in
  it by such code are exact `str`s too (else `'self' in fields` would compare by `==`, out of scope).
- The loops over `base_fields.values()` (:1040: `f.name`), `cls.__dict__.items()` (:1105: `isinstance(value, Field)`)
  and `fields.values()` (:1142: `f._field_type`, `==` with the markers; :1171: `f._field_type`) run Python code between
  their steps; a change it makes to the dict being iterated is seen by the next step exactly as CPython's dict iterator
  sees it: a key added or removed is `RuntimeError('dictionary changed size during iteration')`, keys moved at the same
  size are followed through the entries array (deleted slots, appends, a compacting resize), and more items than the
  dict had at the start is `RuntimeError('dictionary keys changed during iteration')`. `cls_annotations.items()`
  (:1067) is iterated over a dict no other code can reach (below), so it is read once.
- No other local aliases an object that code run by the body can reach: `cls_annotations` is a new dict
  (`annotationlib.get_annotations` "always returns a freshly-created dict", Lib/annotationlib.py:975, built by `dict(ann)`);
  `cls_fields`, `all_init_fields` and `field_list` are new lists, the first two handed only to dataclasses.py's own
  `_init_fn`, which reads them (:674-718); `_fields_in_init_order` returns tuples; the `_DataclassParams` object is not
  read again; the class namespace is read from the state each time (`SlotsEnv.clsDict`); `globals` is passed on by
  identity. Frame introspection (`sys._getframe`, `gc.get_referrers`) reaching a local is out of scope.
- Callbacks with their own rows, pinned by the arguments `_process_class` passes: `_get_field` (`PcEnv.getField`),
  `_get_type_from_annotation` (`PcEnv.typeFromAnn`), `_init_fn` (`PcEnv.initFn`, which gets the `_FuncBuilder` as it
  stands and gives it back with `__init__` added), `_DataclassParams(...)` (`PcEnv.newParams`, an allocator),
  `annotationlib.get_annotations` (`AnnEnv.getAnn`), `abc.update_abstractmethods` (`PcEnv.updateAbstract`), and in
  `add_fns_to_class` the `exec(txt, globals, ns)` with the call `ns['__create_fn__'](**locals)` (`PcEnv.execCreate`, given
  the exact text, the globals object and the locals; its result is the functions `zip` pairs with the names).
- Module globals of dataclasses.py (`MISSING`, `_FIELD`, `_FIELD_INITVAR`, `KW_ONLY`, `_replace`, `recursive_repr`,
  `FrozenInstanceError`, `_auto_docstring`, `sys`, `abc`, `annotationlib`, builtins) are the objects this module
  defines; rebinding them is out of scope. `sys.modules` lookups are callbacks (`PcEnv.modIn`, `PcEnv.modGet`).
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- What `_process_class` reads and runs besides `DcEnv`, `AnnEnv`, `SlotsEnv` and `FnHeap`. -/
structure PcEnv (σ O : Type) where
  /-- `m in sys.modules`: a `dict` lookup of the module name (Python code for a key that is not an exact `str`). -/
  modIn : O → PyS σ Bool
  /-- `sys.modules[m]`, with its `KeyError`. -/
  modGet : O → PyS σ O
  /-- `_DataclassParams(init, repr, eq, order, unsafe_hash, frozen, match_args, kw_only, slots, weakref_slot)`: the new
  object, its ten slots stored (`paramsInit`, which cannot fail). -/
  newParams : List O → σ → O × σ
  /-- `isinstance(o, Field)`: Python code (`__class__` lookups). -/
  isField : O → PyS σ Bool
  /-- `delattr(cls, name)` through the metaclass. -/
  delattr : O → List Char → PyS σ Unit
  /-- `_get_type_from_annotation(annotation, cls)`, Lib/dataclasses.py:759-817, its own row. -/
  typeFromAnn : O → O → PyS σ O
  /-- `_get_field(cls, a_name, a_type, default_kw_only)`, Lib/dataclasses.py:820-913, its own row. -/
  getField : O → O → O → O → PyS σ O
  /-- `_init_fn(fields, std_fields, kw_only_fields, frozen, has_post_init, self_name, func_builder, slots)`,
  Lib/dataclasses.py:663-718, its own row: the builder after it. -/
  initFn : List O → List O → List O → O → Bool → List Char → FuncBuilder O → O → PyS σ (FuncBuilder O)
  /-- `exec(txt, globals, ns)` and `ns['__create_fn__'](**locals)`, Lib/dataclasses.py:498-500: the items of the
  tuple of functions it returns. -/
  execCreate : List Char → O → IDict O → PyS σ (List O)
  /-- `abc.update_abstractmethods(cls)`. -/
  updateAbstract : O → PyS σ O
  /-- A new `tuple` of these items. -/
  newTuple : List O → σ → O × σ
  /-- The names in an `annotation_fields` list (a `list` of `str`, as `_init_fn` builds it at :683). -/
  annNames : O → List (List Char)
  /-- The objects `MISSING`, `False`, `_FIELD`, `_FIELD_INITVAR`, `_replace`, `recursive_repr`,
  `FrozenInstanceError`, `_auto_docstring`. -/
  missing : O
  falseO : O
  fieldMark : O
  initVarMark : O
  replaceO : O
  recReprO : O
  frozenErrO : O
  autoDocO : O

/-! ### :1008-1023, `globals` and `__dataclass_params__` -/

/-- :1010-1018: `cls.__module__ in sys.modules`, then `sys.modules[cls.__module__].__dict__` (`__module__` read again),
or a new `{}`. -/
def pcGlobals (E : DcEnv σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) (cls : O) : PyS σ O := do
  let m ← E.getattr cls "__module__".toList
  let b ← P.modIn m
  if b then
    let m' ← E.getattr cls "__module__".toList
    let mod ← P.modGet m'
    E.getattr mod "__dict__".toList
  else allocS (X.mkDict [])

/-- :1020-1023: `setattr(cls, _PARAMS, _DataclassParams(...))`, the object made first. -/
def pcParams (E : DcEnv σ O) (P : PcEnv σ O) (cls : O) (args : List O) : PyS σ Unit := do
  let p ← allocS (P.newParams args)
  E.setattr cls "__dataclass_params__".toList p

/-! ### :1029-1046, the walk over the bases -/

/-- `fields`, `any_frozen_base`, `all_frozen_bases` (`None` until a dataclass base is seen) and
`has_dataclass_bases`. -/
structure MroAcc (O : Type) where
  fields : IDict O
  anyF : O
  allF : O
  has : Bool

/-- `fields[f.name] = f` for each value of `base_fields.values()` (:1040-1041): per step `next()` of the values
iterator (`valuesSrc`; for a dict, as the state then holds it: `f.name` may have changed it), then `f.name`. -/
def putByName (E : DcEnv σ O) (X : SlotsEnv σ O) : Nat → IDict O → VSrc σ O O → PyS σ (IDict O)
  | 0, acc, src => do
    match ← src.next with
    | none => pure acc
    | some _ => throw .modelFuel
  | n + 1, acc, src => do
    match ← src.next with
    | none => pure acc
    | some (f, src') => do
      let nm ← E.getattr f "name".toList
      putByName E X n (dictPut acc (X.keyOf nm) f) src'

/-- The loop of :1034-1046 over `cls.__mro__[-1:0:-1]`: `getattr(b, _FIELDS, None)`; for one that is not `None`, its
fields put by name, `all_frozen_bases` set to `True` when it is `None`, `getattr(b, _PARAMS).frozen` read, then
`all_frozen_bases and current_frozen` and `any_frozen_base or current_frozen`, each the operand the truth of the first
picks. -/
def mroWalk (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) : List O → MroAcc O → PyS σ (MroAcc O)
  | [], acc => pure acc
  | b :: rest, acc => do
    let bf0 ← dcGetattrDflt E b "__dataclass_fields__".toList
    let bf := bf0.getD E.noneO
    if E.isNone bf then mroWalk E A X rest acc
    else
      let src ← valuesSrc E bf
      let fs ← putByName E X src.fuel acc.fields src
      let all0 := if E.isNone acc.allF then A.trueO else acc.allF
      let pr ← E.getattr b "__dataclass_params__".toList
      let cf ← E.getattr pr "frozen".toList
      let ta ← truthOf E all0
      let tn ← truthOf E acc.anyF
      mroWalk E A X rest { fields := fs, anyF := if tn then acc.anyF else cf, allF := if ta then cf else all0,
                           has := true }

/-- `cls.__mro__[-1:0:-1]`: the MRO without `cls`, reversed. -/
def basesRev (A : AnnEnv σ O) (cls : O) : List O := ((A.mro cls).drop 1).reverse

/-! ### :1057-1083, the annotations -/

/-- :1057-1058: `annotationlib.get_annotations(cls, format=annotationlib.Format.FORWARDREF)`. -/
def pcAnns (E : DcEnv σ O) (A : AnnEnv σ O) (cls : O) : PyS σ (IDict O) := do
  let fc ← E.getattr A.annlib "Format".toList
  let fr ← E.getattr fc "FORWARDREF".toList
  A.getAnn cls fr

/-- The loop of :1067-1083: `isinstance(type, str)` then `_get_type_from_annotation`; `_is_kw_only`; a second `KW_ONLY`
is the `TypeError` with `repr(name)`, the first sets `kw_only = True`; any other annotation is `_get_field(cls, name,
type, kw_only)` appended. -/
def scanLoop (E : DcEnv σ O) (A : AnnEnv σ O) (P : PcEnv σ O) (cls dcm : O) : IDict O → O → Bool → PyS σ (List O)
  | [], _, _ => pure []
  | (k, t) :: rest, kw, seen => do
    let bs ← E.isStrInst t
    let aT ← (if bs then P.typeFromAnn t cls else pure t)
    let bk ← isKwOnly E aT dcm
    if bk then
      if seen then
        let r ← E.repr (E.ofStr k)
        throw (.typeError (String.ofList (r ++ " is KW_ONLY, but KW_ONLY has already been specified".toList)))
      else scanLoop E A P cls dcm rest A.trueO true
    else
      let f ← P.getField cls (E.ofStr k) t kw
      let r ← scanLoop E A P cls dcm rest kw seen
      pure (f :: r)

/-! ### :1085-1107, the class attributes -/

/-- The loop of :1085-1102: `fields[f.name] = f`; `getattr(cls, f.name, None)`; for a `Field` there, `f.default is
MISSING` decides between `delattr(cls, f.name)` and `setattr(cls, f.name, f.default)`, each `f.name` and `f.default`
read where the source reads it. -/
def cleanupLoop (E : DcEnv σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) (cls : O) : IDict O → List O → PyS σ (IDict O)
  | acc, [] => pure acc
  | acc, f :: rest => do
    let n ← E.getattr f "name".toList
    let acc' := dictPut acc (X.keyOf n) f
    let n2 ← E.getattr f "name".toList
    let a0 ← dcGetattrDflt E cls (X.keyOf n2)
    let a := a0.getD E.noneO
    let bf ← P.isField a
    let _ ← (if bf then (do
        let d ← E.getattr f "default".toList
        if E.same d P.missing then (do
          let n3 ← E.getattr f "name".toList
          P.delattr cls (X.keyOf n3))
        else (do
          let n3 ← E.getattr f "name".toList
          let d2 ← E.getattr f "default".toList
          E.setattr cls (X.keyOf n3) d2))
      else pure ())
    cleanupLoop E X P cls acc' rest

/-- The loop of :1105-1107 over `cls.__dict__.items()`: per step `next()` of the iterator over the class namespace as
the state then holds it (`isinstance(value, Field)` is Python code, `__class__` lookups, that may have changed it); a
`Field` whose name is not annotated is the `TypeError` with `repr(name)`. -/
def strayLoop (E : DcEnv σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) (anns : IDict O) (cls : O) :
    Nat → DictSet.DictIter → PyS σ Unit
  | 0, it => do
    match ← dictNextS (X.clsTabO cls) it with
    | none => pure ()
    | some _ => throw .modelFuel
  | n + 1, it => do
    match ← dictNextS (X.clsTabO cls) it with
    | none => pure ()
    | some ((k, v), it') => do
      let bf ← P.isField v
      if bf && !anns.any (·.1 == k) then (do
        let r ← E.repr (E.ofStr k)
        throw (.typeError (String.ofList (r ++ " is a field but has no type annotation".toList))))
      else strayLoop E X P anns cls n it'

/-! ### :1110-1137, the checks -/

/-- :1110-1119: with a dataclass base, `any_frozen_base and not frozen`, then `all_frozen_bases is False and frozen`. -/
def inheritCheck (E : DcEnv σ O) (P : PcEnv σ O) (acc : MroAcc O) (frozen : O) : PyS σ Unit := do
  if acc.has then (do
    let ta ← truthOf E acc.anyF
    let _ ← (if ta then (do
        let bz ← truthOf E frozen
        if !bz then throw (.typeError "cannot inherit non-frozen dataclass from a frozen one") else pure ())
      else pure ())
    if E.same acc.allF P.falseO then (do
      let bz ← truthOf E frozen
      if bz then throw (.typeError "cannot inherit frozen dataclass from a non-frozen one") else pure ())
    else pure ())
  else pure ()

/-- :1130-1132: `class_hash = cls.__dict__.get('__hash__', MISSING)` and `has_explicit_hash`. -/
def explicitHashS (E : DcEnv σ O) (P : PcEnv σ O) (d : IDict O) : Bool :=
  let ch := match d.find? (·.1 == "__hash__".toList) with
    | some p => p.2
    | none => P.missing
  !(E.same ch P.missing || (E.isNone ch && d.any (·.1 == "__eq__".toList)))

/-- :1136-1137: `order and not eq`. -/
def orderCheck (E : DcEnv σ O) (order eq : O) : PyS σ Unit := do
  let bo ← truthOf E order
  if bo then (do
    let bq ← truthOf E eq
    if !bq then throw (.valueError "eq must be true if order is true") else pure ())
  else pure ()

/-! ### :1142-1171, the field lists -/

/-- `x in (a, b, ...)` (`tuple_contains`, Objects/tupleobject.c:424-432): per item, `PyObject_RichCompareBool(item, x,
Py_EQ)`, identity first, then `item == x` and its truth. -/
def inTuple (E : DcEnv σ O) (A : AnnEnv σ O) (x : O) : List O → PyS σ Bool
  | [] => pure false
  | m :: rest => do
    if E.same m x then pure true
    else (do
      let b ← A.eqB m x
      if b then pure true else inTuple E A x rest)

/-- :1142-1143, the list comprehension over `fields.values()`: per step `next()` (the dict as the state then holds it),
then `f._field_type` read and tested against `(_FIELD, _FIELD_INITVAR)` (identity, then `==`); kept when in it. -/
def allInitFields (E : DcEnv σ O) (A : AnnEnv σ O) (P : PcEnv σ O) : Nat → VSrc σ O O → PyS σ (List O)
  | 0, src => do
    match ← src.next with
    | none => pure []
    | some _ => throw .modelFuel
  | n + 1, src => do
    match ← src.next with
    | none => pure []
    | some (f, src') => do
      let ft ← E.getattr f "_field_type".toList
      let keep ← inTuple E A ft [P.fieldMark, P.initVarMark]
      let r ← allInitFields E A P n src'
      pure (if keep then f :: r else r)

/-- `_fields_in_init_order`, Lib/dataclasses.py:408-414, first tuple: `f.init and not f.kw_only`. -/
def stdInitFields (E : DcEnv σ O) : List O → PyS σ (List O)
  | [] => pure []
  | f :: rest => do
    let i ← E.getattr f "init".toList
    let bi ← truthOf E i
    let keep ← (if bi then (do
        let k ← E.getattr f "kw_only".toList
        let bk ← truthOf E k
        pure !bk)
      else pure false)
    let r ← stdInitFields E rest
    pure (if keep then f :: r else r)

/-- `_fields_in_init_order`, second tuple: `f.init and f.kw_only`. -/
def kwInitFields (E : DcEnv σ O) : List O → PyS σ (List O)
  | [] => pure []
  | f :: rest => do
    let i ← E.getattr f "init".toList
    let bi ← truthOf E i
    let keep ← (if bi then (do
        let k ← E.getattr f "kw_only".toList
        truthOf E k)
      else pure false)
    let r ← kwInitFields E rest
    pure (if keep then f :: r else r)

/-- `_set_new_attribute(cls, name, value)`, Lib/dataclasses.py:915-921. -/
def setNewAttr (E : DcEnv σ O) (X : SlotsEnv σ O) (cls : O) (name : List Char) (v : O) : PyS σ Bool := do
  let s ← get
  if (X.clsDict s cls).any (·.1 == name) then pure true
  else (do
    E.setattr cls name v
    pure false)

/-- `k in d` for the exact `dict` `fields` and an exact `str` `k` (:1162): whether the dict, as the state holds it now,
has the key (its keys are exact `str`s, so the lookup runs no code). `fields` is always the exact `dict` made at
:1008, so the `false` of a non-`dict` is never taken. -/
def dictHasStr (E : DcEnv σ O) (d : O) (k : List Char) : PyS σ Bool := do
  let s ← get
  match E.dictItems s d with
  | some its => pure (its.any (fun p => E.asStr p.1 == some k))
  | none => pure false

/-- :1149-1165: for a true `init`, `hasattr(cls, '__post_init__')`, then the arguments of `_init_fn(...)` in order, of
which only `'__dataclass_self__' if 'self' in fields else 'self'` reads anything (the dict object `fd` as the state holds
it after the `hasattr`), then the call. -/
def pcInit (E : DcEnv σ O) (P : PcEnv σ O) (cls init frozen slots fd : O) (all std kw : List O)
    (fb : FuncBuilder O) : PyS σ (FuncBuilder O) := do
  let bi ← truthOf E init
  if bi then (do
    let hp ← hasattrS E.toEnv (E.getattr cls "__post_init__".toList)
    let hs ← dictHasStr E fd "self".toList
    P.initFn all std kw frozen hp (if hs then "__dataclass_self__".toList else "self".toList) fb slots)
  else pure fb

/-- :1171, the list comprehension over `fields.values()`: per step `next()` (the dict as the state then holds it), then
`f._field_type` read; kept when it `is _FIELD`. -/
def realFieldsS (E : DcEnv σ O) (P : PcEnv σ O) : Nat → VSrc σ O O → PyS σ (List O)
  | 0, src => do
    match ← src.next with
    | none => pure []
    | some _ => throw .modelFuel
  | n + 1, src => do
    match ← src.next with
    | none => pure []
    | some (f, src') => do
      let ft ← E.getattr f "_field_type".toList
      let r ← realFieldsS E P n src'
      pure (if E.same ft P.fieldMark then f :: r else r)

/-- `[f for f in fs if f.<attr>]`. -/
def filterAttr (E : DcEnv σ O) (attr : List Char) : List O → PyS σ (List O)
  | [] => pure []
  | f :: rest => do
    let v ← E.getattr f attr
    let keep ← truthOf E v
    let r ← filterAttr E attr rest
    pure (if keep then f :: r else r)

/-! ### :1173-1216, `__repr__`, `__eq__`, the ordering methods -/

/-- `[f"{f.name}={{self.{f.name}!r}}" for f in flds]` (:1178-1179): `f.name` read and formatted twice per field. -/
def reprParts (E : DcEnv σ O) : List O → PyS σ (List (List Char))
  | [] => pure []
  | f :: rest => do
    let n1 ← E.getattr f "name".toList
    let s1 ← fmtS E n1
    let n2 ← E.getattr f "name".toList
    let s2 ← fmtS E n2
    let r ← reprParts E rest
    pure ((s1 ++ "={self.".toList ++ s2 ++ "!r}".toList) :: r)

/-- :1173-1181: `__repr__`. -/
def pcRepr (E : DcEnv σ O) (P : PcEnv σ O) (repr : O) (fl : List O) (fb : FuncBuilder O) : PyS σ (FuncBuilder O) := do
  let br ← truthOf E repr
  if br then do
    let flds ← filterAttr E "repr".toList fl
    let parts ← reprParts E flds
    pure (addFn fb "__repr__".toList ["self".toList]
      ["  return f\"{self.__class__.__qualname__}(".toList ++ ", ".toList.intercalate parts ++ ")\"".toList]
      (some [("__dataclasses_recursive_repr".toList, P.recReprO)]) P.missing (.bool false) false
      (some "@__dataclasses_recursive_repr()".toList) none)
  else pure fb

/-- :1186-1187: the generator over the fields with a true `compare` and the list of `self.<name>==other.<name>`,
interleaved field by field. -/
def eqTerms (E : DcEnv σ O) : List O → PyS σ (List (List Char))
  | [] => pure []
  | f :: rest => do
    let c ← E.getattr f "compare".toList
    let bc ← truthOf E c
    if bc then do
      let n1 ← E.getattr f "name".toList
      let s1 ← fmtS E n1
      let n2 ← E.getattr f "name".toList
      let s2 ← fmtS E n2
      let r ← eqTerms E rest
      pure (("self.".toList ++ s1 ++ "==other.".toList ++ s2) :: r)
    else eqTerms E rest

/-- :1183-1195: `__eq__`; no term is `'True'`. -/
def pcEq (E : DcEnv σ O) (P : PcEnv σ O) (eq : O) (fl : List O) (fb : FuncBuilder O) : PyS σ (FuncBuilder O) := do
  let bq ← truthOf E eq
  if bq then do
    let terms ← eqTerms E fl
    let fc := if terms.isEmpty then "True".toList else " and ".toList.intercalate terms
    pure (addFn fb "__eq__".toList ["self".toList, "other".toList]
      ["  if self is other:".toList, "   return True".toList, "  if other.__class__ is self.__class__:".toList,
       "   return ".toList ++ fc, "  return NotImplemented".toList]
      none P.missing (.bool false) false none none)
  else pure fb

/-- The four ordering methods of :1202-1216, in order. -/
def orderOps : List (List Char × List Char) :=
  [("__lt__".toList, "<".toList), ("__le__".toList, "<=".toList), ("__gt__".toList, ">".toList),
   ("__ge__".toList, ">=".toList)]

/-- One ordering method, :1211-1216. -/
def orderFn (P : PcEnv σ O) (st ot : List Char) (fb : FuncBuilder O) (nop : List Char × List Char) : FuncBuilder O :=
  addFn fb nop.1 ["self".toList, "other".toList]
    ["  if other.__class__ is self.__class__:".toList, "   return ".toList ++ st ++ nop.2 ++ ot,
     "  return NotImplemented".toList]
    none P.missing (.str "Consider using functools.total_ordering".toList) false none none

/-- :1197-1216: the fields with a true `compare`, `_tuple_str('self', flds)`, `_tuple_str('other', flds)`, four
methods. -/
def pcOrder (E : DcEnv σ O) (P : PcEnv σ O) (order : O) (fl : List O) (fb : FuncBuilder O) :
    PyS σ (FuncBuilder O) := do
  let bo ← truthOf E order
  if bo then do
    let flds ← filterAttr E "compare".toList fl
    let st ← dcTupleStr E (E.ofStr "self".toList) flds
    let ot ← dcTupleStr E (E.ofStr "other".toList) flds
    pure (orderOps.foldl (orderFn P st ot) fb)
  else pure fb

/-! ### :1218-1227, frozen and `__hash__` -/

/-- `repr(f.name)` for each field (:726). -/
def reprNames (E : DcEnv σ O) : List O → PyS σ (List (List Char))
  | [] => pure []
  | f :: rest => do
    let n ← E.getattr f "name".toList
    let r ← E.repr n
    let rs ← reprNames E rest
    pure (r :: rs)

/-- `_frozen_set_del_attr(cls, fields, func_builder)`, Lib/dataclasses.py:721-741. -/
def frozenSetDelAttr (E : DcEnv σ O) (P : PcEnv σ O) (cls : O) (fl : List O) (fb : FuncBuilder O) :
    PyS σ (FuncBuilder O) := do
  let locals : IDict O := [("__class__".toList, cls), ("FrozenInstanceError".toList, P.frozenErrO)]
  let cond ← (if fl.isEmpty then pure "type(self) is __class__".toList else (do
    let rs ← reprNames E fl
    pure ("type(self) is __class__".toList ++ " or name in {".toList ++ ", ".toList.intercalate rs ++ "}".toList)))
  let fb1 := addFn fb "__setattr__".toList ["self".toList, "name".toList, "value".toList]
    ["  if ".toList ++ cond ++ ":".toList,
     "   raise FrozenInstanceError(f\"cannot assign to field {name!r}\")".toList,
     "  super(__class__, self).__setattr__(name, value)".toList]
    (some locals) P.missing (.bool true) false none none
  pure (addFn fb1 "__delattr__".toList ["self".toList, "name".toList]
    ["  if ".toList ++ cond ++ ":".toList,
     "   raise FrozenInstanceError(f\"cannot delete field {name!r}\")".toList,
     "  super(__class__, self).__delattr__(name)".toList]
    (some locals) P.missing (.bool true) false none none)

/-- :937: `f.compare if f.hash is None else f.hash` per field (`f.hash` read again when not `None`), then its truth. -/
def hashFlds (E : DcEnv σ O) : List O → PyS σ (List O)
  | [] => pure []
  | f :: rest => do
    let h ← E.getattr f "hash".toList
    let v ← (if E.isNone h then E.getattr f "compare".toList else E.getattr f "hash".toList)
    let keep ← truthOf E v
    let r ← hashFlds E rest
    pure (if keep then f :: r else r)

/-- `_hash_add(cls, fields, func_builder)`, Lib/dataclasses.py:936-942. -/
def hashAddS (E : DcEnv σ O) (P : PcEnv σ O) (fl : List O) (fb : FuncBuilder O) : PyS σ (FuncBuilder O) := do
  let flds ← hashFlds E fl
  let st ← dcTupleStr E (E.ofStr "self".toList) flds
  pure (addFn fb "__hash__".toList ["self".toList] ["  return hash(".toList ++ st ++ ")".toList]
    none P.missing (.bool false) true none none)

/-- :1226-1227: `if hash_action:` and `cls.__hash__ = hash_action(cls, field_list, func_builder)`: the table's `None`
does nothing; an action runs, and what it returns (`None`, for both that return) is stored as `__hash__` through the
metaclass. -/
def hashStep (E : DcEnv σ O) (P : PcEnv σ O) (cls : O) (act : HashAction) (fl : List O) (fb : FuncBuilder O) :
    PyS σ (FuncBuilder O) :=
  match act with
  | .none => pure fb
  | .setNone => do
    hashSetNone E cls E.noneO E.noneO
    E.setattr cls "__hash__".toList E.noneO
    pure fb
  | .add => do
    let fb' ← hashAddS E P fl fb
    E.setattr cls "__hash__".toList E.noneO
    pure fb'
  | .exception => do
    hashException E cls E.noneO E.noneO
    E.setattr cls "__hash__".toList E.noneO
    pure fb

/-- :1222-1227: `bool(unsafe_hash)`, `bool(eq)`, `bool(frozen)` in order, then the table (`hashAction`, :958-973). -/
def pcHash (E : DcEnv σ O) (P : PcEnv σ O) (cls unsafeHash eq frozen : O) (explicit : Bool) (fl : List O)
    (fb : FuncBuilder O) : PyS σ (FuncBuilder O) := do
  let u ← truthOf E unsafeHash
  let e ← truthOf E eq
  let z ← truthOf E frozen
  hashStep E P cls (hashAction u e z explicit) fl fb

/-! ### `_FuncBuilder.add_fns_to_class`, Lib/dataclasses.py:471-526 -/

/-- :473-497: the text given to `exec`. -/
def createFnText (fb : FuncBuilder O) : List Char :=
  let fnsSrc := "\n".toList.intercalate fb.src
  let localVars := ",".toList.intercalate (fb.locals.map (·.1))
  let ret := if fb.names.isEmpty then "()".toList else "(".toList ++ ",".toList.intercalate fb.names ++ ",)".toList
  "def __create_fn__(".toList ++ localVars ++ "):\n".toList ++ fnsSrc ++ "\n return ".toList ++ ret

/-- :520-526: the `TypeError` for a method that may not overwrite: `fn.__name__` and `cls.__name__` read and formatted,
and a `str` `overwrite_error` appended after a space. -/
def overwriteErr (E : DcEnv σ O) (cls fn : O) (oe : OverwriteErr) : PyS σ Unit := do
  let a ← E.getattr fn "__name__".toList
  let sa ← fmtS E a
  let b ← E.getattr cls "__name__".toList
  let sb ← fmtS E b
  let msg := "Cannot overwrite attribute ".toList ++ sa ++ " in class ".toList ++ sb
  match oe with
  | .bool true => throw (.typeError (String.ofList msg))
  | .bool false => throw (.typeError (String.ofList (msg ++ " False".toList)))
  | .str s => throw (.typeError (String.ofList (msg ++ " ".toList ++ s)))

/-- :506-512: when `method_annotations` has the name, `_make_annotate_function(cls, name, annotation_fields,
return_type)` and `fn.__annotate__`. -/
def annStep (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (P : PcEnv σ O) (fb : FuncBuilder O) (cls : O)
    (n : List Char) (fn : O) : PyS σ Unit :=
  match fb.methodAnnotations.find? (·.1 == n) with
  | some (_, af, rt) => do
    let a ← makeAnnotateFunction E A F cls (E.ofStr n) (P.annNames af) rt
    E.setattr fn "__annotate__".toList a
  | none => pure ()

/-- :514-526: `setattr` for an unconditional add; otherwise `_set_new_attribute`, and an existing attribute with a
true `overwrite_errors.get(name)` is the `TypeError`. -/
def storeStep (E : DcEnv σ O) (X : SlotsEnv σ O) (fb : FuncBuilder O) (cls : O) (n : List Char) (fn : O) :
    PyS σ Unit :=
  if ((fb.unconditionalAdds.find? (·.1 == n)).map (·.2)).getD false then E.setattr cls n fn
  else do
    let ex ← setNewAttr E X cls n fn
    if ex then
      match fb.overwriteErrors.find? (·.1 == n) with
      | some (_, oe) => if oe.truth then overwriteErr E cls fn oe else pure ()
      | none => pure ()
    else pure ()

/-- The loop of :503-526 over `zip(self.names, fns)`. -/
def addFnsLoop (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (X : SlotsEnv σ O) (P : PcEnv σ O)
    (fb : FuncBuilder O) (cls : O) : List (List Char) → List O → PyS σ Unit
  | n :: ns, fn :: fns => do
    let q ← E.getattr cls "__qualname__".toList
    let qs ← fmtS E q
    let fnm ← E.getattr fn "__name__".toList
    let fs ← fmtS E fnm
    E.setattr fn "__qualname__".toList (E.ofStr (qs ++ ".".toList ++ fs))
    annStep E A F P fb cls n fn
    storeStep E X fb cls n fn
    addFnsLoop E A F X P fb cls ns fns
  | _, _ => pure ()

/-- `_FuncBuilder.add_fns_to_class(cls)`, Lib/dataclasses.py:471-526. -/
def addFnsToClass (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (X : SlotsEnv σ O) (P : PcEnv σ O)
    (fb : FuncBuilder O) (cls : O) : PyS σ Unit := do
  let fns ← P.execCreate (createFnText fb) fb.globals fb.locals
  addFnsLoop E A F X P fb cls fb.names fns

/-! ### :1232-1250, the end -/

/-- :1232-1235: a false `cls.__doc__` becomes `_auto_docstring`. -/
def pcDoc (E : DcEnv σ O) (P : PcEnv σ O) (cls : O) : PyS σ Unit := do
  let d ← E.getattr cls "__doc__".toList
  let bd ← truthOf E d
  if !bd then E.setattr cls "__doc__".toList P.autoDocO else pure ()

/-- :1237-1240: `__match_args__`, the tuple made before `_set_new_attribute` tests the name. -/
def pcMatchArgs (E : DcEnv σ O) (X : SlotsEnv σ O) (P : PcEnv σ O) (cls matchArgs : O) (std : List O) :
    PyS σ Unit := do
  let bm ← truthOf E matchArgs
  if bm then (do
    let ns ← fieldNamesOf E std
    let t ← allocS (P.newTuple ns)
    let _ ← setNewAttr E X cls "__match_args__".toList t)
  else pure ()

/-- :1243-1246: `weakref_slot and not slots`, then `if slots:` (its truth taken again) and `_add_slots` given the dict
object `fd`. -/
def pcSlots (E : DcEnv σ O) (A : AnnEnv σ O) (X : SlotsEnv σ O) (cls frozen slots weakrefSlot fd : O) :
    PyS σ O := do
  let bw ← truthOf E weakrefSlot
  let _ ← (if bw then (do
      let bs ← truthOf E slots
      if !bs then throw (.typeError "weakref_slot is True but slots is False") else pure ())
    else pure ())
  let bs ← truthOf E slots
  if bs then addSlots E A X cls frozen weakrefSlot fd else pure cls

/-! ### `_process_class` -/

/-- `_process_class(cls, init, repr, eq, order, unsafe_hash, frozen, match_args, kw_only, slots, weakref_slot)`,
Lib/dataclasses.py:1002-1250, the phases in the order of the body. `fields` is a local list of items until :1123 makes
it the dict object `fd`; after that every read of `fields` reads `fd` in the state of that moment, and the two loops
over `fields.values()` read it at every step. -/
def processClassS (E : DcEnv σ O) (A : AnnEnv σ O) (F : FnHeap σ O) (X : SlotsEnv σ O) (P : PcEnv σ O)
    (cls init repr eq order unsafeHash frozen matchArgs kwOnly slots weakrefSlot : O) : PyS σ O := do
  let g ← pcGlobals E X P cls
  pcParams E P cls [init, repr, eq, order, unsafeHash, frozen, matchArgs, kwOnly, slots, weakrefSlot]
  let acc ← mroWalk E A X (basesRev A cls) ⟨[], P.falseO, E.noneO, false⟩
  let anns ← pcAnns E A cls
  let dcm ← P.modGet (E.ofStr "dataclasses".toList)
  let own ← scanLoop E A P cls dcm anns kwOnly false
  let fields ← cleanupLoop E X P cls acc.fields own
  let s7 ← get
  strayLoop E X P anns cls (dictFuel (X.clsIter s7 cls)) (X.clsIter s7 cls)
  inheritCheck E P acc frozen
  let fd ← allocS (X.mkDict fields)
  E.setattr cls "__dataclass_fields__".toList fd
  let s10 ← get
  let explicit := explicitHashS E P (X.clsDict s10 cls)
  orderCheck E order eq
  let src1 ← valuesSrc E fd
  let all ← allInitFields E A P src1.fuel src1
  let std ← stdInitFields E all
  let kw ← kwInitFields E all
  let fb0 := funcBuilderInit g
  let fb1 ← pcInit E P cls init frozen slots fd all std kw fb0
  let _ ← setNewAttr E X cls "__replace__".toList P.replaceO
  let src2 ← valuesSrc E fd
  let fl ← realFieldsS E P src2.fuel src2
  let fb2 ← pcRepr E P repr fl fb1
  let fb3 ← pcEq E P eq fl fb2
  let fb4 ← pcOrder E P order fl fb3
  let bz ← truthOf E frozen
  let fb5 ← (if bz then frozenSetDelAttr E P cls fl fb4 else pure fb4)
  let fb6 ← pcHash E P cls unsafeHash eq frozen explicit fl fb5
  addFnsToClass E A F X P fb6 cls
  pcDoc E P cls
  pcMatchArgs E X P cls matchArgs std
  let cls' ← pcSlots E A X cls frozen slots weakrefSlot fd
  let _ ← P.updateAbstract cls'
  pure cls'

end PyLean.CoreLibs.EnumDC
