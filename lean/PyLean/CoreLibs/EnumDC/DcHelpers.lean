import PyLean.CoreLibs.EnumDC.EnumMember
import PyLean.CoreLibs.EnumDC.DictIter

/-!
The small helpers of `Lib/dataclasses.py` (CPython 3.15.2): the marker and parameter classes (`_FIELD_BASE`, `InitVar`,
`Field`, `_DataclassParams`), the source-text builders (`_tuple_str`, `_FuncBuilder`, `_field_assign`, `_init_param`),
the annotation tests (`_is_classvar`, `_is_initvar`, `_is_kw_only`), two of the `__hash__` actions, `fields`, the
pickling helpers of slotted frozen classes, `_get_slots`, `_is_dataclass_instance` and `is_dataclass`.

Python code these functions run is a callback in `PyS σ` (`EStateM PyExc σ`), as in `EnumMember.lean`: it may raise
and may change the state, and the state after an exception is kept. Objects are of an abstract type `O`; `DcEnv σ O`
holds the operations on them. A theorem quantifies over every `σ`, `O` and `DcEnv`.

Scope, stated once for the file:
- Classes by identity: `is` is `same`, and a metaclass that overrides `__eq__`, `__hash__` or `__repr__` is out of scope.
- An object of one of dataclasses.py's own slotted classes (`Field`, `_DataclassParams`, `InitVar`) keeps its slots in
  the state, read through `view` and written through `set`; reading an unset slot is the `AttributeError` of
  `member_get_object` naming the type (its fully qualified name, `tn`). A subclass that shadows one of these slots with
  a descriptor of its own, or overrides `__setattr__`/`__getattribute__`, is out of scope (except where a model says
  otherwise).
- dataclasses.py's module globals (`MISSING`, `_FIELD`, `InitVar`, `fields`, the builtins it calls) are the objects
  this module defines; rebinding them is out of scope.
- `repr()` and `format()` give text (`List Char`); a `str` subclass returned by a `__repr__` or `__format__` and then
  formatted again by its own `__format__` is out of scope.
- Single thread: the key of `reprlib.recursive_repr` is `id(self)` alone.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

/-- The operations dataclasses.py's helpers run, besides those of `Env`. -/
structure DcEnv (σ O : Type) extends Env σ O where
  /-- `a is b`. -/
  same : O → O → Bool
  /-- `type(o)`. -/
  typeOf : O → O
  /-- The `None` object. -/
  noneO : O
  /-- `format(o, '')` of an object that is not an exact `str` (`PyObject_Format`, Objects/abstract.c:853-909: the
  exact-`int` fast path through `str()`, else the type's `__format__`, whose non-`str` result is a `TypeError`). -/
  fmt : O → PyS σ (List Char)
  /-- `isinstance(o, type)`. -/
  isType : O → PyS σ Bool
  /-- `isinstance(o, str)`, as the class pattern `str(slot)` tests it. -/
  isStrInst : O → PyS σ Bool
  /-- The builtin `getattr(o, name)` with an object `name`, the `TypeError` of a name that is not a `str` included. -/
  getattrO : O → O → PyS σ O
  /-- `setattr(o, name, v)` through the type's `__setattr__`. -/
  setattr : O → List Char → O → PyS σ Unit
  /-- `object.__setattr__(o, name, v)`, the `TypeError` of a name that is not a `str` included. -/
  objSetattr : O → O → O → PyS σ Unit
  /-- `iter(o)`. -/
  iter : O → PyS σ O
  /-- `next(it)`, `none` for exhaustion. -/
  next : O → PyS σ (Option O)
  /-- Iterating `o` to its end (`yield from o`, `list(o)`), what the iteration raises included. -/
  iterAll : O → PyS σ (List O)
  /-- The table of an exact `dict` in this state (`DictIter.lean`: `ma_used` and `dk_entries` with its deleted slots);
  `none` for any other object. A `dict` is an object in the state, so code that runs may change it; each read sees it
  as it is then. -/
  dictTab : σ → O → Option (DictSet.PyDict O O)
  /-- `bool(o != 0)` for an object that is not an exact `int`. -/
  neZero : O → PyS σ Bool
  /-- `PyMapping_Check(o) && !PyList_Check(o) && !PyTuple_Check(o)`, Objects/descrobject.c:1266-1268. -/
  proxyable : O → Bool
  /-- `Py_TYPE(o)->tp_name`. -/
  tpName : O → List Char
  /-- The new `mappingproxy` over a mapping. -/
  proxy : O → O

variable {σ O : Type}

/-- The items (key object, value) of an exact `dict` in this state, in iteration order (`PyDict_Items`); `none` for any
other object. -/
def DcEnv.dictItems (E : DcEnv σ O) (s : σ) (d : O) : Option (List (O × O)) :=
  (E.dictTab s d).map DictSet.dictItemsList

/-- An f-string replacement field with no conversion and no spec, `FORMAT_SIMPLE` (Python/bytecodes.c:5883-5897): an
exact `str` is itself, anything else goes through `PyObject_Format(value, NULL)`. -/
def fmtS (E : DcEnv σ O) (o : O) : PyS σ (List Char) :=
  match E.asStr o with
  | some s => pure s
  | none => E.fmt o

/-- `if o:`: `PyObject_IsTrue` answers `False` for `None` without running code (Objects/object.c:2139-2147), and runs the type's
`__bool__`/`__len__` otherwise. -/
def truthOf (E : DcEnv σ O) (o : O) : PyS σ Bool :=
  if E.isNone o then pure false else E.truth o

/-- `getattr(o, name, None)`: the attribute, or `none` for the default when the lookup raised `AttributeError` (or a
subclass); any other exception goes out. -/
def dcGetattrDflt (E : DcEnv σ O) (o : O) (name : List Char) : PyS σ (Option O) :=
  tryCatch (some <$> E.getattr o name) fun e => if E.catches e "AttributeError" then pure none else throw e

/-- Reading a slot of one of dataclasses.py's slotted classes: `member_get_object` (Python/structmember.c:10-20, called from
`PyMember_GetOne` at :117-118) raises `AttributeError` for an unset `Py_T_OBJECT_EX` slot, `%T` being the fully qualified
name of the type. -/
def slotGet (tn : List Char) (attr : String) : Option O → Py O
  | some v => .ok v
  | none => .error (.named "AttributeError" (String.ofList ("'".toList ++ tn ++ s!"' object has no attribute '{attr}'".toList)))

/-! ### `_FIELD_BASE`, Lib/dataclasses.py:192-196 -/

/-- Where a plain instance (one with a `__dict__`) keeps its attributes. `desc k` is a data descriptor named `k` that
its type defines (a subclass may), its `__set__`. -/
structure DictHome (σ O : Type) where
  dict : σ → IDict O
  setDict : σ → IDict O → σ
  desc : List Char → Option (O → PyS σ Unit)

/-- `self.k = v` through `object.__setattr__` (`_PyObject_GenericSetAttrWithDict`, Objects/object.c): a data descriptor
on the type takes the store; otherwise the instance `__dict__` gets the key. -/
def storeAttr (h : DictHome σ O) (k : List Char) (v : O) : PyS σ Unit :=
  match h.desc k with
  | some set => set v
  | none => modify fun s => h.setDict s (dictPut (h.dict s) k v)

/-- `_FIELD_BASE.__init__(self, name)`, Lib/dataclasses.py:193-194: `self.name = name`. -/
def fieldBaseInit (h : DictHome σ O) (name : O) : PyS σ Unit := storeAttr h "name".toList name

/-! ### `InitVar`, Lib/dataclasses.py:245-260 -/

/-- `InitVar.__init__(self, type)`, Lib/dataclasses.py:248-249: `self.type = type`, into the `type` slot
(`__slots__ = ('type',)`, :246), or through the `__set__` of a data descriptor named `type` that a subclass defines. -/
def initVarInit (set : σ → Option O → σ) (desc : Option (O → PyS σ Unit)) (t : O) :
    PyS σ Unit :=
  match desc with
  | some d => d t
  | none => modify fun s => set s (some t)

/-- What `isinstance(self.type, type)` decides and what the `__repr__` then reads. -/
inductive IVType (σ O : Type) where
  /-- A class: `isinstance` is true without running code, and `__name__` is read (a metaclass that overrides it is out of
  scope, so this is a plain read of the `str` it holds). -/
  | cls (name : List Char)
  /-- Any other object: `isinstance` is false after the `__class__` lookup of `object_isinstance` (Objects/abstract.c),
  `check`, which may run code and raise; an object whose `__class__` claims to be a class is out of scope. -/
  | notType (check : PyS σ Unit)

/-- `InitVar.__repr__(self)`, Lib/dataclasses.py:251-257. `slot` is `self.type` (unset: the `AttributeError`), `kind`
classifies it. -/
def initVarRepr (E : DcEnv σ O) (tn : List Char) (slot : σ → Option O) (kind : O → IVType σ O) :
    PyS σ (List Char) := do
  let t ← liftPy (slotGet tn "type" (slot (← get)))
  let typeName ← match kind t with
    | .cls n => pure n
    | .notType check => do
      check
      let t' ← liftPy (slotGet tn "type" (slot (← get)))
      E.repr t'
  pure ("dataclasses.InitVar[".toList ++ typeName ++ "]".toList)

/-! ### `Field`, Lib/dataclasses.py:272-336 -/

/-- The slots of a `Field`, Lib/dataclasses.py:273-285: `none` for unset. -/
structure FieldObj (O : Type) where
  name : Option O := none
  type : Option O := none
  default : Option O := none
  defaultFactory : Option O := none
  init : Option O := none
  repr : Option O := none
  hash : Option O := none
  compare : Option O := none
  metadata : Option O := none
  kwOnly : Option O := none
  doc : Option O := none
  fieldType : Option O := none

/-- `types.MappingProxyType(metadata)`: `mappingproxy_new_impl`, Objects/descrobject.c:1287-1301, whose check
(:1264-1275) refuses an object that is not a mapping, or is a `list` or a `tuple`. -/
def mappingProxy (E : DcEnv σ O) (m : O) : Py O :=
  if E.proxyable m then .ok (E.proxy m)
  else .error (.typeError (String.ofList ("mappingproxy() argument must be a mapping, not ".toList ++ E.tpName m)))

/-- `Field.__init__`, Lib/dataclasses.py:287-302: the stores in order; `emptyMeta` is `_EMPTY_METADATA`. The `TypeError`
of `mappingproxy` leaves the first eight slots stored. -/
def fieldInit (E : DcEnv σ O) (view : σ → FieldObj O) (set : σ → FieldObj O → σ) (emptyMeta : O)
    (default defaultFactory init repr hash compare metadata kwOnly doc : O) : PyS σ Unit := do
  modify fun s => set s { view s with name := some E.noneO }
  modify fun s => set s { view s with type := some E.noneO }
  modify fun s => set s { view s with default := some default }
  modify fun s => set s { view s with defaultFactory := some defaultFactory }
  modify fun s => set s { view s with init := some init }
  modify fun s => set s { view s with repr := some repr }
  modify fun s => set s { view s with hash := some hash }
  modify fun s => set s { view s with compare := some compare }
  let md ← if E.isNone metadata then pure emptyMeta else liftPy (mappingProxy E metadata)
  modify fun s => set s { view s with metadata := some md }
  modify fun s => set s { view s with kwOnly := some kwOnly }
  modify fun s => set s { view s with doc := some doc }
  modify fun s => set s { view s with fieldType := some E.noneO }

/-- Where `reprlib.recursive_repr`'s `repr_running` set lives: the ids of the objects whose `__repr__` is running. -/
structure Running (σ : Type) where
  get : σ → List Nat
  set : σ → List Nat → σ

/-- The wrapper of `reprlib.recursive_repr()`, Lib/reprlib.py:15-24: `'...'` for a key already running; otherwise the key
is added, the body runs, and the key is discarded whether the body returned or raised. -/
def recursiveRepr (rr : Running σ) (key : Nat) (body : PyS σ (List Char)) : PyS σ (List Char) := fun s =>
  if (rr.get s).contains key then .ok "...".toList s
  else
    match body (rr.set s (key :: rr.get s)) with
    | .ok r s1 => .ok r (rr.set s1 ((rr.get s1).filter (· != key)))
    | .error e s1 => .error e (rr.set s1 ((rr.get s1).filter (· != key)))

/-- `{self.<slot>!r}`: the slot read from the current state, then `repr()` (`CONVERT_VALUE`). -/
def slotRepr (E : DcEnv σ O) (tn : List Char) {V : Type} (view : σ → V) (attr : String) (sel : V → Option O) :
    PyS σ (List Char) := do
  let v ← liftPy (slotGet tn attr (sel (view (← get))))
  E.repr v

/-- The `{self.<slot>!r}` fields of an f-string, left to right: each slot read from the state the field before left, then
its `repr()`. -/
def slotReprs (E : DcEnv σ O) (tn : List Char) {V : Type} (view : σ → V) :
    List (String × (V → Option O)) → PyS σ (List (List Char))
  | [] => pure []
  | (a, sel) :: rest => do
    let r ← slotRepr E tn view a sel
    let rs ← slotReprs E tn view rest
    pure (r :: rs)

/-- `label=text` for each field. -/
def labelEq : List String → List (List Char) → List (List Char)
  | a :: ls, r :: rs => (a.toList ++ "=".toList ++ r) :: labelEq ls rs
  | _, _ => []

/-- The eleven `!r` fields of `Field.__repr__`, Lib/dataclasses.py:307-317, in order. -/
def fieldSlots : List (String × (FieldObj O → Option O)) :=
  [("name", (·.name)), ("type", (·.type)), ("default", (·.default)), ("default_factory", (·.defaultFactory)),
   ("init", (·.init)), ("repr", (·.repr)), ("hash", (·.hash)), ("compare", (·.compare)),
   ("metadata", (·.metadata)), ("kw_only", (·.kwOnly)), ("doc", (·.doc))]

/-- The body of `Field.__repr__`, Lib/dataclasses.py:305-319: one f-string, its fields evaluated left to right, each
followed by `,`; the last, `_field_type`, has no `!r`, so it goes through `format(x, '')`. -/
def fieldReprBody (E : DcEnv σ O) (tn : List Char) (view : σ → FieldObj O) : PyS σ (List Char) := do
  let rs ← slotReprs E tn view fieldSlots
  let ft ← liftPy (slotGet tn "_field_type" (view (← get)).fieldType)
  let t ← fmtS E ft
  pure ("Field(".toList ++ ((labelEq ((fieldSlots (O := O)).map (·.1)) rs).map (· ++ ",".toList)).flatten ++
    "_field_type=".toList ++ t ++ ")".toList)

/-- `Field.__repr__`, `@recursive_repr()` around the body (Lib/dataclasses.py:304). `idOf` is `id()`. -/
def fieldRepr (E : DcEnv σ O) (rr : Running σ) (idOf : O → Nat) (self : O) (tn : List Char)
    (view : σ → FieldObj O) : PyS σ (List Char) :=
  recursiveRepr rr (idOf self) (fieldReprBody E tn view)

/-- `Field.__set_name__(self, owner, name)`, Lib/dataclasses.py:329-334: `getattr(type(self.default), '__set_name__',
None)`, its truth, then the call `func(self.default, owner, name)` with `self.default` read again; the call's result is
dropped. -/
def fieldSetName (E : DcEnv σ O) (tn : List Char) (view : σ → FieldObj O) (owner name : O) : PyS σ Unit := do
  let d ← liftPy (slotGet tn "default" (view (← get)).default)
  let func ← dcGetattrDflt E (E.typeOf d) "__set_name__".toList
  match func with
  | none => pure ()
  | some f =>
    if ← truthOf E f then
      let d' ← liftPy (slotGet tn "default" (view (← get)).default)
      let _ ← E.call f [d', owner, name]
      pure ()
    else pure ()

/-! ### `_DataclassParams`, Lib/dataclasses.py:339-378 -/

/-- The slots of a `_DataclassParams`, Lib/dataclasses.py:340-350. -/
structure ParamsObj (O : Type) where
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

/-- `_DataclassParams.__init__`, Lib/dataclasses.py:352-364: ten slot stores in order, none of which can fail. -/
def paramsInit (view : σ → ParamsObj O) (set : σ → ParamsObj O → σ)
    (init repr eq order unsafeHash frozen matchArgs kwOnly slots weakrefSlot : O) : PyS σ Unit := do
  modify fun s => set s { view s with init := some init }
  modify fun s => set s { view s with repr := some repr }
  modify fun s => set s { view s with eq := some eq }
  modify fun s => set s { view s with order := some order }
  modify fun s => set s { view s with unsafeHash := some unsafeHash }
  modify fun s => set s { view s with frozen := some frozen }
  modify fun s => set s { view s with matchArgs := some matchArgs }
  modify fun s => set s { view s with kwOnly := some kwOnly }
  modify fun s => set s { view s with slots := some slots }
  modify fun s => set s { view s with weakrefSlot := some weakrefSlot }

/-- The ten `!r` fields of `_DataclassParams.__repr__`, Lib/dataclasses.py:368-377, in order. -/
def paramsSlots : List (String × (ParamsObj O → Option O)) :=
  [("init", (·.init)), ("repr", (·.repr)), ("eq", (·.eq)), ("order", (·.order)), ("unsafe_hash", (·.unsafeHash)),
   ("frozen", (·.frozen)), ("match_args", (·.matchArgs)), ("kw_only", (·.kwOnly)), ("slots", (·.slots)),
   ("weakref_slot", (·.weakrefSlot))]

/-- `_DataclassParams.__repr__`, Lib/dataclasses.py:366-378: one f-string, each slot read then `repr()`, left to right,
separated by `,`. -/
def paramsRepr (E : DcEnv σ O) (tn : List Char) (view : σ → ParamsObj O) : PyS σ (List Char) := do
  let rs ← slotReprs E tn view paramsSlots
  pure ("_DataclassParams(".toList ++ ",".toList.intercalate (labelEq ((paramsSlots (O := O)).map (·.1)) rs) ++ ")".toList)

/-! ### `_tuple_str`, Lib/dataclasses.py:417-426 -/

/-- The list comprehension `[f"{obj_name}.{f.name}" for f in fields]`: per field, `obj_name` formatted, `f.name` read,
then formatted. -/
def dcTupleStrParts (E : DcEnv σ O) (objName : O) : List O → PyS σ (List (List Char))
  | [] => pure []
  | f :: rest => do
    let a ← fmtS E objName
    let n ← E.getattr f "name".toList
    let b ← fmtS E n
    let r ← dcTupleStrParts E objName rest
    pure ((a ++ ".".toList ++ b) :: r)

/-- `_tuple_str(obj_name, fields)`, Lib/dataclasses.py:417-426, `fields` a `list` (as both callers, :938 and :1200-1201,
pass). -/
def dcTupleStr (E : DcEnv σ O) (objName : O) (fields : List O) : PyS σ (List Char) := do
  if fields.isEmpty then return "()".toList
  let parts ← dcTupleStrParts E objName fields
  pure ("(".toList ++ ",".toList.intercalate parts ++ ",)".toList)

/-! ### `_FuncBuilder`, Lib/dataclasses.py:429-469 -/

/-- `overwrite_error`: `False`, `True` or a `str`, as the callers (:734, :741, :1216) pass. -/
inductive OverwriteErr where
  | bool (b : Bool)
  | str (s : List Char)
  deriving DecidableEq, Repr

/-- The truth of `overwrite_error`. -/
def OverwriteErr.truth : OverwriteErr → Bool
  | .bool b => b
  | .str s => !s.isEmpty

/-- A `_FuncBuilder`'s seven attributes. `methodAnnotations` maps a name to `(annotation_fields, return_type)`. -/
structure FuncBuilder (O : Type) where
  names : List (List Char)
  src : List (List Char)
  globals : O
  locals : IDict O
  overwriteErrors : IDict OverwriteErr
  unconditionalAdds : IDict Bool
  methodAnnotations : IDict (O × O)

/-- `_FuncBuilder.__init__(self, globals)`, Lib/dataclasses.py:430-437. -/
def funcBuilderInit (globals : O) : FuncBuilder O :=
  { names := [], src := [], globals := globals, locals := [], overwriteErrors := [], unconditionalAdds := [],
    methodAnnotations := [] }

/-- `d.update(other)` for a `dict` `other`: its keys in order. -/
def dcDictUpdate {β : Type} (d other : IDict β) : IDict β := other.foldl (fun m p => dictPut m p.1 p.2) d

/-- `f' {decorator}\n' if decorator else ''`: `None` and `''` are false. -/
def decoratorText : Option (List Char) → List Char
  | some d => if d.isEmpty then [] else " ".toList ++ d ++ "\n".toList
  | none => []

/-- `_FuncBuilder.add_fn`, Lib/dataclasses.py:439-469, the arguments being what the callers pass: `name`, the items of
`args` and `body` and `decorator` are `str`s, `locals` a `dict` or `None`, `unconditional_add` a `bool`, `return_type`
the object given (`MISSING` by default), `annotation_fields` an object or `None`. -/
def addFn (fb : FuncBuilder O) (name : List Char) (args body : List (List Char)) (locals : Option (IDict O))
    (returnType : O) (overwriteError : OverwriteErr) (unconditionalAdd : Bool) (decorator : Option (List Char))
    (annotationFields : Option O) : FuncBuilder O :=
  let fb1 := match locals with
    | some l => { fb with locals := dcDictUpdate fb.locals l }
    | none => fb
  let fb2 := if overwriteError.truth then { fb1 with overwriteErrors := dictPut fb1.overwriteErrors name overwriteError }
    else fb1
  let fb3 := if unconditionalAdd then { fb2 with unconditionalAdds := dictPut fb2.unconditionalAdds name true } else fb2
  let fb4 := { fb3 with names := fb3.names ++ [name] }
  let fb5 := match annotationFields with
    | some a => { fb4 with methodAnnotations := dictPut fb4.methodAnnotations name (a, returnType) }
    | none => fb4
  let a := ",".toList.intercalate args
  let b := "\n".toList.intercalate body
  { fb5 with src := fb5.src ++ [decoratorText decorator ++ " def ".toList ++ name ++ "(".toList ++ a ++ "):\n".toList ++ b] }

/-! ### `_field_assign`, `_init_param`, Lib/dataclasses.py:572-581, :644-660 -/

/-- `_field_assign(frozen, name, value, self_name)`, Lib/dataclasses.py:572-581: `frozen` is the object the user gave
`dataclass(frozen=...)`, tested for truth; `name` is the field's name object; `value` and `self_name` are the `str`s
the module builds. -/
def fieldAssign (E : DcEnv σ O) (frozen name : O) (value selfName : List Char) : PyS σ (List Char) := do
  if ← truthOf E frozen then
    let r ← E.repr name
    pure ("  __dataclass_builtins_object__.__setattr__(".toList ++ selfName ++ ",".toList ++ r ++ ",".toList ++
      value ++ ")".toList)
  else
    let n ← fmtS E name
    pure ("  ".toList ++ selfName ++ ".".toList ++ n ++ "=".toList ++ value)

/-- `_init_param(f)`, Lib/dataclasses.py:644-660, for a `Field` `f`; `missing` is `MISSING`. The `UnboundLocalError` is
where no branch assigned `default`. -/
def initParam (E : DcEnv σ O) (missing : O) (tn : List Char) (view : σ → FieldObj O) : PyS σ (List Char) := do
  let d0 ← liftPy (slotGet tn "default" (view (← get)).default)
  let c1 ← if E.same d0 missing then do
      let f0 ← liftPy (slotGet tn "default_factory" (view (← get)).defaultFactory)
      pure (E.same f0 missing)
    else pure false
  let dflt ← if c1 then pure [] else do
      let d1 ← liftPy (slotGet tn "default" (view (← get)).default)
      if !E.same d1 missing then do
        let n ← liftPy (slotGet tn "name" (view (← get)).name)
        let ns ← fmtS E n
        pure ("=__dataclass_dflt_".toList ++ ns ++ "__".toList)
      else do
        let f1 ← liftPy (slotGet tn "default_factory" (view (← get)).defaultFactory)
        if !E.same f1 missing then pure "=__dataclass_HAS_DEFAULT_FACTORY__".toList
        else throw (.named "UnboundLocalError"
          "cannot access local variable 'default' where it is not associated with a value")
  let n ← liftPy (slotGet tn "name" (view (← get)).name)
  let ns ← fmtS E n
  pure (ns ++ dflt)

/-! ### The annotation tests, Lib/dataclasses.py:744-756 -/

/-- `_is_classvar(a_type, typing)`, Lib/dataclasses.py:744-746: `typing.ClassVar` read, compared; then
`typing.get_origin(a_type)` (read and called), then `typing.ClassVar` read again, compared. -/
def isClassvar (E : DcEnv σ O) (aType typing : O) : PyS σ Bool := do
  let cv ← E.getattr typing "ClassVar".toList
  if E.same aType cv then return true
  let g ← E.getattr typing "get_origin".toList
  let r ← E.call g [aType]
  let cv' ← E.getattr typing "ClassVar".toList
  pure (E.same r cv')

/-- `_is_initvar(a_type, dataclasses)`, Lib/dataclasses.py:749-753. -/
def isInitvar (E : DcEnv σ O) (aType dataclasses : O) : PyS σ Bool := do
  let iv ← E.getattr dataclasses "InitVar".toList
  if E.same aType iv then return true
  let iv' ← E.getattr dataclasses "InitVar".toList
  pure (E.same (E.typeOf aType) iv')

/-- `_is_kw_only(a_type, dataclasses)`, Lib/dataclasses.py:755-756. -/
def isKwOnly (E : DcEnv σ O) (aType dataclasses : O) : PyS σ Bool := do
  let k ← E.getattr dataclasses "KW_ONLY".toList
  pure (E.same aType k)

/-! ### `_hash_set_none`, `_hash_exception`, Lib/dataclasses.py:929-947 -/

/-- `_hash_set_none(cls, fields, func_builder)`, Lib/dataclasses.py:929-934: `cls.__hash__ = None`. -/
def hashSetNone (E : DcEnv σ O) (cls _fields _funcBuilder : O) : PyS σ Unit :=
  E.setattr cls "__hash__".toList E.noneO

/-- `_hash_exception(cls, fields, func_builder)`, Lib/dataclasses.py:944-947: `cls.__name__` read and formatted, then
the `TypeError`. -/
def hashException (E : DcEnv σ O) (cls _fields _funcBuilder : O) : PyS σ Unit := do
  let n ← E.getattr cls "__name__".toList
  let s ← fmtS E n
  throw (.typeError (String.ofList ("Cannot overwrite attribute __hash__ in class ".toList ++ s)))

/-! ### `fields`, `_is_dataclass_instance`, `is_dataclass`, Lib/dataclasses.py:1465-1492 -/

/-- `.values()` of `d`, iterated: for an exact `dict`, a dict iterator over it (`dict.values()` and `iter()` of the view
run no code; every step reads the dict as the state then holds it); for any other object `values` is looked up and
called and its result iterated to its end (`iterAll`) before the loop body runs, which is exact unless that iteration
and the body see each other's effects (out of scope). -/
def valuesSrc (E : DcEnv σ O) (d : O) : PyS σ (VSrc σ O O) := do
  let s ← get
  match E.dictTab s d with
  | some t => pure (.dict (fun s' => E.dictTab s' d) (dictIterOf t))
  | none => do
    let m ← E.getattr d "values".toList
    let r ← E.call m []
    let xs ← E.iterAll r
    pure (.list xs)

/-- The generator of `fields`, Lib/dataclasses.py:1480, as `tuple()` consumes it: `next()` of the values iterator, then
that value's `_field_type` read (Python code: it may change the dict being iterated, which the next step sees), kept
when it `is _FIELD`. `fuel` is what the iterator's `len` allows (`VSrc.fuel`); it never runs out. -/
def keepFields (E : DcEnv σ O) (marker : O) : Nat → VSrc σ O O → PyS σ (List O)
  | 0, src => do
    match ← src.next with
    | none => pure []
    | some _ => throw .modelFuel
  | n + 1, src => do
    match ← src.next with
    | none => pure []
    | some (v, src') => do
      let t ← E.getattr v "_field_type".toList
      let r ← keepFields E marker n src'
      pure (if E.same t marker then v :: r else r)

/-- `fields(class_or_instance)`, Lib/dataclasses.py:1465-1480: `getattr(x, '__dataclass_fields__')`, whose
`AttributeError` (or subclass) becomes the `TypeError`; then `fields.values()` iterated by the generator, its first
iterator made when the generator expression is (`valuesSrc`), and `tuple()` running it. `marker` is `_FIELD`. -/
def dcFields (E : DcEnv σ O) (marker x : O) : PyS σ (List O) := do
  let d ← tryCatch (E.getattr x "__dataclass_fields__".toList) fun e =>
    if E.catches e "AttributeError" then throw (.typeError "must be called with a dataclass type or instance")
    else throw e
  let src ← valuesSrc E d
  keepFields E marker src.fuel src

/-- `_is_dataclass_instance(obj)`, Lib/dataclasses.py:1483-1485: `hasattr(type(obj), '__dataclass_fields__')`. -/
def isDataclassInstance (E : DcEnv σ O) (obj : O) : PyS σ Bool :=
  hasattrS E.toEnv (E.getattr (E.typeOf obj) "__dataclass_fields__".toList)

/-- `is_dataclass(obj)`, Lib/dataclasses.py:1488-1492. -/
def isDataclass (E : DcEnv σ O) (obj : O) : PyS σ Bool := do
  let t ← E.isType obj
  let cls := if t then obj else E.typeOf obj
  hasattrS E.toEnv (E.getattr cls "__dataclass_fields__".toList)

/-! ### `_dataclass_getstate`, `_dataclass_setstate`, Lib/dataclasses.py:1258-1265 -/

/-- `[getattr(self, f.name) for f in ...]`. -/
def getstateItems (E : DcEnv σ O) (self : O) : List O → PyS σ (List O)
  | [] => pure []
  | f :: rest => do
    let n ← E.getattr f "name".toList
    let v ← E.getattrO self n
    let r ← getstateItems E self rest
    pure (v :: r)

/-- `_dataclass_getstate(self)`, Lib/dataclasses.py:1258-1259. -/
def dataclassGetstate (E : DcEnv σ O) (marker self : O) : PyS σ (List O) := do
  let fs ← dcFields E marker self
  getstateItems E self fs

/-- The loop over `zip(fields(self), state)`: `zip` takes the next field first and stops when there is none, without
touching the state's iterator (`zip_next`, Python/bltinmodule.c:3283-3292); then the next item of the state, then `field.name`,
then `object.__setattr__`. -/
def setstateLoop (E : DcEnv σ O) (self it : O) : List O → PyS σ Unit
  | [] => pure ()
  | f :: rest => do
    match ← E.next it with
    | none => pure ()
    | some v => do
      let n ← E.getattr f "name".toList
      E.objSetattr self n v
      setstateLoop E self it rest

/-- `_dataclass_setstate(self, state)`, Lib/dataclasses.py:1262-1265: `fields(self)`, then `iter(state)` when `zip` is
made, then the loop. -/
def dataclassSetstate (E : DcEnv σ O) (marker self state : O) : PyS σ Unit := do
  let fs ← dcFields E marker self
  let it ← E.iter state
  setstateLoop E self it fs

/-! ### `_get_slots`, Lib/dataclasses.py:1268-1288 -/

/-- `getattr(cls, name, -1) != 0`: the default `-1` is not `0`; an exact `int` is compared; anything else runs `!=`
and its truth. -/
def offsetNonZero (E : DcEnv σ O) (r : Option O) : PyS σ Bool :=
  match r with
  | none => pure true
  | some o =>
    match E.asInt o with
    | some n => pure (n != 0)
    | none => E.neZero o

/-- `_get_slots(cls)`, Lib/dataclasses.py:1268-1288, a generator run to its end (as `_add_slots` consumes it): what it
yields. `cls.__dict__.get('__slots__')` is the lookup of `__dict__`, of its `get`, and the call. -/
def getSlots (E : DcEnv σ O) (cls : O) : PyS σ (List O) := do
  let d ← E.getattr cls "__dict__".toList
  let g ← E.getattr d "get".toList
  let sl ← E.call g [E.ofStr "__slots__".toList]
  if E.isNone sl then
    let w ← dcGetattrDflt E cls "__weakrefoffset__".toList
    let bw ← offsetNonZero E w
    let dd ← dcGetattrDflt E cls "__dictoffset__".toList
    let bd ← offsetNonZero E dd
    pure ((if bw then [E.ofStr "__weakref__".toList] else []) ++ (if bd then [E.ofStr "__dict__".toList] else []))
  else if ← E.isStrInst sl then pure [sl]
  else if !(← hasattrS E.toEnv (E.getattr sl "__next__".toList)) then E.iterAll sl
  else do
    let n ← E.getattr cls "__name__".toList
    let s ← fmtS E n
    throw (.typeError (String.ofList ("Slots of '".toList ++ s ++ "' cannot be determined".toList)))

end PyLean.CoreLibs.EnumDC
