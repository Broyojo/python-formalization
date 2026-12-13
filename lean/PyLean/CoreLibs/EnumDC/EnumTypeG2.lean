import PyLean.CoreLibs.EnumDC.EnumG2

/-!
The small methods of `EnumType`, Lib/enum.py (CPython 3.15.2): `__repr__`, `__dir__`, `__members__`,
`__signature__`, `_check_for_existing_members_`, `_get_mixins_`, `_find_data_repr_`, `_find_data_type_`, `_find_new_`.

Classes are known by identity: a type `C` with decidable equality, `is` being `=`. Scope, stated once: a metaclass that
overrides `__eq__`, `__hash__`, `__repr__`, `__bool__`/`__len__` (so that a class is false), `__mro__`, `__name__` or
`__instancecheck__`/`__subclasscheck__` is out of scope, and so is a subclass of `EnumType` that overrides the
`_find_*_` class methods these call through `mcls`. What enum.py reads of a class without running Python code
(`base.__mro__`, `base is object`, `isinstance(base, EnumType)`, `'x' in base.__dict__`, an enum class's own
`_member_names_`, `_member_type_`, `_value_repr_`) is a field of `CG`; Python code it runs is a callback in `PyS`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ C O : Type} [DecidableEq C]

/-- What enum.py reads of a class graph. -/
structure CG (C O : Type) where
  /-- `base.__mro__`. -/
  mro : C → List C
  /-- `base is object`. -/
  isObject : C → Bool
  /-- `isinstance(base, EnumType)`. -/
  isEnum : C → Bool
  /-- `bool(base._member_names_)`, for an enum class (a list). -/
  hasMembers : C → Bool
  /-- `base._member_type_`, for an enum class. -/
  memberType : C → C
  /-- `base._value_repr_`, for an enum class. -/
  valueRepr : C → O
  /-- `name in base.__dict__`. -/
  inDict : C → List Char → Bool

/-- The names enum.py looks up in a class `__dict__`. -/
def kNew : List Char := "__new__".toList
def kDcFields : List Char := "__dataclass_fields__".toList
def kDcParams : List Char := "__dataclass_params__".toList
def kRepr : List Char := "__repr__".toList
def kNewMember : List Char := "__new_member__".toList

/-! ### `EnumType.__repr__`, Lib/enum.py:828-832 -/

/-- `EnumType.__repr__(cls)`: `flagDefined` is `Flag is not None` (false only while enum.py itself runs, before
`Flag` exists), `isFlag` is `issubclass(cls, Flag)`, `name` is `cls.__name__`; `%r` of that `str` is `strRepr`. -/
def enumTypeRepr (flagDefined isFlag : Bool) (name : List Char) : List Char :=
  if flagDefined && isFlag then "<flag ".toList ++ strRepr name ++ ">".toList
  else "<enum ".toList ++ strRepr name ++ ">".toList

/-! ### `EnumType.__dir__`, Lib/enum.py:778-798 -/

/-- The ten names every enum class lists, :783-787. -/
def typeDirBase : List (List Char) :=
  ["__class__".toList, "__contains__".toList, "__doc__".toList, "__getitem__".toList, "__iter__".toList,
   "__len__".toList, "__members__".toList, "__module__".toList, "__name__".toList, "__qualname__".toList]

/-- What `EnumType.__dir__` reads of the class, in source order. Each attribute of `cls` is looked up through the
metaclass (`type_getattro`), which runs a descriptor's `__get__`: Python code that may raise, so each lookup is a
callback in `PyS`. Scope: `issubclass(cls, Flag)` is a fact of the class graph (no `__subclasscheck__` override);
`_member_map_` is a dict with `str` keys and `_member_names_` a list of `str` (as `EnumType.__new__` leaves them;
rebinding them to other types, which makes `[...] + members` or `sorted` raise, is out of scope), and `dir()` of the
member type gives `str`s. -/
structure TypeDirView (σ O : Type) where
  /-- `issubclass(cls, Flag)` (:779). -/
  isFlag : Bool
  /-- `list(cls._member_map_.keys())`, aliases included (:780): the lookup, `.keys()` and `list`. -/
  memberMapKeys : PyS σ (List (List Char))
  /-- `cls._member_names_` (:782). -/
  memberNames : PyS σ (List (List Char))
  /-- `cls._new_member_` (:790). -/
  newMember : PyS σ O
  /-- `o is object.__new__` (:790): `object.__new__` is one object, the `tp_new` wrapper stored in `object`'s dict. -/
  isObjectNew : O → Bool
  /-- `cls.__init_subclass__` (:792). -/
  initSubclass : PyS σ O
  /-- `cls._member_type_` (:794). -/
  memberType : PyS σ O
  /-- `o is object` (:794). -/
  isObject : O → Bool
  /-- `dir(o)` (:798), Python code (the type's `__dir__`): its names. -/
  dir : O → PyS σ (List (List Char))

/-- `members`, :779-782: the keys of `_member_map_` for a `Flag`, `_member_names_` otherwise. -/
def typeDirMembers (v : TypeDirView σ O) : PyS σ (List (List Char)) :=
  if v.isFlag then v.memberMapKeys else v.memberNames

/-- `EnumType.__dir__(cls)`, Lib/enum.py:778-798, every lookup in source order. The test of :792,
`cls.__init_subclass__ is not object.__init_subclass__`, evaluates `cls.__init_subclass__` first (its exception goes
out), then `object.__init_subclass__`: a class method found on `object` as a `classmethod_descriptor`
(Objects/typeobject.c `object_methods`, `METH_CLASS`), which each access binds anew (`classmethod_get`,
Objects/descrobject.c), so the right side is a new bound-method object, never the object the left side gave (that one is
still held on the stack); once the lookup succeeds `'__init_subclass__'` is always added. -/
def enumTypeDir (v : TypeDirView σ O) : PyS σ (List (List Char)) := do
  let members ← typeDirMembers v
  let interesting := (typeDirBase ++ members).foldl setAdd []
  let nm ← v.newMember
  let interesting := if !v.isObjectNew nm then setAdd interesting "__new__".toList else interesting
  let _ ← v.initSubclass
  let interesting := setAdd interesting "__init_subclass__".toList
  let mt ← v.memberType
  if v.isObject mt then pure (sortedSet interesting)
  else do
    let d ← v.dir mt
    pure (sortedSet (d.foldl setAdd [] ++ interesting))

/-! ### `EnumType.__members__`, Lib/enum.py:819-826 -/

/-- A `mappingproxy` object (Objects/descrobject.c `mappingproxyobject`): the mapping object it holds by reference
(`mappingproxy->mapping = Py_NewRef(mapping)`, :1298), not a copy. -/
structure ProxyObj (O : Type) where
  mapping : O

/-- `types.MappingProxyType(m)`, `mappingproxy_new_impl` (Objects/descrobject.c:1286-1301) and
`mappingproxy_check_mapping` (:1263-1275): `isMapping m` is `PyMapping_Check(m) && !PyList_Check(m) &&
!PyTuple_Check(m)`, `tpName m` is `Py_TYPE(m)->tp_name`. -/
def mappingProxyNew (isMapping : O → Bool) (tpName : O → String) (m : O) : PyS σ (ProxyObj O) :=
  if isMapping m then pure ⟨m⟩
  else throw (.typeError ("mappingproxy() argument must be a mapping, not " ++ tpName m))

/-- `EnumType.__members__(cls)`, Lib/enum.py:819-826: `MappingProxyType(cls._member_map_)`. `memberMap` is the lookup
of `cls._member_map_` through the metaclass (a descriptor's `__get__` may raise); the proxy wraps the very object it
gives. Scope: enum.py's global `MappingProxyType` is `types.MappingProxyType` (rebinding it is out of scope). -/
def enumMembers (memberMap : PyS σ O) (isMapping : O → Bool) (tpName : O → String) : PyS σ (ProxyObj O) := do
  let m ← memberMap
  mappingProxyNew isMapping tpName m

/-- `proxy[k]`, `mappingproxy_getitem` (Objects/descrobject.c:1051-1056): `PyObject_GetItem(pp->mapping, key)` on the
wrapped object, run in the state of the access, so a change to that object after the proxy was made is seen. -/
def ProxyObj.getItem (getitem : O → O → PyS σ O) (p : ProxyObj O) (k : O) : PyS σ O :=
  getitem p.mapping k

/-- `proxy[k] = v`: `mappingproxy` has no `mp_ass_subscript` (Objects/descrobject.c:1058-1062), so
`PyObject_SetItem` raises (Objects/abstract.c). -/
def ProxyObj.setItem (_p : ProxyObj O) (_k _v : O) : PyS σ Unit :=
  throw (.typeError "'mappingproxy' object does not support item assignment")

/-! ### `EnumType.__signature__`, Lib/enum.py:1118-1129 -/

/-- The kinds of `inspect.Parameter`. -/
inductive ParamKind where
  | positionalOnly | positionalOrKeyword | varPositional | keywordOnly
  deriving DecidableEq, Repr

/-- A default value of a parameter of `__signature__`: none, `None`, or `1`. -/
inductive ParamDefault where
  | empty | none | one
  deriving DecidableEq, Repr

/-- `EnumType.__signature__(cls)`: `hasMembers` is `bool(cls._member_names_)`. The signature of a call that looks a
value up, or of the functional API. -/
def enumSignature (hasMembers : Bool) : List (String × ParamKind × ParamDefault) :=
  if hasMembers then [("values", .varPositional, .empty)]
  else [("new_class_name", .positionalOnly, .empty), ("names", .positionalOrKeyword, .empty),
        ("module", .keywordOnly, .none), ("qualname", .keywordOnly, .none), ("type", .keywordOnly, .none),
        ("start", .keywordOnly, .one), ("boundary", .keywordOnly, .none)]

/-- `str(inspect.Signature(...))` of these parameters (Lib/inspect.py `Signature.__str__`, `Parameter.__str__`): a `/`
after the positional-only ones, a `*` before the first keyword-only one unless a `*args` precedes it. -/
def ParamDefault.text : ParamDefault → String
  | .empty => ""
  | .none => "=None"
  | .one => "=1"

/-! ### `_check_for_existing_members_`, Lib/enum.py:946-955 -/

/-- `"<enum %r> cannot extend %r" % (class_name, base)`: the `repr` of the `str` `class_name`, then `repr(base)`
(Python code, through the metaclass). -/
def cannotExtend (clsRepr : C → PyS σ (List Char)) (className : List Char) (base : C) : PyS σ Unit := do
  let r ← clsRepr base
  throw (.typeError (String.ofList ("<enum ".toList ++ strRepr className ++ "> cannot extend ".toList ++ r)))

/-- The inner loop over `chain.__mro__`, :951-955: `isinstance(base, EnumType) and base._member_names_`. -/
def checkChain (g : CG C O) (clsRepr : C → PyS σ (List Char)) (className : List Char) : List C → PyS σ Unit
  | [] => pure ()
  | base :: rest =>
    if g.isEnum base && g.hasMembers base then cannotExtend clsRepr className base
    else checkChain g clsRepr className rest

/-- `EnumType._check_for_existing_members_(class_name, bases)`, Lib/enum.py:946-955. -/
def checkExisting (g : CG C O) (clsRepr : C → PyS σ (List Char)) (className : List Char) : List C → PyS σ Unit
  | [] => pure ()
  | chain :: rest => do
    checkChain g clsRepr className (g.mro chain)
    checkExisting g clsRepr className rest

/-! ### `_find_data_type_`, Lib/enum.py:998-1023 -/

/-- `s.add(x)` on a set of classes, by identity. -/
def clsAdd (s : List C) (x : C) : List C := if x ∈ s then s else s ++ [x]

/-- The inner loop of :1004-1018 over `chain.__mro__`, with `candidate` and `data_types`; `base_chain` (:1005) is
written and never read. -/
def dtChain (g : CG C O) : Option C → List C → List C → List C
  | _, [], dts => dts
  | cand, base :: rest, dts =>
    if g.isObject base then dtChain g cand rest dts
    else if g.isEnum base then
      if !g.isObject (g.memberType base) then clsAdd dts (g.memberType base)
      else dtChain g cand rest dts
    else if g.inDict base kNew || g.inDict base kDcFields then
      clsAdd dts (cand.getD base)
    else dtChain g (some (cand.getD base)) rest dts

/-- The outer loop, :1003-1018. -/
def dtLoop (g : CG C O) : List C → List C → List C
  | dts, [] => dts
  | dts, chain :: rest => dtLoop g (dtChain g none (g.mro chain) dts) rest

/-- `EnumType._find_data_type_(class_name, bases)`, Lib/enum.py:998-1023. `candidate or base` is `candidate` when it is
a class (a class is true). More than one data type is `TypeError('too many data types for %r: %r' % (class_name,
data_types))`, whose `repr` of the set (`setRepr`, Python code: the set's order and each class's `repr`) runs first;
one is `data_types.pop()`, none is `None`. -/
def findDataType (g : CG C O) (setRepr : List C → PyS σ (List Char)) (className : List Char) (bases : List C) :
    PyS σ (Option C) :=
  match dtLoop g [] bases with
  | [] => pure none
  | [t] => pure (some t)
  | dts => do
    let r ← setRepr dts
    throw (.typeError (String.ofList ("~too many data types for ".toList ++ strRepr className ++ ": ".toList ++ r)))

/-! ### `_get_mixins_`, Lib/enum.py:957-974 -/

/-- `EnumType._get_mixins_(class_name, bases)`, Lib/enum.py:957-974: `objectC` and `enumC` are `object` and `Enum`. -/
def getMixins (g : CG C O) (setRepr : List C → PyS σ (List Char)) (objectC enumC : C) (className : List Char)
    (bases : List C) : PyS σ (C × C) :=
  match bases.getLast? with
  | none => pure (objectC, enumC)
  | some first =>
    if !g.isEnum first then
      throw (.typeError "new enumerations should be created as `EnumName([mixin_type, ...] [data_type,] enum_type)`")
    else do
      let mt ← findDataType g setRepr className bases
      pure (mt.getD objectC, first)

/-! ### `_find_data_repr_`, Lib/enum.py:976-996 -/

/-- What `_find_data_repr_` returns. -/
inductive DataRepr (C O : Type) where
  /-- `base._value_repr_` of the first enum class. -/
  | valueRepr (o : O)
  /-- The function `_dataclass_repr`. -/
  | dataclass
  /-- `base.__dict__['__repr__']` of this class. -/
  | own (base : C)
  | none

/-- The inner loop of :978-995. `dcRepr base` is `base.__dict__['__dataclass_params__'].repr` and its truth (Python
code: an attribute of the params object). -/
def drChain (g : CG C O) (dcRepr : C → PyS σ Bool) : List C → PyS σ (Option (DataRepr C O))
  | [] => pure none
  | base :: rest =>
    if g.isObject base then drChain g dcRepr rest
    else if g.isEnum base then pure (some (.valueRepr (g.valueRepr base)))
    else if g.inDict base kRepr then
      if g.inDict base kDcFields && g.inDict base kDcParams then do
        if ← dcRepr base then pure (some .dataclass) else pure (some (.own base))
      else pure (some (.own base))
    else drChain g dcRepr rest

/-- `EnumType._find_data_repr_(class_name, bases)`, Lib/enum.py:976-996. -/
def findDataRepr (g : CG C O) (dcRepr : C → PyS σ Bool) : List C → PyS σ (DataRepr C O)
  | [] => pure .none
  | chain :: rest => do
    match ← drChain g dcRepr (g.mro chain) with
    | some r => pure r
    | none => findDataRepr g dcRepr rest

/-! ### `_find_new_`, Lib/enum.py:1025-1068 -/

/-- The objects `_find_new_` compares with, and the operations it runs. -/
structure NewEnv (σ O : Type) where
  /-- `a is b`. -/
  same : O → O → Bool
  /-- `None`, `None.__new__`, `object.__new__`, `Enum.__new__`. -/
  noneO : O
  noneNew : O
  objectNew : O
  enumNew : O
  /-- `getattr(possible, method, None)`: the lookup, with `None` for an `AttributeError` (Python code). -/
  getattrD : O → List Char → PyS σ O
  /-- `hash(x)`, which `x in {...}` runs first (an unhashable value raises `TypeError`). -/
  hash : O → PyS σ Int
  /-- `bool(item == x)` for `item` one of `Enum.__new__`, `object.__new__`: `x`'s reflected `__eq__` decides when the
  item's own comparison gives `NotImplemented` (a function or builtin compares by identity). -/
  eqItem : O → O → PyS σ Bool

/-- `target not in {None, None.__new__, object.__new__, Enum.__new__}` (:1049-1054): the set's hash of `target` runs,
then it is found exactly when it is one of the four (they hash and compare by identity; a `target` whose `__eq__`
claims equality with one of them and whose hash equals its hash is out of scope). -/
def notInSpecial (ne : NewEnv σ O) (t : O) : PyS σ Bool := do
  let _ ← ne.hash t
  pure !(ne.same t ne.noneO || ne.same t ne.noneNew || ne.same t ne.objectNew || ne.same t ne.enumNew)

/-- `x in (Enum.__new__, object.__new__)` (:1063): `PyObject_RichCompareBool(item, x, Py_EQ)` for each item in order,
identity first. -/
def inNewTuple (ne : NewEnv σ O) (x : O) : PyS σ Bool := do
  if ne.same ne.enumNew x then return true
  if ← ne.eqItem ne.enumNew x then return true
  if ne.same ne.objectNew x then return true
  ne.eqItem ne.objectNew x

/-- The inner loop of :1046-1056 over `(member_type, first_enum)`: the first target not in the set. -/
def newSearch (ne : NewEnv σ O) (method : List Char) : List O → PyS σ (Option O)
  | [] => pure none
  | possible :: rest => do
    let t ← ne.getattrD possible method
    if ← notInSpecial ne t then pure (some t) else newSearch ne method rest

/-- The body of `_find_new_` after :1037, with `isNoneNew` the test `__new__ is None`. -/
def findNewCore (ne : NewEnv σ O) (isNoneNew : Bool) (classNew : Option O) (memberType : O) (firstEnum : Option O) :
    PyS σ (O × Bool × Bool) := do
  let saveNew := firstEnum.isSome && !isNoneNew
  let fe := firstEnum.getD ne.noneO
  let new ← if isNoneNew then do
      match ← newSearch ne kNewMember [memberType, fe] with
      | some t => pure t
      | none =>
        match ← newSearch ne kNew [memberType, fe] with
        | some t => pure t
        | none => pure ne.objectNew
    else pure (classNew.getD ne.noneO)
  let useArgs ← if firstEnum.isNone then pure false else do
      let i ← inNewTuple ne new
      pure !i
  pure (new, saveNew, useArgs)

/-- `EnumType._find_new_(classdict, member_type, first_enum)`, Lib/enum.py:1025-1068. `classNew` is
`classdict.get('__new__', None)` (an `EnumDict` lookup, no Python code; `none` for a missing key), and `__new__ is None`
(:1041, :1043) is decided once; `firstEnum` is `none` for `None`. Returns `(__new__, save_new, use_args)`. -/
def findNew (ne : NewEnv σ O) (classNew : Option O) (memberType : O) (firstEnum : Option O) :
    PyS σ (O × Bool × Bool) :=
  findNewCore ne (match classNew with
    | none => true
    | some n => ne.same n ne.noneO) classNew memberType firstEnum

end PyLean.CoreLibs.EnumDC

namespace PyLean.CoreLibs.EnumDC

/-- One parameter as `str(Parameter)` writes it (Lib/inspect.py `Parameter.__str__`): `*name` for `*args`, otherwise the
name and its default. -/
def paramText (p : String × ParamKind × ParamDefault) : String :=
  if p.2.1 = .varPositional then "*" ++ p.1 else p.1 ++ p.2.2.text

/-- `str(Signature(params))` (Lib/inspect.py `Signature.__str__`), for parameters in a valid order: a `/` after the last
positional-only one, a `*` before the first keyword-only one when no `*args` came before it. -/
def sigGo : Bool → Bool → List (String × ParamKind × ParamDefault) → List String
  | posOnly, _, [] => if posOnly then ["/"] else []
  | posOnly, star, p :: ps =>
    let slash := if posOnly && p.2.1 ≠ .positionalOnly then ["/"] else []
    let kw := if p.2.1 = .keywordOnly && !star then ["*"] else []
    slash ++ kw ++ paramText p :: sigGo (p.2.1 = .positionalOnly) (star || p.2.1 = .varPositional || p.2.1 = .keywordOnly) ps

def sigText (ps : List (String × ParamKind × ParamDefault)) : String :=
  "(" ++ ", ".intercalate (sigGo false false ps) ++ ")"

end PyLean.CoreLibs.EnumDC
