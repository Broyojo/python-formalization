import PyLean.CoreLibs.EnumDC.EnumTypeG2

/-!
Group 3 of Lib/enum.py (CPython 3.15.2): `EnumType.__prepare__`, `global_enum`, `EnumType._convert_`, `_old_convert_`.

Classes are known by identity (`C`, `is` being `=`), and the scope of `EnumTypeG2.lean` applies: a metaclass that
overrides `__eq__`, `__hash__`, `__repr__`, `__mro__` or `__instancecheck__`/`__subclasscheck__` is out of scope, and so
is a subclass of `EnumType` that overrides `_check_for_existing_members_` or `_get_mixins_` (both are looked up through
`metacls`). The class name `cls` is a `str` (what a `class` statement passes). Python code is a callback in `PyS`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ C O : Type} [DecidableEq C]

/-! ### `EnumType.__prepare__`, Lib/enum.py:468-479 -/

/-- `d[k] = v` on the items of a dict with `str` keys, in insertion order: an existing key keeps its place. -/
def nsStore (l : List (Name × O)) (k : Name) (v : O) : List (Name × O) :=
  if l.any (fun p => p.1 == k) then l.map (fun p => if p.1 == k then (k, v) else p) else l ++ [(k, v)]

/-- An `EnumDict` over objects of any type `O`: the dict items, and the attributes `EnumDict.__init__` sets
(Lib/enum.py:335-341) plus `_generate_next_value`, which only `__setitem__` sets (:373-374); `gen = none` is that
attribute never set (reading it is then an `AttributeError`). -/
structure EnumDictO (O : Type) where
  items : List (Name × O)
  memberNames : List Name
  lastValues : List O
  ignore : List Name
  autoCalled : Bool
  clsName : Option Name
  gen : Option O

/-- `EnumDict(cls_name)`, Lib/enum.py:335-341: `super().__init__()` (empty), `_member_names = {}`, `_last_values = []`,
`_ignore = []`, `_auto_called = False`, `_cls_name = cls_name`. -/
def EnumDictO.init (cls : Name) : EnumDictO O :=
  { items := [], memberNames := [], lastValues := [], ignore := [], autoCalled := false, clsName := some cls,
    gen := none }

/-- The key `__prepare__` stores. -/
def gnvKey : Name := "_generate_next_value_".toList

/-- `self['_generate_next_value_'] = value`, `EnumDict.__setitem__` (Lib/enum.py:343-443) for this key, its tests in
order: `_is_private(self._cls_name, key)` (:352) stores without further ado; `_is_sunder(key)` (:355) with the
reserved-name test (:356-368); then `key == '_generate_next_value_'` (:369): `_auto_called` refuses (:371-372),
otherwise `_gnv = value.__func__ if isinstance(value, staticmethod) else value` (:373) is set as the attribute
`_generate_next_value` (:374), and `super().__setitem__(key, value)` (:443) stores `value` itself. `asSM v` is
`v.__func__` when `isinstance(v, staticmethod)` (a C member of `staticmethod`; a subclass overriding `__func__` is out of
scope). The branches for other keys (`_ignore_`, dunders, members) are those of `EnumDict.set` (EnumClass.lean); for
this key they are not reached (`modelFuel` marks them; `prepareSetGnv_route` proves it). -/
def EnumDictO.setGnv (asSM : O → Option O) (d : EnumDictO O) (value : O) : Py (EnumDictO O) :=
  let key := gnvKey
  if (match d.clsName with | some c => isPrivate c key | none => false) then
    .ok { d with items := nsStore d.items key value }
  else if isSunder key then
    if sunderReserved key then .error (.valueError "~_sunder_ names, such as %r, are reserved for future Enum use")
    else if key == gnvKey then
      if d.autoCalled then .error (.typeError "_generate_next_value_ must be defined before members")
      else .ok { d with gen := some ((asSM value).getD value), items := nsStore d.items key value }
    else .error .modelFuel
  else .error .modelFuel

/-- What `__prepare__` runs besides the class graph. -/
structure PrepEnv (σ C O : Type) where
  /-- `getattr(c, name)` on a class: the metaclass's attribute lookup (`type_getattro`, whose descriptor `__get__` is
  Python code, or a metaclass `__getattribute__`/`__getattr__`); a missing name is an `AttributeError`. -/
  getattrC : C → Name → PyS σ O
  /-- The object `None`. -/
  noneO : O
  /-- `first_enum is None`: only the global `Enum`, while enum.py defines `Enum` itself, is `None`. -/
  isNoneC : C → Bool
  /-- `v.__func__` when `isinstance(v, staticmethod)`. -/
  asSM : O → Option O
  /-- The bases of each exception class, for the `AttributeError` test of `getattr` with a default. -/
  excParent : String → List String

/-- `getattr(c, name, None)`, `builtin_getattr` (Python/bltinmodule.c) through `PyObject_GetOptionalAttr`
(Objects/object.c): an `AttributeError` (or subclass), whether the lookup's own or one a descriptor raised, gives the
default; any other exception goes out. -/
def getattrDefault (P : PrepEnv σ C O) (c : C) (name : Name) : PyS σ O := fun s =>
  match P.getattrC c name s with
  | .ok v s1 => .ok v s1
  | .error e s1 => if excIs P.excParent e "AttributeError" then .ok P.noneO s1 else .error e s1

/-- `EnumType.__prepare__(metacls, cls, bases, **kwds)`, Lib/enum.py:468-479: `_check_for_existing_members_(cls,
bases)` (:470), `EnumDict(cls)` (:472), `_get_mixins_(cls, bases)` (:474, `objectC`/`enumC` are `object`/`Enum`), and
when `first_enum is not None` (:475) `enum_dict['_generate_next_value_'] = getattr(first_enum,
'_generate_next_value_', None)` (:476-478), the right side first; `**kwds` is not read. -/
def enumPrepareG (g : CG C O) (clsRepr : C → PyS σ (List Char)) (setRepr : List C → PyS σ (List Char))
    (objectC enumC : C) (P : PrepEnv σ C O) (cls : Name) (bases : List C) : PyS σ (EnumDictO O) := do
  checkExisting g clsRepr cls bases
  let d : EnumDictO O := EnumDictO.init cls
  let (_, first) ← getMixins g setRepr objectC enumC cls bases
  if P.isNoneC first then pure d
  else do
    let v ← getattrDefault P first gnvKey
    liftPy (d.setGnv P.asSM v)

/-! ### Namespaces, `sys.modules` and `dict.update` -/

/-- What `global_enum`, `_convert_` and `_old_convert_` read and run. `C` are classes (by identity), `O` objects, `M`
the objects stored in `sys.modules`, `D` dicts whose items live in the state. Scope: `sys.modules` (enum.py's own `sys`)
is a dict; a module's `__dict__` and a class's namespace are dicts with `str` keys (a non-`str` key is out of scope);
`dict.update`'s `keys()` gives `str`s. A comparison (`==`, `<`) of two values is a function of its operands: one that
changes the state is out of scope (`eqB` and `ltB` are not in `PyS`). -/
structure ConvEnv (σ C O M D : Type) where
  /-- `cls.__mro__` (`tp_mro`) in a state: `issubclass(cls, X)` for a class `cls` is `X in cls.__mro__`
  (`PyType_IsSubtype`; `Flag` and `ReprEnum` have the metaclass `EnumType`, which keeps `type.__subclasscheck__`). -/
  mro : σ → C → List C
  /-- `Flag` and `ReprEnum`. -/
  flagC : C
  reprEnumC : C
  /-- The module functions `global_flag_repr`, `global_enum_repr`, `global_str`, and `KEEP`. -/
  gFlagRepr : O
  gEnumRepr : O
  gStr : O
  keepO : O
  /-- A class as an object. -/
  ofC : C → O
  /-- `cls.name`: the metaclass's attribute lookup, Python code. -/
  getattrC : C → Name → PyS σ O
  /-- `cls.name = v`: the metaclass's `__setattr__` (`EnumType.__setattr__`, Lib/enum.py:840-851, for an enum class),
  Python code. -/
  setattrC : C → Name → O → PyS σ Unit
  /-- The text of an exact `str`. -/
  asStr : O → Option Name
  /-- The `str` object with this text. -/
  ofStr : Name → O
  /-- The entries of `sys.modules` in a state, by name. -/
  modules : σ → List (Name × M)
  /-- `sys.modules[k]` for a key that is not an exact `str`: its `__hash__` and `__eq__` are Python code. -/
  lookupOther : O → PyS σ M
  /-- `m.__dict__` of an object in `sys.modules`. -/
  dictOf : M → PyS σ D
  /-- `source.__dict__` (Lib/enum.py:920, :2181) and the dict its `items()` iterates. -/
  dictAttr : O → PyS σ D
  /-- The items of a dict in a state, in insertion order, and the state with them replaced. -/
  nsGet : σ → D → List (Name × O)
  nsSet : D → List (Name × O) → σ → σ
  /-- For `dict.update(arg)` (`dict_update_arg`, Objects/dictobject.c:3991-4005): `PyAnyDict_CheckExact(arg)` gives
  the dict; `PyObject_HasAttrWithError(arg, 'keys')`; `PyMapping_Keys(arg)` (Objects/abstract.c:2459-2469, `arg.keys()`
  collected in a list); `PyObject_GetItem(arg, key)`; `dict_merge_from_seq2` for an `arg` without `keys`. -/
  asDict : O → Option D
  hasKeys : O → PyS σ Bool
  keysList : O → PyS σ (List Name)
  getitem : O → Name → PyS σ O
  mergeSeq2 : D → O → PyS σ Unit
  /-- `bool(o)` and `f(*args)`. -/
  truth : O → PyS σ Bool
  call : O → List O → PyS σ O
  /-- `PyObject_RichCompareBool(a, b, Py_EQ)` (the identity shortcut included) and `bool(a < b)`. -/
  eqB : O → O → Py Bool
  ltB : O → O → Py Bool
  /-- `type(name, (object, ), body)` (Lib/enum.py:938). -/
  mkType : Name → List (Name × O) → PyS σ C
  /-- `_simple_enum(etype=cls, boundary=b)(tmp_cls)` (Lib/enum.py:939): the decorator factory runs no code before it
  returns `convert_class` (:1756-1949), whose call is this callback. -/
  simpleEnum : C → O → C → PyS σ C
  /-- `etype(name, members, module=module, boundary=b)` (Lib/enum.py:2197), `members` a list of 2-tuples. -/
  callFunctional : O → Name → List (Name × O) → O → O → PyS σ O
  /-- The bases of each exception class, for `except TypeError`. -/
  excParent : String → List String

variable {M D : Type}

/-- `d[k] = v` on a dict of the state. -/
def storeIn (X : ConvEnv σ C O M D) (d : D) (k : Name) (v : O) : PyS σ Unit :=
  modify fun s => X.nsSet d (nsStore (X.nsGet s d) k v) s

/-- `sys.modules[key]`, `dict_subscript` (Objects/dictobject.c): an exact `str` key is found by its text, a missing one
is `KeyError(key)`, whose `str` is the key's `repr`; any other key is `lookupOther`. -/
def sysModulesGet (X : ConvEnv σ C O M D) (key : O) : PyS σ M := do
  match X.asStr key with
  | some n =>
    let s ← get
    match (X.modules s).lookup n with
    | some m => pure m
    | none => throw (.keyError (String.ofList (strRepr n)))
  | none => X.lookupOther key

/-- The loop of `dict_merge`'s generic path (Objects/dictobject.c:4297-4341) over the collected keys: `arg[key]`, then
the store, the first exception going out with the items stored so far kept. -/
def updLoop (X : ConvEnv σ C O M D) (d : D) (arg : O) : List Name → PyS σ Unit
  | [] => pure ()
  | k :: ks => do
    let v ← X.getitem arg k
    storeIn X d k v
    updLoop X d arg ks

/-- `d.update(arg)`, `dict_update_arg` (Objects/dictobject.c:3991-4005): an exact dict is merged item by item in its
order (`dict_dict_merge`, :4170, override); otherwise `keys` is looked for, and with it `dict_merge` (:4278-4352) collects
`PyMapping_Keys(arg)` and stores `arg[key]` for each; without it `dict_merge_from_seq2`. -/
def dictUpdate (X : ConvEnv σ C O M D) (d : D) (arg : O) : PyS σ Unit :=
  match X.asDict arg with
  | some src => modify fun s => X.nsSet d ((X.nsGet s src).foldl (fun acc p => nsStore acc p.1 p.2) (X.nsGet s d)) s
  | none => do
    let hk ← X.hasKeys arg
    if hk then do
      let ks ← X.keysList arg
      updLoop X d arg ks
    else X.mergeSeq2 d arg

/-- `sys.modules[cls.__module__].__dict__.update(cls.__members__)` (Lib/enum.py:1753, :943), in Python's order of
evaluation: `cls.__module__`, the subscript, `.__dict__`, then the argument `cls.__members__`, then the call. -/
def exportMembers (X : ConvEnv σ C O M D) (cls : C) : PyS σ Unit := do
  let mo ← X.getattrC cls "__module__".toList
  let m ← sysModulesGet X mo
  let d ← X.dictOf m
  let mem ← X.getattrC cls "__members__".toList
  dictUpdate X d mem

/-! ### `global_enum`, Lib/enum.py:1741-1754 -/

/-- `not issubclass(cls, ReprEnum) or update_str` (Lib/enum.py:1751) for the `__mro__` `mro`: `not` of a class that is
not a `ReprEnum` is `True` and short-circuits; otherwise `update_str` is tested (`none` is the default `False`, whose
test runs no code). -/
def strTest (X : ConvEnv σ C O M D) (mro : List C) (updateStr : Option O) : PyS σ Bool :=
  if X.reprEnumC ∉ mro then pure true
  else match updateStr with
    | none => pure false
    | some o => X.truth o

/-- `if ...: cls.__str__ = global_str` (Lib/enum.py:1751-1752). -/
def strAssign (X : ConvEnv σ C O M D) (cls : C) (doStr : Bool) : PyS σ Unit :=
  if doStr then X.setattrC cls "__str__".toList X.gStr else pure ()

/-- `global_enum(cls, update_str=False)`, Lib/enum.py:1741-1754, for a class `cls` (a non-class, for which
`issubclass` raises `TypeError`, is out of scope): `issubclass(cls, Flag)` (:1747)
chooses `global_flag_repr` or `global_enum_repr` for `cls.__repr__` (:1748, :1750); `not issubclass(cls, ReprEnum) or
update_str` (:1751), with the `__mro__` as the assignment left it, short-circuits on a class that is not a `ReprEnum`
and otherwise tests `update_str` (`none` is the default `False`, which runs no code); then `cls.__str__ = global_str`
(:1752); then the export of :1753; the result is `cls` (:1754). -/
def globalEnum (X : ConvEnv σ C O M D) (cls : C) (updateStr : Option O) : PyS σ C := do
  let s0 ← get
  X.setattrC cls "__repr__".toList (if X.flagC ∈ X.mro s0 cls then X.gFlagRepr else X.gEnumRepr)
  let s1 ← get
  let doStr ← strTest X (X.mro s1 cls) updateStr
  strAssign X cls doStr
  exportMembers X cls
  pure cls

/-! ### `EnumType._convert_`, Lib/enum.py:909-945, and `_old_convert_`, Lib/enum.py:2170-2198 -/

/-- `RuntimeError` of `dictiter_iternextitem` (Objects/dictobject.c:5927-5932). -/
def sizeChanged : PyExc := .named "RuntimeError" "dictionary changed size during iteration"

/-- The comprehension `[(name, value) for name, value in source.items() if filter(name)]` (Lib/enum.py:926-929,
:2187-2190): each step of the `dict_items` iterator (`dictiter_iternextitem`, Objects/dictobject.c:5917-5990) first
compares the dict's size with the size when iteration began (`RuntimeError` when the filter changed it, also on the
step that would end the loop), then reads the item at the next position as the dict now holds it; the filter is called
with the name and its result tested (`filter(name)`, then its truth), each exception going out. Scope: a filter that
deletes and re-adds names keeping the size (the table's dummy entries) is out of scope. `fuel` is `n0 + 1`. -/
def filterLoop (X : ConvEnv σ C O M D) (d : D) (filt : O) (n0 : Nat) :
    Nat → Nat → List (Name × O) → PyS σ (List (Name × O))
  | 0, _, _ => throw .modelFuel
  | fuel + 1, i, acc => fun s =>
    if (X.nsGet s d).length ≠ n0 then .error sizeChanged s
    else match (X.nsGet s d)[i]? with
      | none => .ok acc s
      | some (k, v) =>
        (do
          let r ← X.call filt [X.ofStr k]
          let b ← X.truth r
          filterLoop X d filt n0 fuel (i + 1) (if b then acc ++ [(k, v)] else acc)) s

def filterMembers (X : ConvEnv σ C O M D) (d : D) (filt : O) : PyS σ (List (Name × O)) := fun s =>
  filterLoop X d filt (X.nsGet s d).length ((X.nsGet s d).length + 1) 0 [] s

/-- `(v1, n1) < (v2, n2)` for the keys `(t[1], t[0])` (Lib/enum.py:932, :2193), as `list.sort` compares tuples
(`unsafe_tuple_compare`, Objects/listobject.c): `PyObject_RichCompareBool(v1, v2, Py_EQ)` first (its exception goes
out); equal values compare the names (`str`s: `n1 == n2` then `n1 < n2`, so equal names give false); otherwise the
values are compared with `<` (`tuple_elem_compare`, a specialised compare that agrees with `bool(v1 < v2)`). -/
def convTupLt (X : ConvEnv σ C O M D) (p q : O × Name) : Py Bool :=
  match X.eqB p.1 q.1 with
  | .error e => .error e
  | .ok true => .ok (strLt p.2 q.2)
  | .ok false => X.ltB p.1 q.1

/-- The `try` of Lib/enum.py:930-935 (:2191-2196): `members.sort(key=lambda t: (t[1], t[0]))` (`listSortKeyImplF`; the
key function builds a tuple and never raises), and on a `TypeError` (or subclass) `members.sort(key=lambda t: t[0])`
on the list as the failed sort left it (names are `str`s, so this sort's comparisons never raise); any other exception
goes out. -/
def sortMembers (X : ConvEnv σ C O M D) (members : List (Name × O)) : Py (List (Name × O)) :=
  match ListSort.listSortKeyImplF (convTupLt X) (fun t u => (.ok (t.2, t.1), u)) members false with
  | (r, none) => .ok r
  | (r, some e) =>
    if excIs X.excParent e "TypeError" then
      match ListSort.listSortKeyImplF (fun a b : Name => .ok (strLt a b)) (fun t u => (.ok t.1, u)) r false with
      | (r2, none) => .ok r2
      | (_, some e2) => .error e2
    else .error e

/-- Lib/enum.py:918-935 (:2179-2196): `module_globals = sys.modules[module].__dict__`; `source` is `source.__dict__`
when `source` is true (`none` is `None`, which runs no code) and `module_globals` otherwise; the filtered members,
sorted. Gives `module_globals` and the members. -/
def convertMembers (X : ConvEnv σ C O M D) (module filt : O) (source : Option O) : PyS σ (D × List (Name × O)) := do
  let m ← sysModulesGet X module
  let mg ← X.dictOf m
  let src ← match source with
    | none => pure mg
    | some o => do
      let b ← X.truth o
      if b then X.dictAttr o else pure mg
  let members ← filterMembers X src filt
  let sorted ← liftPy (sortMembers X members)
  pure (mg, sorted)

/-- `boundary or KEEP` (`none` is `None`). -/
def orKeep (X : ConvEnv σ C O M D) (boundary : Option O) : PyS σ O :=
  match boundary with
  | none => pure X.keepO
  | some b => do
    let t ← X.truth b
    pure (if t then b else X.keepO)

/-- `if as_global:` (Lib/enum.py:940): the default `False` (`none`) runs no code; a given object has its truth tested. -/
def globalTest (X : ConvEnv σ C O M D) (asGlobal : Option O) : PyS σ Bool :=
  match asGlobal with
  | none => pure false
  | some o => X.truth o

/-- `if as_global: global_enum(cls) else: <the export line>` (Lib/enum.py:940-943); `global_enum`'s result is
dropped. -/
def globalOrExport (X : ConvEnv σ C O M D) (c : C) (g : Bool) : PyS σ Unit :=
  if g then do let _ ← globalEnum X c none; pure () else exportMembers X c

/-- `EnumType._convert_(cls, name, module, filter, source=None, *, boundary=None, as_global=False)`, Lib/enum.py:909-945:
the members (:918-935), `body = {t[0]: t[1] for t in members}` (:936) with `body['__module__'] = module` (:937),
`tmp_cls = type(name, (object, ), body)` (:938), `boundary or KEEP` then `_simple_enum(etype=cls, boundary=...)(tmp_cls)`
(:939), then `global_enum(cls)` when `as_global` is true (:940-941, `none` is `False`) and the export of :943 otherwise,
then `module_globals[name] = cls` (:944); the result is the new class (:945). `name` is a `str`. -/
def convertG (X : ConvEnv σ C O M D) (cls : C) (name : Name) (module filt : O) (source boundary asGlobal : Option O) :
    PyS σ C := do
  let (mg, members) ← convertMembers X module filt source
  let body := nsStore (members.foldl (fun acc t => nsStore acc t.1 t.2) []) "__module__".toList module
  let tmp ← X.mkType name body
  let b ← orKeep X boundary
  let c ← X.simpleEnum cls b tmp
  let g ← globalTest X asGlobal
  globalOrExport X c g
  storeIn X mg name (X.ofC c)
  pure c

/-- `_old_convert_(etype, name, module, filter, source=None, *, boundary=None)`, Lib/enum.py:2170-2198: the members
(:2179-2196), then `etype(name, members, module=module, boundary=boundary or KEEP)` (:2197), its arguments evaluated
in order, the result returned (:2198). -/
def oldConvertG (X : ConvEnv σ C O M D) (etype : O) (name : Name) (module filt : O) (source boundary : Option O) :
    PyS σ O := do
  let (_, members) ← convertMembers X module filt source
  let b ← orKeep X boundary
  X.callFunctional etype name members module b

end PyLean.CoreLibs.EnumDC
