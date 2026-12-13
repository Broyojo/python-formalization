import PyLean.CoreLibs.EnumDC.EnumG3
import PyLean.ListSort.Fallible

/-!
`EnumType.__new__(metacls, cls, bases, classdict, *, boundary=None, _simple=False, **kwds)`, Lib/enum.py:481-693
(CPython 3.15.2), phase by phase, each mirrored line by line.

Classes are known by identity (`C`, `is` being `=`), and the scope of `EnumTypeG2.lean` applies: a metaclass that
overrides `__eq__`, `__hash__`, `__repr__`, `__mro__` or `__instancecheck__`/`__subclasscheck__` is out of scope, and so
is a subclass of `EnumType` that overrides `_get_mixins_`, `_find_new_`, `_find_data_repr_` (looked up through
`metacls`) or `__getitem__`/`__iter__` in a way the callbacks below do not describe. Python code is a callback in `PyS`.

Further scope, stated once:
* `cls` is a `str` (what a `class` statement passes), and `classdict` is the `EnumDict` that `__prepare__` made: its
  items (exact `str` keys, so the dict methods `__new__` calls on it, `setdefault`, `pop`, `get`, `items`, run no
  Python code) and its `_member_names` (Lib/enum.py:337). Its member names are never sunder names (`EnumDict.__setitem__`
  refuses those, :354-368, or keeps `_order_`, `_ignore_`, `_generate_next_value_` out of `_member_names`), so the keys
  that :530-548 store never replace a `_proto_member` stored at :527.
* The value of `_ignore_` is the exact list of `str` that `EnumDict.__setitem__` stores there (:375-379); a list item
  that is not a `str` (whose `__hash__`/`__eq__` `pop` would run) is out of scope.
* `_order_` is `None` (or absent), a `str` (a subclass overriding `replace`/`split` is out of scope), or a list or tuple
  of `str` (`orderOf`); any other object is out of scope.
* An `int` value (`isinstance(v, int)`, so `bool` and subclasses) is read as its integer: a subclass that overrides
  `<`, `|`/`__ror__` or `&` is out of scope; a `tuple` (subclasses included) is read as its items (a subclass overriding
  `__len__`/`__getitem__` is out of scope).
* `super().__new__(metacls, cls, bases, classdict, **kwds)` is one callback, `typeNew`, given the exact items of
  `classdict` in order (`type_new`, Objects/typeobject.c, a row of its own: it copies the namespace, then
  `type_new_set_names` calls `__set_name__` on each value that has one, so `_proto_member.__set_name__`, Lib/enum.py:240-325,
  modelled by `EClassG.setName`, runs for each placeholder in namespace order, then `__init_subclass__`).
* The `__notes__` of an exception are not modelled (`PyExc` has none): the `except` of :577-582 deletes them and
  re-raises the same exception, which is therefore the callback's own.
* After `type.__new__`, the new class's `__dict__` (`clsItems`, read by `dict.update` through the mapping proxy's
  `keys()` and `[key]`, :584, no Python code for a class dict with `str` keys), `__mro__` (`mroS`), `_member_map_`
  (`memberMapOf`) and `_member_names_` (`memberNamesOf`) are read from the state; an `__init_subclass__` that
  replaces `_member_map_` or `_member_names_` with something other than a `str`-keyed dict and a list of `str` is
  out of scope. A comparison of two values in `sorted` and `!=` (:666) is a function of its operands (`ltB`, `eqB`).
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ C O : Type} [DecidableEq C]

/-- What a fresh `[]` or `{}` is. -/
inductive Fresh where
  | list
  | dict
  deriving DecidableEq, Repr

/-- `_order_` as `__new__` sees it (`orderOf`). -/
inductive OrderArg where
  /-- `None`, or `_order_` absent (`classdict.pop('_order_', None)`). -/
  | none
  /-- A `str`. -/
  | str (s : List Char)
  /-- A list or tuple of `str`. -/
  | names (l : List Name)

/-- What `EnumType.__new__` reads and runs besides the class graph `g` and the callbacks of `_find_new_` (`ne`). -/
structure TNEnv (σ C O : Type) where
  g : CG C O
  /-- `repr(data_types)` of `_find_data_type_`'s message. -/
  setRepr : List C → PyS σ (List Char)
  /-- `base.__dict__['__dataclass_params__'].repr`, tested, for `_find_data_repr_`. -/
  dcRepr : C → PyS σ Bool
  /-- The callbacks of `_find_new_`; `ne.same` is `is`, `ne.noneO` is `None`. -/
  ne : NewEnv σ O
  /-- `object`, and the module globals `Enum`, `Flag`, `ReprEnum`; `isNoneC` marks a global still `None` (while
  enum.py itself runs). -/
  objectC : C
  enumC : C
  flagC : C
  reprEnumC : C
  isNoneC : C → Bool
  /-- A class as an object (the `None` marker is `None`). -/
  ofC : C → O
  /-- `base.__dict__['__repr__']`, and the function `_dataclass_repr`. -/
  ownRepr : C → O
  dataclassReprO : O
  /-- The objects `True`/`False`, an `int`, a `tuple` built from items. -/
  boolO : Bool → O
  intO : Int → O
  tupleO : List O → O
  /-- `isinstance(v, int)` with its integer; `isinstance(v, tuple)` with its items. -/
  asInt : O → Option Int
  asTuple : O → Option (List O)
  /-- `type(v) is staticmethod`, and `staticmethod(v)` (a new object; it never fails). -/
  isExactSM : O → Bool
  mkSM : O → O
  /-- `bool(o)`: Python code. -/
  truth : O → PyS σ Bool
  /-- A new empty `list` or `dict`. -/
  fresh : Fresh → σ → O × σ
  /-- The items of a list of `str` in a state, and the state with them replaced. -/
  strList : σ → O → List Name
  setStrList : O → List Name → σ → σ
  /-- `_proto_member(value)` (Lib/enum.py:237-238: a new object whose `value` is `value`), `p.value` and
  `p.value = v`. -/
  mkProto : O → σ → O × σ
  protoValue : σ → O → O
  setProtoValue : O → O → σ → σ
  /-- The iteration order of the set `set(member_names) & {'mro', ''}` (:500), given by the `str` hashes. -/
  setOrder : List Name → List Name
  /-- What `_order_` is (scope above). -/
  orderOf : O → OrderArg
  /-- `super().__new__(metacls, cls, bases, classdict, **kwds)`, the namespace's items in order. -/
  typeNew : O → Name → List C → List (Name × O) → List (Name × O) → PyS σ C
  /-- `getattr(o, name)`, `o.name`: Python code; a missing name is an `AttributeError`. -/
  getattrO : O → Name → PyS σ O
  /-- `setattr(c, name, v)`, `c.name = v` (the metaclass's `__setattr__`: `EnumType.__setattr__`, :840-851), and
  `delattr(c, name)` (`EnumType.__delattr__`, :771-776): Python code. -/
  setattrC : C → Name → O → PyS σ Unit
  delattrC : C → Name → PyS σ Unit
  /-- The new class's `__dict__` items, `__mro__`, `_member_map_` and `_member_names_` in a state. -/
  clsItems : σ → C → List (Name × O)
  mroS : σ → C → List C
  memberMapOf : σ → C → List (Name × O)
  memberNamesOf : σ → C → List Name
  /-- `bool(a == b)` (Python's dispatch, the result's truth included; no identity shortcut). -/
  eqS : O → O → PyS σ Bool
  /-- `iter(c)` (the metaclass's `__iter__`) and `next(it)` (`none` at `StopIteration`). -/
  iterC : C → PyS σ O
  nextO : O → PyS σ (Option O)
  /-- `bool(a < b)` and `PyObject_RichCompareBool(a, b, Py_EQ)` (identity shortcut included), for the member values. -/
  ltB : O → O → Py Bool
  eqB : O → O → Py Bool
  /-- `_is_single_bit(v)` (Lib/enum.py:91-98) for a value that is not an `int`: `v == 0`, `v - 1`, `&=`, `== 0`, all
  Python code. -/
  singleBitOther : O → PyS σ Bool
  /-- The bases of each exception class (`except AttributeError` of `getattr` with a default). -/
  excParent : String → List String

variable (X : TNEnv σ C O)

/-! ### Keys -/

def kIgnore : Name := "_ignore_".toList
def kOrder : Name := "_order_".toList
def kNewMember_ : Name := "_new_member_".toList
def kUseArgs : Name := "_use_args_".toList

/-- `'_%s__in_progress' % cls` for a `str` `cls`. -/
def inProgKey (cls : Name) : Name := "_".toList ++ cls ++ "__in_progress".toList

/-- `d.pop(k, None)` on the items of a dict with `str` keys (each key at most once): the item goes. -/
def nsPop (l : List (Name × O)) (k : Name) : List (Name × O) := l.filter (fun p => p.1 != k)

/-! ### :491-494, `_ignore_` -/

/-- `classdict.setdefault('_ignore_', []).append('_ignore_')` (:491): the argument `[]` is built first; `setdefault`
gives the stored list, or stores the new one at the end; `'_ignore_'` is appended to that list. Then `ignore =
classdict['_ignore_']` (:492), the same list, and `classdict.pop(key, None)` for each of its items (:493-494), in
order; nothing changes the list meanwhile. -/
def ignorePhase (items : List (Name × O)) : PyS σ (List (Name × O)) := fun s =>
  let (nl, s1) := X.fresh .list s
  let (items1, lst) := match items.lookup kIgnore with
    | some v => (items, v)
    | none => (items ++ [(kIgnore, nl)], nl)
  let s2 := X.setStrList lst (X.strList s1 lst ++ [kIgnore]) s1
  .ok ((X.strList s2 lst).foldl nsPop items1) s2

/-! ### :497-504, invalid names -/

/-- `', '.join`-free `','.join(l)`. -/
def joinComma : List (List Char) → List Char
  | [] => []
  | [a] => a
  | a :: rest => a ++ [','] ++ joinComma rest

/-- The members named `'mro'` or `''` (:500, `set(member_names) & {'mro', ''}`, the member names being distinct). -/
def invalidOf (names : List Name) : List Name := names.filter (fun n => n == "mro".toList || n == [])

/-- :500-504: a non-empty intersection is `ValueError('invalid enum member name(s) %s' % ','.join(repr(n) for n in
invalid_names))`, the names in the set's order. -/
def invalidPhase (names : List Name) : PyS σ Unit :=
  if (invalidOf names).isEmpty then pure ()
  else throw (.valueError (String.ofList
    ("invalid enum member name(s) ".toList ++ joinComma ((X.setOrder (invalidOf names)).map strRepr))))

/-! ### :507-514, the sunders and the plain dict -/

/-- `_gnv` after :508-510: `classdict.get('_generate_next_value_')`; `None` (absent or the object `None`) stays `None`;
anything whose type is not exactly `staticmethod` is wrapped. -/
def gnvOf (items : List (Name × O)) : Option O :=
  match items.lookup gnvKey with
  | none => none
  | some v => if X.ne.same v X.ne.noneO then none else some (if X.isExactSM v then v else X.mkSM v)

/-- :507-514: `_order_ = classdict.pop('_order_', None)`; `_gnv` (`gnvOf`); `classdict = dict(classdict.items())`, the
same items in order; then `classdict['_generate_next_value_'] = _gnv` when `_gnv is not None` (the key keeps its
place). Gives the items and `_order_`. -/
def sunderPhase (items : List (Name × O)) : List (Name × O) × O :=
  let order := (items.lookup kOrder).getD X.ne.noneO
  let items1 := nsPop items kOrder
  let items2 := match gnvOf X items1 with
    | some v => nsStore items1 gnvKey v
    | none => items1
  (items2, order)

/-! ### :525-527, the `_proto_member` placeholders -/

/-- `for name in member_names: value = classdict[name]; classdict[name] = _proto_member(value)` (:525-527): a missing
name is `KeyError(name)` (its `str` the name's `repr`). Gives the items and the placeholders, by name, in order. -/
def protoLoop : List Name → List (Name × O) → List (Name × O) → PyS σ (List (Name × O) × List (Name × O))
  | [], items, acc => pure (items, acc)
  | n :: rest, items, acc => fun s =>
    match items.lookup n with
    | none => .error (.keyError (String.ofList (strRepr n))) s
    | some v =>
      let (p, s1) := X.mkProto v s
      protoLoop rest (nsStore items n p) (acc ++ [(n, p)]) s1

/-! ### :530-548, house-keeping -/

/-- A new empty `list` or `dict`. -/
def freshS (k : Fresh) : PyS σ O := fun s => let (o, s1) := X.fresh k s; .ok o s1

/-- `getattr(o, name, None)`: an `AttributeError` (or subclass) gives `None`, any other exception goes out. -/
def getattrDflt (o : O) (name : Name) : PyS σ O := fun s =>
  match X.getattrO o name s with
  | .ok v s1 => .ok v s1
  | .error e s1 => if excIs X.excParent e "AttributeError" then .ok X.ne.noneO s1 else .error e s1

/-- `boundary or getattr(first_enum, '_boundary_', None)` (:541-544): `none` is the default `None`, false without code;
a given object has its truth tested and is the result when true. -/
def boundaryOr (boundary : Option O) (first : C) : PyS σ O := do
  let t ← match boundary with
    | none => pure false
    | some b => X.truth b
  if t then pure (boundary.getD X.ne.noneO) else getattrDflt X (X.ofC first) "_boundary_".toList

/-- What `_find_data_repr_` returns, as the object stored. -/
def drObj : DataRepr C O → O
  | .valueRepr o => o
  | .dataclass => X.dataclassReprO
  | .own b => X.ownRepr b
  | .none => X.ne.noneO

/-- :530-548, in order: `_member_names_ = []`, `_member_map_ = {}`, `_value2member_map_ = {}`, `_hashable_values_ = []`,
`_unhashable_values_ = []`, `_unhashable_values_map_ = {}` (each a new object), `_member_type_ = member_type`,
`_value_repr_ = metacls._find_data_repr_(cls, bases)`, `_boundary_` (`boundaryOr`), `_flag_mask_ = 0`,
`_singles_mask_ = 0`, `_all_bits_ = 0`, `_inverted_ = None`. -/
def housePhase (bases : List C) (mt first : C) (boundary : Option O) (items : List (Name × O)) :
    PyS σ (List (Name × O)) := do
  let l1 ← freshS X .list
  let items := nsStore items "_member_names_".toList l1
  let d1 ← freshS X .dict
  let items := nsStore items "_member_map_".toList d1
  let d2 ← freshS X .dict
  let items := nsStore items "_value2member_map_".toList d2
  let l2 ← freshS X .list
  let items := nsStore items "_hashable_values_".toList l2
  let l3 ← freshS X .list
  let items := nsStore items "_unhashable_values_".toList l3
  let d3 ← freshS X .dict
  let items := nsStore items "_unhashable_values_map_".toList d3
  let items := nsStore items "_member_type_".toList (X.ofC mt)
  let dr ← findDataRepr X.g X.dcRepr bases
  let items := nsStore items "_value_repr_".toList (drObj X dr)
  let b ← boundaryOr X boundary first
  let items := nsStore items "_boundary_".toList b
  let items := nsStore items "_flag_mask_".toList (X.intO 0)
  let items := nsStore items "_singles_mask_".toList (X.intO 0)
  let items := nsStore items "_all_bits_".toList (X.intO 0)
  pure (nsStore items "_inverted_".toList X.ne.noneO)

/-! ### :550-571, negative `Flag` values -/

/-- `Flag is not None and bases and issubclass(bases[-1], Flag)` (:550). -/
def invGate (bases : List C) : Bool :=
  !X.isNoneC X.flagC && (match bases.getLast? with
    | none => false
    | some b => decide (X.flagC ∈ X.g.mro b))

/-- What :555-566 does with one value: a negative `int` (or a tuple whose first item is one) is inverted; a
non-negative one is or-ed into `bits`; anything else (`None`, an empty tuple, a tuple not headed by an `int`, another
object) is passed over. -/
inductive InvClass where
  | neg
  | bits (n : Nat)
  | skip

def invClass (v : O) : InvClass :=
  match X.asInt v with
  | some n => if n < 0 then .neg else .bits n.toNat
  | none =>
    if X.ne.same v X.ne.noneO then .skip
    else match X.asTuple v with
      | some (h :: _) => match X.asInt h with
        | some n => if n < 0 then .neg else .bits n.toNat
        | none => .skip
      | _ => .skip

/-- The loop of :553-566 over the placeholders (`p = classdict[n]` is the one stored at :527, scope above), reading
each `p.value` in the state `s`: gives `bits` and `inverted`. -/
def invScan (s : σ) : List O → Nat → List O → Nat × List O
  | [], bits, inv => (bits, inv)
  | p :: rest, bits, inv =>
    match invClass X (X.protoValue s p) with
    | .neg => invScan s rest bits (inv ++ [p])
    | .bits n => invScan s rest (bits ||| n) inv
    | .skip => invScan s rest bits inv

/-- One step of :567-571: `p.value = bits & p.value` for an `int`, otherwise `p.value = (bits & p.value[0], ) +
p.value[1:]` (a new exact tuple). `bits` is non-negative, so `&` is `andMask`. Every `p` here was found a negative
`int` or a tuple headed by one, and nothing changed it since; another value (not reached) is kept. -/
def invNew (bits : Nat) (v : O) : O :=
  match X.asInt v with
  | some n => X.intO (andMask n bits)
  | none => match X.asTuple v with
    | some (h :: t) => match X.asInt h with
      | some n => X.tupleO (X.intO (andMask n bits) :: t)
      | none => v
    | _ => v

def invApply (bits : Nat) : List O → σ → σ
  | [], s => s
  | p :: rest, s => invApply bits rest (X.setProtoValue p (invNew X bits (X.protoValue s p)) s)

/-- :550-571. -/
def invPhase (bases : List C) (protos : List O) : PyS σ Unit :=
  if invGate X bases then
    modify fun s => let r := invScan X s protos 0 []; invApply X r.1 r.2 s
  else pure ()

/-! ### :572-584, `type.__new__` and the namespace update -/

/-- :572-582: `classdict['_%s__in_progress' % cls] = True`, `super().__new__(...)`, `classdict[...] = False`,
`delattr(enum_class, ...)`; an exception goes out (its notes deleted, scope above). Gives the class and the items. -/
def typePhase (metacls : O) (cls : Name) (bases : List C) (items kwds : List (Name × O)) :
    PyS σ (C × List (Name × O)) := do
  let items1 := nsStore items (inProgKey cls) (X.boolO true)
  let c ← X.typeNew metacls cls bases items1 kwds
  let items2 := nsStore items1 (inProgKey cls) (X.boolO false)
  X.delattrC c (inProgKey cls)
  pure (c, items2)

/-- `classdict.update(enum_class.__dict__)` (:584): each item of the class's dict, in order, stored. -/
def updateFrom (items cd : List (Name × O)) : List (Name × O) := cd.foldl (fun acc p => nsStore acc p.1 p.2) items

/-! ### :592-608, `ReprEnum` -/

def hasKey (items : List (Name × O)) (k : Name) : Bool := items.any (fun p => p.1 == k)

def reprEnumMsg : String := "ReprEnum subclasses must be mixed with a data type (i.e. int, str, float, etc.)"

/-- :598-600. -/
def fmtStep (c mt : C) (items : List (Name × O)) : PyS σ (List (Name × O)) :=
  if hasKey items "__format__".toList then pure items
  else do
    let f ← X.getattrO (X.ofC mt) "__format__".toList
    X.setattrC c "__format__".toList f
    let f2 ← X.getattrO (X.ofC c) "__format__".toList
    pure (nsStore items "__format__".toList f2)

/-- :601-608. -/
def strStep (c mt : C) (items : List (Name × O)) : PyS σ (List (Name × O)) :=
  if hasKey items "__str__".toList then pure items
  else do
    let m ← X.getattrO (X.ofC mt) "__str__".toList
    let os ← X.getattrO (X.ofC X.objectC) "__str__".toList
    let m ← if X.ne.same m os then X.getattrO (X.ofC mt) "__repr__".toList else pure m
    X.setattrC c "__str__".toList m
    let m2 ← X.getattrO (X.ofC c) "__str__".toList
    pure (nsStore items "__str__".toList m2)

/-- :592-608: `ReprEnum is not None and ReprEnum in bases` (a tuple of classes: by identity); a mixin-less
`ReprEnum` subclass is the `TypeError`. -/
def reprEnumPhase (c : C) (bases : List C) (mt : C) (items : List (Name × O)) : PyS σ (List (Name × O)) :=
  if !X.isNoneC X.reprEnumC && decide (X.reprEnumC ∈ bases) then
    if X.g.isObject mt then throw (.typeError reprEnumMsg)
    else do
      let items ← fmtStep X c mt items
      strStep X c mt items
  else pure items

/-! ### :609-617, `__repr__` and friends -/

def enumMethodNames : List Name := ["__repr__".toList, "__str__".toList, "__format__".toList, "__reduce_ex__".toList]

/-- `found in (a, b)` (`tuple_contains`, Objects/tupleobject.c:424-432): `PyObject_RichCompareBool(item, found, Py_EQ)`
for each item in order, identity first. -/
def tupIn (found : O) : List O → PyS σ Bool
  | [] => pure false
  | i :: rest => if X.ne.same i found then pure true else do
    if ← X.eqS i found then pure true else tupIn found rest

/-- :609-617: for each name not in `classdict`: `getattr(first_enum, name)`, `getattr(enum_class, name)`,
`getattr(object, name)`, `getattr(member_type, name)` in that order, then `setattr(enum_class, name, enum_method)` when
the found method is in `(data_type_method, object_method)`. `classdict` does not change in this loop. -/
def methodLoop (c first mt : C) (items : List (Name × O)) : List Name → PyS σ Unit
  | [] => pure ()
  | n :: rest => do
    if !hasKey items n then
      let em ← X.getattrO (X.ofC first) n
      let fm ← X.getattrO (X.ofC c) n
      let om ← X.getattrO (X.ofC X.objectC) n
      let dm ← X.getattrO (X.ofC mt) n
      if ← tupIn X fm [dm, om] then X.setattrC c n em
    methodLoop c first mt items rest

/-! ### :620-638, the `Flag` operators and `__new__` -/

def flagOpNames : List Name :=
  ["__or__".toList, "__and__".toList, "__xor__".toList, "__ror__".toList, "__rand__".toList, "__rxor__".toList,
   "__invert__".toList]

/-- `Flag is not None and issubclass(enum_class, Flag)` in a state. -/
def isFlagNow (s : σ) (c : C) : Bool := !X.isNoneC X.flagC && decide (X.flagC ∈ X.mroS s c)

/-- The loop of :621-629. -/
def flagOpsLoop (c : C) : List Name → List (Name × O) → PyS σ (List (Name × O))
  | [], items => pure items
  | n :: rest, items =>
    if hasKey items n then flagOpsLoop c rest items
    else do
      let em ← X.getattrO (X.ofC X.flagC) n
      X.setattrC c n em
      flagOpsLoop c rest (nsStore items n em)

/-- :620-629. -/
def flagOpsPhase (c : C) (items : List (Name × O)) : PyS σ (List (Name × O)) := do
  let s ← get
  if isFlagNow X s c then flagOpsLoop X c flagOpNames items else pure items

/-- :633-638: `enum_class.__new_member__ = __new__` when `save_new`; `enum_class.__new__ = Enum.__new__` (the right
side read first). -/
def newPhase (c : C) (new : O) (saveNew : Bool) : PyS σ Unit :=
  if !X.isNoneC X.enumC then do
    if saveNew then X.setattrC c "__new_member__".toList new
    let en ← X.getattrO (X.ofC X.enumC) "__new__".toList
    X.setattrC c "__new__".toList en
  else pure ()

/-! ### :649-691, the `Flag` structures and `_order_` -/

/-- `_order_` after step 1 (:649-651): `None` stays `None` (`none`), a `str` is `replace(',', ' ').split()`, a list or
tuple of `str` stays itself (its truth and iteration are those of its items). -/
def orderStep1 : OrderArg → Option (List Name)
  | .none => none
  | .str s => some (splitNames s)
  | .names l => some l

/-- `[m._value_ for m in enum_class]` (:665) after `iter(enum_class)`: `next`, then `m._value_`, until the end.
`fuel` bounds the iteration; `modelFuel` is never a Python outcome. -/
def valuesLoop (it : O) : Nat → List O → PyS σ (List O)
  | 0, _ => throw .modelFuel
  | fuel + 1, acc => do
    match ← X.nextO it with
    | none => pure acc
    | some m =>
      let v ← X.getattrO m "_value_".toList
      valuesLoop it fuel (acc ++ [v])

/-- `a != b` for two lists (`list_richcompare`, Objects/listobject.c:3460-3507): different lengths differ; otherwise the
first index whose items are not the same object and not equal (`PyObject_RichCompareBool`, whose exception goes out)
makes them differ. -/
def listNe : List O → List O → Py Bool
  | [], [] => .ok false
  | a :: as, b :: bs =>
    if X.ne.same a b then listNe as bs
    else match X.eqB a b with
      | .error e => .error e
      | .ok true => listNe as bs
      | .ok false => .ok true
  | _, _ => .ok true

def iterFuel : Nat := 2 ^ 64

/-- :665-667: the member values, `sorted(member_list)` (`list(...)` then `list.sort`, whose exception goes out), and
`enum_class._iter_member_ = enum_class._iter_member_by_def_` (right side first) when they differ. -/
def iterPhase (c : C) : PyS σ Unit := do
  let it ← X.iterC c
  let ml ← valuesLoop X it iterFuel []
  match ListSort.listSortImplF X.ltB ml false with
  | (_, some e) => throw e
  | (srt, none) =>
    if ← liftPy (listNe X ml srt) then
      let f ← X.getattrO (X.ofC c) "_iter_member_by_def_".toList
      X.setattrC c "_iter_member_".toList f

/-- `_is_single_bit(v)` (Lib/enum.py:91-98): for an `int`, `False` for `0`, otherwise `v & (v - 1) == 0`, which is
`isSingleBitInt` (a negative `int` has infinitely many bits set); any other value runs Python code. -/
def singleBitO (v : O) : PyS σ Bool :=
  match X.asInt v with
  | some n => pure (isSingleBitInt n)
  | none => X.singleBitOther v

/-- Step 2 (:670-674): `[o for o in _order_ if o not in enum_class._member_map_ or
_is_single_bit(enum_class[o]._value_)]`, `enum_class[o]` being `cls._member_map_[o]` (`EnumType.__getitem__`,
:800-804). -/
def orderStep2 (c : C) : List Name → PyS σ (List Name)
  | [] => pure []
  | o :: rest => do
    let s ← get
    let keep ← match (X.memberMapOf s c).lookup o with
      | none => pure true
      | some m => do
        let v ← X.getattrO m "_value_".toList
        singleBitO X v
    let r ← orderStep2 c rest
    pure (if keep then o :: r else r)

/-- `repr` of a list of `str`. -/
def namesRepr (l : List Name) : List Char :=
  ['['] ++ (match l with
    | [] => []
    | a :: rest => rest.foldl (fun acc n => acc ++ ", ".toList ++ strRepr n) (strRepr a)) ++ [']']

def orderMsg (names order : List Name) : String :=
  String.ofList ("member order does not match _order_:\n  ".toList ++ namesRepr names ++ "\n  ".toList ++
    namesRepr order)

/-- Steps 3 and 4 (:676-691) for a non-empty `_order_`: aliases (names in `_member_map_` but not in `_member_names_`)
go, and what is left must equal `_member_names_`, else `TypeError('member order does not match _order_:\n  %r\n  %r'
% (enum_class._member_names_, _order_))`. -/
def orderStep34 (c : C) (order : List Name) : PyS σ Unit := do
  let s ← get
  let mm := X.memberMapOf s c
  let names := X.memberNamesOf s c
  let order := order.filter (fun o => (mm.lookup o).isNone || ((mm.lookup o).isSome && names.contains o))
  if order != names then throw (.typeError (orderMsg names order)) else pure ()

def flagKeys : List Name :=
  ["_boundary_".toList, "_flag_mask_".toList, "_singles_mask_".toList, "_all_bits_".toList, "_inverted_".toList]

/-- `delattr(enum_class, k)` for each key in order (:658-662). -/
def delAll (c : C) : List Name → PyS σ Unit
  | [] => pure ()
  | k :: rest => do X.delattrC c k; delAll c rest

/-- :649-691: step 1, then the `Flag` structures go when the class is not a `Flag` (or, while `Flag` is `None`, when
it is not `Flag` itself); for a `Flag`, the iteration order (`iterPhase`) and step 2 when `_order_` is non-empty; then
steps 3 and 4 when `_order_` is non-empty. -/
def orderPhase (cls : Name) (c : C) (orderO : O) : PyS σ Unit := do
  let order := orderStep1 (X.orderOf orderO)
  let s ← get
  let order ←
    if (X.isNoneC X.flagC && cls != "Flag".toList) || (!X.isNoneC X.flagC && !decide (X.flagC ∈ X.mroS s c)) then do
      delAll X c flagKeys
      pure order
    else if !X.isNoneC X.flagC && decide (X.flagC ∈ X.mroS s c) then do
      iterPhase X c
      match order with
      | some (o :: os) => do let r ← orderStep2 X c (o :: os); pure (some r)
      | _ => pure order
    else pure order
  match order with
  | some (o :: os) => orderStep34 X c (o :: os)
  | _ => pure ()

/-! ### The whole body -/

/-- `if _simple:` (:487): the default `False` (`none`) runs no code. -/
def simpleTest (simple : Option O) : PyS σ Bool :=
  match simple with
  | none => pure false
  | some o => X.truth o

/-- `EnumType.__new__(metacls, cls, bases, classdict, *, boundary=None, _simple=False, **kwds)`, Lib/enum.py:481-693.
`classdict` is the `EnumDict` (`items` and `memberNames` are read), `boundary` and `_simple` are `none` for their
defaults, `kwds` are passed on. -/
def enumTypeNewG (metacls : O) (cls : Name) (bases : List C) (cd : EnumDictO O) (boundary simple : Option O)
    (kwds : List (Name × O)) : PyS σ C := do
  if ← simpleTest X simple then X.typeNew metacls cls bases cd.items kwds
  else do
    let items1 ← ignorePhase X cd.items
    invalidPhase X cd.memberNames
    let (items2, orderO) := sunderPhase X items1
    let (mt, first) ← getMixins X.g X.setRepr X.objectC X.enumC cls bases
    let (new, saveNew, useArgs) ←
      findNew X.ne (items2.lookup kNew) (X.ofC mt) (if X.isNoneC first then none else some (X.ofC first))
    let items3 := nsStore (nsStore items2 kNewMember_ new) kUseArgs (X.boolO useArgs)
    let (items4, protos) ← protoLoop X cd.memberNames items3 []
    let items5 ← housePhase X bases mt first boundary items4
    invPhase X bases (protos.map Prod.snd)
    let (c, items6) ← typePhase X metacls cls bases items5 kwds
    let s ← get
    let items7 := updateFrom items6 (X.clsItems s c)
    let items8 ← reprEnumPhase X c bases mt items7
    methodLoop X c first mt items8 enumMethodNames
    let _ ← flagOpsPhase X c items8
    newPhase X c new saveNew
    orderPhase X cls c orderO
    pure c

end PyLean.CoreLibs.EnumDC
