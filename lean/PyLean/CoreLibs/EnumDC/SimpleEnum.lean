import PyLean.CoreLibs.EnumDC.EnumTypeNew

/-!
`_simple_enum(etype=Enum, *, boundary=None, use_args=None)`, Lib/enum.py:1756-1949 (CPython 3.15.2), and the decorator
`convert_class(cls)` it returns (:1772-1948), phase by phase, each mirrored line by line.

`convert_class` rebuilds what `EnumType.__new__` (`EnumTypeNew.lean`) and `_proto_member.__set_name__` do, without an
`EnumDict` and without the safety checks: it copies the class's `__dict__` into a `body` (sunders, dunders, private
names and descriptors) and `attrs` (the members), creates the class with `type(cls_name, (etype, ), body,
boundary=boundary, _simple=True)`, then makes each member itself. Where the code is the same as `EnumType.__new__` the
pieces of `EnumTypeNew.lean` are reused (`tupIn` for `found in (a, b)`, `iterPhase` for :1888-1890, `singleBitO` for
`_is_single_bit`, `freshS` for `[]`), and `_is_descriptor` is `isDescriptor` of `EnumMember.lean`.

Scope, stated once (that of `EnumTypeNew.lean` applies; the objects and callbacks of `TNEnv` are reused):
* Classes are known by identity (`C`); a metaclass that overrides `__eq__`, `__hash__`, `__repr__`, `__mro__`,
  `__name__`, `__dict__` or `__subclasscheck__` is out of scope. `cls.__name__` is `nameOf cls` (a `str`), and
  `cls.__dict__` is read from the state (`clsItems`, a class `__dict__` with exact `str` keys, so `get` and `items` run
  no Python code); the loop of :1810-1816 reads the items once, when it starts: an `_is_descriptor` whose lookups
  change `cls.__dict__` (the `RuntimeError` of a dict changed during iteration) is out of scope.
* `attrs` and `body` are local dicts that only this code fills (`type` copies `body`): Lean item lists. The other
  fresh lists and dicts are objects (`fresh`) kept in `body`, so the class holds the same objects; `member_names` is a
  list of `str` (`strList`), `member_map[name] = member` (a `str` key) and `list.append` on an exact list run no Python
  code (`dictSetStr`, `listAppend`). `d.get(k)`, `d[k] = v` and `x in l` hash and compare values, Python code
  (`dictGetV`, `dictSetV`, `listInV`).
* `type(cls_name, (etype, ), body, boundary=boundary, _simple=True)` is one callback, `typeCall`, given the name,
  `etype`, the items of `body` in order and `boundary` (`type_call`, Objects/typeobject.c, calls the winning metaclass's
  `__new__`, for `EnumType` the `_simple` path of :487-488, `type.__new__`, its `__set_name__` and `__init_subclass__`
  calls, then `type.__init__`); it does not change `body`.
* The closure cell `use_args` (`nonlocal`, :1773) is `cell` in the state: one `convert_class` closure is modelled.
* An `int` value (`asInt`, `bool` included) is read as its integer: an `int` subclass that overrides `|`, `__ror__` or
  `bit_length` is out of scope, so `single_bits | value` of two `int`s is the integer `|` and gives an exact `int`;
  for any other operand `|` is Python code (`orOther`), and `2 ** k - 1` for a `k` that is not a non-negative `int`
  (`powOther`). A `tuple` value is read as its items (`asTuple`; a subclass overriding `__iter__`/`__getitem__` is out
  of scope).
* A comparison of two values in `sorted` and `!=` (:1889) is a function of its operands (`ltB`, `eqB`), as in
  `EnumTypeNew.lean`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ C O : Type} [DecidableEq C]

/-- What `convert_class` reads and runs besides `TNEnv`. -/
structure SEnv (σ C O : Type) extends TNEnv σ C O where
  /-- `cls.__name__`. -/
  nameOf : C → Name
  /-- The `str` object with this text. -/
  strO : List Char → O
  /-- `isinstance(value, auto)` (`auto` has the default metaclass). -/
  isAuto : O → Bool
  /-- The class `auto` and the class `_auto_null`, as objects. -/
  autoO : O
  autoNullO : O
  /-- `o.name = v` on an object that is not the class (a member, an `auto`): Python code. -/
  setattrO : O → Name → O → PyS σ Unit
  /-- `f(*args)`: Python code. -/
  callO : O → List O → PyS σ O
  /-- `d.get(k)` (`None` when missing), `d[k] = v`, `x in l`: hash and `==` of the values, Python code. -/
  dictGetV : O → O → PyS σ O
  dictSetV : O → O → O → PyS σ Unit
  listInV : O → O → PyS σ Bool
  /-- `d[name] = v` for an exact `dict` and a `str` key, `l.append(v)` for an exact `list`: no Python code. -/
  dictSetStr : O → Name → O → σ → σ
  listAppend : O → O → σ → σ
  /-- `a | b` when one operand is not an `int`; `2 ** k - 1` when `k` is not a non-negative `int`. -/
  orOther : O → O → PyS σ O
  powOther : O → PyS σ O
  /-- The closure cell `use_args`, and the cell with a new value. -/
  cell : σ → O
  setCell : O → σ → σ
  /-- `type(cls_name, (etype, ), body, boundary=boundary, _simple=True)`. -/
  typeCall : Name → C → List (Name × O) → Option O → PyS σ C

variable (X : SEnv σ C O)

/-- `None`. -/
abbrev SEnv.noneO : O := X.ne.noneO

/-- `a is None`. -/
abbrev SEnv.isNone (a : O) : Bool := X.ne.same a X.ne.noneO

/-- The environment `isDescriptor` (`_is_descriptor`, Lib/enum.py:37-45) runs in: it reads only `getattr` and the
exception classes (`hasattr`); the other fields are never read by it. -/
def SEnv.descEnv : Env σ O :=
  { repr := fun _ => pure [], str := fun _ => pure [], truth := X.truth, call := X.callO, hash := fun _ => pure 0,
    getattr := X.getattrO, getitem := fun _ _ => pure X.ne.noneO, isNone := X.isNone, asStr := fun _ => none,
    asInt := X.asInt, ofStr := X.strO, tupleItems := X.asTuple, excParent := X.excParent }

/-! ### :1774-1776, `use_args` -/

/-- `if use_args is None: use_args = etype._use_args_` (:1775-1776), the `nonlocal` cell. -/
def useArgsPhase (etype : C) : PyS σ Unit := do
  let s ← get
  if X.isNone (X.cell s) then
    let v ← X.getattrO (X.ofC etype) "_use_args_".toList
    modify (X.setCell v)
  else pure ()

/-! ### :1777-1781, `new_member` -/

/-- `__new__ = cls.__dict__.get('__new__')` (:1777), `None` when absent; then `new_member = __new__.__func__` when it is
not `None` (:1778-1779), else `etype._member_type_.__new__` (:1780-1781). Gives `__new__` and `new_member`. -/
def newMemberPhase (etype cls : C) : PyS σ (O × O) := do
  let s ← get
  let nw := ((X.clsItems s cls).lookup kNew).getD X.noneO
  if !X.isNone nw then
    let nm ← X.getattrO nw "__func__".toList
    pure (nw, nm)
  else
    let mt ← X.getattrO (X.ofC etype) "_member_type_".toList
    let nm ← X.getattrO mt "__new__".toList
    pure (nw, nm)

/-! ### :1782-1809, `body` -/

/-- The locals :1782-1809 leave: `body`'s items, `gnv`, the lists and dicts `member_names`, `member_map`,
`value2member_map`, `hashable_values`, `unhashable_values`, and `member_type`. -/
structure SBody (O : Type) where
  items : List (Name × O)
  gnv : O
  mn : O
  mm : O
  v2m : O
  hv : O
  uh : O
  mt : O

/-- The names of :1803-1809, in that order. -/
def simpleFlagOps : List Name :=
  ["__or__".toList, "__xor__".toList, "__and__".toList, "__ror__".toList, "__rxor__".toList, "__rand__".toList,
   "__invert__".toList]

/-- `body[n] = Flag.n` for each name in turn (:1803-1809), each lookup able to raise. -/
def flagOpsStore : List Name → List (Name × O) → PyS σ (List (Name × O))
  | [], body => pure body
  | n :: rest, body => do
    let f ← X.getattrO (X.ofC X.flagC) n
    flagOpsStore rest (nsStore body n f)

/-- :1797-1809 for a `Flag` `etype`: `body['_boundary_'] = boundary or etype._boundary_` (the default `None` false
without code; a given object's truth tested, the object itself when true), the four `None`s, then the seven `Flag`
operators. -/
def flagBody (etype : C) (boundary : Option O) (body : List (Name × O)) : PyS σ (List (Name × O)) := do
  let t ← match boundary with
    | none => pure false
    | some b => X.truth b
  let bd ← if t then pure (boundary.getD X.noneO) else X.getattrO (X.ofC etype) "_boundary_".toList
  let body := nsStore body "_boundary_".toList bd
  let body := nsStore body "_flag_mask_".toList X.noneO
  let body := nsStore body "_all_bits_".toList X.noneO
  let body := nsStore body "_singles_mask_".toList X.noneO
  let body := nsStore body "_inverted_".toList X.noneO
  flagOpsStore X simpleFlagOps body

/-- :1782-1809: `body['__new_member__'] = new_member` when `__new__` is not `None`, `_new_member_`, `_use_args_` (the
cell), `_generate_next_value_ = gnv = etype._generate_next_value_`, the six new lists and dicts in order,
`_member_type_ = member_type = etype._member_type_`, `_value_repr_ = etype._value_repr_`, then for
`issubclass(etype, Flag)` (`etype.__mro__` holds `Flag`) `flagBody`. -/
def bodyPhase (etype : C) (boundary : Option O) (nw nm : O) : PyS σ (SBody O) := do
  let b0 : List (Name × O) := if !X.isNone nw then [("__new_member__".toList, nm)] else []
  let b1 := nsStore b0 kNewMember_ nm
  let s ← get
  let b2 := nsStore b1 kUseArgs (X.cell s)
  let gnv ← X.getattrO (X.ofC etype) gnvKey
  let b3 := nsStore b2 gnvKey gnv
  let mn ← freshS X.toTNEnv .list
  let b4 := nsStore b3 "_member_names_".toList mn
  let mm ← freshS X.toTNEnv .dict
  let b5 := nsStore b4 "_member_map_".toList mm
  let v2m ← freshS X.toTNEnv .dict
  let b6 := nsStore b5 "_value2member_map_".toList v2m
  let hv ← freshS X.toTNEnv .list
  let b7 := nsStore b6 "_hashable_values_".toList hv
  let uh ← freshS X.toTNEnv .list
  let b8 := nsStore b7 "_unhashable_values_".toList uh
  let um ← freshS X.toTNEnv .dict
  let b9 := nsStore b8 "_unhashable_values_map_".toList um
  let mt ← X.getattrO (X.ofC etype) "_member_type_".toList
  let b10 := nsStore b9 "_member_type_".toList mt
  let vr ← X.getattrO (X.ofC etype) "_value_repr_".toList
  let b11 := nsStore b10 "_value_repr_".toList vr
  let b12 ← if decide (X.flagC ∈ X.g.mro etype) then flagBody X etype boundary b11 else pure b11
  pure ⟨b12, gnv, mn, mm, v2m, hv, uh, mt⟩

/-! ### :1810-1818, `body` and `attrs` from the class -/

/-- :1810-1816: `'__dict__'` and `'__weakref__'` are skipped; a dunder, private (`_is_private(cls_name, name)`) or
sunder name goes to `body` without `_is_descriptor` running (`or` stops there); otherwise `_is_descriptor(obj)` decides
between `body` and `attrs`. -/
def splitLoop (clsName : Name) :
    List (Name × O) → List (Name × O) → List (Name × O) → PyS σ (List (Name × O) × List (Name × O))
  | [], body, attrs => pure (body, attrs)
  | (n, o) :: rest, body, attrs =>
    if n == "__dict__".toList || n == "__weakref__".toList then splitLoop clsName rest body attrs
    else if isDunder n || isPrivate clsName n || isSunder n then splitLoop clsName rest (nsStore body n o) attrs
    else do
      if ← isDescriptor X.descEnv o then splitLoop clsName rest (nsStore body n o) attrs
      else splitLoop clsName rest body (nsStore attrs n o)

/-- :1817-1818: `cls.__dict__.get('__doc__') is None` (absent, or the object `None`) stores `'An enumeration.'`. -/
def docPhase (cls : C) (body : List (Name × O)) : PyS σ (List (Name × O)) := do
  let s ← get
  if X.isNone (((X.clsItems s cls).lookup "__doc__".toList).getD X.noneO) then
    pure (nsStore body "__doc__".toList (X.strO "An enumeration.".toList))
  else pure body

/-! ### :1825-1833, `__repr__` and friends -/

/-- :1825-1833: for each name not in `body`: `getattr(etype, name)`, `getattr(enum_class, name)`,
`getattr(object, name)`, `getattr(member_type, name)` in that order, then `setattr(enum_class, name, enum_method)` when
the found method is in `(data_type_method, object_method)`. `member_type` is the object `etype._member_type_` gave. -/
def smMethodLoop (c etype : C) (mt : O) (body : List (Name × O)) : List Name → PyS σ Unit
  | [] => pure ()
  | n :: rest => do
    if !hasKey body n then
      let em ← X.getattrO (X.ofC etype) n
      let fm ← X.getattrO (X.ofC c) n
      let om ← X.getattrO (X.ofC X.objectC) n
      let dm ← X.getattrO mt n
      if ← tupIn X.toTNEnv fm [dm, om] then X.setattrC c n em
    smMethodLoop c etype mt body rest

/-! ### The members, :1835-1944 -/

/-- `len(member_names)` as an `int` in a state. -/
def lenMN (b : SBody O) (s : σ) : O := X.intO (X.strList s b.mn).length

/-- `gnv(name, 1, len(member_names), gnv_last_values)` (:1840, :1896). -/
def gnvCall (b : SBody O) (gl : O) (name : Name) : PyS σ O := do
  let s ← get
  X.callO b.gnv [X.strO name, X.intO 1, lenMN X b s, gl]

/-- :1842-1850 and :1899-1907: `if use_args:` (the cell's truth, tested at each member); a value that is not a tuple
is wrapped in one, `member = new_member(enum_class, *value)` and `value = value[0]` (the `IndexError` of an empty
tuple, after the call); otherwise `new_member(enum_class)`. Then `member._value_ = value` when `__new__` is `None`.
Gives the member and the value. -/
def makeMember (c : C) (nw nm value : O) : PyS σ (O × O) := do
  let s ← get
  let ua ← X.truth (X.cell s)
  let (member, value) ← if ua then do
      let items := match X.asTuple value with
        | some l => l
        | none => [value]
      let member ← X.callO nm (X.ofC c :: items)
      match items with
      | v :: _ => pure (member, v)
      | [] => throw (.indexError "tuple index out of range")
    else do
      let member ← X.callO nm [X.ofC c]
      pure (member, value)
  if X.isNone nw then X.setattrO member "_value_".toList value
  pure (member, value)

/-- The loop of :1857-1860 and :1914-1917 over `iter(enum_class)`: the first `m` with `m._value_ == member._value_`
(left operand read first; `bool(==)`, no identity shortcut), `None` at the end. `fuel` bounds the iteration;
`modelFuel` is never a Python outcome. -/
def scanEq (it member : O) : Nat → PyS σ O
  | 0 => throw .modelFuel
  | fuel + 1 => do
    match ← X.nextO it with
    | none => pure X.noneO
    | some m => do
      let mv ← X.getattrO m "_value_".toList
      let v ← X.getattrO member "_value_".toList
      if ← X.eqS mv v then pure m else scanEq it member fuel

/-- The handler of :1854-1860 and :1911-1917: `member._value_ in unhashable_values or member.<second> in
hashable_values` (`second` is `value` in the `Flag` loop, :1856, and `_value_` in the other, :1913), then the scan. -/
def aliasHandler (c : C) (b : SBody O) (member : O) (second : Name) : PyS σ O := do
  let v1 ← X.getattrO member "_value_".toList
  let hit ← if ← X.listInV b.uh v1 then pure true else do
    let v2 ← X.getattrO member second
    X.listInV b.hv v2
  if hit then do
    let it ← X.iterC c
    scanEq X it member iterFuel
  else pure X.noneO

/-- :1852-1860 and :1909-1917: `contained = value2member_map.get(member._value_)`; a `TypeError` (or subclass) from
the read or the lookup runs the handler; any other exception goes out. -/
def aliasCheck (c : C) (b : SBody O) (member : O) (second : Name) : PyS σ O := fun s =>
  match (do let v ← X.getattrO member "_value_".toList; X.dictGetV b.v2m v : PyS σ O) s with
  | .ok r s1 => .ok r s1
  | .error e s1 => if excIs X.excParent e "TypeError" then aliasHandler X c b member second s1 else .error e s1

/-- :1863 and :1920: `contained._add_alias_(name)`. -/
def addAlias (contained : O) (name : Name) : PyS σ Unit := do
  let f ← X.getattrO contained "_add_alias_".toList
  let _ ← X.callO f [X.strO name]

/-- :1866-1874 and :1923-1931: `_name_`, `__objclass__`, `member.__init__(value)`, `_sort_order_ =
len(member_names)`; then for a name other than `'name'` and `'value'`, `setattr(enum_class, name, member)` and
`member_map[name] = member`, else `enum_class._add_member_(name, member)`. -/
def finishMember (c : C) (b : SBody O) (name : Name) (member value : O) : PyS σ Unit := do
  X.setattrO member "_name_".toList (X.strO name)
  X.setattrO member "__objclass__".toList (X.ofC c)
  let init ← X.getattrO member "__init__".toList
  let _ ← X.callO init [value]
  let s ← get
  X.setattrO member "_sort_order_".toList (lenMN X b s)
  if !(name == "name".toList || name == "value".toList) then do
    X.setattrC c name member
    modify (X.dictSetStr b.mm name member)
  else do
    let am ← X.getattrO (X.ofC c) "_add_member_".toList
    let _ ← X.callO am [X.strO name, member]

/-- `member_names.append(name)`. -/
def appendName (b : SBody O) (name : Name) : PyS σ Unit :=
  modify fun s => X.setStrList b.mn (X.strList s b.mn ++ [name]) s

/-- `a | b`: the integer `|` of two `int`s (an exact `int`), else Python code. -/
def orV (a b : O) : PyS σ O :=
  match X.asInt a, X.asInt b with
  | some x, some y => pure (X.intO (twos (· ||| ·) x y))
  | _, _ => X.orOther a b

/-- `2 ** (m.bit_length()) - 1` (:1886): for an `int` `m`, `2 ** bit_length - 1`; otherwise `m.bit_length()` is looked
up and called, and `2 ** k - 1` is the integer for a non-negative `int` `k`, Python code for anything else. -/
def allBitsV (m : O) : PyS σ O :=
  match X.asInt m with
  | some n => pure (X.intO (2 ^ intBitLength n - 1))
  | none => do
    let f ← X.getattrO m "bit_length".toList
    let k ← X.callO f []
    match X.asInt k with
    | some n => if 0 ≤ n then pure (X.intO (2 ^ n.toNat - 1)) else X.powOther k
    | none => X.powOther k

/-- `isinstance(value, auto) and auto.value is _auto_null` (:1839): the second test reads `value` from the class `auto`
(not from the instance), then `value = gnv(...)` (:1840). -/
def flagAutoValue (b : SBody O) (gl : O) (name : Name) (value : O) : PyS σ O := do
  if X.isAuto value then
    let av ← X.getattrO X.autoO "value".toList
    if X.ne.same av X.autoNullO then gnvCall X b gl name else pure value
  else pure value

/-- One member of the `Flag` loop, :1839-1883, with `(single_bits, multi_bits)`: the value (`flagAutoValue`), the
member (`makeMember`), the alias check (`aliasCheck` with `member.value`); an alias is `contained._add_alias_(name)`;
otherwise `finishMember`, `value2member_map[value] = member`, `hashable_values.append(value)`, `_is_single_bit(value)`
(`singleBitO`), and `member_names.append(name)` with `single_bits |= value` or `multi_bits |= value`, then
`gnv_last_values.append(value)`. -/
def flagStep (c : C) (b : SBody O) (gl nw nm : O) (acc : O × O) (name : Name) (value0 : O) : PyS σ (O × O) := do
  let value ← flagAutoValue X b gl name value0
  let (member, value) ← makeMember X c nw nm value
  let contained ← aliasCheck X c b member "value".toList
  if !X.isNone contained then
    addAlias X contained name
    pure acc
  else do
    finishMember X c b name member value
    X.dictSetV b.v2m value member
    modify (X.listAppend b.hv value)
    let acc ← if ← singleBitO X.toTNEnv value then do
        appendName X b name
        let r ← orV X acc.1 value
        pure (r, acc.2)
      else do
        let r ← orV X acc.2 value
        pure (acc.1, r)
    modify (X.listAppend gl value)
    pure acc

/-- The `Flag` loop over `attrs.items()` (:1838-1883). -/
def flagLoop (c : C) (b : SBody O) (gl nw nm : O) : List (Name × O) → O × O → PyS σ (O × O)
  | [], acc => pure acc
  | (n, v) :: rest, acc => do
    let acc ← flagStep X c b gl nw nm acc n v
    flagLoop c b gl nw nm rest acc

/-- :1884-1890: `_flag_mask_ = single_bits | multi_bits`, `_singles_mask_ = single_bits`, `_all_bits_ = 2 **
((single_bits|multi_bits).bit_length()) - 1` (the `|` computed again), then the iteration order (`iterPhase`, the same
code as :665-667). -/
def flagTail (c : C) (acc : O × O) : PyS σ Unit := do
  let fm ← orV X acc.1 acc.2
  X.setattrC c "_flag_mask_".toList fm
  X.setattrC c "_singles_mask_".toList acc.1
  let m ← orV X acc.1 acc.2
  let ab ← allBitsV X m
  X.setattrC c "_all_bits_".toList ab
  iterPhase X.toTNEnv c

/-- :1894-1897: for an `auto`, `value.value is _auto_null` (read from the instance) sets `value.value = gnv(...)`;
then `value = value.value`, read again. -/
def enumAutoValue (b : SBody O) (gl : O) (name : Name) (value : O) : PyS σ O := do
  if X.isAuto value then
    let av ← X.getattrO value "value".toList
    if X.ne.same av X.autoNullO then
      let g ← gnvCall X b gl name
      X.setattrO value "value".toList g
    X.getattrO value "value".toList
  else pure value

/-- :1934-1944: `enum_class._value2member_map_.setdefault(value, member)` and `if value not in hashable_values:
hashable_values.append(value)`; a `TypeError` (or subclass) from any of it runs
`enum_class._unhashable_values_.append(value)` and `enum_class._unhashable_values_map_.setdefault(name,
[]).append(value)` (the attribute, then the method, then the new list); any other exception goes out. -/
def valueTables (c : C) (b : SBody O) (name : Name) (member value : O) : PyS σ Unit := fun s =>
  let body : PyS σ Unit := do
    let d ← X.getattrO (X.ofC c) "_value2member_map_".toList
    let sd ← X.getattrO d "setdefault".toList
    let _ ← X.callO sd [value, member]
    if !(← X.listInV b.hv value) then modify (X.listAppend b.hv value)
  match body s with
  | .ok () s1 => .ok () s1
  | .error e s1 =>
    if excIs X.excParent e "TypeError" then
      (do
        let u ← X.getattrO (X.ofC c) "_unhashable_values_".toList
        let ap ← X.getattrO u "append".toList
        let _ ← X.callO ap [value]
        let um ← X.getattrO (X.ofC c) "_unhashable_values_map_".toList
        let sdm ← X.getattrO um "setdefault".toList
        let nl ← freshS X.toTNEnv .list
        let r ← X.callO sdm [X.strO name, nl]
        let ap2 ← X.getattrO r "append".toList
        let _ ← X.callO ap2 [value]
        pure () : PyS σ Unit) s1
    else .error e s1

/-- One member of the other loop, :1894-1944: the value (`enumAutoValue`), the member, the alias check (with
`member._value_`); an alias is `contained._add_alias_(name)`; otherwise `finishMember`, `member_names.append(name)`,
`gnv_last_values.append(value)`, then `valueTables`. -/
def enumStep (c : C) (b : SBody O) (gl nw nm : O) (name : Name) (value0 : O) : PyS σ Unit := do
  let value ← enumAutoValue X b gl name value0
  let (member, value) ← makeMember X c nw nm value
  let contained ← aliasCheck X c b member "_value_".toList
  if !X.isNone contained then addAlias X contained name
  else do
    finishMember X c b name member value
    appendName X b name
    modify (X.listAppend gl value)
    valueTables X c b name member value

/-- The loop over `attrs.items()` (:1893-1944). -/
def enumLoop (c : C) (b : SBody O) (gl nw nm : O) : List (Name × O) → PyS σ Unit
  | [] => pure ()
  | (n, v) :: rest => do
    enumStep X c b gl nw nm n v
    enumLoop c b gl nw nm rest

/-- :1835-1944: `issubclass(enum_class, Flag)` (the new class's `__mro__` in the state) picks the `Flag` loop, started
with `single_bits = multi_bits = 0`, and `flagTail`; otherwise the other loop. -/
def membersPhase (c : C) (b : SBody O) (gl nw nm : O) (attrs : List (Name × O)) : PyS σ Unit := do
  let s ← get
  if decide (X.flagC ∈ X.mroS s c) then
    let acc ← flagLoop X c b gl nw nm attrs (X.intO 0, X.intO 0)
    flagTail X c acc
  else enumLoop X c b gl nw nm attrs

/-! ### :1945-1948, `__new__` -/

/-- :1945-1947: `enum_class.__new_member__ = enum_class.__new__` when `body` has `'__new__'`; then
`enum_class.__new__ = Enum.__new__` (the right side read first). -/
def newEnd (c : C) (body : List (Name × O)) : PyS σ Unit := do
  if hasKey body kNew then
    let n ← X.getattrO (X.ofC c) kNew
    X.setattrC c "__new_member__".toList n
  let en ← X.getattrO (X.ofC X.enumC) kNew
  X.setattrC c kNew en

/-! ### The whole body -/

/-- `convert_class(cls)`, Lib/enum.py:1772-1948, in the closure of `_simple_enum(etype, boundary=boundary, ...)`. -/
def convertClass (etype : C) (boundary : Option O) (cls : C) : PyS σ C := do
  let clsName := X.nameOf cls
  useArgsPhase X etype
  let (nw, nm) ← newMemberPhase X etype cls
  let b ← bodyPhase X etype boundary nw nm
  let s ← get
  let (body, attrs) ← splitLoop X clsName (X.clsItems s cls) b.items []
  let body ← docPhase X cls body
  let c ← X.typeCall clsName etype body boundary
  smMethodLoop X c etype b.mt body enumMethodNames
  let gl ← freshS X.toTNEnv .list
  membersPhase X c b gl nw nm attrs
  newEnd X c body
  pure c

/-- `_simple_enum(etype, boundary=boundary, use_args=use_args)(cls)`, Lib/enum.py:1756-1949: the call makes the cell
`use_args` and returns `convert_class` (:1949), which the decoration then calls. `boundary` is `none` for its default
`None`, and `use_args` is the object given (`None` by default). -/
def simpleEnum (etype : C) (boundary : Option O) (useArgs : O) (cls : C) : PyS σ C := do
  modify (X.setCell useArgs)
  convertClass X etype boundary cls

end PyLean.CoreLibs.EnumDC
