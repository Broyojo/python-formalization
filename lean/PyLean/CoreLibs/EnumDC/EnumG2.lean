import PyLean.CoreLibs.EnumDC.EnumMember
import PyLean.ListSort.Fallible

/-!
More of Lib/enum.py (CPython 3.15.2): `EnumDict.member_names`, `Enum._generate_next_value_` over an abstract value
type, and `Enum.__dir__`. The objects and callbacks are those of `EnumMember.lean` (`Env`, `PyS`) and of
`EnumObj.lean` (`Ops`).
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

/-! ### `EnumDict.member_names`, Lib/enum.py:445-447 -/

/-- `EnumDict.member_names`: `list(self._member_names)`, the keys of the `_member_names` dict in insertion order
(`EnumDict.memberNames` holds them in that order). -/
def EnumDict.memberNamesProp (d : EnumDict) : List Name := d.memberNames

/-- The branch of `EnumDict.__setitem__` (Lib/enum.py:404-442) that records `key` in `_member_names` (:440): not a
private name (:351), not a `_sunder_` (:354) or `__dunder__` (:383) name, not already a member (:386), not in `_ignore_`
(:389), not a `nonmember` (:391), not a descriptor (:394), not a class defined in the body (:397). -/
def EnumDict.takesMemberBranch (d : EnumDict) (key : Name) (v : EV) : Bool :=
  !d.privateName key && !isSunder key && !isDunder key && !d.memberNames.contains key && !d.ignore.contains key &&
  (match v with
   | .nonmember _ | .descr _ | .gen _ => false
   | .inner _ => !d.internal
   | _ => true)

/-! ### `Enum._generate_next_value_`, Lib/enum.py:1265-1283 -/

variable {α : Type}

/-- `Enum._generate_next_value_(name, start, count, last_values)`, Lib/enum.py:1265-1283, for values of any type
`α`, `last_values` a list. `if not last_values` (:1275) is the truth of a list. `sorted(last_values)` (:1278) is
`list.sort` of a copy, `ListSort.listSortImplF` with `bool(a < b)` (`o.lt`) as the comparison, which may raise: count_run,
binarysort and the merges of `Objects/listobject.c`, so whether and which comparison raises, and which of equal items
ends last, are those of the C code. A comparison is a function of its operands (one that changes other objects is out of
scope). A `TypeError` (or subclass) from the sort is replaced by `TypeError('unable to sort non-numeric values')`
(:1279-1280), anything else goes out. `.pop()` (:1278) takes the last item; the sorted list of a non-empty list is not
empty, so the `IndexError` branch is never taken. `last_value + 1` (:1282) is `o.succ`; a `TypeError` (or subclass)
from it is replaced by `TypeError('unable to increment %r' % (last_value, ))` (:1283-1284), whose `%r` runs first
(`o.repr`; its exception goes out instead). -/
def enumGenerateG (o : Ops α) (start : α) (last : List α) : Py α :=
  if last.isEmpty then .ok start
  else
    match ListSort.listSortImplF o.lt last false with
    | (_, some e) => if o.isInst e "TypeError" then .error (.typeError "unable to sort non-numeric values") else .error e
    | (r, none) =>
      match r.getLast? with
      | none => .error (.indexError "pop from empty list")
      | some lv =>
        match o.succ lv with
        | .ok v => .ok v
        | .error e =>
          if o.isInst e "TypeError" then
            match o.repr lv with
            | .ok t => .error (.typeError ("unable to increment " ++ t))
            | .error e' => .error e'
          else .error e

/-! ### `Enum.__dir__`, Lib/enum.py:1296-1323 -/

/-- `a < b` for two `str`s: code points compared in order, a proper prefix first (`unicode_compare`,
Objects/unicodeobject.c). -/
def strLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.toNat < b.toNat then true else if a.toNat = b.toNat then strLt as bs else false

/-- One `str` put into a sorted list without repeats. -/
def insStr (x : List Char) : List (List Char) → List (List Char)
  | [] => [x]
  | y :: ys => if strLt x y then x :: y :: ys else if strLt y x then y :: insStr x ys else y :: ys

/-- `sorted(set(l))` for `str`s: the comparisons of `str`s never raise and are a strict total order, so the result is
the one increasing list of the distinct items, whatever the set's iteration order and the sort's algorithm. -/
def sortedSet (l : List (List Char)) : List (List Char) := l.foldl (fun acc x => insStr x acc) []

/-- `s.add(x)` on a set of `str`s kept as a list. -/
def setAdd (s : List (List Char)) (x : List Char) : List (List Char) := if s.contains x then s else s ++ [x]

/-- `s.discard(x)`. -/
def setDiscard (s : List (List Char)) (x : List Char) : List (List Char) := s.filter (· != x)

/-- `name[0]` of a `str`: the `IndexError` of an empty one. -/
def firstChar (name : List Char) : Py Char :=
  match name with
  | [] => .error (.indexError "string index out of range")
  | c :: _ => .ok c

variable {σ O : Type}

/-- What `Enum.__dir__` reads. -/
structure DirView (σ O : Type) where
  /-- `self.__class__._member_type_ is not object` (:1301). -/
  mixin : Bool
  /-- `object.__dir__(self)` (:1302), Python code (it reads `self.__dict__` and `self.__class__`): its names. -/
  objectDir : PyS σ (List (List Char))
  /-- The lookup of `getattr(self, '__dict__', [])` (:1303), which may raise; the keys of the dict it gives, `str`s
  (an instance `__dict__` with a key that is not a `str` is out of scope). -/
  instDict : PyS σ (List (List Char))
  /-- The keys of `self._member_map_`. -/
  memberKeys : List (List Char)
  /-- `self.__class__.mro()` (:1306), each class with its `__dict__.items()` in order (`type.mro`; a metaclass
  overriding `mro` is out of scope). -/
  mro : List (List (List Char × O))
  /-- `isinstance(obj, property)` (:1310), `property` being `enum.property`: Python code when `obj`'s own type is not
  that class, since `object_isinstance` (Objects/abstract.c) then looks up `obj.__class__`. -/
  isProp : O → PyS σ Bool

/-- The loop over the instance `__dict__`, :1303-1305: `name[0] != '_'` (an empty name is the `IndexError`) and
`name not in self._member_map_` add the name. -/
def dirInstLoop (members : List (List Char)) : List (List Char) → List (List Char) → PyS σ (List (List Char))
  | acc, [] => pure acc
  | acc, name :: rest => do
    let c ← liftPy (firstChar name)
    if c != '_' && !members.contains name then dirInstLoop members (setAdd acc name) rest
    else dirInstLoop members acc rest

/-- The inner loop over one class's `__dict__.items()`, :1307-1320. -/
def dirClsLoop (E : Env σ O) (isProp : O → PyS σ Bool) (members : List (List Char)) :
    List (List Char) → List (List Char × O) → PyS σ (List (List Char))
  | acc, [] => pure acc
  | acc, (name, obj) :: rest => do
    let c ← liftPy (firstChar name)
    if c == '_' then dirClsLoop E isProp members acc rest
    else if ← isProp obj then
      -- `obj.fget is not None or name not in self._member_map_`: `fget` read first
      let f ← E.getattr obj "fget".toList
      if !E.isNone f || !members.contains name then dirClsLoop E isProp members (setAdd acc name) rest
      else dirClsLoop E isProp members (setDiscard acc name) rest
    else if !members.contains name then dirClsLoop E isProp members (setAdd acc name) rest
    else dirClsLoop E isProp members acc rest

/-- The outer loop over the classes of the mro, :1306. -/
def dirMroLoop (E : Env σ O) (isProp : O → PyS σ Bool) (members : List (List Char)) :
    List (List Char) → List (List (List Char × O)) → PyS σ (List (List Char))
  | acc, [] => pure acc
  | acc, d :: rest => do
    let acc ← dirClsLoop E isProp members acc d
    dirMroLoop E isProp members acc rest

/-- The names every member lists, :1321. -/
def dirBase : List (List Char) :=
  ["__class__".toList, "__doc__".toList, "__eq__".toList, "__hash__".toList, "__module__".toList]

/-- `Enum.__dir__(self)`, Lib/enum.py:1296-1323. `interesting` starts as `set()`, or as `set(object.__dir__(self))`
for a class with a mixed-in type; `getattr(self, '__dict__', [])` gives `[]` on an `AttributeError` (or subclass) and
passes any other exception on; then the two loops; then `sorted(set([...]) | interesting)`. -/
def enumDir (E : Env σ O) (dv : DirView σ O) : PyS σ (List (List Char)) := do
  let init ← if dv.mixin then do let l ← dv.objectDir; pure (l.foldl setAdd []) else pure []
  let keys ← tryCatch dv.instDict fun e => if E.catches e "AttributeError" then pure [] else throw e
  let acc ← dirInstLoop dv.memberKeys init keys
  let acc ← dirMroLoop E dv.isProp dv.memberKeys acc dv.mro
  pure (sortedSet (dirBase ++ acc))

end PyLean.CoreLibs.EnumDC
