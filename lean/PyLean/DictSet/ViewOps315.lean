import PyLean.DictSet.Views315
import PyLean.DictSet.Views

/-!
The set operations of dict views (CPython 3.15.2, `Objects/dictobject.c:6483-6952`):
`all_contained_in`, `dictview_richcompare`, `dictviews_to_set`, `dictviews_sub`,
`_PyDictView_Intersect`, `dictviews_or`, `dictitems_xor_lock_held`, `dictitems_xor`,
`dictviews_xor` and `dictviews_isdisjoint`.

Their operands are any objects: a view, a set or a set subclass, or (for `&`, `-`, `|`, `^` and
`isdisjoint`) any iterable. Every call these functions make on an operand reaches Python code:
`len()` of a set subclass runs `__len__`, `PyIter_Next` runs `__next__`, `PySequence_Contains`
runs `__contains__` (or, on a view, the keys' `__hash__` and `__eq__`), and each of them may raise
and may change any object, the dict a view refers to included. So the model runs in a world state
`σ`, and every call is an action in `M σ`, which keeps the changes made before an exception, as C
does. The world's objects are an abstract type `O`; its iterators an abstract type `I`.
Lean equality is not used on objects: `same` is the pointer comparison `self == other`.
-/

namespace PyLean.DictSet

open PyLean

/-- The set methods the view operations call by name. -/
inductive ViewSetMeth where
  /-- `PyObject_CallMethodOneArg(result, &_Py_ID(difference_update), other)` (:6646-6647). -/
  | differenceUpdate
  /-- `PyObject_CallMethodOneArg(result, &_Py_ID(symmetric_difference_update), other)` (:6873-6874). -/
  | symmetricDifferenceUpdate
  /-- `PyObject_CallMethodObjArgs(other, &_Py_ID(intersection), self, NULL)` (:6683-6684). -/
  | intersection
  deriving DecidableEq, Repr

/-- The type tests these functions make, and the calls they make on objects, in world state `σ`.
The type tests read the type, which no callback can change for the objects involved (a view's type
is final, and `__class__` assignment cannot turn a set into a non-set). -/
structure ViewWorld (O I σ : Type) where
  /-- `PyAnySet_Check`. -/
  isAnySet : O → Bool
  /-- `PySet_CheckExact`. -/
  isSetExact : O → Bool
  /-- `PyDictKeys_Check`, `PyDictItems_Check`, `PyDictValues_Check`: the view types are final. -/
  viewKind : O → Option ViewKind
  /-- Pointer equality, `self == other` in C. -/
  same : O → O → Bool
  /-- `dictview_len(v)` (:6424-6431): `ma_used` of the view's dict as the world has it now. -/
  viewLen : O → σ → Nat
  /-- `((_PyDictViewObject *)v)->dv_dict`. -/
  viewDict : O → O
  /-- `PyAnyDict_CheckExact(dv_dict)`. -/
  dictExact : O → Bool
  /-- `PyObject_Size` of an exact set: `set_len`, which reads `used` and runs no Python code. -/
  exactSetLen : O → σ → Nat
  /-- `PyObject_Size(o)`; on a set subclass it runs `__len__`, which may raise (`-1` in C) or
  change the world. -/
  size : O → σ → Py Nat × σ
  /-- `PyObject_GetIter(o)`. -/
  getIter : O → σ → Py I × σ
  /-- `PyIter_Next(it)`: an item, `none` at the end, or the exception. -/
  next : I → σ → Py (Option O) × σ
  /-- `PySequence_Contains(container, x)`; on a keys or items view it is the `sq_contains` slot,
  `dictkeys_contains` or `dictitems_contains`, the slot `_PyDictView_Intersect` calls directly. -/
  contains : O → O → σ → Py Bool × σ
  /-- `PySet_New(x)`, or `PySet_New(NULL)` for `none`. -/
  setNew : Option O → σ → Py O × σ
  /-- `PySet_Add(set, key)`. -/
  setAdd : O → O → σ → Py Unit × σ
  /-- `_PySet_Update(set, iterable)`. -/
  setUpdate : O → O → σ → Py Unit × σ
  /-- A set method called by name on `obj` with one argument; the result object. -/
  callMethod : O → ViewSetMeth → O → σ → Py O × σ
  /-- `copy_lock_held_untracked(d, 0)` then `_PyObject_GC_TRACK`. -/
  copyDict : O → σ → Py O × σ
  /-- `_PyDict_Next(d, &pos, &key, &value, &hash)` on the dict as the world has it now:
  `(new pos, key, value, hash)`, or `none` at the end. -/
  dictNext : O → Int → σ → Option (Int × O × O × Int)
  /-- `_PyDict_GetItem_KnownHash(d, key, hash)`: the value, `none` for a miss, or the exception. -/
  getKnownHash : O → O → Int → σ → Py (Option O) × σ
  /-- `PyObject_RichCompareBool(a, b, Py_EQ)`. -/
  richEq : O → O → σ → Py Bool × σ
  /-- `_PyDict_DelItem_KnownHash(d, key, hash)`. -/
  delKnownHash : O → O → Int → σ → Py Unit × σ
  /-- `_PyTuple_FromPairSteal(key, value)`, which may fail to allocate. -/
  pairOf : O → O → σ → Py O × σ
  /-- `PyObject_CallMethodNoArgs(d, &_Py_ID(items))`. -/
  itemsOf : O → σ → Py O × σ

namespace ViewWorld
variable {O I σ : Type} (W : ViewWorld O I σ)

/-- `PyDictViewSet_Check`: a keys or an items view (`Include/dictobject.h:97-98`). -/
def isViewSet (o : O) : Bool :=
  match W.viewKind o with
  | some .keys | some .items => true
  | _ => false

end ViewWorld

section
variable {O I σ : Type} (W : ViewWorld O I σ)

/-- The loop of `all_contained_in` (:6490-6501): `PyIter_Next`; at the end (no error) the answer is
1; an exception is the result; otherwise `PySequence_Contains(other, next)`, whose exception or `0`
ends the loop with that answer. -/
def acLoop (it : I) (other : O) : Nat → σ → Py Bool × σ
  | 0 => fun s => (.error .modelFuel, s)
  | n + 1 => fun s =>
    match W.next it s with
    | (.error e, s') => (.error e, s')
    | (.ok none, s') => (.ok true, s')
    | (.ok (some x), s') =>
      match W.contains other x s' with
      | (.error e, s'') => (.error e, s'')
      | (.ok false, s'') => (.ok false, s'')
      | (.ok true, s'') => acLoop it other n s''

/-- `all_contained_in` (:6483-6504): `PyObject_GetIter(self)`, whose failure is the result, then the
loop. -/
def allContainedIn315 (self other : O) (fuel : Nat) : σ → Py Bool × σ := fun s =>
  match W.getIter self s with
  | (.error e, s') => (.error e, s')
  | (.ok it, s') => acLoop W it other fuel s'

/-- One arm of the `switch` in `dictview_richcompare` (:6528-6556): when the length test `c` holds,
`all_contained_in(a, b)`, whose exception is the result; otherwise `ok` stays 0. -/
def rcArm (a b : O) (c : Bool) (fuel : Nat) : σ → Py Bool × σ := fun s =>
  if c then allContainedIn315 W a b fuel s else (.ok false, s)

/-- `dictview_richcompare` (:6507-6563). `none` is `NotImplemented`: `other` that is neither a set
(`PyAnySet_Check`) nor a keys or items view. Then `PyObject_Size(self)` and `PyObject_Size(other)`,
in that order, either failing being the result; then the arm of the operator, from the state the
two sizes left: `==`, `!=`, `<`, `<=` test `self` against `other`, `>`, `>=` test `other` against
`self`; `!=` negates an answer (not an exception, :6532-6535), and is `True` when the lengths
differ. -/
def dictviewRichcompare315 (self other : O) (op : CmpOp) (fuel : Nat) : σ → Py (Option Bool) × σ := fun s =>
  if !W.isAnySet other && !W.isViewSet other then (.ok none, s)
  else
    match W.size self s with
    | (.error e, s1) => (.error e, s1)
    | (.ok ls, s1) =>
      match W.size other s1 with
      | (.error e, s2) => (.error e, s2)
      | (.ok lo, s2) =>
        let r : Py Bool × σ := match op with
          | .eq => rcArm W self other (ls == lo) fuel s2
          | .ne =>
            match rcArm W self other (ls == lo) fuel s2 with
            | (.ok b, s3) => (.ok !b, s3)
            | (.error e, s3) => (.error e, s3)
          | .lt => rcArm W self other (decide (ls < lo)) fuel s2
          | .le => rcArm W self other (decide (ls ≤ lo)) fuel s2
          | .gt => rcArm W other self (decide (ls > lo)) fuel s2
          | .ge => rcArm W other self (decide (ls ≥ lo)) fuel s2
        match r with
        | (.ok b, s3) => (.ok (some b), s3)
        | (.error e, s3) => (.error e, s3)

/-- The loop of `dictviews_isdisjoint` (:6935-6948): `PyIter_Next`; the end (no error) is `True`;
otherwise `PySequence_Contains(self, item)`, whose exception is the result, and a hit is `False`. -/
def disjLoop (self : O) (it : I) : Nat → σ → Py Bool × σ
  | 0 => fun s => (.error .modelFuel, s)
  | n + 1 => fun s =>
    match W.next it s with
    | (.error e, s') => (.error e, s')
    | (.ok none, s') => (.ok true, s')
    | (.ok (some x), s') =>
      match W.contains self x s' with
      | (.error e, s'') => (.error e, s'')
      | (.ok true, s'') => (.ok false, s'')
      | (.ok false, s'') => disjLoop self it n s''

/-- `dictviews_isdisjoint` (:6904-6952). `self is other` answers whether the view is empty. When
`other` is a set or a keys or items view, `dictview_len(self)` is read first, then
`PyObject_Size(other)` (which may fail, or run `__len__` and change the dict), and the two swap when
`other` is longer. Then `PyObject_GetIter(other)` and the loop. -/
def dictviewsIsdisjoint315 (self other : O) (fuel : Nat) : σ → Py Bool × σ := fun s =>
  if W.same self other then (.ok (W.viewLen self s == 0), s)
  else
    let order : Py (O × O) × σ :=
      if W.isAnySet other || W.isViewSet other then
        let ls := W.viewLen self s
        match W.size other s with
        | (.error e, s1) => (.error e, s1)
        | (.ok lo, s1) => (.ok (if lo > ls then (other, self) else (self, other)), s1)
      else (.ok (self, other), s)
    match order with
    | (.error e, s1) => (.error e, s1)
    | (.ok (a, b), s1) =>
      match W.getIter b s1 with
      | (.error e, s2) => (.error e, s2)
      | (.ok it, s2) => disjLoop W a it fuel s2

/-- The loop of `_PyDictView_Intersect` (:6719-6730): `PyIter_Next`; the end (no error) ends it,
an exception is the result; `dict_contains(self, key)`, whose exception is the result; a hit is
`PySet_Add(result, key)`, whose failure is the result. -/
def interLoop (self result : O) (it : I) : Nat → σ → Py Unit × σ
  | 0 => fun s => (.error .modelFuel, s)
  | n + 1 => fun s =>
    match W.next it s with
    | (.error e, s') => (.error e, s')
    | (.ok none, s') => (.ok (), s')
    | (.ok (some key), s') =>
      match W.contains self key s' with
      | (.error e, s'') => (.error e, s'')
      | (.ok false, s'') => interLoop self result it n s''
      | (.ok true, s'') =>
        match W.setAdd result key s'' with
        | (.error e, s3) => (.error e, s3)
        | (.ok (), s3) => interLoop self result it n s3

/-- `_PyDictView_Intersect` (:6661-6743). The operands swap when `self` is not a keys or items view
(the reflected `__rand__`, :6672-6676). `len_self` is `dictview_len(self)`. An exact set `other` at
least as long delegates to `other.intersection(self)` (:6682-6685). Otherwise, when `other` is a
keys or items view longer than `self`, the two swap (:6689-6696); then `PySet_New(NULL)`,
`PyObject_GetIter(other)`, and the loop, each failure being the result. -/
def dictviewIntersect315 (self0 other0 : O) (fuel : Nat) : σ → Py O × σ := fun s =>
  let self := if W.isViewSet self0 then self0 else other0
  let other := if W.isViewSet self0 then other0 else self0
  let lenSelf := W.viewLen self s
  if W.isSetExact other && decide (lenSelf ≤ W.exactSetLen other s) then
    W.callMethod other .intersection self s
  else
    let sw := W.isViewSet other && decide (W.viewLen other s > lenSelf)
    let a := if sw then other else self
    let b := if sw then self else other
    match W.setNew none s with
    | (.error e, s1) => (.error e, s1)
    | (.ok result, s1) =>
      match W.getIter b s1 with
      | (.error e, s2) => (.error e, s2)
      | (.ok it, s2) =>
        match interLoop W a result it fuel s2 with
        | (.error e, s3) => (.error e, s3)
        | (.ok (), s3) => (.ok result, s3)

/-- `dictviews_to_set` (:6625-6636): `PySet_New` of the view's dict when `self` is a keys view of an
exact dict or frozendict, otherwise of `self` (which, for a reflected operator, is the other
operand). -/
def dictviewsToSet315 (self : O) : σ → Py O × σ :=
  W.setNew (some (if W.viewKind self == some .keys && W.dictExact self then W.viewDict self else self))

/-- `dictviews_sub` (:6639-6655). -/
def dictviewsSub315 (self other : O) : σ → Py O × σ := fun s =>
  match dictviewsToSet315 W self s with
  | (.error e, s1) => (.error e, s1)
  | (.ok r, s1) =>
    match W.callMethod r .differenceUpdate other s1 with
    | (.error e, s2) => (.error e, s2)
    | (.ok _, s2) => (.ok r, s2)

/-- `dictviews_or` (:6746-6758). -/
def dictviewsOr315 (self other : O) : σ → Py O × σ := fun s =>
  match dictviewsToSet315 W self s with
  | (.error e, s1) => (.error e, s1)
  | (.ok r, s1) =>
    match W.setUpdate r other s1 with
    | (.error e, s2) => (.error e, s2)
    | (.ok (), s2) => (.ok r, s2)

/-- The loop of `dictitems_xor_lock_held` (:6782-6822), over `d2` by `_PyDict_Next` as the world
has it at each turn (`d2` is not locked against Python code in the default build, and there is no
size check). A key of `d2` is looked up in `temp` with its stored hash: an exception is the result,
a miss keeps the pair; a hit compares `temp`'s value with `d2`'s (`val1 == val2`), whose exception
is the result. An equal pair is deleted from `temp` (a failure being the result); an unequal one, or
a miss, becomes the tuple `(key, val2)` added to the result, each failure being the result. -/
def xorLoop (temp result d2 : O) : Nat → Int → σ → Py Unit × σ
  | 0, _ => fun s => (.error .modelFuel, s)
  | n + 1, pos => fun s =>
    match W.dictNext d2 pos s with
    | none => (.ok (), s)
    | some (pos', key, val2, hash) =>
      let step : Py Bool × σ :=
        match W.getKnownHash temp key hash s with
        | (.error e, s1) => (.error e, s1)
        | (.ok none, s1) => (.ok false, s1)
        | (.ok (some val1), s1) => W.richEq val1 val2 s1
      match step with
      | (.error e, s1) => (.error e, s1)
      | (.ok true, s1) =>
        match W.delKnownHash temp key hash s1 with
        | (.error e, s2) => (.error e, s2)
        | (.ok (), s2) => xorLoop temp result d2 n pos' s2
      | (.ok false, s1) =>
        match W.pairOf key val2 s1 with
        | (.error e, s2) => (.error e, s2)
        | (.ok pair, s2) =>
          match W.setAdd result pair s2 with
          | (.error e, s3) => (.error e, s3)
          | (.ok (), s3) => xorLoop temp result d2 n pos' s3

/-- `dictitems_xor_lock_held` (:6761-6844): copy `d1` into `temp`, `PySet_New(NULL)`, the loop from
position 0, then `temp.items()` and `_PySet_Update(result, remaining)`; each failure is the
result. -/
def dictitemsXorLockHeld315 (d1 d2 : O) (fuel : Nat) : σ → Py O × σ := fun s =>
  match W.copyDict d1 s with
  | (.error e, s1) => (.error e, s1)
  | (.ok temp, s1) =>
    match W.setNew none s1 with
    | (.error e, s2) => (.error e, s2)
    | (.ok result, s2) =>
      match xorLoop W temp result d2 fuel 0 s2 with
      | (.error e, s3) => (.error e, s3)
      | (.ok (), s3) =>
        match W.itemsOf temp s3 with
        | (.error e, s4) => (.error e, s4)
        | (.ok rem, s4) =>
          match W.setUpdate result rem s4 with
          | (.error e, s5) => (.error e, s5)
          | (.ok (), s5) => (.ok result, s5)

/-- `dictitems_xor` (:6847-6860): the two views' dicts; the critical section is a no-op in the
default build. -/
def dictitemsXor315 (self other : O) (fuel : Nat) : σ → Py O × σ :=
  dictitemsXorLockHeld315 W (W.viewDict self) (W.viewDict other) fuel

/-- `dictviews_xor` (:6863-6882): two items views take `dictitems_xor`; otherwise
`dictviews_to_set(self)` then its `symmetric_difference_update(other)`, each failure the result. -/
def dictviewsXor315 (self other : O) (fuel : Nat) : σ → Py O × σ := fun s =>
  if W.viewKind self == some .items && W.viewKind other == some .items then
    dictitemsXor315 W self other fuel s
  else
    match dictviewsToSet315 W self s with
    | (.error e, s1) => (.error e, s1)
    | (.ok r, s1) =>
      match W.callMethod r .symmetricDifferenceUpdate other s1 with
      | (.error e, s2) => (.error e, s2)
      | (.ok _, s2) => (.ok r, s2)

end

/-- `dictview_repr` (:6566-6587), for any view (of any of the three kinds). `enter` is
`Py_ReprEnter(dv)` (its failure, or whether the view is being printed already, in which case it
changes nothing), `toList` is `PySequence_List(dv)`, `lrepr` the `%R` of `PyUnicode_FromFormat`
on that list, and `leave` is `Py_ReprLeave(dv)`. The last three run Python code (the view's
iteration hashes nothing, but `repr` of a key or value is arbitrary code) and may raise and change
the world. A view already being printed is `...`; otherwise a failure of the list or of its repr is
the result, and the view is left (`goto Done`, :6578, :6584-6585) on every path past the enter. The
allocation of the strings is not modelled. -/
def dictviewRepr315 {O σ : Type} (tpName : String) (enter : σ → Py Bool × σ) (toList : σ → Py O × σ)
    (lrepr : O → σ → Py String × σ) (leave : σ → σ) : σ → Py String × σ := fun s =>
  match enter s with
  | (.error e, s1) => (.error e, s1)
  | (.ok true, s1) => (.ok "...", s1)
  | (.ok false, s1) =>
    match toList s1 with
    | (.error e, s2) => (.error e, leave s2)
    | (.ok seq, s2) =>
      match lrepr seq s2 with
      | (.error e, s3) => (.error e, leave s3)
      | (.ok r, s3) => (.ok s!"{tpName}({r})", leave s3)


/-! ## The world of the dict and set models

`envWorld E` is a `ViewWorld` whose callees are the reviewed models of this module: `argContains`
(`dictkeys_contains`, `dictitems_contains`, `set_contains`), `makeNewSet` (`PySet_New`),
`setAddKey`, `setUpdate`, `setDifferenceUpdateMulti`, `setSymmetricDifferenceUpdate`,
`setIntersection`, `dictCopy`, `dictNext`, `dictGetItemKnownHash`, `dictDelItemKnownHash`. Its
operands run no Python code of their own (a set subclass's `__iter__` is a fixed list), so it is the
honest case; the difftest runs the view operations in it. -/

/-- An object of the view operations: an operand, a key or element, a value, a dict, the new set
(held in the state), the `temp` copy of `dictitems_xor` (held in the state), or `None`. -/
inductive VO (K V : Type) where
  | arg (a : ViewArg K V)
  | elem (x : K)
  | val (v : V)
  | dict (d : PyDict K V)
  | res
  | tmp
  | none_

/-- The state: the one live iterator's remaining items and its end, the new set, and `temp`. -/
structure VSt (K V : Type) where
  items : List K := []
  stop : Option PyExc := none
  res : SetObj K := {}
  tmp : PyDict K V := {}

section EnvWorld
variable {K V : Type}

def onRes {α : Type} (m : SM K α) : VSt K V → Py α × VSt K V := fun st =>
  match m st.res with
  | (r, s) => (r, { st with res := s })

def onTmp {α : Type} (m : DM K V α) : VSt K V → Py α × VSt K V := fun st =>
  match m st.tmp with
  | (r, t) => (r, { st with tmp := t })

/-- Not an object these functions are given here. -/
def vNone : PyExc := .named "vworld" ""

variable [DecidableEq K] (E : Env K V)

/-- `PyObject_GetIter` of an operand: a set subclass yields its own `__iter__`'s list. -/
def vIterable (a : ViewArg K V) : Iterable K :=
  match a with
  | .other (.sub _ it) =>
    { items := it.steps.filterMap fun m => match m {} with
        | (.ok (some x), _) => some x
        | _ => none }
  | a => (a.toSetArg E).toIterable

def envWorld (id : Nat) (same : Bool) : ViewWorld (VO K V) Unit (VSt K V) :=
  { isAnySet := fun
      | .arg (.set _) | .arg (.other (.set _)) | .arg (.other (.sub _ _)) => true
      | _ => false
    isSetExact := fun
      | .arg (.set s) => s.exact && !s.frozen
      | _ => false
    viewKind := fun
      | .arg (.view v) => some v.kind
      | _ => none
    same := fun _ _ => same
    viewLen := fun o _ => match o with
      | .arg (.view v) => dictviewLen v
      | _ => 0
    viewDict := fun o => match o with
      | .arg (.view v) => .dict v.d
      | o => o
    dictExact := fun o => match o with
      | .arg (.view v) => v.exactDict
      | _ => false
    exactSetLen := fun o _ => match o with
      | .arg (.set s) => s.used
      | _ => 0
    size := fun o st => match o with
      | .arg a => (.ok (argLen a), st)
      | _ => (.error vNone, st)
    getIter := fun o st => match o with
      | .arg a =>
        let it := vIterable E a
        match it.getIter with
        | some e => (.error e, st)
        | none => (.ok (), { st with items := it.items, stop := it.stop })
      | _ => (.error vNone, st)
    next := fun _ st => match st.items with
      | x :: rest => (.ok (some (.elem x)), { st with items := rest })
      | [] => match st.stop with
        | some e => (.error e, st)
        | none => (.ok none, st)
    contains := fun c x st => match c, x with
      | .arg a, .elem y => (argContains E a y, st)
      | _, _ => (.error vNone, st)
    setNew := fun o st => match o with
      | none => (.ok .res, { st with res := { ident := id } })
      | some (.dict d) =>
        match makeNewSet E.S { ident := id } (some (.dict (dictAsArg E d))) with
        | .ok r => (.ok .res, { st with res := r })
        | .error e => (.error e, st)
      | some (.arg a) =>
        match makeNewSet E.S { ident := id } (some (a.toSetArg E)) with
        | .ok r => (.ok .res, { st with res := r })
        | .error e => (.error e, st)
      | _ => (.error vNone, st)
    setAdd := fun r x st => match r, x with
      | .res, .elem y => onRes (setAddKey E.S y) st
      | _, _ => (.error vNone, st)
    setUpdate := fun r o st => match r, o with
      | .res, .arg a => onRes (setUpdate E.S (a.toSetArg E)) st
      | _, _ => (.error vNone, st)
    callMethod := fun r m o st => match r, m, o with
      | .res, .differenceUpdate, .arg a =>
        match onRes (setDifferenceUpdateMulti E.S [a.toSetArg E] (tempId id)) st with
        | (.ok (), st') => (.ok .none_, st')
        | (.error e, st') => (.error e, st')
      | .res, .symmetricDifferenceUpdate, .arg a =>
        match onRes (setSymmetricDifferenceUpdate E.S (a.toSetArg E) (tempId id)) st with
        | (.ok (), st') => (.ok .none_, st')
        | (.error e, st') => (.error e, st')
      | .arg (.set s), .intersection, .arg (.view v) =>
        match (setIntersection E.S (.iter (viewIterable E v)) id s).1 with
        | .ok rs => (.ok .res, { st with res := rs })
        | .error e => (.error e, st)
      | _, _, _ => (.error vNone, st)
    copyDict := fun d st => match d with
      | .dict d1 =>
        match dictCopy E.D d1 0 false (.dict d1) with
        | .ok t => (.ok .tmp, { st with tmp := t })
        | .error e => (.error e, st)
      | _ => (.error vNone, st)
    dictNext := fun d pos _ => match d with
      | .dict d2 => (dictNext d2 pos).map fun (p, k, v, h) => (p, .elem k, .val v, h)
      | _ => none
    getKnownHash := fun t k h st => match t, k with
      | .tmp, .elem key =>
        match onTmp (dictGetItemKnownHash E.D true key h) st with
        | (.ok r, st') => (.ok (r.map .val), st')
        | (.error e, st') => (.error e, st')
      | _, _ => (.error vNone, st)
    richEq := fun a b st => match a, b with
      | .val x, .val y => (E.veq x y, st)
      | _, _ => (.error vNone, st)
    delKnownHash := fun t k h st => match t, k with
      | .tmp, .elem key => onTmp (dictDelItemKnownHash E.D key h) st
      | _, _ => (.error vNone, st)
    pairOf := fun k v st => match k, v with
      | .elem x, .val y => (.ok (.elem (E.pair x y)), st)
      | _, _ => (.error vNone, st)
    itemsOf := fun t st => match t with
      | .tmp => (.ok (.arg (.view { kind := .items, d := st.tmp })), st)
      | _ => (.error vNone, st) }

/-- Run a view operation that makes a new set; the set is the state's `res`. -/
def vRunSet (m : VSt K V → Py (VO K V) × VSt K V) : Py (SetObj K) :=
  match m {} with
  | (.ok .res, st) => .ok st.res
  | (.ok _, _) => .error vNone
  | (.error e, _) => .error e

end EnvWorld

end PyLean.DictSet

