import PyLean.DictSet.SetOps

/-!
The entry points of `Objects/setobject.c` (CPython 3.15.2) through which Python code reaches the set
algebra of `SetOps`: the number-protocol slots with their `NotImplemented` tests, `tp_richcompare`,
`set.add`, `set.remove`, `set.discard`, `__sizeof__`, `repr`, `__reduce__`, the iterator's
`__reduce__`, the constructors with `_PyFrozenSet_MaybeUntrack`, and the C API. Line numbers refer to
`Objects/setobject.c` of 3.15.2.
-/

namespace PyLean.DictSet

open PyLean

variable {K : Type}

/-- `PyAnySet_Check(other)`: the set an argument is (an exact set or frozenset, or an instance of a
subclass), or `none`. -/
def SetArg.anySet : SetArg K → Option (SetObj K)
  | .set s => some s
  | .sub s _ => some s
  | _ => none

/-- `sizeof(setentry)` on a 64-bit build: a pointer and a `Py_hash_t`. -/
def setentrySize : Nat := 16

/-- `set___sizeof___impl` (:2741-2750): `_PyObject_SIZE(Py_TYPE(so))`, the type's `tp_basicsize`
(200 for `set`, `frozenset` and a subclass with a managed `__dict__` on a 64-bit build, more for a
subclass with `__slots__`), plus the table when it is not `so->smalltable`. `tableId = 0` is
`so->table == so->smalltable` (`SetBody`). -/
def setSizeof (basicsize : Nat) (so : SetObj K) : Nat :=
  if so.tableId != 0 then basicsize + (so.mask + 1) * setentrySize else basicsize

/-- `list_repr` (`Objects/listobject.c`) of a list of keys, as characters: `[`, the reprs joined by
`", "`, `]`. `krepr` is `PyObject_Repr` of one element inside `Py_EnterRecursiveCall`, so it may
raise (a `RecursionError` too); the first failure is the result. -/
def listReprChars (krepr : K → Py String) (keys : List K) : Py (List Char) :=
  match keys.mapM krepr with
  | .error e => .error e
  | .ok rs => .ok ('[' :: (", ".intercalate rs).toList ++ [']'])

/-- `set_repr_lock_held` (:757-808), `set_repr` (:810-819). `enter` is `Py_ReprEnter(so)`: `.ok true`
when a repr of this very set is already running on the thread (`status > 0`), `.error` when it cannot
record the entry (`status < 0`). The keys are taken by `set_next` into a new list (:774-785), so an
element repr that changes the set does not change the text; `repr(keys)[1:-1]` (:787-796) is
`PyUnicode_Substring(listrepr, 1, len - 1)`, the characters between the brackets. Only an exact `set`
(`PySet_CheckExact`, :798) prints `{...}` alone. Scope: `krepr` does not change the set's type (a
`__class__` assignment from inside an element repr is out of scope). -/
def setReprLockHeld (enter : Py Bool) (krepr : K → Py String) (so : SetObj K) : Py String :=
  match enter with
  | .error e => .error e
  | .ok true => .ok s!"{so.tname}(...)"
  | .ok false =>
    if so.used == 0 then .ok s!"{so.tname}()"
    else
      match listReprChars krepr ((setEntries so).map (·.1)) with
      | .error e => .error e
      | .ok lr =>
        let tmp := String.ofList (lr.drop 1).dropLast
        if !(!so.frozen && so.exact) then .ok s!"{so.tname}(\{{tmp}})"
        else .ok ("{" ++ tmp ++ "}")

/-- `PySequence_List(so)` for a set whose type keeps `set`'s `__iter__`: `set_iter`, the length hint
`set_len`, then `setiter_iternext` to the end. Nothing in it runs Python code. -/
def setAsList (so : SetObj K) : Py (List K) := (setiterToList so (setIterNew so)).1

/-- `set___reduce___impl` (:2710-2731): `keys = PySequence_List(so)` (which runs the type's
`__iter__`: `iterKeys`), then `args = (keys,)`, then `state = _PyObject_GetState(so)` (`__getstate__`,
Python code in general: `getState`); the result is `(type(so), (keys,), state)`, here
`(keys, state)`. A failure of either is the result, and `getState` does not run when the keys fail. -/
def setReduce {S : Type} (iterKeys : SM K (List K)) (getState : SM K S) : SM K (List K × S) := do
  let keys ← iterKeys
  let state ← getState
  return (keys, state)

/-- `_PyFrozenSet_MaybeUntrack` (:1410-1428): whether it calls `_PyObject_GC_UNTRACK(op)`. Only an
exact frozenset (`PyFrozenSet_CheckExact`, :1415) is considered, and the `set_next` walk stops at
the first key that `_PyObject_GC_MAY_BE_TRACKED` (`mayTrack`: a GC type, and for an exact tuple one
that is tracked). -/
def untrackScan (mayTrack : K → Bool) : List (K × Int) → Bool
  | [] => true
  | (k, _) :: rest => if mayTrack k then false else untrackScan mayTrack rest

def frozensetMaybeUntrack (mayTrack : K → Bool) (op : SetObj K) : Bool :=
  if !op.frozenExact then false
  else untrackScan mayTrack (setEntries op)

section
variable [DecidableEq K] (P : Proto K (SetObj K))

/-! ### Number-protocol slots (`set_as_number`) and `tp_richcompare` -/

/-- `set_or` (:1673-1693). `selfAny` is `PyAnySet_Check(self)`: the slot is also called with the set
on the right (`[1] | {1}` calls it with `self = [1]`), and then the state's set is not used. `none`
is `NotImplemented`. `set_copy` is `set_copy_impl`, also for a frozenset. -/
def setOrSlot (selfAny : Bool) (other : SetArg K) (id : Nat) : SM K (Option (SetObj K)) := do
  if !selfAny then return none
  match other.anySet with
  | none => return none
  | some o =>
    let so ← M.get
    let r ← setCopy P id
    if so.ident == o.ident then return some r
    let x ← onResult r (setUpdate P other)
    return some x.2

/-- `set_ior` (:1695-1706): `NotImplemented` (`false`) unless `other` is a set, then
`set_update_internal(so, other)` and `so` itself (`true`). -/
def setIorSlot (other : SetArg K) : SM K Bool :=
  match other.anySet with
  | none => pure false
  | some _ => do
    setUpdate P other
    return true

/-- `set_and` (:1866-1879). -/
def setAndSlot (selfAny : Bool) (other : SetArg K) (id : Nat) : SM K (Option (SetObj K)) := do
  if !selfAny then return none
  match other.anySet with
  | none => return none
  | some _ =>
    let r ← setIntersection P other id
    return some r

/-- `set_iand` (:1881-1898): `set_intersection_update(so, other)` (:1828-1839). -/
def setIandSlot (other : SetArg K) (id : Nat) : SM K Bool :=
  match other.anySet with
  | none => pure false
  | some _ => do
    setIntersectionUpdate P other id
    return true

/-- `set_sub` (:2192-2207): `set_difference_untracked(so, other)`. -/
def setSubSlot (selfAny : Bool) (other : SetArg K) (id : Nat) : SM K (Option (SetObj K)) := do
  if !selfAny then return none
  match other.anySet with
  | none => return none
  | some _ =>
    let r ← setDifference P other id
    return some r

/-- `set_isub` (:2209-2224): `set_difference_update_internal(so, other)`. -/
def setIsubSlot (other : SetArg K) (id : Nat) : SM K Bool :=
  match other.anySet with
  | none => pure false
  | some _ => do
    setDifferenceUpdateInternal P other id
    return true

/-- `set_xor` (:2368-2375): `set_symmetric_difference(so, other)`, the clinic wrapper of
`set_symmetric_difference_impl`. -/
def setXorSlot (selfAny : Bool) (other : SetArg K) (id : Nat) : SM K (Option (SetObj K)) := do
  if !selfAny then return none
  match other.anySet with
  | none => return none
  | some _ =>
    let r ← setSymmetricDifference P other id
    return some r

/-- `set_ixor` (:2377-2391): `set_symmetric_difference_update(so, other)`, the wrapper of
`set_symmetric_difference_update_impl`. -/
def setIxorSlot (other : SetArg K) (id : Nat) : SM K Bool :=
  match other.anySet with
  | none => pure false
  | some _ => do
    setSymmetricDifferenceUpdate P other id
    return true

/-- `set_richcompare` (:2479-2521): `NotImplemented` (`none`) unless `w` is a set
(`PyAnySet_Check(w)`, :2486), then the comparison of `setRichcompare`. -/
def setRichcompareSlot (w : SetArg K) (op : CmpOp) (id : Nat) : SM K (Option Bool) :=
  match w.anySet with
  | none => pure none
  | some o => do
    let b ← setRichcompare P o op id
    return some b

/-! ### `set.add`, `set.remove`, `set.discard` -/

/-- `set_add_impl` (:2535-2542): `set_add_key`, then `None`. -/
def setAddImpl (key : K) : SM K Unit := setAddKey P key

/-! ### Construction -/

/-- `make_new_frozenset` (:1430-1446). `exactType` is `type == &PyFrozenSet_Type`. A subclass is
`make_new_set` (:1433-1435); `frozenset(f)` for an exact frozenset `f` is `f` itself (:1437-1440);
otherwise a new frozenset, then `_PyFrozenSet_MaybeUntrack` (:1441-1444). The `Bool` is whether that
untracked the result. -/
def makeNewFrozenset (mayTrack : K → Bool) (exactType : Bool) (shell : SetObj K)
    (iterable : Option (SetArg K)) : Py (SetObj K × Bool) :=
  let fresh : Py (SetObj K × Bool) :=
    match makeNewSet P shell iterable with
    | .ok r => .ok (r, frozensetMaybeUntrack mayTrack r)
    | .error e => .error e
  if !exactType then
    match makeNewSet P shell iterable with
    | .ok r => .ok (r, false)
    | .error e => .error e
  else
    match iterable with
    | some (.set f) => if f.frozenExact then .ok (f, false) else fresh
    | _ => fresh

/-- `frozenset_new` (:1448-1464), what `type(...)` runs for a frozenset type without a vectorcall
(a subclass). `kwCheck` is `type == &PyFrozenSet_Type || type->tp_init == PyFrozenSet_Type.tp_init`:
then keywords are refused; then `PyArg_UnpackTuple(args, type->tp_name, 0, 1)`. -/
def frozensetNew (mayTrack : K → Bool) (exactType kwCheck : Bool) (shell : SetObj K)
    (args : List (SetArg K)) (hasKw : Bool) : Py (SetObj K × Bool) :=
  if kwCheck && hasKw then .error (.typeError "frozenset() takes no keyword arguments")
  else
    match args with
    | [] => makeNewFrozenset P mayTrack exactType shell none
    | [a] => makeNewFrozenset P mayTrack exactType shell (some a)
    | _ => .error (.typeError s!"{shell.tname} expected at most 1 argument, got {args.length}")

/-- `frozenset_vectorcall` (:1466-1481), `frozenset(...)` itself: `_PyArg_NoKwnames`, then
`_PyArg_CheckPositional("frozenset", nargs, 0, 1)`, then `make_new_frozenset(frozenset, iterable)`. -/
def frozensetVectorcall315 (mayTrack : K → Bool) (id : Nat) (args : List (SetArg K)) (hasKw : Bool) :
    Py (SetObj K × Bool) :=
  let shell : SetObj K := { ident := id, frozen := true, tname := "frozenset" }
  if hasKw then .error (.typeError "frozenset() takes no keyword arguments")
  else
    match args with
    | [] => makeNewFrozenset P mayTrack true shell none
    | [a] => makeNewFrozenset P mayTrack true shell (some a)
    | _ => .error (.typeError s!"frozenset expected at most 1 argument, got {args.length}")

/-- `set_new` (:1483-1487): `make_new_set(type, NULL)`, whatever the arguments (`args`, `hasKw`):
`set_init` reads them. -/
def setNew (shell : SetObj K) (_args : List (SetArg K)) (_hasKw : Bool) : Py (SetObj K) :=
  makeNewSet P shell none

/-- `set_init` (:2752-2779). `unique` is `_PyObject_IsUniquelyReferenced(self)`. A uniquely
referenced set that never held anything (`fill == 0`) only gets `hash = -1` and `set_update_local`
(:2763-2768); otherwise a set that holds or held something is cleared, `hash = -1`, and
`set_update_internal` (:2769-2778). -/
def setInit315 (unique : Bool) (args : List (SetArg K)) (hasKw : Bool) : SM K Unit := do
  if hasKw then M.throw (.typeError "set() takes no keyword arguments")
  let self ← M.get
  let iterable ← match args with
    | [] => pure none
    | [a] => pure (some a)
    | _ => M.throw (.typeError s!"{self.tname} expected at most 1 argument, got {args.length}")
  if unique && self.fill == 0 then
    M.put { self with hash := -1 }
    match iterable with
    | none => return ()
    | some it => setUpdate P it
  else
    M.put { (if self.fill != 0 then setClearInternal self else self) with hash := -1 }
    match iterable with
    | none => return ()
    | some it => setUpdate P it

/-- `type(...)` for a `set` subclass that keeps `set`'s `__new__` and `__init__`: `set_new`, then
`set_init` on the new object, which only the call holds (`unique`). -/
def setTypeCall (shell : SetObj K) (args : List (SetArg K)) (hasKw : Bool) : Py (SetObj K) :=
  match setNew P shell args hasKw with
  | .error e => .error e
  | .ok so => runNew (setInit315 P true args hasKw) so

/-- `PySet_New` (:3020-3024): `make_new_set(&PySet_Type, iterable)`. -/
def pySetNew (id : Nat) (iterable : Option (SetArg K)) : Py (SetObj K) :=
  makeNewSet P { ident := id } iterable

/-- `PyFrozenSet_New` (:3026-3036): a new frozenset even from a frozenset (no `make_new_frozenset`),
then `_PyFrozenSet_MaybeUntrack`. -/
def pyFrozenSetNew (mayTrack : K → Bool) (id : Nat) (iterable : Option (SetArg K)) :
    Py (SetObj K × Bool) :=
  match makeNewSet P { ident := id, frozen := true, tname := "frozenset" } iterable with
  | .ok r => .ok (r, frozensetMaybeUntrack mayTrack r)
  | .error e => .error e

/-! ### The C API -/

/-- `PySet_Size` (:3038-3046). `isAny` is `PyAnySet_Check(anyset)`. -/
def pySetSize (isAny : Bool) (so : SetObj K) : Py Nat :=
  if !isAny then .error setBadInternalCall else .ok so.used

/-- `PySet_Clear` (:3048-3057). `isSet` is `PySet_Check(set)`: a frozenset is refused. -/
def pySetClear (isSet : Bool) : SM K Unit := do
  if !isSet then M.throw setBadInternalCall
  M.modify setClearInternal

/-- `PySet_Pop` (:3158-3166). -/
def pySetPop (isSet : Bool) : SM K K :=
  if !isSet then M.throw setBadInternalCall else setPop

/-- `_PySet_NextEntry` (:3125-3139) and `_PySet_NextEntryRef` (:3141-3156): the entry after `pos`
and the new position, `none` at the end (`0`). `pos` is a valid position (`*pos_ptr >= 0`, which
`set_next` asserts); the two differ only in the reference they hand out. -/
def pySetNextEntry (isAny : Bool) (so : SetObj K) (pos : Nat) : Py (Option (Nat × K × Int)) :=
  if !isAny then .error setBadInternalCall
  else .ok (setNext so.table so.mask (so.mask + 2) pos)

/-- `_PySet_Update` (:3168-3176): `set_update_internal`. -/
def pySetUpdate (isSet : Bool) (other : SetArg K) : SM K Unit :=
  if !isSet then M.throw setBadInternalCall else setUpdate P other

/-- `set_update_internal` (:1283-1317): the `Py_Is(so, other)` test for a set argument (:1287-1289)
before `set_merge_lock_held`; dict and frozendict (`PyDict_CheckExact`, `PyFrozenDict_CheckExact`)
go to `set_update_dict_lock_held`, anything else to `set_update_iterable_lock_held`. -/
def setUpdateInternal (other : SetArg K) : SM K Unit := do
  let so ← M.get
  match other.anySet with
  | some o => if o.ident == so.ident then return () else setMerge P o
  | none =>
    match other with
    | .dict d => setUpdateDict P d
    | _ => setUpdateIterable P other.toReIter

end

end PyLean.DictSet
