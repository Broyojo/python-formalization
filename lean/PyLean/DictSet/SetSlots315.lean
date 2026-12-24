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

/-- How `_PyObject_GetState(so)` (`Objects/typeobject.c:8126-8130`, `object_getstate(obj, 0)`,
:8103-8124) runs for this set. `custom call`: the `__getstate__` that `PyObject_GetAttr` finds
(:8108-8111) is not `object.__getstate__` bound to `so` (:8112-8114), so it is called with no
arguments (:8120), Python code with any effect and any result (a failed lookup is a `call` that
fails). `dflt dict slots`: `object_getstate_default(so, 0)` (:7978-8101), where `required = 0` skips
both `cannot pickle` checks (:7984, :8008): `dict` is the instance `__dict__` when
`_PyObject_IsInstanceDictEmpty` says it is not empty (:7991-7999), and `slots` is
`_PyType_GetSlotNames` and the walk over `__slotnames__` (:8001-8098), Python code (`copyreg`) that
may fail, giving the dict of the slot attributes found, `none` when there are no slot names or none
of them is set (:8031, :8084). Scope: a
`__getattribute__` override that answers `object.__getstate__` but has other effects is not modelled. -/
inductive GetStateHow (K S : Type) where
  | custom (call : SM K S)
  | dflt (dict : Option S) (slots : SM K (Option S))

/-- The `state` of `__reduce__`: what a custom `__getstate__` returned; `None` (:7991); the instance
dict (:7995); or the pair `(state, slots)` of `_PyTuple_FromPair` (:8087), `state` being `None` or
the dict. -/
inductive ReduceState (S : Type) where
  | value (v : S)
  | none
  | dict (d : S)
  | withSlots (dict : Option S) (slots : S)
  deriving Repr, DecidableEq

/-- `_PyObject_GetState(so)`, as `GetStateHow` describes it. -/
def objectGetState {S : Type} : GetStateHow K S → SM K (ReduceState S)
  | .custom call => do
    let v ← call
    return .value v
  | .dflt dict slots => do
    let sl ← slots
    match sl with
    | some s => return .withSlots dict s
    | none =>
      match dict with
      | some d => return .dict d
      | none => return .none

/-- The tuple `set.__reduce__` returns: `(type(so), (keys,), state)`. `type` is the type's name
(classes by identity: a metaclass that overrides `__eq__` or `__repr__` is out of scope); `args` is
the 1-tuple `(keys,)`. -/
structure SetReduceResult (K S : Type) where
  type : String
  args : List (List K)
  state : ReduceState S
  deriving Repr, DecidableEq

/-- `set___reduce___impl` (:2710-2731). `keys = PySequence_List(so)` (:2716): `iterOverride` is
`none` for a type that keeps `set`'s `__iter__` (and `__len__`, which `PySequence_List` asks for a
length hint), and then it is `setAsList` of the set as it is now, running no Python code; `some it`
is an overriding `__iter__` listed to the end, Python code with any effect and any keys. Its failure
is the result (:2717-2718). `args = PyTuple_Pack(1, keys)` (:2719, its `MemoryError` not modelled);
`state = _PyObject_GetState(so)` (:2722), whose failure is the result (:2723-2724); then
`PyTuple_Pack(3, Py_TYPE(so), args, state)` (:2725), the type read from the object as the state
call left it. Scope: a `__class__` assignment is not in `SetObj`, so `tname` is the type. -/
def setReduce {S : Type} (iterOverride : Option (SM K (List K))) (gs : GetStateHow K S) :
    SM K (SetReduceResult K S) := do
  let keys ← match iterOverride with
    | none => do
      let so ← M.get
      M.lift (setAsList so)
    | some it => it
  let args := [keys]
  let state ← objectGetState gs
  let so ← M.get
  return { type := so.tname, args := args, state := state }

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

/-! ### References to the key

`set_add_entry_takeref` takes over the reference it is handed: it stores it in a slot or drops it
with `Py_DECREF(key)`. Which of the two happens is visible from Python as `sys.getrefcount(key)`
(a key the set already holds, or a failing comparison, leaves the count where it was after
`s.add(key)`; a new key raises it by one), and it is what separates `set_add_entry` (which first
takes a new reference, `Py_NewRef`) from `_PySet_AddTakeRef` (which steals the caller's). `RM` runs
the set model with a count beside it: the references to the key that the call has taken (+1) or
dropped (-1), the ones the table holds included. -/

/-- The set model's state with the count of references to the key taken (+1) or dropped (-1). -/
abbrev RM (K : Type) := M (SetObj K × Int)

namespace RM
/-- A step of the set model that does not touch the key's references. -/
def liftS {α : Type} (m : SM K α) : RM K α := fun p =>
  match m p.1 with
  | (x, s') => (x, (s', p.2))
/-- `Py_INCREF(key)` (`d = 1`) or `Py_DECREF(key)` (`d = -1`). -/
def ref (d : Int) : RM K Unit := fun p => (.ok (), (p.1, p.2 + d))
/-- Run from a count of 0 and pair the result with the count it ends at (an exception forgets it). -/
def withCount {α : Type} (m : RM K α) : SM K (α × Int) := fun s =>
  match m (s, 0) with
  | (.ok a, (s', d)) => (.ok (a, d), s')
  | (.error e, (s', _)) => (.error e, s')
end RM

section
variable [DecidableEq K] (P : Proto K (SetObj K))

/-- `set_add_entry_takeref` (:252-335) with the reference it is handed followed: the walk of
`setAddEntryAux` (the same `addOuter`, restarts and stores), and `Py_DECREF(key)` at
`comparison_error` (:332-334), the walk's exception, and at `found_active` (:328-330). A key stored
in a slot (:314-317, :319-323) keeps the reference, also when the resize after it fails (:324-326). -/
def setAddEntryTakerefRC (key : K) (hash : Int) : Nat → RM K Unit
  | 0 => M.throw .modelFuel
  | restarts + 1 => do
    let so ← RM.liftS M.get
    let u := toU64 hash
    let r ← M.tryCatch (RM.liftS (addOuter P key hash (setProbeFuel so.mask) (u &&& so.mask) u so.mask none))
      fun e => do
        RM.ref (-1)
        M.throw e
    match r with
    | .active => RM.ref (-1)
    | .restart => setAddEntryTakerefRC key hash restarts
    | .next _ _ => M.unreachable
    | .unused slot freeslot mask =>
      let so ← RM.liftS M.get
      match freeslot with
      | none =>
        let so' := { so.storeAt slot (.active key hash) with
          fill := so.fill + 1
          used := so.used + 1 }
        RM.liftS (M.put so')
        if so'.fill * 5 < mask * 3 then return ()
        RM.liftS setGrow
      | some fs =>
        match so.mem fs with
        | .dummy =>
          RM.liftS (M.put { so.storeAt fs (.active key hash) with used := so.used + 1 })
        | _ => setAddEntryTakerefRC key hash restarts

/-- `set_add_entry` (:337-343): `set_add_entry_takeref(so, Py_NewRef(key), hash)` (:342): a new reference
(+1), which the walk then stores or drops, so the caller's own is never consumed. -/
def setAddEntryNewRef (key : K) (hash : Int) : RM K Unit := do
  RM.ref 1
  setAddEntryTakerefRC P key hash 256

/-- `_PySet_AddTakeRef` (:361-373), what `BUILD_SET` and `SET_ADD` (`{x for ...}`) call with a
reference they hand over: `_PyObject_HashFast(key)`, Python code whose effect stands; on failure
`set_unhashable_type(key)` and `Py_DECREF(key)`, dropping the stolen reference (:364-369);
otherwise `set_add_entry_takeref` with that reference, no new one taken (:370-372). -/
def pySetAddTakeRef (key : K) : RM K Unit := do
  let hash ← M.tryCatch (RM.liftS (P.hashM key)) fun e => do
    RM.ref (-1)
    M.throw (setUnhashableType P key e)
  setAddEntryTakerefRC P key hash 256

/-- `set_add_key` (:600-609) as `set_add_impl` reaches it: the hash (`setHashKey`, its failure
`set_unhashable_type`'s exception, :603-607), then `set_add_entry`, which takes its own reference
(:608). -/
def setAddKeyRC (key : K) : RM K Unit := do
  let hash ← RM.liftS (setHashKey P key)
  setAddEntryNewRef P key hash

end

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

/-- `set_add_impl` (:2535-2542): `set_add_key(so, key)` (`setAddKeyRC`, which takes its own
reference to the key and leaves the caller's alone, :2539); a failure is the result (`return NULL`,
:2540), otherwise `None` (:2541). -/
def setAddImplRC (key : K) : RM K Unit := do
  setAddKeyRC P key
  return ()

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

/-- `frozenset_vectorcall` (:1466-1481), `frozenset(...)` itself: `_PyArg_NoKwnames` (:1470-1472),
then `_PyArg_CheckPositional("frozenset", nargs, 0, 1)` (:1474-1477), then
`make_new_frozenset(frozenset, nargs ? args[0] : NULL)` (:1479-1480). -/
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

/-- `PySet_New` (:3022-3026): `make_new_set(&PySet_Type, iterable)` (:3025). -/
def pySetNew (id : Nat) (iterable : Option (SetArg K)) : Py (SetObj K) :=
  makeNewSet P { ident := id } iterable

/-- `PyFrozenSet_New` (:3028-3036): `make_new_set(&PyFrozenSet_Type, iterable)` (:3031), a new
frozenset even from an exact frozenset (no `make_new_frozenset`), then, when that succeeded,
`_PyFrozenSet_MaybeUntrack(result)` (:3032-3034). -/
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

/-- `set_clear_impl` (:1630-1636), `set.clear()`: `set_clear_internal(so)` (:1634), whose result
(always 0) is not looked at, then `None` (:1635). The `Py_DECREF`s of the old keys at :684-689 can
run `__del__`, which the finalization scope leaves out. -/
def setClearImpl : SM K Unit := do
  let so ← M.get
  M.put (setClearInternal so)
  return ()

/-- `_PySet_ClearInternal` (:3059-3063): `(void)set_clear_internal(so)` (:3062), no type check and no
result. -/
def pySetClearInternal : SM K Unit := M.modify setClearInternal

/-- `PySet_Pop` (:3158-3166). -/
def pySetPop (isSet : Bool) : SM K K :=
  if !isSet then M.throw setBadInternalCall else setPop

/-- `_PySet_NextEntry` (:3125-3139) and `_PySet_NextEntryRef` (:3141-3156): the entry after `pos`
and the new position, `none` at the end (`0`). `pos` is a valid position (`*pos_ptr >= 0`, which
`set_next` asserts); the two differ only in the reference they hand out. -/
def pySetNextEntry (isAny : Bool) (so : SetObj K) (pos : Nat) : Py (Option (Nat × K × Int)) :=
  if !isAny then .error setBadInternalCall
  else .ok (setNext so.table so.mask (so.mask + 2) pos)

/-- `PySet_Add` (:3097-3123) with `PyObject_GC_IsTracked(anyset)` threaded through: `tracked` is the
flag on entry, the second component the flag on return. `isSet` is `PySet_Check(anyset)` (:3100);
`frozenUnique` is `PyFrozenSet_Check(anyset) && _PyObject_IsUniquelyReferenced(anyset)` (:3108);
`gcTracked key` is `PyObject_GC_IsTracked(key)` (`Python/gc.c:2132-2138`: a GC type that is tracked).

* A set (a subclass too): `set_add_key` under the critical section (:3100-3106); the flag is not
  touched.
* A uniquely referenced frozenset (a subclass too): first, when it is an exact frozenset
  (`PyFrozenSet_CheckExact`, `so.frozenExact`), not tracked, and the key is tracked,
  `_PyObject_GC_TRACK(anyset)` (:3115-3117); then `set_add_key` (:3118). The tracking comes before
  the hash, so a key whose hash fails (`set_unhashable_type`) still leaves the frozenset tracked.
* Anything else: `PyErr_BadInternalCall()` (:3121-3122), nothing changed.

Python code run by `__hash__` or `__eq__` cannot untrack an object (`PyObject_GC_UnTrack` is C API
only, and the collector untracks only exact tuples, `Python/gc.c:665-676`, and immortal objects,
`gc.c:406-410`, which a uniquely referenced frozenset is not), so the flag after :3117 is the
flag on return; C code that untracks it during the call is out of scope. -/
def pySetAdd315 (gcTracked : K → Bool) (isSet frozenUnique : Bool) (key : K) (tracked : Bool)
    (so : SetObj K) : (Py Unit × SetObj K) × Bool :=
  if isSet then
    (setAddKey P key so, tracked)
  else if frozenUnique then
    let tracked := if so.frozenExact && !tracked && gcTracked key then true else tracked
    (setAddKey P key so, tracked)
  else
    ((.error setBadInternalCall, so), tracked)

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
