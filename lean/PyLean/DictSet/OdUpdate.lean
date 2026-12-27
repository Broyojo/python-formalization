import PyLean.DictSet.OdTable

/-!
What an `OrderedDict` does with another object (Objects/odictobject.c, CPython 3.15.2): `mutablemapping_add_pairs` (:2222-2281),
`mutablemapping_update_arg` (:2284-2344), `mutablemapping_update` (:2347-2383), `odict_init` (:1558-1579), `odict_or` (:897-921),
`odict_inplace_or` (:924-930) and `OrderedDict.fromkeys` (:958-962, with `_PyDict_FromKeys`, dictobject.c:3417-3600).

An object is a value of any type `O`, equal values being one object, and `OW` says what the operations on objects do: any function
of the state, which can raise, change anything and answer differently the next time. A registered statement `XBody` says for every
world and every state that the outcome `R` fulfils `XSteps` exactly if it is that of the program `xP`: the steps hold of one
outcome only.

`PyIter_Next` gives NULL without an exception at the end and with one else, so the tests of `PyErr_Occurred` after it are the
two cases of `next`. `MemoryError` of a new tuple is not in the model, and `Exn.fuel` is no outcome of Python.
-/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The functions of one od: its nodes and keys (`NodeW`), and the functions of dictobject.c that are called on it. -/
structure MW (σ O N K : Type) extends NodeW σ O N K where
  /-- `_PyDict_SetItem_KnownHash_LockHeld(od, key, value, hash)`. -/
  dictSet : O → O → Int → JM σ O Unit
  /-- `_PyDict_DelItem_KnownHash(od, key, hash)`, with and without `_LockHeld`. -/
  dictDel : O → Int → JM σ O Unit
  /-- `chain e2 e` is the exception `e2` with `e` as its `__context__` (`_PyErr_ChainExceptions1`). -/
  chain : Exn O → Exn O → Exn O
  /-- `PyDict_GetItemWithError(od, key)`: `none` for NULL without an exception. -/
  getItemErr : O → JM σ O (Option O)
  /-- `_PyDict_Clear_LockHeld(od)`, whose finalizers can run anything. -/
  dictClear : σ → σ
  /-- `_PyDict_SizeOf_LockHeld(od)`. -/
  dictSizeof : σ → Nat
  /-- `Py_BEGIN_CRITICAL_SECTION(od)` and `Py_END_CRITICAL_SECTION()`: nothing in the default build, a lock in the free-threaded one. -/
  enter : σ → σ
  leave : σ → σ

/-- What the functions use of other objects. -/
structure OW (σ O N K : Type) where
  /-- The od that an object is. -/
  od : O → MW σ O N K
  none : O
  notImpl : O
  bool : Bool → O
  /-- A new `str`, a new tuple and a new list. -/
  str : String → O
  tuple : List O → O
  list : List O → O
  /-- `Py_TYPE(o)`, and `_PyType_Name` of a type. -/
  typeOf : O → σ → O
  typeName : O → σ → String
  /-- `PyODict_Check`, `PyODict_CheckExact`, `PyAnyDict_Check`, `PyAnyDict_CheckExact`. -/
  isOd : O → σ → Bool
  isOdExact : O → σ → Bool
  isAnyDict : O → σ → Bool
  isAnyDictExact : O → σ → Bool
  /-- `PyObject_GetIter`, `PyIter_Next`, `PyObject_GetItem`, `PyObject_SetItem`, `PySequence_Contains`. -/
  iter : O → JM σ O O
  next : O → JM σ O (Option O)
  getItem : O → O → JM σ O O
  setItem : O → O → O → JM σ O Unit
  contains : O → O → JM σ O Bool
  /-- `PyObject_GetOptionalAttr`: `none` for an attribute that is not there. -/
  optAttr : O → String → JM σ O (Option O)
  /-- A call without and with one argument, and `PyObject_CallMethodNoArgs`. -/
  call0 : O → JM σ O O
  call1 : O → O → JM σ O O
  meth0 : O → String → JM σ O O
  /-- `PyDict_Items(d)`, a new list of tuples; `PyDict_GET_SIZE(d)`; `PyDict_Copy(d)`; `PyDict_Type.tp_richcompare(v, w, Py_EQ)`,
  and with `Py_NE` for `true`. -/
  dictItems : O → JM σ O O
  dictSize : O → σ → Nat
  dictCopy : O → JM σ O O
  dictCompare : O → O → Bool → JM σ O O
  /-- `PyObject_RichCompareBool(a, b, Py_EQ)`. -/
  eqBool : O → O → JM σ O Bool
  /-- `%R` of a format, `Py_ReprEnter` (true for an object whose `repr` runs already) and `Py_ReprLeave`. -/
  repr : O → JM σ O String
  reprEnter : O → JM σ O Bool
  reprLeave : O → σ → σ
  /-- `_PyObject_GetState(o)` and `_PyEval_GetBuiltin(name)`. -/
  getState : O → JM σ O O
  builtin : String → JM σ O O
  /-- The type `OrderedDict`; `tp_alloc` of a type, and the fields that `dict_new` sets (dictobject.c:5326-5331). -/
  odType : O
  alloc : O → JM σ O O
  dictEmpty : O → σ → σ
  /-- An exact `dict`, or a `frozendict` of any class; what `_PyDict_FromKeys` does if `cls()` gives one (dictobject.c:3417-3600). -/
  isPlainDict : O → σ → Bool
  fromKeysDict : O → O → O → O → JM σ O O
  /-- `Py_BEGIN_CRITICAL_SECTION2(a, b)` and `Py_END_CRITICAL_SECTION2()`. -/
  enter2 : O → O → σ → σ
  leave2 : σ → σ
  /-- `PyObject_GC_New` of an iterator and of a view: a `MemoryError`, or nothing; `Py_TYPE(o)->tp_name`. -/
  gcNew : JM σ O Unit
  tpName : O → σ → String
  /-- The lock of an iterator, as `enter` and `leave`. -/
  enterIt : σ → σ
  leaveIt : σ → σ
  /-- The copy of an iterator that `odictiter_reduce` makes (:1886). -/
  tmp : σ → It O
  setTmp : It O → σ → σ
  /-- `PyErr_ExceptionMatches(PyExc_StopIteration)`. -/
  isStop : Exn O → Bool

section
variable {σ O N K : Type}

def valueErr (m : String) : Exn O := .py (.named "ValueError" m)
def typeErr {O : Type} (m : String) : Exn O := .py (.typeError m)

/-! ### `mutablemapping_add_pairs` -/

/-- One pass of the loop (:2232-2274). -/
def pairPass (H : OW σ O N K) (self iterator : O) (_ : Unit) : JM σ O (Unit ⊕ Unit) := do
  match ← H.next iterator with
  | none => pure (.inr ())
  | some pair =>
    let it ← H.iter pair
    let some key ← H.next it | raise (valueErr "need more than 0 values to unpack")
    let some value ← H.next it | raise (valueErr "need more than 1 value to unpack")
    if (← H.next it).isSome then raise (valueErr "too many values to unpack (expected 2)")
    H.setItem self key value
    pure (.inl ())

/-- `mutablemapping_add_pairs(self, pairs)`. -/
def addPairsP (H : OW σ O N K) (fuel : Nat) (self pairs : O) : JM σ O Unit := do
  let iterator ← H.iter pairs
  whileX (pairPass H self iterator) fuel ()

/-- The outcome `R` of `mutablemapping_add_pairs`: `iter(pairs)`, then for each of its items `iter(item)` and three steps of it.
The first two give the key and the value, and the third has to be the end: else `ValueError` with one of three texts. Then
`self[key] = value`, before the next item is asked for. Every exception goes out at once, and what was set before stays. -/
def AddPairsSteps (H : OW σ O N K) (fuel : Nat) (self pairs : O) (s : σ) (R : Out σ O Unit) : Prop :=
  Then (H.iter pairs s) R fun iterator s =>
    LoopThen (fun (_ : Unit) s again k => Then (H.next iterator s) R fun pair s =>
        (pair = none → k () s) ∧
        ∀ p, pair = some p → Then (H.iter p s) R fun it s => Then (H.next it s) R fun key s =>
          (key = none → R = (.error (valueErr "need more than 0 values to unpack"), s)) ∧
          ∀ x, key = some x → Then (H.next it s) R fun value s =>
            (value = none → R = (.error (valueErr "need more than 1 value to unpack"), s)) ∧
            ∀ v, value = some v → Then (H.next it s) R fun more s =>
              (more ≠ none → R = (.error (valueErr "too many values to unpack (expected 2)"), s)) ∧
              (more = none → Then (H.setItem self x v s) R fun _ s => again () s))
      R (fun _ s => R = (.ok (), s)) fuel () s

theorem addPairs_iff (H : OW σ O N K) (fuel : Nat) (self pairs : O) (s : σ) (R : Out σ O Unit) :
    AddPairsSteps H fuel self pairs s R ↔ R = addPairsP H fuel self pairs s := by
  rw [← then_last (addPairsP H fuel self pairs s) R]
  simp only [addPairsP, AddPairsSteps, then_bind]
  refine then_congr fun iterator s => loop_iff id (fun x s again => ?_) fuel () s
  simp only [pairPass, then_bind]
  refine then_congr fun pair s => ?_
  cases pair with
  | none => simp [then_pure, onward]
  | some p =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', then_bind]
    refine then_congr fun it s => then_congr fun key s => ?_
    cases key with
    | none => simp [then_raise]
    | some x =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', then_bind]
      refine then_congr fun value s => ?_
      cases value with
      | none => simp [then_raise]
      | some v =>
        simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', then_bind]
        refine then_congr fun more s => ?_
        cases more <;> simp [then_raise, then_bind, then_pure, onward]

/-! ### `mutablemapping_update_arg` -/

/-- One pass of the loop over `keys()` (:2312-2322). -/
def keyPass (H : OW σ O N K) (self arg iterator : O) (_ : Unit) : JM σ O (Unit ⊕ Unit) := do
  match ← H.next iterator with
  | none => pure (.inr ())
  | some key =>
    let value ← H.getItem arg key
    H.setItem self key value
    pure (.inl ())

/-- `mutablemapping_update_arg(self, arg)`. -/
def updateArgP (H : OW σ O N K) (fuel : Nat) (self arg : O) : JM σ O Unit := do
  if ← read (H.isAnyDictExact arg) then
    let items ← H.dictItems arg
    addPairsP H fuel self items
  else match ← H.optAttr arg "keys" with
    | some func =>
      let keys ← H.call0 func
      let iterator ← H.iter keys
      whileX (keyPass H self arg iterator) fuel ()
    | none => match ← H.optAttr arg "items" with
      | some func =>
        let items ← H.call0 func
        addPairsP H fuel self items
      | none => addPairsP H fuel self arg

/-- The outcome `R` of `mutablemapping_update_arg`, by what `arg` is.

- An exact `dict` or `frozendict`: `AddPairsSteps` for the list that `PyDict_Items` makes of it, first; no attribute is looked up.
- It has `keys`: `arg.keys()` and its iterator; for each key `arg[key]`, then `self[key] = value`, before the next key.
- Else it has `items`: `AddPairsSteps` for `arg.items()`.
- Else `AddPairsSteps` for `arg` itself.

An exception goes out at once; an attribute that is not there is not one. -/
def UpdateArgSteps (H : OW σ O N K) (fuel : Nat) (self arg : O) (s : σ) (R : Out σ O Unit) : Prop :=
  (H.isAnyDictExact arg s = true → Then (H.dictItems arg s) R fun items s => AddPairsSteps H fuel self items s R) ∧
  (H.isAnyDictExact arg s = false → Then (H.optAttr arg "keys" s) R fun func s =>
    (∀ f, func = some f → Then (H.call0 f s) R fun keys s => Then (H.iter keys s) R fun iterator s =>
      LoopThen (fun (_ : Unit) s again k => Then (H.next iterator s) R fun key s =>
          (key = none → k () s) ∧
          ∀ x, key = some x → Then (H.getItem arg x s) R fun value s => Then (H.setItem self x value s) R fun _ s => again () s)
        R (fun _ s => R = (.ok (), s)) fuel () s) ∧
    (func = none → Then (H.optAttr arg "items" s) R fun func s =>
      (∀ f, func = some f → Then (H.call0 f s) R fun items s => AddPairsSteps H fuel self items s R) ∧
      (func = none → AddPairsSteps H fuel self arg s R)))

theorem updateArg_iff (H : OW σ O N K) (fuel : Nat) (self arg : O) (s : σ) (R : Out σ O Unit) :
    UpdateArgSteps H fuel self arg s R ↔ R = updateArgP H fuel self arg s := by
  rw [← then_last (updateArgP H fuel self arg s) R]
  have A (x : O) (s : σ) : AddPairsSteps H fuel self x s R ↔ Then (addPairsP H fuel self x s) R fun a s => R = (.ok a, s) :=
    (addPairs_iff H fuel self x s R).trans (then_last _ _).symm
  simp only [updateArgP, UpdateArgSteps, then_bind, then_read, A]
  cases H.isAnyDictExact arg s with
  | true => simp [then_bind]
  | false =>
    simp only [Bool.false_eq_true, false_implies, true_and, true_implies, ite_false, then_bind]
    refine then_congr fun func s => ?_
    cases func with
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, then_bind]
      refine then_congr fun func s => ?_
      cases func <;> simp [then_bind]
    | some f =>
      simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, then_bind]
      refine then_congr fun keys s => then_congr fun iterator s => loop_iff id (fun x s again => ?_) fuel () s
      simp only [keyPass, then_bind]
      refine then_congr fun key s => ?_
      cases key <;> simp [then_bind, then_pure, onward]

/-! ### `update` and `__init__` -/

/-- `mutablemapping_update(self, args, kwargs)`: `args` are the items of the tuple, none for NULL. -/
def updateP (H : OW σ O N K) (fuel : Nat) (self : O) (args : List O) (kwargs : Option O) : JM σ O O := do
  if args.length > 1 then raise (typeErr s!"update() takes at most 1 positional argument ({args.length} given)")
  if let other :: _ := args then updateArgP H fuel self other
  if let some kw := kwargs then
    if (← read (H.dictSize kw)) ≠ 0 then
      let items ← H.dictItems kw
      addPairsP H fuel self items
  return H.none

/-- What `update` does with the keyword arguments: nothing for NULL or an empty dict, else `AddPairsSteps` for their items; then
the result is `None`. -/
def KwargsSteps (H : OW σ O N K) (fuel : Nat) (self : O) (kwargs : Option O) (s : σ) (R : Out σ O O) : Prop :=
  ((∀ kw, kwargs = some kw → H.dictSize kw s = 0) → R = (.ok H.none, s)) ∧
  ∀ kw, kwargs = some kw → H.dictSize kw s ≠ 0 → Then (H.dictItems kw s) R fun items s =>
    ∀ I, AddPairsSteps H fuel self items s I → Then I R fun _ s => R = (.ok H.none, s)

/-- The outcome `R` of `od.update(*args, **kwargs)`: `TypeError` with the number of arguments for more than one, before anything is
set. Else `UpdateArgSteps` for the argument, if there is one, and only then the keyword arguments; an exception of the first goes
out and the second is not looked at. -/
def UpdateSteps (H : OW σ O N K) (fuel : Nat) (self : O) (args : List O) (kwargs : Option O) (s : σ) (R : Out σ O O) : Prop :=
  match args with
  | [] => KwargsSteps H fuel self kwargs s R
  | [other] => ∀ I, UpdateArgSteps H fuel self other s I → Then I R fun _ s => KwargsSteps H fuel self kwargs s R
  | _ => R = (.error (typeErr s!"update() takes at most 1 positional argument ({args.length} given)"), s)

theorem update_iff (H : OW σ O N K) (fuel : Nat) (self : O) (args : List O) (kwargs : Option O) (s : σ) (R : Out σ O O) :
    UpdateSteps H fuel self args kwargs s R ↔ R = updateP H fuel self args kwargs s := by
  rw [← then_last (updateP H fuel self args kwargs s) R]
  have Kw (s : σ) : KwargsSteps H fuel self kwargs s R ↔ Then ((do
      if let some kw := kwargs then
        if (← read (H.dictSize kw)) ≠ 0 then
          let items ← H.dictItems kw
          addPairsP H fuel self items
      return H.none : JM σ O O) s) R fun a s => R = (.ok a, s) := by
    simp only [KwargsSteps, addPairs_iff, forall_eq]
    cases kwargs with
    | none => simp [then_pure]
    | some kw =>
      simp only [Option.some.injEq, forall_eq', then_bind, then_read]
      by_cases h : H.dictSize kw s = 0 <;> simp [h, then_bind, then_pure]
  match args with
  | [] => simp only [UpdateSteps, Kw, updateP, List.length_nil, Nat.not_lt_zero, gt_iff_lt, ite_false]
  | [other] =>
    simp only [UpdateSteps, Kw, updateArg_iff, forall_eq]
    simp only [updateP, List.length_singleton, gt_iff_lt, Nat.lt_irrefl, ite_false, then_bind]
  | a :: b :: t =>
    have : (a :: b :: t).length > 1 := by simp
    simp only [UpdateSteps, updateP, this, ite_true, then_bind, then_raise]

/-- `odict_init(self, args, kwds)`; -1 is an exception. -/
def initP (H : OW σ O N K) (fuel : Nat) (self : O) (args : List O) (kwds : Option O) : JM σ O Unit := do
  let len := args.length
  if len > 1 then raise (typeErr s!"expected at most 1 argument, got {len}")
  let _ ← updateP H fuel self args kwds
  return ()

/-- The outcome `R` of `OrderedDict.__init__(self, *args, **kwds)`: `TypeError` for more than one argument, with a text of its own;
else `UpdateSteps`, that is the C function and not an `update` that a subclass defines, and its exceptions. A second call adds to
what the od has. -/
def InitSteps (H : OW σ O N K) (fuel : Nat) (self : O) (args : List O) (kwds : Option O) (s : σ) (R : Out σ O Unit) : Prop :=
  (args.length > 1 → R = (.error (typeErr s!"expected at most 1 argument, got {args.length}"), s)) ∧
  (args.length ≤ 1 → ∀ I, UpdateSteps H fuel self args kwds s I → Then I R fun _ s => R = (.ok (), s))

theorem init_iff (H : OW σ O N K) (fuel : Nat) (self : O) (args : List O) (kwds : Option O) (s : σ) (R : Out σ O Unit) :
    InitSteps H fuel self args kwds s R ↔ R = initP H fuel self args kwds s := by
  rw [← then_last (initP H fuel self args kwds s) R]
  simp only [initP, InitSteps, update_iff, forall_eq]
  by_cases h : args.length > 1
  · simp [h, then_bind, then_raise, Nat.not_le.2 h]
  · simp [h, then_bind, then_pure, Nat.le_of_not_lt h]

/-! ### `|` and `|=` -/

/-- `odict_or(left, right)`. -/
def orP (H : OW σ O N K) (fuel : Nat) (left right : O) : JM σ O O := do
  let leftOd ← read (H.isOd left)
  let type ← read (H.typeOf (if leftOd then left else right))
  let other := if leftOd then right else left
  if !(← read (H.isAnyDict other)) then return H.notImpl
  let new ← H.call1 type left
  updateArgP H fuel new right
  return new

/-- The outcome `R` of `left | right`, where one of them is an od: `left` if both are. `NotImplemented` if the other one is neither a
dict nor a frozendict. Else the class of the od is called with `left`, whichever of them is the od, and the new object is updated
with `right` (`UpdateArgSteps`), so `right` has the last word; neither operand is changed. -/
def OrSteps (H : OW σ O N K) (fuel : Nat) (left right : O) (s : σ) (R : Out σ O O) : Prop :=
  let side (od other : O) : Prop :=
    (H.isAnyDict other s = false → R = (.ok H.notImpl, s)) ∧
    (H.isAnyDict other s = true → Then (H.call1 (H.typeOf od s) left s) R fun new s =>
      ∀ I, UpdateArgSteps H fuel new right s I → Then I R fun _ s => R = (.ok new, s))
  (H.isOd left s = true → side left right) ∧ (H.isOd left s = false → side right left)

theorem or_iff' (H : OW σ O N K) (fuel : Nat) (left right : O) (s : σ) (R : Out σ O O) :
    OrSteps H fuel left right s R ↔ R = orP H fuel left right s := by
  rw [← then_last (orP H fuel left right s) R]
  simp only [orP, OrSteps, updateArg_iff, forall_eq, then_bind, then_read]
  cases H.isOd left s
  · cases h : H.isAnyDict left s <;> simp [h, then_bind, then_pure]
  · cases h : H.isAnyDict right s <;> simp [h, then_bind, then_pure]

/-- `odict_inplace_or(self, other)`. -/
def iorP (H : OW σ O N K) (fuel : Nat) (self other : O) : JM σ O O := do
  updateArgP H fuel self other
  return self

/-- The outcome `R` of `self |= other`: `UpdateArgSteps` for any `other`, so an iterable of pairs too, with no `NotImplemented`; the
result is `self` itself. What was set before an exception stays. -/
def IorSteps (H : OW σ O N K) (fuel : Nat) (self other : O) (s : σ) (R : Out σ O O) : Prop :=
  ∀ I, UpdateArgSteps H fuel self other s I → Then I R fun _ s => R = (.ok self, s)

theorem ior_iff (H : OW σ O N K) (fuel : Nat) (self other : O) (s : σ) (R : Out σ O O) :
    IorSteps H fuel self other s R ↔ R = iorP H fuel self other s := by
  rw [← then_last (iorP H fuel self other s) R]
  simp only [iorP, IorSteps, updateArg_iff, forall_eq, then_bind, then_pure]

/-! ### `fromkeys` -/

def fromKeysPass (H : OW σ O N K) (d value it : O) (_ : Unit) : JM σ O (Unit ⊕ Unit) := do
  match ← H.next it with
  | none => pure (.inr ())
  | some key =>
    H.setItem d key value
    pure (.inl ())

/-- `OrderedDict.fromkeys(iterable, value)` for the class `type`: `_PyDict_FromKeys(type, seq, value)`. -/
def fromKeysP (H : OW σ O N K) (fuel : Nat) (type seq value : O) : JM σ O O := do
  let d ← H.call0 type
  if ← read (H.isPlainDict d) then H.fromKeysDict type d seq value
  else
    let it ← H.iter seq
    whileX (fromKeysPass H d value it) fuel ()
    return d

/-- The outcome `R` of `type.fromkeys(seq, value)`: `type()` first, then `iter(seq)`, then `d[key] = value` for each key as it comes,
with the one `value` for all; the result is the object that `type()` gave. An exception goes out at once. If `type()` gives an exact
`dict` or a frozendict, which a subclass can do, the rest is what dictobject.c does with one. -/
def FromKeysSteps (H : OW σ O N K) (fuel : Nat) (type seq value : O) (s : σ) (R : Out σ O O) : Prop :=
  Then (H.call0 type s) R fun d s =>
    (H.isPlainDict d s = true → R = H.fromKeysDict type d seq value s) ∧
    (H.isPlainDict d s = false → Then (H.iter seq s) R fun it s =>
      LoopThen (fun (_ : Unit) s again k => Then (H.next it s) R fun key s =>
          (key = none → k () s) ∧ ∀ x, key = some x → Then (H.setItem d x value s) R fun _ s => again () s)
        R (fun _ s => R = (.ok d, s)) fuel () s)

theorem fromKeys_iff (H : OW σ O N K) (fuel : Nat) (type seq value : O) (s : σ) (R : Out σ O O) :
    FromKeysSteps H fuel type seq value s R ↔ R = fromKeysP H fuel type seq value s := by
  rw [← then_last (fromKeysP H fuel type seq value s) R]
  simp only [fromKeysP, FromKeysSteps, then_bind, then_read]
  refine then_congr fun d s => ?_
  cases H.isPlainDict d s with
  | true => simp [then_last]
  | false =>
    simp only [Bool.false_eq_true, false_implies, true_and, true_implies, ite_false, then_bind, then_pure]
    refine then_congr fun it s => loop_iff id (fun x s again => ?_) fuel () s
    simp only [fromKeysPass, then_bind]
    refine then_congr fun key s => ?_
    cases key <;> simp [then_bind, then_pure, onward]

end

/-! ### What is registered -/

def AddPairsBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (fuel : Nat) (self pairs : O) (s : σ) (R : Out σ O Unit),
  AddPairsSteps H fuel self pairs s R ↔ R = addPairsP H fuel self pairs s
theorem addPairsBody_proven : AddPairsBody := fun _ _ _ _ => addPairs_iff
def UpdateArgBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (fuel : Nat) (self arg : O) (s : σ) (R : Out σ O Unit),
  UpdateArgSteps H fuel self arg s R ↔ R = updateArgP H fuel self arg s
theorem updateArgBody_proven : UpdateArgBody := fun _ _ _ _ => updateArg_iff
def UpdateBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (fuel : Nat) (self : O) (args : List O) (kwargs : Option O) (s : σ)
  (R : Out σ O O), UpdateSteps H fuel self args kwargs s R ↔ R = updateP H fuel self args kwargs s
theorem updateBody_proven : UpdateBody := fun _ _ _ _ => update_iff
def InitBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (fuel : Nat) (self : O) (args : List O) (kwds : Option O) (s : σ)
  (R : Out σ O Unit), InitSteps H fuel self args kwds s R ↔ R = initP H fuel self args kwds s
theorem initBody_proven : InitBody := fun _ _ _ _ => init_iff
def OrBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (fuel : Nat) (left right : O) (s : σ) (R : Out σ O O),
  OrSteps H fuel left right s R ↔ R = orP H fuel left right s
theorem orBody_proven : OrBody := fun _ _ _ _ => or_iff'
def IorBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (fuel : Nat) (self other : O) (s : σ) (R : Out σ O O),
  IorSteps H fuel self other s R ↔ R = iorP H fuel self other s
theorem iorBody_proven : IorBody := fun _ _ _ _ => ior_iff
def FromKeysBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (fuel : Nat) (type seq value : O) (s : σ) (R : Out σ O O),
  FromKeysSteps H fuel type seq value s R ↔ R = fromKeysP H fuel type seq value s
theorem fromKeysBody_proven : FromKeysBody := fun _ _ _ _ => fromKeys_iff

end PyLean.DictSet.OdObj
