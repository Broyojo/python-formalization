import PyLean.DictSet.OdMeth

/-!
New iterators and views of an `OrderedDict` (Objects/odictobject.c, CPython 3.15.2): `odictiter_new` (:1939-1968), `odict_iter`
(:1550-1553), `odict_reversed` (:1318-1322), `__iter__` and `__reversed__` of the three views (:1973-1992, 2042-2061, 2111-2130),
`keys()`, `items()` and `values()` (:2034-2037, 2103-2106, 2172-2175), `odictiter_iternext` (:1866-1873) and `odictiter_reduce`
(:1881-1898). The worlds and the form of the statements are those of OdUpdate.lean.
-/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- A new `odictiterobject`: `di_odict`, `kind`, `di_result`, and the other fields. -/
structure NewIter (O : Type) where
  odict : O
  kind : Kind
  result : Option O
  it : It O
  deriving DecidableEq

/-- A new view: the `tp_name` of its type, and `dv_dict`. -/
structure NewView (O : Type) where
  type : String
  dict : O
  deriving DecidableEq

section
variable {σ O N K : Type}

/-! ### `odictiter_new` -/

/-- `odictiter_new(od, kind)`. -/
def iterNewP (H : OW σ O N K) (od : O) (kind : Kind) : JM σ O (NewIter O) := do
  let result ← if kind.keys && kind.values then (do return some (← (H.od od).ow.newPair H.none H.none)) else pure none
  H.gcNew
  let node ← read fun s => if kind.reversed then ((H.od od).od s).last else ((H.od od).od s).first
  let cur ← read fun s => node.map ((H.od od).od s).key
  let size ← read (H.od od).ow.size
  let st ← read fun s => ((H.od od).od s).state
  return { odict := od, kind, result, it := ⟨true, cur, size, st⟩ }

/-- The outcome `R` of `odictiter_new`. An iterator over items first makes the pair `(None, None)` that it will reuse, the others have
none; then the object is made; an exception of either goes out. The iterator has the od, the kind, the key of the first node, or of
the last one if it goes backwards, as its current key (none for an empty list), and the size and the `od_state` that the od has now,
with which the later steps compare. -/
def IterNewSteps (H : OW σ O N K) (od : O) (kind : Kind) (s : σ) (R : Out σ O (NewIter O)) : Prop :=
  let make (result : Option O) (s : σ) : Prop := Then (H.gcNew s) R fun _ s =>
    let f := (H.od od).od s
    let node := if kind.reversed then f.last else f.first
    ∀ cur, (node = none → cur = none) → (∀ n, node = some n → cur = some (f.key n)) →
      R = (.ok { odict := od, kind, result, it := ⟨true, cur, (H.od od).ow.size s, f.state⟩ }, s)
  (kind.keys = true ∧ kind.values = true → Then ((H.od od).ow.newPair H.none H.none s) R fun pair s => make (some pair) s) ∧
  (¬(kind.keys = true ∧ kind.values = true) → make none s)

theorem iterNew_iff (H : OW σ O N K) (od : O) (kind : Kind) (s : σ) (R : Out σ O (NewIter O)) :
    IterNewSteps H od kind s R ↔ R = iterNewP H od kind s := by
  rw [← then_last (iterNewP H od kind s) R]
  have C (node : Option N) (key : N → O) (P : Option O → Prop) :
      (∀ cur, (node = none → cur = none) → (∀ n, node = some n → cur = some (key n)) → P cur) ↔ P (node.map key) := by
    cases node <;> simp
  simp only [iterNewP, IterNewSteps, then_bind, C]
  cases h1 : kind.keys <;> cases h2 : kind.values <;> simp [then_pure, then_bind, then_read]

/-- `odict_iter(od)`, `odict_reversed(od)`. -/
def odictIterP (H : OW σ O N K) (od : O) : JM σ O (NewIter O) := iterNewP H od ⟨true, false, false⟩
def odictReversedP (H : OW σ O N K) (od : O) : JM σ O (NewIter O) := iterNewP H od ⟨true, false, true⟩

/-- `m` gives an iterator over keys only, with no pair, whose current key is that of `node`, and with the size and the `od_state` of
the od; an exception of `PyObject_GC_New` goes out. -/
def KeyIter (H : OW σ O N K) (od : O) (rev : Bool) (node : OdF O N K → Option N) (s : σ) (R : Out σ O (NewIter O)) : Prop :=
  Then (H.gcNew s) R fun _ s =>
    let f := (H.od od).od s
    R = (.ok ⟨od, ⟨true, false, rev⟩, none, ⟨true, (node f).map f.key, (H.od od).ow.size s, f.state⟩⟩, s)

/-- `iter(od)` starts at the key of the first node, `reversed(od)` at that of the last one. -/
theorem odictIter_iff (H : OW σ O N K) (od : O) (s : σ) (R : Out σ O (NewIter O)) :
    KeyIter H od false (·.first) s R ↔ R = odictIterP H od s := by
  rw [← then_last (odictIterP H od s) R]
  simp [KeyIter, odictIterP, iterNewP, then_bind, then_pure, then_read]
theorem odictReversed_iff (H : OW σ O N K) (od : O) (s : σ) (R : Out σ O (NewIter O)) :
    KeyIter H od true (·.last) s R ↔ R = odictReversedP H od s := by
  rw [← then_last (odictReversedP H od s) R]
  simp [KeyIter, odictReversedP, iterNewP, then_bind, then_pure, then_read]

/-! ### The iterators of a view -/

/-- `odictkeys_iter(dv)` and the five others; `dv` is `dv_dict`, `none` for NULL, and `none` as a result is `None`. -/
def keysIterP (H : OW σ O N K) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od ⟨true, false, false⟩)
def keysReversedP (H : OW σ O N K) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od ⟨true, false, true⟩)
def itemsIterP (H : OW σ O N K) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od ⟨true, true, false⟩)
def itemsReversedP (H : OW σ O N K) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od ⟨true, true, true⟩)
def valuesIterP (H : OW σ O N K) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od ⟨false, true, false⟩)
def valuesReversedP (H : OW σ O N K) (dv : Option O) : JM σ O (Option (NewIter O)) := do
  let some od := dv | return none
  return some (← iterNewP H od ⟨false, true, true⟩)

/-- The outcome `R` for a view: `None` if it has no dict; else a new iterator of this kind over its od (`IterNewSteps`), or the
exception of that. -/
def ViewIterSteps (H : OW σ O N K) (kind : Kind) (dv : Option O) (s : σ) (R : Out σ O (Option (NewIter O))) : Prop :=
  (dv = none → R = (.ok none, s)) ∧
  ∀ od, dv = some od → ∀ I, IterNewSteps H od kind s I → Then I R fun it s => R = (.ok (some it), s)

theorem viewIter_iff (H : OW σ O N K) (kind : Kind) (dv : Option O) (s : σ) (R : Out σ O (Option (NewIter O))) :
    ViewIterSteps H kind dv s R ↔ R = (do
      let some od := dv | return none
      return some (← iterNewP H od kind) : JM σ O (Option (NewIter O))) s := by
  rw [← then_last (_ : Out σ O (Option (NewIter O))) R]
  simp only [ViewIterSteps, iterNew_iff, forall_eq]
  cases dv <;> simp [then_pure, then_bind]

/-! ### `keys()`, `items()`, `values()` -/

/-- `_PyDictView_New(dict, type)` (dictobject.c:6434-6454), for a type with this `tp_name`; `dict` is not NULL. -/
def viewNewP (H : OW σ O N K) (type : String) (dict : O) : JM σ O (NewView O) := do
  if !(← read (H.isAnyDict dict)) then
    raise (typeErr s!"{type}() requires a dict argument, not '{← read (H.tpName dict)}'")
  H.gcNew
  return { type, dict }

/-- `odictkeys_new(od)`, `odictitems_new(od)`, `odictvalues_new(od)`. -/
def keysNewP (H : OW σ O N K) (od : O) : JM σ O (NewView O) := viewNewP H "odict_keys" od
def itemsNewP (H : OW σ O N K) (od : O) : JM σ O (NewView O) := viewNewP H "odict_items" od
def valuesNewP (H : OW σ O N K) (od : O) : JM σ O (NewView O) := viewNewP H "odict_values" od

/-- The outcome `R` of a method that makes a view of the type `type`: a new view of just this type whose dict is the od itself, not
a copy, or the `MemoryError`. No item is read and no method of a subclass is called. The test for a dict, a `TypeError` with the name
of `type`, always holds for an od. -/
def ViewNewSteps (H : OW σ O N K) (type : String) (od : O) (s : σ) (R : Out σ O (NewView O)) : Prop :=
  (H.isAnyDict od s = true → Then (H.gcNew s) R fun _ s => R = (.ok ⟨type, od⟩, s)) ∧
  (H.isAnyDict od s = false → R = (.error (typeErr (type ++ "() requires a dict argument, not '" ++ H.tpName od s ++ "'")), s))

theorem viewNew_iff (H : OW σ O N K) (type : String) (od : O) (s : σ) (R : Out σ O (NewView O)) :
    ViewNewSteps H type od s R ↔ R = viewNewP H type od s := by
  rw [← then_last (viewNewP H type od s) R]
  simp only [viewNewP, ViewNewSteps, then_bind, then_read]
  cases H.isAnyDict od s with
  | true => simp [then_bind, then_pure]
  | false =>
    simp only [Bool.false_eq_true, false_implies, true_implies, true_and, Bool.not_false, ite_true, then_bind, then_read, then_raise]
    exact Iff.rfl

/-! ### `next(it)` with the lock, and `it.__reduce__()` -/

variable [DecidableEq N] [DecidableEq K]

/-- `odictiter_iternext(di)`. -/
def iternextLockP (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind) : JM σ O (Option O) :=
  critical H.enterIt H.leaveIt (iternextP (full (H.od od).toNodeW fuel) kind)

/-- `IternextSteps` (OdObj.lean), for the od whose list and table are those of OdTable.lean, with the lock of the iterator, which is
given back also after an exception. -/
def IternextLockSteps (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind) (s : σ) (R : Out σ O (Option O)) : Prop :=
  ∀ I, IternextSteps (full (H.od od).toNodeW fuel) kind (H.enterIt s) I → WithLock H.enterIt H.leaveIt (fun _ => I) s R
theorem iternextLock_iff (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind) (s : σ) (R : Out σ O (Option O)) :
    IternextLockSteps H fuel od kind s R ↔ R = iternextLockP H fuel od kind s := by
  simp only [IternextLockSteps, iternext_iff, forall_eq, iternextLockP]
  exact critical_iff H.enterIt H.leaveIt (iternextP (full (H.od od).toNodeW fuel) kind) s R

/-- The od with the copy of the iterator as the one that is stepped. -/
def tmpWorld (H : OW σ O N K) (fuel : Nat) (od : O) : OdWorld σ O N K :=
  { full (H.od od).toNodeW fuel with it := H.tmp, setIt := H.setTmp }

/-- One pass of the loop of `PySequence_List` (listobject.c:1338-1359). -/
def listPass (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind) (l : List O) : JM σ O (List O ⊕ List O) := do
  match ← tryX (iternextP (tmpWorld H fuel od) kind) H.isStop fun _ => pure none with
  | none => pure (.inr l)
  | some x => pure (.inl (l ++ [x]))

/-- `odictiter_reduce(di)`. -/
def iterReduceP (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind) : JM σ O O := do
  let di ← read (H.od od).ow.it
  change (H.setTmp di)
  let l ← whileX (listPass H fuel od kind) fuel []
  let iter ← H.builtin "iter"
  return H.tuple [iter, H.tuple [H.list l]]

/-- The outcome `R` of `it.__reduce__()`: a copy of the iterator is stepped (`IternextSteps`) to its end, so `it` itself is not
moved, and what it gave is a list; a `StopIteration` that a key raises is an end too. Any other exception goes out. Only then the
builtin `iter` is looked up. The result is `(iter, (list,))`. -/
def IterReduceSteps (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind) (s : σ) (R : Out σ O O) : Prop :=
  LoopThen (fun (l : List O) s again k => ∀ I, IternextSteps (tmpWorld H fuel od) kind s I →
      Tries I H.isStop R (fun x s => (x = none → k l s) ∧ ∀ v, x = some v → again (l ++ [v]) s) (fun _ s => k l s))
    R (fun l s => Then (H.builtin "iter" s) R fun iter s => R = (.ok (H.tuple [iter, H.tuple [H.list l]]), s))
    fuel [] (H.setTmp ((H.od od).ow.it s) s)

theorem iterReduce_iff (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind) (s : σ) (R : Out σ O O) :
    IterReduceSteps H fuel od kind s R ↔ R = iterReduceP H fuel od kind s := by
  rw [← then_last (iterReduceP H fuel od kind s) R]
  simp only [iterReduceP, IterReduceSteps, iternext_iff, forall_eq, then_bind, then_read, then_change, then_pure]
  refine loop_iff id (fun l s again => ?_) fuel [] _
  simp only [listPass, id, then_bind, then_try]
  refine tries_congr (fun x s => ?_) (fun e s => ?_)
  · cases x <;> simp [then_pure, onward]
  · simp [then_pure, onward]

end

/-! ### What is registered -/

def IterNewBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (od : O) (kind : Kind) (s : σ) (R : Out σ O (NewIter O)),
  IterNewSteps H od kind s R ↔ R = iterNewP H od kind s
theorem iterNewBody_proven : IterNewBody := fun _ _ _ _ => iterNew_iff
def OdictIterBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (od : O) (s : σ) (R : Out σ O (NewIter O)),
  (KeyIter H od false (·.first) s R ↔ R = odictIterP H od s) ∧ (KeyIter H od true (·.last) s R ↔ R = odictReversedP H od s)
theorem odictIterBody_proven : OdictIterBody := fun _ _ _ _ H od s R => ⟨odictIter_iff H od s R, odictReversed_iff H od s R⟩
def ViewIterBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (dv : Option O) (s : σ) (R : Out σ O (Option (NewIter O))),
  (ViewIterSteps H ⟨true, false, false⟩ dv s R ↔ R = keysIterP H dv s) ∧ (ViewIterSteps H ⟨true, false, true⟩ dv s R ↔ R = keysReversedP H dv s) ∧
  (ViewIterSteps H ⟨true, true, false⟩ dv s R ↔ R = itemsIterP H dv s) ∧ (ViewIterSteps H ⟨true, true, true⟩ dv s R ↔ R = itemsReversedP H dv s) ∧
  (ViewIterSteps H ⟨false, true, false⟩ dv s R ↔ R = valuesIterP H dv s) ∧ (ViewIterSteps H ⟨false, true, true⟩ dv s R ↔ R = valuesReversedP H dv s)
theorem viewIterBody_proven : ViewIterBody := fun _ _ _ _ H dv s R =>
  ⟨viewIter_iff H _ dv s R, viewIter_iff H _ dv s R, viewIter_iff H _ dv s R, viewIter_iff H _ dv s R, viewIter_iff H _ dv s R,
    viewIter_iff H _ dv s R⟩
def ViewNewOdBody : Prop := ∀ (σ O N K : Type) (H : OW σ O N K) (od : O) (s : σ) (R : Out σ O (NewView O)),
  (ViewNewSteps H "odict_keys" od s R ↔ R = keysNewP H od s) ∧ (ViewNewSteps H "odict_items" od s R ↔ R = itemsNewP H od s) ∧
  (ViewNewSteps H "odict_values" od s R ↔ R = valuesNewP H od s)
theorem viewNewOdBody_proven : ViewNewOdBody := fun _ _ _ _ H od s R =>
  ⟨viewNew_iff H _ od s R, viewNew_iff H _ od s R, viewNew_iff H _ od s R⟩
def IternextLockBody : Prop := ∀ (σ O N K : Type) [DecidableEq N] [DecidableEq K] (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind)
  (s : σ) (R : Out σ O (Option O)), IternextLockSteps H fuel od kind s R ↔ R = iternextLockP H fuel od kind s
theorem iternextLockBody_proven : IternextLockBody := fun _ _ _ _ _ _ => iternextLock_iff
def IterReduceBody : Prop := ∀ (σ O N K : Type) [DecidableEq N] [DecidableEq K] (H : OW σ O N K) (fuel : Nat) (od : O) (kind : Kind)
  (s : σ) (R : Out σ O O), IterReduceSteps H fuel od kind s R ↔ R = iterReduceP H fuel od kind s
theorem iterReduceBody_proven : IterReduceBody := fun _ _ _ _ _ _ => iterReduce_iff

end PyLean.DictSet.OdObj
