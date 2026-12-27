import PyLean.DictSet.OdUpdate

/-!
The methods of an `OrderedDict` and its C API (Objects/odictobject.c, CPython 3.15.2) that OdUpdate.lean does not have:
`odict_mp_ass_sub` (:873-879), `__sizeof__` (:970-979), `__reduce__` (:989-1022), `setdefault` (:1041-1075), `pop` (:1131-1139),
`clear` (:1222-1228), `copy` (:1241-1303), `move_to_end` (:1340-1373), `odict_repr` (:1439-1466), `odict_richcompare` (:1504-1545),
`PyODict_New` (:1631-1634), and what sets and deletes an item (:1637-1698).

The worlds and the form of the statements are those of OdUpdate.lean. For a subclass a statement says which operation goes through
the object (`H.getItem`, `H.setItem`, `H.contains`, `H.meth0`, `H.call0 type`), and so reaches a method that the class overrides, and
which is a C function on the od itself.

A comparison of keys by `is` is `=` of the type of objects: a value of `O` is a reference.
-/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O N K : Type} [DecidableEq N] [DecidableEq K]

/-- The od of OdObj.lean whose list, table, `_odict_get_index` and `_odict_clear_node` are those of OdTable.lean. -/
def full (W : NodeW σ O N K) (fuel : Nat) : OdWorld σ O N K :=
  { W.ow with
    getIndex := getIndexP W fuel
    clearNode := fun n key hash => clearNodeP W fuel (some n) key hash
    fastAt := fun i s => (W.od s).fast i
    first := fun s => (W.od s).first
    last := fun s => (W.od s).last
    next := fun n s => (W.od s).next n
    prev := fun n s => (W.od s).prev n
    key := fun n s => (W.od s).key n
    hashOf := fun n s => (W.od s).hash n
    odState := fun s => (W.od s).state }

/-! ### An item set or deleted -/

omit [DecidableEq N] [DecidableEq K] in
/-- `Py_BEGIN_CRITICAL_SECTION(od); res = m; Py_END_CRITICAL_SECTION(); return res;`. -/
def critical {α : Type} (enter leave : σ → σ) (m : JM σ O α) : JM σ O α := fun s =>
  match m (enter s) with
  | (r, s) => (r, leave s)

/-- `m` runs with the lock, which is given back after a value and after an exception, and its outcome is that of the whole. -/
def WithLock {α : Type} (enter leave : σ → σ) (m : σ → Out σ O α) (s : σ) (R : Out σ O α) : Prop :=
  (∀ a s', m (enter s) = (.ok a, s') → R = (.ok a, leave s')) ∧
  ∀ e s', m (enter s) = (.error e, s') → R = (.error e, leave s')

omit [DecidableEq N] [DecidableEq K] in
theorem critical_iff {α : Type} (enter leave : σ → σ) (m : JM σ O α) (s : σ) (R : Out σ O α) :
    WithLock enter leave m s R ↔ R = critical enter leave m s := by
  unfold WithLock critical
  rcases m (enter s) with ⟨e | a, s1⟩ <;> simp

/-- The node of the key, and what is done if there can be none (:1643-1649). -/
def addOrUndo (W : MW σ O N K) (fuel : Nat) (key : O) (hash : Int) : JM σ O Unit := fun s =>
  match addNewP W.toNodeW fuel key hash s with
  | (.ok _, s) => (.ok (), s)
  | (.error .fuel, s) => (.error .fuel, s)
  | (.error e, s) => match W.dictDel key hash s with
    | (.ok _, s) => (.error e, s)
    | (.error e2, s) => (.error (W.chain e2 e), s)

/-- `_PyODict_SetItem_KnownHash_LockHeld(od, key, value, hash)`. -/
def setKnownP (W : MW σ O N K) (fuel : Nat) (key value : O) (hash : Int) : JM σ O Unit := do
  W.dictSet key value hash
  addOrUndo W fuel key hash

/-- The outcome `R` of `_PyODict_SetItem_KnownHash_LockHeld`. The dict gets the item first; an exception of that goes out and the
list is not touched. Then `_odict_add_new_node`, which does nothing for a key that has a node, so a key keeps its place. If that
raises, the key is deleted from the dict again and the exception goes out; one of the deletion goes out in its place, with the first
as its `__context__`. (`Exn.fuel` is not an exception.) -/
def SetKnownSteps (W : MW σ O N K) (fuel : Nat) (key value : O) (hash : Int) (s : σ) (R : Out σ O Unit) : Prop :=
  Then (W.dictSet key value hash s) R fun _ s =>
    (∀ s', addNewP W.toNodeW fuel key hash s = (.ok (), s') → R = (.ok (), s')) ∧
    (∀ s', addNewP W.toNodeW fuel key hash s = (.error .fuel, s') → R = (.error .fuel, s')) ∧
    ∀ e s', addNewP W.toNodeW fuel key hash s = (.error e, s') → e ≠ .fuel →
      (∀ s'', W.dictDel key hash s' = (.ok (), s'') → R = (.error e, s'')) ∧
      ∀ e2 s'', W.dictDel key hash s' = (.error e2, s'') → R = (.error (W.chain e2 e), s'')

theorem setKnown_iff (W : MW σ O N K) (fuel : Nat) (key value : O) (hash : Int) (s : σ) (R : Out σ O Unit) :
    SetKnownSteps W fuel key value hash s R ↔ R = setKnownP W fuel key value hash s := by
  rw [← then_last (setKnownP W fuel key value hash s) R]
  simp only [setKnownP, SetKnownSteps, then_bind]
  refine then_congr fun _ s => ?_
  rw [then_last]
  unfold addOrUndo
  rcases addNewP W.toNodeW fuel key hash s with ⟨e | a, s1⟩
  · cases e <;> rcases h : W.dictDel key hash s1 with ⟨e2 | a, s2⟩ <;> simp [h]
  · simp

/-- `PyODict_SetItem_LockHeld(od, key, value)`. -/
def setItemLockedP (W : MW σ O N K) (fuel : Nat) (key value : O) : JM σ O Unit := do
  let hash ← W.ow.hash key
  setKnownP W fuel key value hash
/-- `PyODict_SetItem(od, key, value)`. -/
def setItemP (W : MW σ O N K) (fuel : Nat) (key value : O) : JM σ O Unit := critical W.enter W.leave (setItemLockedP W fuel key value)

/-- `hash(key)` once; an exception of it goes out with nothing done; else `SetKnownSteps` with this hash. -/
def SetItemLockedSteps (W : MW σ O N K) (fuel : Nat) (key value : O) (s : σ) (R : Out σ O Unit) : Prop :=
  Then (W.ow.hash key s) R fun hash s => SetKnownSteps W fuel key value hash s R
theorem setItemLocked_iff (W : MW σ O N K) (fuel : Nat) (key value : O) (s : σ) (R : Out σ O Unit) :
    SetItemLockedSteps W fuel key value s R ↔ R = setItemLockedP W fuel key value s := by
  rw [← then_last (setItemLockedP W fuel key value s) R]
  simp only [setItemLockedP, SetItemLockedSteps, setKnown_iff, then_bind]
  simp only [then_last]

/-- `SetItemLockedSteps` with the lock of the od. -/
def SetItemSteps (W : MW σ O N K) (fuel : Nat) (key value : O) (s : σ) (R : Out σ O Unit) : Prop :=
  ∀ I, SetItemLockedSteps W fuel key value (W.enter s) I → WithLock W.enter W.leave (fun _ => I) s R
theorem setItem_iff (W : MW σ O N K) (fuel : Nat) (key value : O) (s : σ) (R : Out σ O Unit) :
    SetItemSteps W fuel key value s R ↔ R = setItemP W fuel key value s := by
  simp only [SetItemSteps, setItemLocked_iff, forall_eq, setItemP]
  exact critical_iff W.enter W.leave (setItemLockedP W fuel key value) s R

/-- `PyODict_DelItem_LockHeld(od, key)`. -/
def delItemLockedP (W : MW σ O N K) (fuel : Nat) (key : O) : JM σ O Unit := do
  let hash ← W.ow.hash key
  clearNodeP W.toNodeW fuel none key hash
  W.dictDel key hash
/-- `PyODict_DelItem(od, key)`. -/
def delItemP (W : MW σ O N K) (fuel : Nat) (key : O) : JM σ O Unit := critical W.enter W.leave (delItemLockedP W fuel key)

/-- The outcome `R` of `PyODict_DelItem_LockHeld`: `hash(key)` once; then the node of the key goes (`_odict_clear_node` with a NULL
node, `ClearNodeSteps`), which is no error if there is none; then the key goes from the dict, and `KeyError` for one that is not
there is that of the dict. An exception goes out before the next step. -/
def DelItemLockedSteps (W : MW σ O N K) (fuel : Nat) (key : O) (s : σ) (R : Out σ O Unit) : Prop :=
  Then (W.ow.hash key s) R fun hash s => ∀ I, ClearNodeSteps W.toNodeW fuel none key hash s I → Then I R fun _ s =>
    Then (W.dictDel key hash s) R fun _ s => R = (.ok (), s)
theorem delItemLocked_iff (W : MW σ O N K) (M : Mem W.toNodeW) (fuel : Nat) (key : O) (s : σ) (R : Out σ O Unit) :
    DelItemLockedSteps W fuel key s R ↔ R = delItemLockedP W fuel key s := by
  rw [← then_last (delItemLockedP W fuel key s) R]
  simp only [delItemLockedP, DelItemLockedSteps, clearNode_iff W.toNodeW M, forall_eq, then_bind]

/-- `DelItemLockedSteps` with the lock of the od. -/
def DelItemSteps (W : MW σ O N K) (fuel : Nat) (key : O) (s : σ) (R : Out σ O Unit) : Prop :=
  ∀ I, DelItemLockedSteps W fuel key (W.enter s) I → WithLock W.enter W.leave (fun _ => I) s R
theorem delItem_iff (W : MW σ O N K) (M : Mem W.toNodeW) (fuel : Nat) (key : O) (s : σ) (R : Out σ O Unit) :
    DelItemSteps W fuel key s R ↔ R = delItemP W fuel key s := by
  simp only [DelItemSteps, delItemLocked_iff W M, forall_eq, delItemP]
  exact critical_iff W.enter W.leave (delItemLockedP W fuel key) s R

/-- `odict_mp_ass_sub(od, v, w)`; `none` is a NULL `w`. -/
def assSubP (W : MW σ O N K) (fuel : Nat) (v : O) (w : Option O) : JM σ O Unit := match w with
  | none => delItemP W fuel v
  | some w => setItemP W fuel v w

/-- `od[v] = w` is `SetItemSteps`, and `del od[v]`, a NULL `w`, is `DelItemSteps`. -/
def AssSubSteps (W : MW σ O N K) (fuel : Nat) (v : O) (w : Option O) (s : σ) (R : Out σ O Unit) : Prop :=
  (w = none → DelItemSteps W fuel v s R) ∧ ∀ x, w = some x → SetItemSteps W fuel v x s R
theorem assSub_iff (W : MW σ O N K) (M : Mem W.toNodeW) (fuel : Nat) (v : O) (w : Option O) (s : σ) (R : Out σ O Unit) :
    AssSubSteps W fuel v w s R ↔ R = assSubP W fuel v w s := by
  simp only [AssSubSteps, delItem_iff W M, setItem_iff]
  cases w <;> simp [assSubP]

/-! ### `setdefault`, `pop`, `clear` -/

/-- `OrderedDict.setdefault(self, key, default_value)`. -/
def setdefaultP (H : OW σ O N K) (fuel : Nat) (self key dflt : O) : JM σ O O := do
  if ← read (H.isOdExact self) then
    match ← (H.od self).getItemErr key with
    | some v => return v
    | none =>
      setItemLockedP (H.od self) fuel key dflt
      return dflt
  else if ← H.contains self key then H.getItem self key
  else
    H.setItem self key dflt
    return dflt

/-- The outcome `R` of `od.setdefault(key, default)`. For an exact `OrderedDict` the C functions: the value that the dict has for the
key, or `SetItemLockedSteps` and the default. For a subclass its methods: `key in self`; then `self[key]`, so a `__getitem__` or
`__missing__` of the class counts, or else `self[key] = default` and the default. Every exception goes out at once. -/
def SetdefaultSteps (H : OW σ O N K) (fuel : Nat) (self key dflt : O) (s : σ) (R : Out σ O O) : Prop :=
  (H.isOdExact self s = true → Then ((H.od self).getItemErr key s) R fun result s =>
    (∀ v, result = some v → R = (.ok v, s)) ∧
    (result = none → ∀ I, SetItemLockedSteps (H.od self) fuel key dflt s I → Then I R fun _ s => R = (.ok dflt, s))) ∧
  (H.isOdExact self s = false → Then (H.contains self key s) R fun there s =>
    (there = true → R = H.getItem self key s) ∧
    (there = false → Then (H.setItem self key dflt s) R fun _ s => R = (.ok dflt, s)))

theorem setdefault_iff (H : OW σ O N K) (fuel : Nat) (self key dflt : O) (s : σ) (R : Out σ O O) :
    SetdefaultSteps H fuel self key dflt s R ↔ R = setdefaultP H fuel self key dflt s := by
  rw [← then_last (setdefaultP H fuel self key dflt s) R]
  simp only [setdefaultP, SetdefaultSteps, setItemLocked_iff, forall_eq, then_bind, then_read]
  cases H.isOdExact self s with
  | true =>
    simp only [true_implies, Bool.true_eq_false, false_implies, and_true, ite_true, then_bind]
    refine then_congr fun r s => ?_
    cases r <;> simp [then_bind, then_pure]
  | false =>
    simp only [true_implies, Bool.false_eq_true, false_implies, true_and, ite_false, then_bind]
    refine then_congr fun r s => ?_
    cases r
    · simp [then_bind, then_pure]
    · simp [then_last]

/-- `OrderedDict.pop(self, key, default_value)`; `none` is no default. -/
def popP (W : MW σ O N K) (fuel : Nat) (key : O) (dflt : Option O) : JM σ O O := do
  let hash ← W.ow.hash key
  popkeyP (full W.toNodeW fuel) key dflt hash

/-- The outcome `R` of `od.pop(key)` and `od.pop(key, default)`: `hash(key)` once, whose exception goes out, also for an empty od;
then `_odict_popkey_hash` (`PopkeySteps`) with this hash and the default. No method of a subclass is called. -/
def PopSteps (W : MW σ O N K) (fuel : Nat) (key : O) (dflt : Option O) (s : σ) (R : Out σ O O) : Prop :=
  Then (W.ow.hash key s) R fun hash s => PopkeySteps (full W.toNodeW fuel) key dflt hash s R

theorem pop_iff (W : MW σ O N K) (fuel : Nat) (key : O) (dflt : Option O) (s : σ) (R : Out σ O O) :
    PopSteps W fuel key dflt s R ↔ R = popP W fuel key dflt s := by
  rw [← then_last (popP W fuel key dflt s) R]
  simp only [popP, PopSteps, popkey_iff, then_bind]
  simp only [then_last]

/-- `OrderedDict.clear(self)`. -/
def clearP (H : OW σ O N K) (fuel : Nat) (self : O) : JM σ O O := do
  change (H.od self).dictClear
  clearNodesP (H.od self).toNodeW fuel
  return H.none

/-- The outcome `R` of `od.clear()`: the dict is cleared, with what the finalizers of its items do; on what they left all nodes go
(`ClearNodesSteps`); `None`. -/
def ClearSteps (H : OW σ O N K) (fuel : Nat) (self : O) (s : σ) (R : Out σ O O) : Prop :=
  ∀ I, ClearNodesSteps (H.od self).toNodeW fuel ((H.od self).dictClear s) I → Then I R fun _ s => R = (.ok H.none, s)

omit [DecidableEq N] [DecidableEq K] in
theorem clear_iff (H : OW σ O N K) (fuel : Nat) (self : O) (M : Mem (H.od self).toNodeW) (s : σ) (R : Out σ O O) :
    ClearSteps H fuel self s R ↔ R = clearP H fuel self s := by
  rw [← then_last (clearP H fuel self s) R]
  simp only [clearP, ClearSteps, clearNodes_iff _ M, forall_eq, then_bind, then_change, then_pure]

/-! ### `copy` -/

def mutated : Exn O := .py (.named "RuntimeError" "OrderedDict mutated during iteration")

/-- One pass of a loop of `copy`: that of an exact od (:1259-1276), and that of a subclass (:1279-1293). `st` is `od_state` at the
start. -/
def copyPass (H : OW σ O N K) (fuel : Nat) (exact : Bool) (self new : O) (st : Nat) : Option N → JM σ O (Option N ⊕ Unit)
  | none => pure (.inr ())
  | some n => do
    let key ← read fun s => ((H.od self).od s).key n
    if exact then
      let hash ← read fun s => ((H.od self).od s).hash n
      let some value ← (H.od self).getItemErr key | raise ((H.od self).ow.keyError (some key))
      setKnownP (H.od new) fuel key value hash
    else
      let value ← H.getItem self key
      H.setItem new key value
    if (← read fun s => ((H.od self).od s).state) ≠ st then raise mutated
    let next ← read fun s => ((H.od self).od s).next n
    pure (.inl next)

/-- `PyODict_New()`: `dict_new(&PyODict_Type, NULL, NULL)` (dictobject.c:5314-5354), the memory of the type and the fields that a dict
has at its start. The allocator fills the new object with zeros. -/
def newOdP (H : OW σ O N K) : JM σ O O := do
  let o ← H.alloc H.odType
  change fun s => (H.od o).setOd { (H.od o).od s with
    first := none, last := none, fast := fun _ => none, fastSize := 0, sentinel := none, state := 0 } s
  change (H.dictEmpty o)
  return o

/-- The outcome `R` of `PyODict_New`: the object that the allocator gives for the type `OrderedDict`, or its `MemoryError`. It has no
node, no table and `od_state` 0, and its dict has no item. No `__new__` and no `__init__` is called. -/
def NewOdSteps (H : OW σ O N K) (s : σ) (R : Out σ O O) : Prop :=
  Then (H.alloc H.odType s) R fun o s => ∀ od : OdF O N K,
    od.first = none → od.last = none → (∀ i, od.fast i = none) → od.fastSize = 0 → od.sentinel = none → od.state = 0 →
    od.next = ((H.od o).od s).next → od.prev = ((H.od o).od s).prev → od.key = ((H.od o).od s).key → od.hash = ((H.od o).od s).hash →
    R = (.ok o, H.dictEmpty o ((H.od o).setOd od s))

omit [DecidableEq N] [DecidableEq K] in
theorem newOd_iff (H : OW σ O N K) (s : σ) (R : Out σ O O) : NewOdSteps H s R ↔ R = newOdP H s := by
  rw [← then_last (newOdP H s) R]
  simp only [newOdP, NewOdSteps, then_bind, then_change, then_pure]
  refine then_congr fun o s => ⟨fun h => h _ rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  intro h od h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h3 : od.fast = fun _ => none := funext h3
  rw [h]
  cases od
  simp_all

/-- The new object of `copy` (:1247-1250). -/
def copyNewP (H : OW σ O N K) (self : O) : JM σ O O := do
  if ← read (H.isOdExact self) then newOdP H
  else
    let type ← read (H.typeOf self)
    H.call0 type

/-- `OrderedDict.copy(od)`. -/
def copyP (H : OW σ O N K) (fuel : Nat) (self : O) : JM σ O O := do
  let new ← copyNewP H self
  let st ← read fun s => ((H.od self).od s).state
  let exact ← read (H.isOdExact self)
  let node ← read fun s => ((H.od self).od s).first
  whileX (copyPass H fuel exact self new st) fuel node
  return new

/-- The outcome `R` of `od.copy()`. The new object is that of `PyODict_New` for an exact `OrderedDict`, and `type(od)()` for a
subclass. Then the nodes of the od are walked from the first one, and each key is set in the new object, at its end.

- Exact: the value that the dict has for the key, or `KeyError(key)` if it has none; it is set with the hash of the node
  (`_PyODict_SetItem_KnownHash_LockHeld`), so `hash` is not called for that.
- A subclass: `od[key]` and `new[key] = value`, with the methods of the classes.

After each key, if `od_state` of the od is not what it was before the first one, `RuntimeError('OrderedDict mutated during
iteration')`. Every exception goes out at once, and the new object is let go. -/
def CopySteps (H : OW σ O N K) (fuel : Nat) (self : O) (s : σ) (R : Out σ O O) : Prop :=
  let od (s : σ) : OdF O N K := (H.od self).od s
  Then ((if H.isOdExact self s then newOdP H else H.call0 (H.typeOf self s)) s) R fun new s0 =>
    LoopThen (fun (node : Option N) s again k =>
        let goOn (n : N) (s : σ) : Prop :=
          ((od s).state ≠ (od s0).state → R = (.error mutated, s)) ∧ ((od s).state = (od s0).state → again ((od s).next n) s)
        (node = none → k () s) ∧
        ∀ n, node = some n →
          (H.isOdExact self s0 = true → Then ((H.od self).getItemErr ((od s).key n) s) R fun value s' =>
            (value = none → R = (.error ((H.od self).ow.keyError (some ((od s).key n))), s')) ∧
            ∀ v, value = some v → Then (setKnownP (H.od new) fuel ((od s).key n) v ((od s).hash n) s') R fun _ s => goOn n s) ∧
          (H.isOdExact self s0 = false → Then (H.getItem self ((od s).key n) s) R fun v s' =>
            Then (H.setItem new ((od s).key n) v s') R fun _ s => goOn n s))
      R (fun _ s => R = (.ok new, s)) fuel (od s0).first s0

theorem copy_iff (H : OW σ O N K) (fuel : Nat) (self : O) (s : σ) (R : Out σ O O) :
    CopySteps H fuel self s R ↔ R = copyP H fuel self s := by
  rw [← then_last (copyP H fuel self s) R]
  simp only [copyP, CopySteps, then_bind, then_read]
  have X (k : O → σ → Prop) : Then (copyNewP H self s) R k ↔
      Then ((if H.isOdExact self s = true then newOdP H else H.call0 (H.typeOf self s)) s) R k := by
    simp only [copyNewP, then_bind, then_read]
    cases H.isOdExact self s <;> simp [then_bind, then_read]
  rw [X]
  refine then_congr fun new s0 => ?_
  simp only [then_pure]
  refine loop_iff id (fun x s again => ?_) fuel _ s0
  cases x with
  | none => simp [copyPass, then_pure, onward]
  | some n =>
    simp only [copyPass, id, reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', then_bind, then_read]
    have G (s : σ) (again : Option N → σ → Prop) : ((((H.od self).od s).state ≠ ((H.od self).od s0).state → R = (.error mutated, s)) ∧
        (((H.od self).od s).state = ((H.od self).od s0).state → again (((H.od self).od s).next n) s)) ↔
        Then ((if ((H.od self).od s).state ≠ ((H.od self).od s0).state then raise mutated else do
          let next ← read fun s => ((H.od self).od s).next n
          pure (.inl next) : JM σ O (Option N ⊕ Unit)) s) R (onward again fun _ s => R = (.ok new, s)) := by
      by_cases h : ((H.od self).od s).state = ((H.od self).od s0).state <;> simp [h, then_raise, then_bind, then_read, then_pure, onward]
    cases H.isOdExact self s0 with
    | true =>
      simp only [true_implies, Bool.true_eq_false, false_implies, and_true, ite_true, then_bind, then_read]
      refine then_congr fun v s => ?_
      cases v with
      | none => simp [then_raise, then_bind]
      | some v =>
        simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', then_bind, then_read]
        exact then_congr fun _ s => G s again
    | false =>
      simp only [true_implies, Bool.false_eq_true, false_implies, true_and, ite_false, then_bind, then_read]
      exact then_congr fun _ s => then_congr fun _ s => G s again

/-! ### `move_to_end` -/

variable [DecidableEq O]

/-- `OrderedDict.move_to_end(self, key, last)`. A list with a first node has a last one, a type invariant. -/
def moveP (H : OW σ O N K) (fuel : Nat) (self key : O) (last : Bool) : JM σ O O := do
  let W := H.od self
  match ← read fun s => (W.od s).first with
  | none => raise (W.ow.keyError (some key))
  | some first =>
    let node ← read fun s => if last then (W.od s).last.getD first else first
    if key ≠ (← read fun s => (W.od s).key node) then
      match ← findP (full W.toNodeW fuel) key with
      | none => raise (W.ow.keyError (some key))
      | some node =>
        if last then
          if (← read fun s => (W.od s).last) ≠ some node then
            change (modOd W.toNodeW (removeNode node))
            change (modOd W.toNodeW (addTail node))
        else
          if (← read fun s => (W.od s).first) ≠ some node then
            change (modOd W.toNodeW (removeNode node))
            change (modOd W.toNodeW (addHead node))
    return H.none

/-- The outcome `R` of `od.move_to_end(key, last)`. `KeyError(key)` for an empty od, without a call of `hash`. If the last node, or
the first one for a false `last`, has this very key object, nothing is done, and `hash` is not called. Else the node of the key is
looked up (`FindSteps`): an exception goes out, and `KeyError(key)` if there is none. If the node is at that end already nothing
changes; else it is taken out of the list and put there, so `od_state` counts two more. `None`. The dict is not touched. -/
def MoveSteps (H : OW σ O N K) (fuel : Nat) (self key : O) (last : Bool) (s : σ) (R : Out σ O O) : Prop :=
  let W := H.od self
  ((W.od s).first = none → R = (.error (W.ow.keyError (some key)), s)) ∧
  ∀ first, (W.od s).first = some first →
    let node := if last then (W.od s).last.getD first else first
    (key = (W.od s).key node → R = (.ok H.none, s)) ∧
    (key ≠ (W.od s).key node → ∀ I, FindSteps (full W.toNodeW fuel) key s I → Then I R fun found s =>
      let atEnd := if last then (W.od s).last else (W.od s).first
      let put (n : N) (od : OdF O N K) : OdF O N K := if last then addTail n od else addHead n od
      (found = none → R = (.error (W.ow.keyError (some key)), s)) ∧
      ∀ n, found = some n →
        (atEnd = some n → R = (.ok H.none, s)) ∧
        (atEnd ≠ some n → R = (.ok H.none, W.setOd (put n (removeNode n (W.od s))) s)))

theorem move_iff (H : OW σ O N K) (fuel : Nat) (self key : O) (last : Bool) (M : Mem (H.od self).toNodeW) (s : σ) (R : Out σ O O) :
    MoveSteps H fuel self key last s R ↔ R = moveP H fuel self key last s := by
  rw [← then_last (moveP H fuel self key last s) R]
  simp only [moveP, MoveSteps, find_iff, forall_eq, then_bind, then_read]
  cases h : ((H.od self).od s).first with
  | none => simp [then_raise]
  | some f =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', then_bind, then_read]
    generalize ((H.od self).od s).key (if last = true then ((H.od self).od s).last.getD f else f) = k
    by_cases hk : key = k
    · simp [hk, then_pure]
    · simp only [hk, ne_eq, not_false_eq_true, false_implies, true_and, true_implies, ite_true, then_bind]
      refine then_congr fun found s => ?_
      cases found with
      | none => simp [then_raise, then_bind]
      | some n =>
        cases last
        · by_cases he : ((H.od self).od s).first = some n <;>
            simp [he, then_pure, then_bind, then_read, then_change, modOd, M.get, M.set]
        · by_cases he : ((H.od self).od s).last = some n <;>
            simp [he, then_pure, then_bind, then_read, then_change, modOd, M.get, M.set]

/-! ### `__sizeof__`, `__reduce__` and `repr` -/

omit [DecidableEq N] [DecidableEq K] [DecidableEq O]

/-- `OrderedDict.__sizeof__(self)` on a 64-bit machine: 8 is the size of a pointer and 32 that of a node (:511-516). -/
def sizeofP (W : MW σ O N K) : JM σ O Nat := do
  let res ← read W.dictSizeof
  let res := res + 8 * (← read fun s => (W.od s).fastSize)
  if (← read fun s => (W.od s).first).isSome then return res + 32 * (← read W.ow.size)
  return res

/-- `od.__sizeof__()` is that of the dict, 8 bytes for each place of `od_fast_nodes`, and 32 bytes for each item of the dict if the
list is not empty. Nothing is called and nothing changes. -/
def SizeofSteps (W : MW σ O N K) (s : σ) (R : Out σ O Nat) : Prop :=
  ((W.od s).first = none → R = (.ok (W.dictSizeof s + 8 * (W.od s).fastSize), s)) ∧
  ((W.od s).first ≠ none → R = (.ok (W.dictSizeof s + 8 * (W.od s).fastSize + 32 * W.ow.size s), s))
theorem sizeof_iff (W : MW σ O N K) (s : σ) (R : Out σ O Nat) : SizeofSteps W s R ↔ R = sizeofP W s := by
  rw [← then_last (sizeofP W s) R]
  simp only [sizeofP, SizeofSteps, then_bind, then_read]
  cases (W.od s).first <;> simp [then_pure, then_bind, then_read]

/-- `OrderedDict.__reduce__(od)`. -/
def reduceP (H : OW σ O N K) (od : O) : JM σ O O := do
  let state ← H.getState od
  let args := H.tuple []
  let items ← H.meth0 od "items"
  let itemsIter ← H.iter items
  let type ← read (H.typeOf od)
  return H.tuple [type, args, state, H.none, itemsIter]

/-- The outcome `R` of `od.__reduce__()`: first the state of the object (`_PyObject_GetState`, so a `__getstate__` of the class), then
`od.items()` through the object, so an `items` of a subclass counts, then its iterator; each exception goes out at once. The result
is `(type(od), (), state, None, iterator)`. -/
def ReduceSteps (H : OW σ O N K) (od : O) (s : σ) (R : Out σ O O) : Prop :=
  Then (H.getState od s) R fun state s => Then (H.meth0 od "items" s) R fun items s => Then (H.iter items s) R fun it s =>
    R = (.ok (H.tuple [H.typeOf od s, H.tuple [], state, H.none, it]), s)
theorem reduce_iff (H : OW σ O N K) (od : O) (s : σ) (R : Out σ O O) : ReduceSteps H od s R ↔ R = reduceP H od s := by
  rw [← then_last (reduceP H od s) R]
  simp only [reduceP, ReduceSteps, then_bind, then_read, then_pure]

/-- `odict_repr(self)`; the result is the text. -/
def reprP (H : OW σ O N K) (self : O) : JM σ O String := do
  if (← read (H.od self).ow.size) = 0 then
    return s!"{← read fun s => H.typeName (H.typeOf self s) s}()"
  if ← H.reprEnter self then return "..."
  let dcopy ← orElse (H.dictCopy self) (H.reprLeave self)
  let name ← read fun s => H.typeName (H.typeOf self s) s
  let text ← orElse (H.repr dcopy) (H.reprLeave self)
  change (H.reprLeave self)
  return s!"{name}({text})"

/-- The outcome `R` of `repr(od)`: `Name()` for an od without items, `Name` being that of its class. `'...'` if the `repr` of this od
runs already, and an exception of that test goes out. Else a dict with its items is made and its `repr` put between `Name(` and `)`.
However that ends, also with an exception, the od is no longer marked as one whose `repr` runs. -/
def ReprSteps (H : OW σ O N K) (self : O) (s : σ) (R : Out σ O String) : Prop :=
  ((H.od self).ow.size s = 0 → R = (.ok (H.typeName (H.typeOf self s) s ++ "()"), s)) ∧
  ((H.od self).ow.size s ≠ 0 → Then (H.reprEnter self s) R fun running s =>
    (running = true → R = (.ok "...", s)) ∧
    (running = false → ThenOr (H.dictCopy self s) (H.reprLeave self) R fun dcopy s =>
      ThenOr (H.repr dcopy s) (H.reprLeave self) R fun text s' =>
        R = (.ok (H.typeName (H.typeOf self s) s ++ "(" ++ text ++ ")"), H.reprLeave self s')))
theorem repr_iff (H : OW σ O N K) (self : O) (s : σ) (R : Out σ O String) : ReprSteps H self s R ↔ R = reprP H self s := by
  rw [← then_last (reprP H self s) R]
  simp only [reprP, ReprSteps, then_bind, then_read]
  by_cases h : (H.od self).ow.size s = 0
  · simp only [h, true_implies, ne_eq, not_true_eq_false, false_implies, and_true, ite_true, then_bind, then_read, then_pure]
    exact Iff.rfl
  · simp only [h, false_implies, ne_eq, not_false_eq_true, true_implies, true_and, ite_false, then_bind]
    refine then_congr fun r s => ?_
    cases r with
    | true => simp [then_pure]
    | false =>
      simp only [Bool.false_eq_true, false_implies, true_implies, true_and, ite_false, then_bind, then_orElse, then_read, then_change,
        then_pure]
      exact thenOr_congr fun d s => thenOr_congr fun t s => Iff.rfl

/-! ### `==` and the other comparisons -/

/-- The third argument of `tp_richcompare`. -/
inductive CmpOp
  | lt | le | eq | ne | gt | ge
  deriving DecidableEq

/-- `odict_richcompare_lock_held(v, w, op)`. `isTrue` and `isFalse` compare with the two constants. -/
def cmpP [DecidableEq O] (H : OW σ O N K) (fuel : Nat) (v w : O) (op : CmpOp) : JM σ O O := do
  if !(← read (H.isOd v)) || !(← read (H.isAnyDict w)) then return H.notImpl
  if op = .eq ∨ op = .ne then
    let cmp ← H.dictCompare v w (op = .ne)
    if !(← read (H.isOd w)) then return cmp
    if op = .eq ∧ cmp = H.bool false then return cmp
    if op = .ne ∧ cmp = H.bool true then return cmp
    let eq ← keysEqualP (H.od v).od (H.od w).od H.eqBool fuel
    return H.bool (eq == decide (op = .eq))
  else return H.notImpl

/-- The outcome `R` of `odict_richcompare_lock_held`. `NotImplemented` for every operator but `==` and `!=`, if `v` is no od, and if
`w` is neither a dict nor a frozendict, with nothing called. Else the two are compared as dicts (`dict_richcompare`), and an
exception goes out. If `w` is not an od, this is the answer, so the order does not count; also if it says that they are different.
Else the keys are compared in order (`KeysEqualSteps`): `==` is true if they are equal, and `!=` if not. -/
def CmpSteps (H : OW σ O N K) (fuel : Nat) (v w : O) (op : CmpOp) (s : σ) (R : Out σ O O) : Prop :=
  let can := H.isOd v s = true ∧ H.isAnyDict w s = true ∧ (op = .eq ∨ op = .ne)
  (¬can → R = (.ok H.notImpl, s)) ∧
  (can → Then (H.dictCompare v w (op = .ne) s) R fun cmp s =>
    let differ := H.bool (op = .ne)
    (H.isOd w s = false ∨ cmp = differ → R = (.ok cmp, s)) ∧
    (H.isOd w s = true → cmp ≠ differ → ∀ I, KeysEqualSteps (H.od v).od (H.od w).od H.eqBool fuel s I → Then I R fun eq s =>
      R = (.ok (H.bool (if op = .eq then eq else !eq)), s)))

theorem cmp_iff [DecidableEq O] (H : OW σ O N K) (fuel : Nat) (v w : O) (op : CmpOp) (s : σ) (R : Out σ O O) :
    CmpSteps H fuel v w op s R ↔ R = cmpP H fuel v w op s := by
  rw [← then_last (cmpP H fuel v w op s) R]
  simp only [cmpP, CmpSteps, keysEqual_iff, forall_eq, then_bind, then_read]
  cases h1 : H.isOd v s <;> cases h2 : H.isAnyDict w s <;> cases op <;> simp [then_pure, then_bind, then_read]
  all_goals
    refine then_congr fun cmp s => ?_
    cases h3 : H.isOd w s <;> simp [then_pure]
    split <;> simp_all [then_bind, then_pure]

/-- `odict_richcompare(v, w, op)`. -/
def richcompareP [DecidableEq O] (H : OW σ O N K) (fuel : Nat) (v w : O) (op : CmpOp) : JM σ O O :=
  critical (H.enter2 v w) H.leave2 (cmpP H fuel v w op)

/-- `CmpSteps` with the locks of both objects. -/
def RichcompareSteps (H : OW σ O N K) (fuel : Nat) (v w : O) (op : CmpOp) (s : σ) (R : Out σ O O) : Prop :=
  ∀ I, CmpSteps H fuel v w op (H.enter2 v w s) I → WithLock (H.enter2 v w) H.leave2 (fun _ => I) s R
theorem richcompare_iff [DecidableEq O] (H : OW σ O N K) (fuel : Nat) (v w : O) (op : CmpOp) (s : σ) (R : Out σ O O) :
    RichcompareSteps H fuel v w op s R ↔ R = richcompareP H fuel v w op s := by
  simp only [RichcompareSteps, cmp_iff, forall_eq, richcompareP]
  exact critical_iff (H.enter2 v w) H.leave2 (cmpP H fuel v w op) s R

end

/-! ### What is registered -/

section
abbrev ForAll (P : ∀ {σ O N K : Type} [DecidableEq O] [DecidableEq N] [DecidableEq K], OW σ O N K → Nat → Prop) : Prop :=
  ∀ (σ O N K : Type) [DecidableEq O] [DecidableEq N] [DecidableEq K] (H : OW σ O N K) (fuel : Nat), P H fuel

def SetKnownBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self key value : O) hash s R,
  SetKnownSteps (H.od self) fuel key value hash s R ↔ R = setKnownP (H.od self) fuel key value hash s
theorem setKnownBody_proven : SetKnownBody := fun _ _ _ _ _ _ _ H fuel self => setKnown_iff (H.od self) fuel
def SetItemLockedBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self key value : O) s R,
  SetItemLockedSteps (H.od self) fuel key value s R ↔ R = setItemLockedP (H.od self) fuel key value s
theorem setItemLockedBody_proven : SetItemLockedBody := fun _ _ _ _ _ _ _ H fuel self => setItemLocked_iff (H.od self) fuel
def SetItemBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self key value : O) s R,
  SetItemSteps (H.od self) fuel key value s R ↔ R = setItemP (H.od self) fuel key value s
theorem setItemBody_proven : SetItemBody := fun _ _ _ _ _ _ _ H fuel self => setItem_iff (H.od self) fuel
def DelItemLockedBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self key : O) s R, Mem (H.od self).toNodeW →
  (DelItemLockedSteps (H.od self) fuel key s R ↔ R = delItemLockedP (H.od self) fuel key s)
theorem delItemLockedBody_proven : DelItemLockedBody := fun _ _ _ _ _ _ _ H fuel self key s R M => delItemLocked_iff (H.od self) M fuel key s R
def DelItemBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self key : O) s R, Mem (H.od self).toNodeW →
  (DelItemSteps (H.od self) fuel key s R ↔ R = delItemP (H.od self) fuel key s)
theorem delItemBody_proven : DelItemBody := fun _ _ _ _ _ _ _ H fuel self key s R M => delItem_iff (H.od self) M fuel key s R
def AssSubBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self v : O) (w : Option O) s R, Mem (H.od self).toNodeW →
  (AssSubSteps (H.od self) fuel v w s R ↔ R = assSubP (H.od self) fuel v w s)
theorem assSubBody_proven : AssSubBody := fun _ _ _ _ _ _ _ H fuel self v w s R M => assSub_iff (H.od self) M fuel v w s R
def SetdefaultBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self key dflt : O) s R,
  SetdefaultSteps H fuel self key dflt s R ↔ R = setdefaultP H fuel self key dflt s
theorem setdefaultBody_proven : SetdefaultBody := fun _ _ _ _ _ _ _ => setdefault_iff
def PopBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self key : O) (dflt : Option O) s R,
  PopSteps (H.od self) fuel key dflt s R ↔ R = popP (H.od self) fuel key dflt s
theorem popBody_proven : PopBody := fun _ _ _ _ _ _ _ H fuel self => pop_iff (H.od self) fuel
def ClearBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self : O) s R, Mem (H.od self).toNodeW →
  (ClearSteps H fuel self s R ↔ R = clearP H fuel self s)
theorem clearBody_proven : ClearBody := fun _ _ _ _ _ _ _ H fuel self s R M => clear_iff H fuel self M s R
def NewOdBody : Prop := ForAll fun H _ => ∀ s R, NewOdSteps H s R ↔ R = newOdP H s
theorem newOdBody_proven : NewOdBody := fun _ _ _ _ _ _ _ H _ => newOd_iff H
def CopyBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self : O) s R, CopySteps H fuel self s R ↔ R = copyP H fuel self s
theorem copyBody_proven : CopyBody := fun _ _ _ _ _ _ _ => copy_iff
def MoveBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (self key : O) (last : Bool) s R, Mem (H.od self).toNodeW →
  (MoveSteps H fuel self key last s R ↔ R = moveP H fuel self key last s)
theorem moveBody_proven : MoveBody := fun _ _ _ _ _ _ _ H fuel self key last s R M => move_iff H fuel self key last M s R
def SizeofBody : Prop := ForAll fun {_ O _ _} _ _ _ H _ => ∀ (self : O) s R, SizeofSteps (H.od self) s R ↔ R = sizeofP (H.od self) s
theorem sizeofBody_proven : SizeofBody := fun _ _ _ _ _ _ _ H _ self => sizeof_iff (H.od self)
def ReduceBody : Prop := ForAll fun {_ O _ _} _ _ _ H _ => ∀ (od : O) s R, ReduceSteps H od s R ↔ R = reduceP H od s
theorem reduceBody_proven : ReduceBody := fun _ _ _ _ _ _ _ H _ => reduce_iff H
def ReprBody : Prop := ForAll fun {_ O _ _} _ _ _ H _ => ∀ (self : O) s R, ReprSteps H self s R ↔ R = reprP H self s
theorem reprBody_proven : ReprBody := fun _ _ _ _ _ _ _ H _ => repr_iff H
def CmpBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (v w : O) (op : CmpOp) s R, CmpSteps H fuel v w op s R ↔ R = cmpP H fuel v w op s
theorem cmpBody_proven : CmpBody := fun _ _ _ _ _ _ _ => cmp_iff
def RichcompareBody : Prop := ForAll fun {_ O _ _} _ _ _ H fuel => ∀ (v w : O) (op : CmpOp) s R,
  RichcompareSteps H fuel v w op s R ↔ R = richcompareP H fuel v w op s
theorem richcompareBody_proven : RichcompareBody := fun _ _ _ _ _ _ _ => richcompare_iff
end

end PyLean.DictSet.OdObj
