import PyLean.JsonMod.AnyTape
import PyLean.TypeObj.MethObj

/-!
Functions of Objects/odictobject.c (CPython 3.15.2) over any keys and any dict: `_odict_get_index_raw` (:536-555),
`_odict_find_node_hash` (:619-631), `_odict_find_node` (:634-650), `_odict_popkey_hash` (:1080-1113), `OrderedDict.popitem`
(:1157-1178), the two steps of an iterator (:1740-1790 with :1793-1805, :1808-1863) and `odict_dealloc` (:1424-1434).

The list of nodes, the table `od_fast_nodes`, the dict and the iterator are in the state, which is of any type. An operation
that can run Python code (`__hash__`, `__eq__` in a lookup, a finalizer) is any function of the state: it can raise, change
anything, the iterator that is stepped too, and answer differently the next time. Fields are read when the C code reads them.
A statement holds of exactly one function (`_unique`).

What is not said here, because C says nothing about it either:
* `_odict_get_index_raw` takes `ma_keys` before the lookup (:540) and reads `dk_nentries` of that object after it (:549). `keys`
  and `nentries` have the same order; whether the object is still there after a lookup that changed the dict is no claim.
* `_odict_popkey_hash` hands `failobj` to `Py_NewRef` (:1098) also if it is NULL. That is `newRefNull`, of which nothing is said;
  bugs/dictset-odict-stale-fast-nodes.yaml has the case.
* `odictiter_iternext_lock_held` reads `di_odict` again after the step (:1822). The world has one od.
* `MemoryError`, but for the new tuple of `items()`.
-/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The fields of an `odictiterobject` that change: `di_odict` is there, `di_current`, `di_size`, `di_state`. -/
structure It (O : Type) where
  od : Bool
  cur : Option O
  size : Int
  st : Nat
  deriving DecidableEq

/-- `di->kind`. `items()` has both `_odict_ITER_KEYS` and `_odict_ITER_VALUES`. -/
structure Kind where
  keys : Bool
  values : Bool
  reversed : Bool
  deriving DecidableEq

/-- What the functions use: `N` are pointers to nodes, `K` pointers to keys objects of the dict. -/
structure OdWorld (σ O N K : Type) where
  /-- The exception of `PyErr_SetObject(PyExc_KeyError, key)`; `none` is NULL. -/
  keyError : Option O → Exn O
  /-- `_Py_dict_lookup(od, key, hash)`: an index, or `none` for `DKIX_EMPTY`; it raises for `DKIX_ERROR`. -/
  lookup : O → Int → JM σ O (Option Nat)
  /-- `ma_keys`, and `dk_nentries` of a keys object. -/
  keys : σ → K
  nentries : K → σ → Nat
  /-- `_odict_get_index`: `_odict_get_index_raw` after `_odict_resize`, if the table is of another keys object. -/
  getIndex : O → Int → JM σ O Nat
  /-- `od_fast_nodes[i]`. -/
  fastAt : Nat → σ → Option N
  first : σ → Option N
  last : σ → Option N
  next : N → σ → Option N
  prev : N → σ → Option N
  key : N → σ → O
  hashOf : N → σ → Int
  /-- `od_state` and `PyODict_SIZE`. -/
  odState : σ → Nat
  size : σ → Nat
  /-- `PyObject_Hash`. -/
  hash : O → JM σ O Int
  /-- `_odict_clear_node(od, node, key, hash)`. -/
  clearNode : N → O → Int → JM σ O Unit
  /-- `_PyDict_Pop_KnownHash(od, key, hash, &value)`: `none` if it returns 0. -/
  dictPop : O → Int → JM σ O (Option O)
  /-- `Py_NewRef(NULL)`. -/
  newRefNull : JM σ O O
  /-- `PyDict_GetItemRef(od, key, &value)`: `none` if it returns 0. -/
  getItemRef : O → JM σ O (Option O)
  /-- The iterator that is stepped. -/
  it : σ → It O
  setIt : It O → σ → σ
  /-- `_PyObject_IsUniquelyReferenced(di_result)`, the reuse of `di_result` (:1838-1847), which can run finalizers of the old
  items, and `_PyTuple_FromPairSteal`. -/
  resultFree : σ → Bool
  recycle : O → O → JM σ O O
  newPair : O → O → JM σ O O

section
variable {σ O N K α β : Type}

def read (f : σ → α) : JM σ O α := fun s => (.ok (f s), s)
def change (f : σ → σ) : JM σ O Unit := fun s => (.ok (), f s)
/-- `f` is done if `m` raises. -/
def orElse (m : JM σ O α) (f : σ → σ) : JM σ O α := fun s => match m s with
  | (.error e, s) => (.error e, f s)
  | r => r

/-- After an exception of the step, `f` is done and it goes out; after a value the rest holds. -/
def ThenOr (r : Out σ O α) (f : σ → σ) (R : Out σ O β) (k : α → σ → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → R = (.error e, f s)) ∧ ∀ a s, r = (.ok a, s) → k a s

theorem then_read (f : σ → α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) : Then ((read f : JM σ O α) s) R k ↔ k (f s) s :=
  then_ok _ _ _ _
theorem then_change (f : σ → σ) (s : σ) (R : Out σ O β) (k : Unit → σ → Prop) : Then ((change f : JM σ O Unit) s) R k ↔ k () (f s) :=
  then_ok _ _ _ _
theorem then_orElse (m : JM σ O α) (f : σ → σ) (s : σ) (R : Out σ O β) (k : α → σ → Prop) :
    Then (orElse m f s) R k ↔ ThenOr (m s) f R k := by
  unfold orElse ThenOr
  rcases m s with ⟨e | a, s1⟩
  · simp only [then_error]; simp
  · simp only [then_ok]; simp
theorem is_pure (a : α) (s : σ) (R : Out σ O α) : R = (pure a : JM σ O α) s ↔ R = (.ok a, s) := Iff.rfl
theorem thenOr_congr {r : Out σ O α} {f : σ → σ} {R : Out σ O β} {k k' : α → σ → Prop} (h : ∀ a s, k a s ↔ k' a s) :
    ThenOr r f R k ↔ ThenOr r f R k' := by
  have : k = k' := by funext a s; exact propext (h a s)
  rw [this]

/-! ### The lookups -/

/-- `_odict_get_index_raw(od, key, hash)`. -/
def indexRawP (W : OdWorld σ O N K) (key : O) (hash : Int) : JM σ O Nat := do
  let keys ← read W.keys
  match ← W.lookup key hash with
  | none => read (W.nentries keys)
  | some ix => pure ix

/-- The outcome `R` of `_odict_get_index_raw`: the index of the entry that the lookup finds; for a key that is not there the
`dk_nentries` of the keys object from before the lookup; -1 with the exception of the lookup. -/
def IndexRawSteps (W : OdWorld σ O N K) (key : O) (hash : Int) (s : σ) (R : Out σ O Nat) : Prop :=
  let keys := W.keys s
  Then (W.lookup key hash s) R fun ix s =>
    (∀ i, ix = some i → R = (.ok i, s)) ∧ (ix = none → R = (.ok (W.nentries keys s), s))

theorem indexRaw_iff (W : OdWorld σ O N K) (key : O) (hash : Int) (s : σ) (R : Out σ O Nat) :
    IndexRawSteps W key hash s R ↔ R = indexRawP W key hash s := by
  rw [← then_last (indexRawP W key hash s) R]
  simp only [indexRawP, IndexRawSteps, then_bind, then_read]
  refine then_congr fun ix s => ?_
  cases ix <;> simp [then_read, then_pure]

/-- `_odict_find_node_hash(od, key, hash)`. -/
def findHashP (W : OdWorld σ O N K) (key : O) (hash : Int) : JM σ O (Option N) := do
  if (← read W.first).isNone then return none
  let i ← W.getIndex key hash
  read (W.fastAt i)

/-- The outcome `R` of `_odict_find_node_hash`: NULL without any lookup if the list is empty; NULL with the exception of the
lookup or of the resize; else `od_fast_nodes` at the index. -/
def FindHashSteps (W : OdWorld σ O N K) (key : O) (hash : Int) (s : σ) (R : Out σ O (Option N)) : Prop :=
  (W.first s = none → R = (.ok none, s)) ∧
  (W.first s ≠ none → Then (W.getIndex key hash s) R fun i s => R = (.ok (W.fastAt i s), s))

theorem findHash_iff (W : OdWorld σ O N K) (key : O) (hash : Int) (s : σ) (R : Out σ O (Option N)) :
    FindHashSteps W key hash s R ↔ R = findHashP W key hash s := by
  rw [← then_last (findHashP W key hash s) R]
  simp only [findHashP, FindHashSteps, then_bind, then_read]
  cases W.first s <;> simp [then_pure, then_bind, then_read]

/-- `_odict_find_node(od, key)`. -/
def findP (W : OdWorld σ O N K) (key : O) : JM σ O (Option N) := do
  if (← read W.first).isNone then return none
  let hash ← W.hash key
  let i ← W.getIndex key hash
  read (W.fastAt i)

/-- The outcome `R` of `_odict_find_node`: NULL if the list is empty, with no call of `hash`; else `hash(key)`, once, and what
`_odict_find_node_hash` does; an exception of `hash` goes out before any lookup. -/
def FindSteps (W : OdWorld σ O N K) (key : O) (s : σ) (R : Out σ O (Option N)) : Prop :=
  (W.first s = none → R = (.ok none, s)) ∧
  (W.first s ≠ none → Then (W.hash key s) R fun hash s => Then (W.getIndex key hash s) R fun i s => R = (.ok (W.fastAt i s), s))

theorem find_iff (W : OdWorld σ O N K) (key : O) (s : σ) (R : Out σ O (Option N)) :
    FindSteps W key s R ↔ R = findP W key s := by
  rw [← then_last (findP W key s) R]
  simp only [findP, FindSteps, then_bind, then_read]
  cases W.first s <;> simp [then_pure, then_bind, then_read]

/-! ### `pop` and `popitem` -/

/-- `_odict_popkey_hash(od, key, failobj, hash)`; `none` is a NULL `failobj`. -/
def popkeyP (W : OdWorld σ O N K) (key : O) (failobj : Option O) (hash : Int) : JM σ O O := do
  match ← findHashP W key hash with
  | some node =>
    W.clearNode node key hash
    match ← W.dictPop key hash with
    | some value => pure value
    | none => match failobj with
      | some f => pure f
      | none => W.newRefNull
  | none => match failobj with
    | some f => pure f
    | none => raise (W.keyError (some key))

/-- The outcome `R` of `_odict_popkey_hash`. The node is looked up (`FindHashSteps`), and an exception of that goes out with
nothing popped.

- There is a node: first it is cleared; an exception of that goes out, with the dict as it is. Then the dict pops the key: its
  value is the result. If the dict has no such key, the result is `failobj`; for NULL that is `Py_NewRef(NULL)`.
- There is none: `failobj`, or `KeyError(key)` for NULL; the dict is not touched. -/
def PopkeySteps (W : OdWorld σ O N K) (key : O) (failobj : Option O) (hash : Int) (s : σ) (R : Out σ O O) : Prop :=
  Then (findHashP W key hash s) R fun node s =>
    (∀ n, node = some n → Then (W.clearNode n key hash s) R fun _ s => Then (W.dictPop key hash s) R fun value s =>
      (∀ v, value = some v → R = (.ok v, s)) ∧
      (value = none → ∀ f, failobj = some f → R = (.ok f, s)) ∧
      (value = none → failobj = none → R = W.newRefNull s)) ∧
    (node = none → ∀ f, failobj = some f → R = (.ok f, s)) ∧
    (node = none → failobj = none → R = (.error (W.keyError (some key)), s))

theorem popkey_iff (W : OdWorld σ O N K) (key : O) (failobj : Option O) (hash : Int) (s : σ) (R : Out σ O O) :
    PopkeySteps W key failobj hash s R ↔ R = popkeyP W key failobj hash s := by
  rw [← then_last (popkeyP W key failobj hash s) R]
  simp only [popkeyP, PopkeySteps, then_bind]
  refine then_congr fun node s => ?_
  cases node with
  | none => cases failobj <;> simp [then_pure, then_raise]
  | some n =>
    simp only [then_bind, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
    refine then_congr fun _ s => then_congr fun value s => ?_
    cases value <;> cases failobj <;> simp [then_pure, then_last, is_pure]

/-- `od.popitem(last)`. A list with a first node has a last one, a type invariant. -/
def popitemP (W : OdWorld σ O N K) (last : Bool) : JM σ O (O × O) := do
  match ← read W.first with
  | none => raise (.py (.keyError "'dictionary is empty'"))
  | some first =>
    let node ← read fun s => if last then (W.last s).getD first else first
    let key ← read (W.key node)
    let hash ← read (W.hashOf node)
    let value ← popkeyP W key none hash
    return (key, value)

/-- The outcome `R` of `od.popitem(last)`: `KeyError('dictionary is empty')` for an empty list; else the key and the hash of the
last node, or of the first one for a false `last`, and the pair of this key and what `_odict_popkey_hash` gives for it without a
`failobj`; its exceptions go out. No `hash` is called. -/
def PopitemSteps (W : OdWorld σ O N K) (last : Bool) (s : σ) (R : Out σ O (O × O)) : Prop :=
  (W.first s = none → R = (.error (.py (.keyError "'dictionary is empty'")), s)) ∧
  ∀ first, W.first s = some first →
    let node := if last then (W.last s).getD first else first
    Then (popkeyP W (W.key node s) none (W.hashOf node s) s) R fun value s' => R = (.ok (W.key node s, value), s')

theorem popitem_iff (W : OdWorld σ O N K) (last : Bool) (s : σ) (R : Out σ O (O × O)) :
    PopitemSteps W last s R ↔ R = popitemP W last s := by
  rw [← then_last (popitemP W last s) R]
  simp only [popitemP, PopitemSteps, then_bind, then_read]
  cases W.first s with
  | none => simp [then_raise]
  | some f => simp only [then_bind, then_read, then_pure]; simp

/-! ### The iterator -/

/-- `Py_CLEAR(di->di_odict)`, `Py_CLEAR(di->di_current)`. -/
def dropOd (W : OdWorld σ O N K) (s : σ) : σ := W.setIt { W.it s with od := false } s
def dropCur (W : OdWorld σ O N K) (s : σ) : σ := W.setIt { W.it s with cur := none } s

/-- `odictiter_nextkey(di)`, :1793-1805, with `odictiter_nextkey_lock_held`; `none` is NULL without an exception. -/
def nextkeyP (W : OdWorld σ O N K) (rev : Bool) : JM σ O (Option O) := do
  if (← read W.it).od = false then return none
  match (← read W.it).cur with
  | none =>
    change (dropOd W)
    return none
  | some cur =>
    if (← read W.odState) ≠ (← read W.it).st then
      change (dropOd W)
      raise (.py (.named "RuntimeError" "OrderedDict mutated during iteration"))
    else if (← read W.it).size ≠ (← read W.size) then
      change fun s => W.setIt { W.it s with size := -1 } s
      raise (.py (.named "RuntimeError" "OrderedDict changed size during iteration"))
    else match ← orElse (findP W cur) (dropCur W) with
      | none =>
        let cur ← read fun s => (W.it s).cur
        change (dropCur W)
        raise (W.keyError cur)
      | some node =>
        let key ← read fun s => (W.it s).cur
        change fun s => W.setIt { W.it s with cur := (if rev then W.prev node s else W.next node s).map fun n => W.key n s } s
        return key

/-- The outcome `R` of a step of the iterator that gives a key.

- The od was let go before: the end, and nothing changes.
- No current key: the end, and the od is let go.
- `od_state` is not `di_state`: `RuntimeError('OrderedDict mutated during iteration')`, and the od is let go, so the next step is
  the end.
- `di_size` is not the size of the od: `RuntimeError('OrderedDict changed size during iteration')`, and `di_size` is -1, so every
  later step is the same as long as `od_state` is.
- Else the node of the current key is looked up (`FindSteps`). An exception of that goes out, and there is no current key any
  more; `KeyError(key)` if there is no node, the same. With a node, the current key is the result, and the new one is that of the
  node after it, or before it if the iterator goes backwards; no key after the last one. -/
def NextkeySteps (W : OdWorld σ O N K) (rev : Bool) (s : σ) (R : Out σ O (Option O)) : Prop :=
  let di := W.it s
  (di.od = false → R = (.ok none, s)) ∧
  (di.od = true → di.cur = none → R = (.ok none, dropOd W s)) ∧
  ∀ cur, di.od = true → di.cur = some cur →
    (W.odState s ≠ di.st → R = (.error (.py (.named "RuntimeError" "OrderedDict mutated during iteration")), dropOd W s)) ∧
    (W.odState s = di.st → di.size ≠ W.size s →
      R = (.error (.py (.named "RuntimeError" "OrderedDict changed size during iteration")), W.setIt { di with size := -1 } s)) ∧
    (W.odState s = di.st → di.size = W.size s → ThenOr (findP W cur s) (dropCur W) R fun node s =>
      (node = none → R = (.error (W.keyError (W.it s).cur), dropCur W s)) ∧
      ∀ n, node = some n → R = (.ok (W.it s).cur,
        W.setIt { W.it s with cur := (if rev then W.prev n s else W.next n s).map fun n => W.key n s } s))

theorem nextkey_iff (W : OdWorld σ O N K) (rev : Bool) (s : σ) (R : Out σ O (Option O)) :
    NextkeySteps W rev s R ↔ R = nextkeyP W rev s := by
  rw [← then_last (nextkeyP W rev s) R]
  simp only [nextkeyP, NextkeySteps, then_bind, then_read]
  cases h1 : (W.it s).od with
  | false => simp [then_pure]
  | true =>
    cases h2 : (W.it s).cur with
    | none => simp [then_pure, then_bind, then_read, then_change, h2]
    | some cur =>
      simp only [then_bind, then_read, h2, Bool.true_eq_false, ite_false, false_implies, true_and, true_implies,
        Option.some.injEq, forall_eq', reduceCtorEq]
      by_cases h3 : W.odState s = (W.it s).st
      · simp only [h3, ne_eq, not_true_eq_false, ite_false, false_implies, true_and, true_implies, then_bind, then_read]
        by_cases h4 : (W.it s).size = W.size s
        · simp only [h4, not_true_eq_false, ite_false, false_implies, true_and, true_implies, then_bind, then_orElse]
          refine thenOr_congr fun node s => ?_
          cases node <;> simp [then_pure, then_bind, then_read, then_change, then_raise]
        · simp [h4, h1, h2, then_bind, then_change, then_raise]
      · simp [h3, then_bind, then_change, then_raise]

/-- Both are let go, `error:` of `odictiter_iternext_lock_held`. -/
def dropBoth (W : OdWorld σ O N K) (s : σ) : σ := dropOd W (dropCur W s)

/-- `next(di)`, `odictiter_iternext_lock_held`. -/
def iternextP (W : OdWorld σ O N K) (kind : Kind) : JM σ O (Option O) := do
  match ← nextkeyP W kind.reversed with
  | none => return none
  | some key =>
    if kind.values = false then return some key
    match ← orElse (W.getItemRef key) (dropBoth W) with
    | none =>
      change (dropBoth W)
      raise (W.keyError (some key))
    | some value =>
      if kind.keys = false then return some value
      if ← read W.resultFree then return some (← W.recycle key value)
      return some (← orElse (W.newPair key value) (dropBoth W))

/-- The outcome `R` of `next(di)`: the step of `NextkeySteps`, whose end and exceptions go out. An iterator over keys gives the
key. Else the value is looked up in the dict; an exception of that, or `KeyError(key)` if there is no entry, goes out, and the
iterator has neither an od nor a current key any more, so every later step is the end. An iterator over values gives the value; one
over items gives the pair `(key, value)`: the tuple of the step before, filled again, if nothing else refers to it, and a new one
otherwise. -/
def IternextSteps (W : OdWorld σ O N K) (kind : Kind) (s : σ) (R : Out σ O (Option O)) : Prop :=
  Then (nextkeyP W kind.reversed s) R fun key s =>
    (key = none → R = (.ok none, s)) ∧
    ∀ k, key = some k →
      (kind.values = false → R = (.ok (some k), s)) ∧
      (kind.values = true → ThenOr (W.getItemRef k s) (dropBoth W) R fun value s =>
        (value = none → R = (.error (W.keyError (some k)), dropBoth W s)) ∧
        ∀ v, value = some v →
          (kind.keys = false → R = (.ok (some v), s)) ∧
          (kind.keys = true → W.resultFree s = true → Then (W.recycle k v s) R fun t s => R = (.ok (some t), s)) ∧
          (kind.keys = true → W.resultFree s = false → ThenOr (W.newPair k v s) (dropBoth W) R fun t s => R = (.ok (some t), s)))

theorem iternext_iff (W : OdWorld σ O N K) (kind : Kind) (s : σ) (R : Out σ O (Option O)) :
    IternextSteps W kind s R ↔ R = iternextP W kind s := by
  rw [← then_last (iternextP W kind s) R]
  simp only [iternextP, IternextSteps, then_bind]
  refine then_congr fun key s => ?_
  cases key with
  | none => simp [then_pure]
  | some k =>
    cases h1 : kind.values with
    | false => simp [then_pure]
    | true =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', Bool.true_eq_false, ite_false, true_implies,
        then_bind, then_orElse]
      refine thenOr_congr fun value s => ?_
      cases value with
      | none => simp [then_bind, then_change, then_raise]
      | some v =>
        cases h2 : kind.keys with
        | false => simp [then_pure]
        | true =>
          cases h3 : W.resultFree s <;> simp [then_bind, then_read, h3, then_pure, then_orElse]

/-! ### One function each -/

def IndexRawIs (f : {σ O N K : Type} → OdWorld σ O N K → O → Int → JM σ O Nat) : Prop :=
  ∀ (σ O N K : Type) (W : OdWorld σ O N K) (key : O) (hash : Int) (s : σ), IndexRawSteps W key hash s (f W key hash s)
def FindHashIs (f : {σ O N K : Type} → OdWorld σ O N K → O → Int → JM σ O (Option N)) : Prop :=
  ∀ (σ O N K : Type) (W : OdWorld σ O N K) (key : O) (hash : Int) (s : σ), FindHashSteps W key hash s (f W key hash s)
def FindIs (f : {σ O N K : Type} → OdWorld σ O N K → O → JM σ O (Option N)) : Prop :=
  ∀ (σ O N K : Type) (W : OdWorld σ O N K) (key : O) (s : σ), FindSteps W key s (f W key s)
def PopkeyIs (f : {σ O N K : Type} → OdWorld σ O N K → O → Option O → Int → JM σ O O) : Prop :=
  ∀ (σ O N K : Type) (W : OdWorld σ O N K) (key : O) (failobj : Option O) (hash : Int) (s : σ),
    PopkeySteps W key failobj hash s (f W key failobj hash s)
def PopitemIs (f : {σ O N K : Type} → OdWorld σ O N K → Bool → JM σ O (O × O)) : Prop :=
  ∀ (σ O N K : Type) (W : OdWorld σ O N K) (last : Bool) (s : σ), PopitemSteps W last s (f W last s)
def NextkeyIs (f : {σ O N K : Type} → OdWorld σ O N K → Bool → JM σ O (Option O)) : Prop :=
  ∀ (σ O N K : Type) (W : OdWorld σ O N K) (rev : Bool) (s : σ), NextkeySteps W rev s (f W rev s)
def IternextIs (f : {σ O N K : Type} → OdWorld σ O N K → Kind → JM σ O (Option O)) : Prop :=
  ∀ (σ O N K : Type) (W : OdWorld σ O N K) (kind : Kind) (s : σ), IternextSteps W kind s (f W kind s)

theorem indexRaw_is : IndexRawIs indexRawP := fun _ _ _ _ W k h s => (indexRaw_iff W k h s _).2 rfl
theorem findHash_is : FindHashIs findHashP := fun _ _ _ _ W k h s => (findHash_iff W k h s _).2 rfl
theorem find_is : FindIs findP := fun _ _ _ _ W k s => (find_iff W k s _).2 rfl
theorem popkey_is : PopkeyIs popkeyP := fun _ _ _ _ W k f h s => (popkey_iff W k f h s _).2 rfl
theorem popitem_is : PopitemIs popitemP := fun _ _ _ _ W l s => (popitem_iff W l s _).2 rfl
theorem nextkey_is : NextkeyIs nextkeyP := fun _ _ _ _ W r s => (nextkey_iff W r s _).2 rfl
theorem iternext_is : IternextIs iternextP := fun _ _ _ _ W k s => (iternext_iff W k s _).2 rfl

theorem indexRaw_unique {f : {σ O N K : Type} → OdWorld σ O N K → O → Int → JM σ O Nat} (h : IndexRawIs f) (W : OdWorld σ O N K)
    (key : O) (hash : Int) (s : σ) : f W key hash s = indexRawP W key hash s := (indexRaw_iff W _ _ s _).1 (h _ _ _ _ W key hash s)
theorem findHash_unique {f : {σ O N K : Type} → OdWorld σ O N K → O → Int → JM σ O (Option N)} (h : FindHashIs f)
    (W : OdWorld σ O N K) (key : O) (hash : Int) (s : σ) : f W key hash s = findHashP W key hash s :=
  (findHash_iff W _ _ s _).1 (h _ _ _ _ W key hash s)
theorem find_unique {f : {σ O N K : Type} → OdWorld σ O N K → O → JM σ O (Option N)} (h : FindIs f) (W : OdWorld σ O N K)
    (key : O) (s : σ) : f W key s = findP W key s := (find_iff W _ s _).1 (h _ _ _ _ W key s)
theorem popkey_unique {f : {σ O N K : Type} → OdWorld σ O N K → O → Option O → Int → JM σ O O} (h : PopkeyIs f)
    (W : OdWorld σ O N K) (key : O) (failobj : Option O) (hash : Int) (s : σ) :
    f W key failobj hash s = popkeyP W key failobj hash s := (popkey_iff W _ _ _ s _).1 (h _ _ _ _ W key failobj hash s)
theorem popitem_unique {f : {σ O N K : Type} → OdWorld σ O N K → Bool → JM σ O (O × O)} (h : PopitemIs f) (W : OdWorld σ O N K)
    (last : Bool) (s : σ) : f W last s = popitemP W last s := (popitem_iff W _ s _).1 (h _ _ _ _ W last s)
theorem nextkey_unique {f : {σ O N K : Type} → OdWorld σ O N K → Bool → JM σ O (Option O)} (h : NextkeyIs f)
    (W : OdWorld σ O N K) (rev : Bool) (s : σ) : f W rev s = nextkeyP W rev s := (nextkey_iff W _ s _).1 (h _ _ _ _ W rev s)
theorem iternext_unique {f : {σ O N K : Type} → OdWorld σ O N K → Kind → JM σ O (Option O)} (h : IternextIs f)
    (W : OdWorld σ O N K) (kind : Kind) (s : σ) : f W kind s = iternextP W kind s := (iternext_iff W _ s _).1 (h _ _ _ _ W kind s)

end

/-! ### What is registered: the program is the function that its statement fixes -/

def IndexRawBody : Prop := IndexRawIs indexRawP
theorem indexRawBody_proven : IndexRawBody := indexRaw_is
def FindHashBody : Prop := FindHashIs findHashP
theorem findHashBody_proven : FindHashBody := findHash_is
def FindBody : Prop := FindIs findP
theorem findBody_proven : FindBody := find_is
def PopkeyBody : Prop := PopkeyIs popkeyP
theorem popkeyBody_proven : PopkeyBody := popkey_is
def PopitemBody : Prop := PopitemIs popitemP
theorem popitemBody_proven : PopitemBody := popitem_is
def NextkeyBody : Prop := NextkeyIs nextkeyP
theorem nextkeyBody_proven : NextkeyBody := nextkey_is
def IternextBody : Prop := IternextIs iternextP
theorem iternextBody_proven : IternextBody := iternext_is

/-! ### `odict_dealloc` -/

open PyLean.TypeObj.MethObj (WRef ftClearWeakrefs clearWeakRefs)

section
variable {σ α : Type}

/-- What `odict_dealloc` lets go. `drop` is `Py_DECREF` of an object, which for a last reference can run anything. -/
structure DeadOd (σ α : Type) where
  drop : α → σ → σ
  /-- `od_inst_dict`, `None` for NULL. -/
  instDict : Option α
  /-- `od_weakreflist` when it is read, and the keys of the nodes. -/
  weakrefs : σ → List (WRef σ α)
  nodeKeys : List α
  /-- `PyDict_Type.tp_dealloc`: the entries of the dict are let go. -/
  dictDealloc : σ → σ

/-- `odict_dealloc`: the `__dict__` (:1429), the weak references (:1430), the nodes (:1432) and the dict (:1433). The second value
has the exceptions that `sys.unraisablehook` gets from the callbacks. -/
def odictDealloc (d : DeadOd σ α) (s : σ) : σ × List (TypeObj.ObjProto.Exn α) :=
  let s := match d.instDict with | none => s | some o => d.drop o s
  let (s, xs) := ftClearWeakrefs (d.weakrefs s) s
  let s := d.nodeKeys.foldl (fun s k => d.drop k s) s
  (d.dictDealloc s, xs)

/-- One weak reference: a callback runs with the reference already dead, on the state the one before left; its exception is kept
and stops nothing. -/
def callback (acc : σ × List (TypeObj.ObjProto.Exn α)) : WRef σ α → σ × List (TypeObj.ObjProto.Exn α)
  | .basic => acc
  | .cb f => ((f false acc.1).1, acc.2 ++ (f false acc.1).2.toList)

/-- First the `__dict__` of the od is let go, then the callbacks of the weak references that there are run in the order of their
list, and only then are the keys of the nodes let go, first to last, and the dict last. -/
def DeallocIs (F : ∀ {σ α : Type}, DeadOd σ α → σ → σ × List (TypeObj.ObjProto.Exn α)) : Prop :=
  ∀ (σ α : Type) (d : DeadOd σ α) (s : σ),
    let s1 := d.instDict.toList.foldl (fun s o => d.drop o s) s
    let after := (d.weakrefs s1).foldl callback (s1, [])
    F d s = (d.dictDealloc (d.nodeKeys.foldl (fun s k => d.drop k s) after.1), after.2)

theorem clear_fold : ∀ (l : List (WRef σ α)) (s : σ) (xs : List (TypeObj.ObjProto.Exn α)),
    l.foldl callback (s, xs) = ((clearWeakRefs l s).1, xs ++ (clearWeakRefs l s).2)
  | [], s, xs => by simp [clearWeakRefs]
  | .basic :: l, s, xs => clear_fold l s xs
  | .cb f :: l, s, xs => by
    simp only [List.foldl_cons, callback, clearWeakRefs]
    rw [clear_fold l]
    simp

theorem dealloc_is : DeallocIs @odictDealloc := by
  intro σ α d s
  have h (l : List (WRef σ α)) (s : σ) : ftClearWeakrefs l s = l.foldl callback (s, []) := by
    rw [clear_fold l s []]
    cases l <;> simp [ftClearWeakrefs, clearWeakRefs]
  simp only [odictDealloc, h]
  cases d.instDict <;> rfl

def DeallocBody : Prop := DeallocIs @odictDealloc
theorem deallocBody_proven : DeallocBody := dealloc_is

end
end PyLean.DictSet.OdObj
