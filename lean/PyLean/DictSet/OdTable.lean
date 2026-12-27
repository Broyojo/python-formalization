import PyLean.DictSet.OdNode

/-!
The functions of OdNode.lean that call others: the table `od_fast_nodes`, a new node, a node that goes, all nodes that go, and the
comparison of the keys of two ods (Objects/odictobject.c:561-615, 682-716, 762-863, CPython 3.15.2). A loop over the nodes has
`fuel` passes, and the statements are for every `fuel`: `Exn.fuel` is no outcome of Python.

C code tests in `_odict_add_new_node` (:691-692) and `_odict_clear_node` (:777) whether an exception is set after a negative index.
Every such index comes with one: `_odict_get_index_raw` gives -1 only for `DKIX_ERROR`, and `_odict_resize` after an exception or
`PyErr_NoMemory`. So these tests always go one way.
-/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- What the functions use. `ow` has the dict and the keys (OdObj.lean); its accessors of the list, `getIndex` and `clearNode` are
not used, `full` puts the functions of this file there. -/
structure NodeW (σ O N K : Type) where
  ow : OdWorld σ O N K
  /-- `dk_log2_size` of a keys object. -/
  log2 : K → σ → Nat
  /-- The fields of the od and of the nodes. -/
  od : σ → OdF O N K
  setOd : OdF O N K → σ → σ
  /-- `PyMem_NEW` of a table and `PyMem_Malloc` of a node: a `MemoryError`, or a node that is in no list. -/
  newTable : Nat → JM σ O Unit
  newNode : JM σ O N
  /-- `Py_DECREF` of the key of a node, which can run anything. -/
  drop : O → σ → σ

section
variable {σ O N K : Type} [DecidableEq N] [DecidableEq K]

def modOd (W : NodeW σ O N K) (f : OdF O N K → OdF O N K) (s : σ) : σ := W.setOd (f (W.od s)) s

/-! ### The table -/

/-- One pass of `_odict_FOREACH` in `_odict_resize` (:578-586): the node, and the table so far. -/
def fillPass (W : NodeW σ O N K) : Option N × (Nat → Option N) → JM σ O ((Option N × (Nat → Option N)) ⊕ (Nat → Option N))
  | (none, t) => pure (.inr t)
  | (some n, t) => do
    let key ← read fun s => (W.od s).key n
    let hash ← read fun s => (W.od s).hash n
    let i ← indexRawP W.ow key hash
    let next ← read fun s => (W.od s).next n
    pure (.inl (next, upd t i (some n)))

/-- `_odict_resize(od)`. -/
def resizeP (W : NodeW σ O N K) (fuel : Nat) : JM σ O Unit := do
  let size ← read fun s => 2 ^ W.log2 (W.ow.keys s) s
  W.newTable size
  let first ← read fun s => (W.od s).first
  let table ← whileX (fillPass W) fuel (first, fun _ => none)
  change fun s => modOd W (fun od => { od with fast := table, fastSize := size, sentinel := some (W.ow.keys s) }) s

/-- The outcome `R` of `_odict_resize`. The size is that of the index table of the dict, read first. A new table of this size is
made; `MemoryError` goes out. Then every node, from `od_first` on, is put into the new table at the index that the lookup of its key
and stored hash gives (`_odict_get_index_raw`); an exception of a lookup goes out, and the od has its old table still. After the
last node the od gets the new table, its size, and the keys object that the dict has now as `od_resize_sentinel`. -/
def ResizeSteps (W : NodeW σ O N K) (fuel : Nat) (s : σ) (R : Out σ O Unit) : Prop :=
  let size := 2 ^ W.log2 (W.ow.keys s) s
  Then (W.newTable size s) R fun _ s =>
    LoopThen (fun (x : Option N × (Nat → Option N)) s again k =>
        (x.1 = none → k x.2 s) ∧
        ∀ n, x.1 = some n → Then (indexRawP W.ow ((W.od s).key n) ((W.od s).hash n) s) R fun i s =>
          again ((W.od s).next n, upd x.2 i (some n)) s)
      R (fun (table : Nat → Option N) s =>
        R = (.ok (), W.setOd { W.od s with fast := table, fastSize := size, sentinel := some (W.ow.keys s) } s))
      fuel ((W.od s).first, fun _ => none) s

omit [DecidableEq N] [DecidableEq K] in
theorem resize_iff (W : NodeW σ O N K) (fuel : Nat) (s : σ) (R : Out σ O Unit) : ResizeSteps W fuel s R ↔ R = resizeP W fuel s := by
  rw [← then_last (resizeP W fuel s) R]
  simp only [resizeP, ResizeSteps, then_bind, then_read, then_change]
  refine then_congr fun _ s => ?_
  refine loop_iff id (fun x s again => ?_) fuel _ s
  obtain ⟨o, t⟩ := x
  cases o with
  | none => simp [fillPass, then_pure, onward]
  | some n => simp [fillPass, then_pure, then_bind, then_read, onward]

/-- `_odict_get_index(od, key, hash)`. -/
def getIndexP (W : NodeW σ O N K) (fuel : Nat) (key : O) (hash : Int) : JM σ O Nat := do
  let keys ← read W.ow.keys
  let stale ← read fun s => decide ((W.od s).sentinel ≠ some keys) || decide ((W.od s).fastSize ≠ 2 ^ W.log2 keys s)
  if stale then resizeP W fuel
  indexRawP W.ow key hash

/-- The outcome `R` of `_odict_get_index`: if the table was made for another keys object, or has another size than the index table
of this one, `_odict_resize` first, whose exceptions go out; else no resize. Then what `_odict_get_index_raw` gives. -/
def GetIndexSteps (W : NodeW σ O N K) (fuel : Nat) (key : O) (hash : Int) (s : σ) (R : Out σ O Nat) : Prop :=
  let fresh := (W.od s).sentinel = some (W.ow.keys s) ∧ (W.od s).fastSize = 2 ^ W.log2 (W.ow.keys s) s
  (fresh → IndexRawSteps W.ow key hash s R) ∧
  (¬fresh → ∀ R', ResizeSteps W fuel s R' → Then R' R fun _ s => IndexRawSteps W.ow key hash s R)

omit [DecidableEq N] in
theorem getIndex_iff (W : NodeW σ O N K) (fuel : Nat) (key : O) (hash : Int) (s : σ) (R : Out σ O Nat) :
    GetIndexSteps W fuel key hash s R ↔ R = getIndexP W fuel key hash s := by
  rw [← then_last (getIndexP W fuel key hash s) R]
  simp only [getIndexP, GetIndexSteps, then_bind, then_read, resize_iff, forall_eq, indexRaw_iff]
  by_cases h1 : (W.od s).sentinel = some (W.ow.keys s) <;> by_cases h2 : (W.od s).fastSize = 2 ^ W.log2 (W.ow.keys s) s <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true, Bool.or_self, Bool.or_true, Bool.true_or,
      Bool.false_eq_true, ite_true, ite_false, and_self, and_true, and_false, true_implies, false_implies, then_bind] <;>
    simp only [true_and, and_true, then_last]

/-! ### A new node -/

/-- `_odict_add_new_node(od, key, hash)`. -/
def addNewP (W : NodeW σ O N K) (fuel : Nat) (key : O) (hash : Int) : JM σ O Unit := do
  let i ← getIndexP W fuel key hash
  if (← read fun s => (W.od s).fast i).isSome then return ()
  let node ← W.newNode
  change (modOd W fun od => { od with key := upd od.key node key, hash := upd od.hash node hash })
  change (modOd W (addTail node))
  change (modOd W fun od => { od with fast := upd od.fast i (some node) })

/-- The outcome `R` of `_odict_add_new_node`, for a world whose fields are read as they were written. The index is looked up
(`GetIndexSteps`); an exception goes out and nothing is added. If the table has a node there, nothing changes. Else a node is made,
whose `MemoryError` goes out; it gets the key and the hash, goes to the end of the list (`AddTailIs`) and into the table at that
index. -/
def AddNewSteps (W : NodeW σ O N K) (fuel : Nat) (key : O) (hash : Int) (s : σ) (R : Out σ O Unit) : Prop :=
  ∀ I, GetIndexSteps W fuel key hash s I → Then I R fun i s =>
    ((W.od s).fast i ≠ none → R = (.ok (), s)) ∧
    ((W.od s).fast i = none → Then (W.newNode s) R fun node s =>
      let od := W.od s
      R = (.ok (), W.setOd { addTail node { od with key := upd od.key node key, hash := upd od.hash node hash } with
        fast := upd od.fast i (some node) } s))

/-- The fields of an od are memory: what is written last is there, and is read back. -/
structure Mem (W : NodeW σ O N K) : Prop where
  get : ∀ od s, W.od (W.setOd od s) = od
  set : ∀ od od' s, W.setOd od (W.setOd od' s) = W.setOd od s

omit [DecidableEq K] in
theorem addTail_fast (n : N) (od : OdF O N K) : (addTail n od).fast = od.fast := by
  simp only [addTail]; cases od.last <;> rfl

theorem addNew_iff (W : NodeW σ O N K) (M : Mem W) (fuel : Nat) (key : O) (hash : Int) (s : σ) (R : Out σ O Unit) :
    AddNewSteps W fuel key hash s R ↔ R = addNewP W fuel key hash s := by
  rw [← then_last (addNewP W fuel key hash s) R]
  simp only [addNewP, AddNewSteps, getIndex_iff, forall_eq, then_bind, then_read]
  refine then_congr fun i s => ?_
  cases h : (W.od s).fast i with
  | some n => simp [then_pure]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, then_bind, then_change, modOd, M.get, M.set, addTail_fast, ne_eq,
      not_true_eq_false, false_implies, true_and, true_implies, then_pure]

/-! ### A node that goes -/

/-- `_odict_clear_node(od, node, key, hash)`; `none` is a NULL `node`. -/
def clearNodeP (W : NodeW σ O N K) (fuel : Nat) (node : Option N) (key : O) (hash : Int) : JM σ O Unit := do
  if (← read fun s => (W.od s).first).isNone then return ()
  let i ← getIndexP W fuel key hash
  let there ← read fun s => (W.od s).fast i
  match node <|> there with
  | none => return ()
  | some n =>
    change (modOd W fun od => { od with fast := upd od.fast i none })
    change (modOd W (removeNode n))
    change fun s => W.drop ((W.od s).key n) s

/-- The outcome `R` of `_odict_clear_node`. For an empty list nothing is done, without a lookup. Else the index of the key is looked
up; an exception goes out with the list as it is. The node is the one that was passed, or for NULL the one in the table at that
index; if there is none nothing changes and there is no exception. Else its place in the table is emptied, it is taken out of the
list (`RemoveNodeIs`), and only then its key is let go. -/
def ClearNodeSteps (W : NodeW σ O N K) (fuel : Nat) (node : Option N) (key : O) (hash : Int) (s : σ) (R : Out σ O Unit) : Prop :=
  ((W.od s).first = none → R = (.ok (), s)) ∧
  ((W.od s).first ≠ none → ∀ I, GetIndexSteps W fuel key hash s I → Then I R fun i s =>
    (node = none → (W.od s).fast i = none → R = (.ok (), s)) ∧
    ∀ n, (node = some n ∨ node = none ∧ (W.od s).fast i = some n) →
      let od := W.od s
      R = (.ok (), W.drop (od.key n) (W.setOd (removeNode n { od with fast := upd od.fast i none }) s)))

omit [DecidableEq K] in
theorem removeNode_key (n : N) (od : OdF O N K) : (removeNode n od).key = od.key := by
  simp only [removeNode]; repeat' split
  all_goals rfl

theorem clearNode_iff (W : NodeW σ O N K) (M : Mem W) (fuel : Nat) (node : Option N) (key : O) (hash : Int) (s : σ) (R : Out σ O Unit) :
    ClearNodeSteps W fuel node key hash s R ↔ R = clearNodeP W fuel node key hash s := by
  rw [← then_last (clearNodeP W fuel node key hash s) R]
  simp only [clearNodeP, ClearNodeSteps, getIndex_iff, forall_eq, then_bind, then_read]
  cases hf : (W.od s).first with
  | none => simp [then_pure]
  | some f =>
    simp only [reduceCtorEq, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, Option.isNone_some, Bool.false_eq_true,
      ite_false, then_bind, then_read]
    refine then_congr fun i s => ?_
    cases node with
    | some n => simp [then_bind, then_change, modOd, M.get, M.set, removeNode_key]
    | none => cases h : (W.od s).fast i <;> simp [then_bind, then_change, then_pure, modOd, M.get, M.set, removeNode_key]

/-! ### All nodes go -/

/-- One pass of the loop of `_odict_clear_nodes` (:807-811). -/
def dropPass (W : NodeW σ O N K) : Option N → JM σ O (Option N ⊕ Unit)
  | none => pure (.inr ())
  | some n => do
    let next ← read fun s => (W.od s).next n
    change fun s => W.drop ((W.od s).key n) s
    pure (.inl next)

/-- `_odict_clear_nodes(od)`. -/
def clearNodesP (W : NodeW σ O N K) (fuel : Nat) : JM σ O Unit := do
  change (modOd W fun od => { od with fast := fun _ => none, fastSize := 0, sentinel := none })
  let node ← read fun s => (W.od s).first
  change (modOd W fun od => { od with first := none, last := none })
  whileX (dropPass W) fuel node
  change (modOd W fun od => { od with state := bump od.state })

/-- The outcome `R` of `_odict_clear_nodes`: first the od has no table and an empty list, then the keys of the nodes are let go one
by one from the old `od_first` on, the pointer to the next node read before each; what a finalizer does to the od stays. `od_state`
counts one more at the end, on what the finalizers left. There is no exception. -/
def ClearNodesSteps (W : NodeW σ O N K) (fuel : Nat) (s : σ) (R : Out σ O Unit) : Prop :=
  LoopThen (fun (node : Option N) s again k =>
      (node = none → k () s) ∧ ∀ n, node = some n → again ((W.od s).next n) (W.drop ((W.od s).key n) s))
    R (fun _ s => R = (.ok (), W.setOd { W.od s with state := bump (W.od s).state } s))
    fuel (W.od s).first
    (W.setOd { W.od s with fast := fun _ => none, fastSize := 0, sentinel := none, first := none, last := none } s)

omit [DecidableEq N] [DecidableEq K] in
theorem clearNodes_iff (W : NodeW σ O N K) (M : Mem W) (fuel : Nat) (s : σ) (R : Out σ O Unit) :
    ClearNodesSteps W fuel s R ↔ R = clearNodesP W fuel s := by
  rw [← then_last (clearNodesP W fuel s) R]
  simp only [clearNodesP, ClearNodesSteps, then_bind, then_read, then_change, modOd, M.get, M.set]
  refine loop_iff id (fun x s again => ?_) fuel _ _
  cases x with
  | none => simp [dropPass, then_pure, onward]
  | some n => simp [dropPass, then_pure, then_bind, then_read, then_change, onward]

/-! ### The keys of two ods -/

/-- One pass of the loop of `_odict_keys_equal` (:830-862). `a` and `b` give the fields of the two ods, `eq` is
`PyObject_RichCompareBool(key_a, key_b, Py_EQ)`; `sa` and `sb` are the states at the start. -/
def keysPass (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (sa sb : Nat) :
    Option N × Option N → JM σ O ((Option N × Option N) ⊕ Bool)
  | (none, none) => pure (.inr true)
  | (some x, some y) => do
    let kx ← read fun s => (a s).key x
    let ky ← read fun s => (b s).key y
    let res ← eq kx ky
    if (← read fun s => decide ((a s).state ≠ sa) || decide ((b s).state ≠ sb)) then
      raise (.py (.named "RuntimeError" "OrderedDict mutated during iteration"))
    else if res = false then pure (.inr false)
    else
      let nx ← read fun s => (a s).next x
      let ny ← read fun s => (b s).next y
      pure (.inl (nx, ny))
  | _ => pure (.inr false)

/-- `_odict_keys_equal(a, b)`. -/
def keysEqualP (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (fuel : Nat) : JM σ O Bool := do
  let sa ← read fun s => (a s).state
  let sb ← read fun s => (b s).state
  let x ← read fun s => (a s).first
  let y ← read fun s => (b s).first
  whileX (keysPass a b eq sa sb) fuel (x, y)

/-- The outcome `R` of `_odict_keys_equal`. The two lists are walked together. At the end of both the answer is true, at the end of
one of them false. Else the two keys are compared, that of `a` on the left; an exception goes out. If one of the ods has another
`od_state` than at the start, `RuntimeError('OrderedDict mutated during iteration')`, whatever the answer was; if they are not equal
the answer is false, and no more keys are compared; else both go on to the next node. -/
def KeysEqualSteps (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (fuel : Nat) (s : σ) (R : Out σ O Bool) : Prop :=
  let same (t : σ) : Prop := (a t).state = (a s).state ∧ (b t).state = (b s).state
  LoopThen (fun (x : Option N × Option N) s again k =>
      (x.1 = none → x.2 = none → k true s) ∧
      (x.1 = none ∧ x.2 ≠ none ∨ x.1 ≠ none ∧ x.2 = none → k false s) ∧
      ∀ m n, x.1 = some m → x.2 = some n → Then (eq ((a s).key m) ((b s).key n) s) R fun res s =>
        (¬same s → R = (.error (.py (.named "RuntimeError" "OrderedDict mutated during iteration")), s)) ∧
        (same s → res = false → k false s) ∧
        (same s → res = true → again ((a s).next m, (b s).next n) s))
    R (fun res s => R = (.ok res, s)) fuel ((a s).first, (b s).first) s

omit [DecidableEq N] [DecidableEq K] in
theorem keysEqual_iff (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (fuel : Nat) (s : σ) (R : Out σ O Bool) :
    KeysEqualSteps a b eq fuel s R ↔ R = keysEqualP a b eq fuel s := by
  rw [← then_last (keysEqualP a b eq fuel s) R]
  simp only [keysEqualP, KeysEqualSteps, then_bind, then_read]
  refine loop_iff id (fun x t again => ?_) fuel _ s
  obtain ⟨x, y⟩ := x
  cases x <;> cases y
  · simp [keysPass, then_pure, onward]
  · simp [keysPass, then_pure, onward]
  · simp [keysPass, then_pure, onward]
  · simp only [reduceCtorEq, false_implies, ne_eq, not_false_eq_true, and_false, false_and, or_self, true_and,
      Option.some.injEq, keysPass, id, then_bind, then_read]
    refine Iff.trans ⟨fun h => h _ _ rfl rfl, fun h m n hm hn => hm ▸ hn ▸ h⟩ (then_congr fun r u => ?_)
    by_cases h1 : (a u).state = (a s).state <;> by_cases h2 : (b u).state = (b s).state <;> cases r <;>
      simp [h1, h2, then_raise, then_pure, then_bind, then_read, onward]

/-! ### One function each -/

abbrev NFun (α : Type) : Type 1 := ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → α → JM σ O Unit

def ResizeIs (f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → JM σ O Unit) : Prop :=
  ∀ (σ O N K : Type) [DecidableEq N] [DecidableEq K] (W : NodeW σ O N K) (fuel : Nat) (s : σ), Mem W → ResizeSteps W fuel s (f W fuel s)
def GetIndexIs (f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → O → Int → JM σ O Nat) : Prop :=
  ∀ (σ O N K : Type) [DecidableEq N] [DecidableEq K] (W : NodeW σ O N K) (fuel : Nat) (key : O) (hash : Int) (s : σ), Mem W →
    GetIndexSteps W fuel key hash s (f W fuel key hash s)
def AddNewIs (f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → O → Int → JM σ O Unit) : Prop :=
  ∀ (σ O N K : Type) [DecidableEq N] [DecidableEq K] (W : NodeW σ O N K) (fuel : Nat) (key : O) (hash : Int) (s : σ), Mem W →
    AddNewSteps W fuel key hash s (f W fuel key hash s)
def ClearNodeIs (f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → Option N → O → Int → JM σ O Unit) : Prop :=
  ∀ (σ O N K : Type) [DecidableEq N] [DecidableEq K] (W : NodeW σ O N K) (fuel : Nat) (node : Option N) (key : O) (hash : Int) (s : σ),
    Mem W → ClearNodeSteps W fuel node key hash s (f W fuel node key hash s)
def ClearNodesIs (f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → JM σ O Unit) : Prop :=
  ∀ (σ O N K : Type) [DecidableEq N] [DecidableEq K] (W : NodeW σ O N K) (fuel : Nat) (s : σ), Mem W →
    ClearNodesSteps W fuel s (f W fuel s)
def KeysEqualIs (f : ∀ {σ O N K : Type}, (σ → OdF O N K) → (σ → OdF O N K) → (O → O → JM σ O Bool) → Nat → JM σ O Bool) : Prop :=
  ∀ (σ O N K : Type) (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (fuel : Nat) (s : σ),
    KeysEqualSteps a b eq fuel s (f a b eq fuel s)

theorem resize_is : ResizeIs resizeP := fun _ _ _ _ _ _ W n s _ => (resize_iff W n s _).2 rfl
theorem getIndex_is : GetIndexIs getIndexP := fun _ _ _ _ _ _ W n k h s _ => (getIndex_iff W n k h s _).2 rfl
theorem addNew_is : AddNewIs addNewP := fun _ _ _ _ _ _ W n k h s M => (addNew_iff W M n k h s _).2 rfl
theorem clearNode_is : ClearNodeIs clearNodeP := fun _ _ _ _ _ _ W n x k h s M => (clearNode_iff W M n x k h s _).2 rfl
theorem clearNodes_is : ClearNodesIs clearNodesP := fun _ _ _ _ _ _ W n s M => (clearNodes_iff W M n s _).2 rfl
theorem keysEqual_is : KeysEqualIs keysEqualP := fun _ _ _ _ a b e n s => (keysEqual_iff a b e n s _).2 rfl

theorem resize_unique {f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → JM σ O Unit} (h : ResizeIs f)
    (W : NodeW σ O N K) (M : Mem W) (fuel : Nat) (s : σ) : f W fuel s = resizeP W fuel s := (resize_iff W _ s _).1 (h _ _ _ _ W fuel s M)
theorem getIndex_unique {f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → O → Int → JM σ O Nat}
    (h : GetIndexIs f) (W : NodeW σ O N K) (M : Mem W) (fuel : Nat) (key : O) (hash : Int) (s : σ) :
    f W fuel key hash s = getIndexP W fuel key hash s := (getIndex_iff W _ _ _ s _).1 (h _ _ _ _ W fuel key hash s M)
theorem addNew_unique {f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → O → Int → JM σ O Unit}
    (h : AddNewIs f) (W : NodeW σ O N K) (M : Mem W) (fuel : Nat) (key : O) (hash : Int) (s : σ) :
    f W fuel key hash s = addNewP W fuel key hash s := (addNew_iff W M _ _ _ s _).1 (h _ _ _ _ W fuel key hash s M)
theorem clearNode_unique {f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → Option N → O → Int → JM σ O Unit}
    (h : ClearNodeIs f) (W : NodeW σ O N K) (M : Mem W) (fuel : Nat) (node : Option N) (key : O) (hash : Int) (s : σ) :
    f W fuel node key hash s = clearNodeP W fuel node key hash s := (clearNode_iff W M _ _ _ _ s _).1 (h _ _ _ _ W fuel node key hash s M)
theorem clearNodes_unique {f : ∀ {σ O N K : Type} [DecidableEq N] [DecidableEq K], NodeW σ O N K → Nat → JM σ O Unit}
    (h : ClearNodesIs f) (W : NodeW σ O N K) (M : Mem W) (fuel : Nat) (s : σ) : f W fuel s = clearNodesP W fuel s :=
  (clearNodes_iff W M _ s _).1 (h _ _ _ _ W fuel s M)
omit [DecidableEq N] [DecidableEq K] in
theorem keysEqual_unique {f : ∀ {σ O N K : Type}, (σ → OdF O N K) → (σ → OdF O N K) → (O → O → JM σ O Bool) → Nat → JM σ O Bool}
    (h : KeysEqualIs f) (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (fuel : Nat) (s : σ) :
    f a b eq fuel s = keysEqualP a b eq fuel s := (keysEqual_iff a b eq fuel s _).1 (h _ _ _ _ a b eq fuel s)

/-! ### On a list -/

/-- `od` has the list `l`, and letting one of its keys go leaves the pointers and keys of the nodes that are still to go. -/
def Quiet (W : NodeW σ O N K) (l : List N) (nx : N → Option N) (ky : N → O) : Prop :=
  ∀ s, (∀ m ∈ l, (W.od s).next m = nx m ∧ (W.od s).key m = ky m) → ∀ n ∈ l, ∀ m ∈ l,
    (W.od (W.drop (ky n) s)).next m = nx m ∧ (W.od (W.drop (ky n) s)).key m = ky m

/-- `_odict_clear_nodes` on an od with the list `l`, whatever the finalizers do to the od, whose list is empty by then: the keys go in
the order of the list, each once, and after the last one `od_state` counts one more. -/
def ClearNodesLaw : Prop :=
  ∀ (σ O N K : Type) [DecidableEq N] [DecidableEq K] (W : NodeW σ O N K) (l : List N) (s : σ) (fuel : Nat), Mem W → Lists (W.od s) l →
    Quiet W l (W.od s).next (W.od s).key → l.length < fuel →
    let empty := W.setOd { W.od s with fast := fun _ => none, fastSize := 0, sentinel := none, first := none, last := none } s
    let s' := (l.map (W.od s).key).foldl (fun s k => W.drop k s) empty
    clearNodesP W fuel s = (.ok (), W.setOd { W.od s' with state := bump (W.od s').state } s')

omit [DecidableEq N] [DecidableEq K] in
theorem drop_loop (W : NodeW σ O N K) (od : OdF O N K) (l : List N) (Q : Quiet W l od.next od.key) : ∀ (t a : List N) (s : σ) (n : Nat) (p : Option N),
    l = a ++ t → Seg od p t none → (∀ m ∈ l, (W.od s).next m = od.next m ∧ (W.od s).key m = od.key m) → t.length < n →
    whileX (dropPass W) n t.head? s = (.ok (), (t.map od.key).foldl (fun s k => W.drop k s) s)
  | t, a, s, 0, _, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | [], a, s, n + 1, _, _, _, _, _ => rfl
  | x :: t, a, s, n + 1, p, hl, hs, hq, hn => by
    have hx : x ∈ l := by simp [hl]
    have h1 := hq x hx
    have ih := drop_loop W od l Q t (a ++ [x]) (W.drop (od.key x) s) n (some x) (by simp [hl]) hs.2.2 (Q s hq x hx) (by simpa using hn)
    have h2 : od.next x = t.head? := by simpa using hs.2.1
    simp only [whileX, List.head?_cons, bind_run, dropPass, read, change, pure_run, h1.1, h1.2, h2]
    exact ih

theorem clearNodesLaw_proven : ClearNodesLaw := by
  intro σ O N K _ _ W l s fuel M L Q hn
  have := drop_loop W (W.od s) l Q l []
    (W.setOd { W.od s with fast := fun _ => none, fastSize := 0, sentinel := none, first := none, last := none } s) fuel none rfl L.seg (fun m _ => by simp [M.get]) hn
  simp only [clearNodesP, bind_run, read, change, modOd, M.get, M.set, L.first, this]

/-- `_odict_keys_equal` for two ods with the lists `la` and `lb` and a `==` that answers `e` and changes nothing: true exactly if the
lists have one length and the keys at the same place are equal. -/
def KeysEqualLaw : Prop :=
  ∀ (σ O N K : Type) (a b : σ → OdF O N K) (e : O → O → Bool) (la lb : List N) (s : σ) (fuel : Nat), Lists (a s) la → Lists (b s) lb →
    la.length < fuel →
    keysEqualP a b (fun x y => pure (e x y)) fuel s =
      (.ok (decide (la.length = lb.length) && (la.zip lb).all fun p => e ((a s).key p.1) ((b s).key p.2)), s)

theorem keysEqualLaw_proven : KeysEqualLaw := by
  intro σ O N K a b e la lb s fuel ha hb hn
  have H : ∀ (la lb : List N) (p q : Option N) (n : Nat), Seg (a s) p la none → Seg (b s) q lb none → la.length < n →
      whileX (keysPass a b (fun x y => pure (e x y)) (a s).state (b s).state) n (la.head?, lb.head?) s =
        (.ok (decide (la.length = lb.length) && (la.zip lb).all fun p => e ((a s).key p.1) ((b s).key p.2)), s) := by
    intro la
    induction la with
    | nil => intro lb p q n _ _ hn; cases n with
      | zero => exact absurd hn (Nat.not_lt_zero _)
      | succ n => cases lb <;> simp [whileX, keysPass, bind_run, pure_run]
    | cons x la ih => intro lb p q n h1 h2 hn; cases n with
      | zero => exact absurd hn (Nat.not_lt_zero _)
      | succ n => cases lb with
        | nil => simp [whileX, keysPass, bind_run, pure_run]
        | cons y lb =>
          have n1 : (a s).next x = la.head? := by simpa using h1.2.1
          have n2 : (b s).next y = lb.head? := by simpa using h2.2.1
          have ih := ih lb (some x) (some y) n h1.2.2 h2.2.2 (by simpa using hn)
          simp only [whileX, keysPass, List.head?_cons, bind_run, read, pure_run, ite_run, ne_eq, not_true_eq_false, decide_false,
            Bool.or_self, Bool.false_eq_true, ite_false, n1, n2]
          cases he : e ((a s).key x) ((b s).key y) with
          | false => simp [he, pure_run]
          | true => simp [he, ih]
  simp only [keysEqualP, bind_run, read, ha.first, hb.first]
  exact H la lb none none fuel ha.seg hb.seg hn

end

def ResizeBody : Prop := ResizeIs resizeP
theorem resizeBody_proven : ResizeBody := resize_is
def GetIndexBody : Prop := GetIndexIs getIndexP
theorem getIndexBody_proven : GetIndexBody := getIndex_is
def AddNewBody : Prop := AddNewIs addNewP
theorem addNewBody_proven : AddNewBody := addNew_is
def ClearNodeBody : Prop := ClearNodeIs clearNodeP
theorem clearNodeBody_proven : ClearNodeBody := clearNode_is
def ClearNodesBody : Prop := ClearNodesIs clearNodesP
theorem clearNodesBody_proven : ClearNodesBody := clearNodes_is
def KeysEqualBody : Prop := KeysEqualIs keysEqualP
theorem keysEqualBody_proven : KeysEqualBody := keysEqual_is

end PyLean.DictSet.OdObj
