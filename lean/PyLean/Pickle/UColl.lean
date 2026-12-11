import PyLean.Pickle.UGlobProps

/-!
`load_appends`, `load_additems` and the `load()` loop of `_Unpickler` (`Lib/pickle.py`,
3.15.2) over user objects: the attribute lookups (`list_obj.extend`, `.append`,
`set_obj.update`, `.add`) and the calls of what they return are any action on the state;
they may raise and re-enter. The `for item in items` loops iterate a list by index,
re-reading its length at every step (`listiter_next`, `Objects/listobject.c`), so a callback
that grows or shrinks the list is mirrored; they run on fuel (`PyExc.modelFuel` is never a
Python outcome).
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-- Attribute lookup and calls on user objects. -/
structure CEnv where
  /-- `getattr(obj, name)`. -/
  ga : UV → List Nat → UM UV
  /-- `isinstance(e, AttributeError)`. -/
  isAttr : PyExc → Bool
  /-- `f(*args)`. -/
  call : UV → List UV → UM UV
  /-- `PyObject_TypeCheck(obj, &PySet_Type)`: `type(obj)` is `set` or a subclass (a read of
  the type's MRO, no user code). -/
  tySet : UV → Bool
  /-- `icls != Py_TYPE(inst) && PyType_Check(icls) && PyType_IsSubtype(icls, &PySet_Type)`
  for the object and the value its `__class__` lookup returned (no user code). -/
  clsSub : UV → UV → Bool

def nameExtend : List Nat := "extend".toList.map Char.toNat
def nameAppend : List Nat := "append".toList.map Char.toNat
def nameUpdate : List Nat := "update".toList.map Char.toNat
def nameAdd : List Nat := "add".toList.map Char.toNat
def nameClass : List Nat := "__class__".toList.map Char.toNat

/-- `isinstance(o, set)`: `PyObject_IsInstance` (`Objects/abstract.c:2639-2647`): the exact
type, else `object_isinstance` (:2603-2623) since `set`'s type is exactly `type`:
`PyObject_TypeCheck`, and only when that fails `PyObject_GetOptionalAttr(inst,
'__class__')`, which runs user code (a `__class__` property, `__getattribute__`): an
`AttributeError` (any subclass) means `False`, any other exception propagates, a value
counts when it is a type other than `type(inst)` that is a subtype of `set`. -/
def uIsInstanceSet (C : CEnv) (o : UV) : UM Bool :=
  if C.tySet o then pure true
  else do
    let icls ← tryCatch (do let c ← C.ga o nameClass; pure (some c))
      (fun e => if C.isAttr e then pure none else throw e)
    match icls with
    | none => pure false
    | some c => pure (C.clsSub o c)

/-- `for item in L: f(item)` over the list with id `a` from index `i`: each step re-reads
the list (`listiter_next`). -/
def iterCall (C : CEnv) (f : UV) (a : Nat) : Nat → Nat → UM Unit
  | 0, _ => throw .modelFuel
  | fuel + 1, i => do
    match ((← get).list a).reverse[i]? with
    | none => pure ()
    | some item =>
      let _ ← C.call f [item]
      iterCall C f a fuel (i + 1)

/-- `load_appends` (:1810-1826). -/
def uLoadAppends (C : CEnv) (fuel : Nat) : UM Unit := do
  let a ← uPopMark
  let listObj ← topOf (← get).sid
  let ext ← tryCatch (do let f ← C.ga listObj nameExtend; pure (some f))
    (fun e => if C.isAttr e then pure none else throw e)
  match ext with
  | some f =>
    let _ ← C.call f [.list a]
    pure ()
  | none =>
    let app ← C.ga listObj nameAppend
    iterCall C app a fuel 0

/-- `load_additems` (:1843-1851). -/
def uLoadAdditems (C : CEnv) (fuel : Nat) : UM Unit := do
  let a ← uPopMark
  let setObj ← topOf (← get).sid
  if ← uIsInstanceSet C setObj then
    let upd ← C.ga setObj nameUpdate
    let _ ← C.call upd [.list a]
    pure ()
  else
    let add ← C.ga setObj nameAdd
    iterCall C add a fuel 0

/-! ## `load()` (:1320-1348) -/

/-- The handler table `self.dispatch`: a handler continues (`none`) or raises `_Stop` with
a value (`some v`, `load_stop`). -/
abbrev Dispatch := Nat → Option (UM (Option UV))

/-- The `while True` of `load()` (:1338-1346), with `read = self.read` (the unframer's). -/
def uLoadLoop (F : File) (disp : Dispatch) : Nat → UM UV
  | 0 => throw .modelFuel
  | fuel + 1 => do
    let key ← uRead F 1
    match key with
    | [] => throw (eofError "")
    | b :: _ =>
      match disp b.toNat with
      | none => throw (.keyError (toString b.toNat))
      | some h =>
        match ← h with
        | some v => pure v
        | none => uLoadLoop F disp fuel

/-- What `load()` sets up (:1328-1336): no frame, `self.metastack = []`, a new empty list as
`self.stack`, `self.append` bound to it, `self.proto = 0`. -/
def loadReset (s : US) : US :=
  { s with
    frame := none
    metastack := []
    lists := (s.fresh, []) :: s.lists
    sid := s.fresh
    aid := s.fresh
    fresh := s.fresh + 1
    proto := 0 }

/-- `load()` (:1320-1348): the `_file_read` check (`init`), a fresh `_Unframer` (no frame),
an empty metastack, a new empty list as `self.stack` with `self.append` bound to it,
`self.proto = 0`, then the loop. -/
def uLoad (F : File) (init : Bool) (clsName : String) (disp : Dispatch) (fuel : Nat) : UM UV := do
  if ¬ init then
    throw (unpicklingError s!"Unpickler.__init__() was not called by {clsName}.__init__()")
  modify loadReset
  uLoadLoop F disp fuel

/-! ## Specifications -/

/-- The `for` loop's steps: past the end of the list it stops; else it calls `f(item)` (its
exception propagates) and goes on with the list as the call left it. -/
def IterCallSpec : Prop :=
  ∀ (C : CEnv) (f : UV) (a fuel i : Nat) (s : US), iterCall C f a (fuel + 1) i s =
    match ((s.list a).reverse)[i]? with
    | none => .ok () s
    | some item =>
      match C.call f [item] s with
      | .error e s1 => .error e s1
      | .ok _ s1 => iterCall C f a fuel (i + 1) s1

theorem iterCallSpec_proven : IterCallSpec := by
  intro C f a fuel i s
  show (do match ((← get).list a).reverse[i]? with
    | none => pure ()
    | some item =>
      let _ ← C.call f [item]
      iterCall C f a fuel (i + 1) : UM Unit) s = _
  rw [run_bind, run_get]
  simp only
  cases ((s.list a).reverse)[i]? with
  | none => rfl
  | some item =>
    simp only
    rw [run_bind]
    rcases C.call f [item] s with ⟨_, s1⟩ | ⟨e, s1⟩ <;> rfl

/-- **`load_appends`** (`Lib/pickle.py:1810-1826`), for every attribute lookup and call (any
action) and state: `self.pop_mark()` (`IndexError` on an empty metastack), `self.stack[-1]`
(`IndexError` on an empty stack); `list_obj.extend` inside `try`: an `AttributeError` (any
subclass) falls back, any other exception propagates; found, `extend(items)` with the popped
list object and its answer dropped; else `list_obj.append` (its exception propagates) and
`append(item)` for each item of the popped list, read afresh at each step. The loop itself is
`IterCallSpec`. -/
def LoadAppendsSpec : Prop :=
  (∀ (C : CEnv) (fuel : Nat) (s : US), uLoadAppends C fuel s =
    match s.metastack with
    | [] => .error (.indexError "pop from empty list") s
    | mk :: r =>
      let s1 := { s with sid := mk, aid := mk, metastack := r }
      match s1.list mk with
      | [] => .error (.indexError "list index out of range") s1
      | listObj :: _ =>
        match C.ga listObj nameExtend s1 with
        | .ok f s2 =>
          match C.call f [.list s.sid] s2 with
          | .error e s3 => .error e s3
          | .ok _ s3 => .ok () s3
        | .error e s2 =>
          if C.isAttr e then
            match C.ga listObj nameAppend s2 with
            | .error e' s3 => .error e' s3
            | .ok app s3 => iterCall C app s.sid fuel 0 s3
          else .error e s2) ∧ IterCallSpec

theorem topOf_eq (t : Nat) (s : US) : topOf t s = match s.list t with
    | v :: _ => .ok v s
    | [] => .error (.indexError "list index out of range") s := by
  unfold topOf
  rw [run_bind, run_get]
  simp only
  cases s.list t <;> rfl

theorem loadAppendsSpec_proven : LoadAppendsSpec := by
  refine ⟨fun C fuel s => ?_, iterCallSpec_proven⟩
  unfold uLoadAppends
  rw [run_bind, uPopMark_eq]
  cases s.metastack with
  | nil => rfl
  | cons mk r =>
    simp only
    rw [run_bind, run_get]
    simp only
    rw [run_bind, topOf_eq]
    cases (US.list { s with sid := mk, aid := mk, metastack := r } mk) with
    | nil => rfl
    | cons listObj rest =>
      simp only
      rw [run_bind, run_tryCatch, run_bind]
      rcases C.ga listObj nameExtend _ with ⟨f, s2⟩ | ⟨e, s2⟩
      · simp only [run_pure]
        rw [run_bind]
        rcases C.call f [.list s.sid] s2 with ⟨_, s3⟩ | ⟨e, s3⟩ <;> rfl
      · simp only
        by_cases ha : C.isAttr e = true
        · rw [if_pos ha, if_pos ha]
          simp only [run_pure]
          rw [run_bind]
          rcases C.ga listObj nameAppend s2 with ⟨app, s3⟩ | ⟨e', s3⟩ <;> rfl
        · rw [if_neg ha, if_neg ha]; rfl

/-- `isinstance(o, set)` (`uIsInstanceSet`): `True` with the state unchanged when `type(o)`
is `set` or a subclass; else the `__class__` lookup runs: its `AttributeError` means `False`
(in the state the lookup left), another exception propagates, a value `c` gives
`clsSub o c`. -/
def IsInstanceSetSpec : Prop :=
  ∀ (C : CEnv) (o : UV) (s : US), uIsInstanceSet C o s =
    if C.tySet o then .ok true s
    else match C.ga o nameClass s with
      | .ok c s1 => .ok (C.clsSub o c) s1
      | .error e s1 => if C.isAttr e then .ok false s1 else .error e s1

theorem isInstanceSetSpec_proven : IsInstanceSetSpec := by
  intro C o s
  unfold uIsInstanceSet
  cases ht : C.tySet o with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [run_bind, run_tryCatch, run_bind]
    rcases C.ga o nameClass s with ⟨c, s1⟩ | ⟨e, s1⟩
    · rfl
    · simp only
      cases C.isAttr e <;> rfl

/-- **`load_additems`** (`Lib/pickle.py:1843-1851`), for every attribute lookup and call
(any action) and state: `self.pop_mark()`, `self.stack[-1]` (`IndexError`s); then
`isinstance(set_obj, set)`: a `set` (or subclass) instance goes on without user code, any
other object has its `__class__` looked up (user code: it may raise, which propagates unless
it is an `AttributeError`, and it may re-enter), and counts as a set when that answer is a
set subclass other than its type; a set gets `set_obj.update(items)` (lookup and call,
exceptions propagate, answer dropped) with the popped list object; anything else
`set_obj.add` (an `AttributeError` propagates) and `add(item)` for each item, the list read
afresh. -/
def LoadAdditemsSpec : Prop :=
  IsInstanceSetSpec ∧
  ∀ (C : CEnv) (fuel : Nat) (s : US), uLoadAdditems C fuel s =
    match s.metastack with
    | [] => .error (.indexError "pop from empty list") s
    | mk :: r =>
      let s1 := { s with sid := mk, aid := mk, metastack := r }
      match s1.list mk with
      | [] => .error (.indexError "list index out of range") s1
      | setObj :: _ =>
        match uIsInstanceSet C setObj s1 with
        | .error e s1' => .error e s1'
        | .ok true s1' =>
          match C.ga setObj nameUpdate s1' with
          | .error e s2 => .error e s2
          | .ok upd s2 =>
            match C.call upd [.list s.sid] s2 with
            | .error e s3 => .error e s3
            | .ok _ s3 => .ok () s3
        | .ok false s1' =>
          match C.ga setObj nameAdd s1' with
          | .error e s2 => .error e s2
          | .ok add s2 => iterCall C add s.sid fuel 0 s2

theorem loadAdditemsSpec_proven : LoadAdditemsSpec := by
  refine ⟨isInstanceSetSpec_proven, ?_⟩
  intro C fuel s
  unfold uLoadAdditems
  rw [run_bind, uPopMark_eq]
  cases s.metastack with
  | nil => rfl
  | cons mk r =>
    simp only
    rw [run_bind, run_get]
    simp only
    rw [run_bind, topOf_eq]
    cases (US.list { s with sid := mk, aid := mk, metastack := r } mk) with
    | nil => rfl
    | cons setObj rest =>
      simp only
      rw [run_bind]
      rcases uIsInstanceSet C setObj { s with sid := mk, aid := mk, metastack := r } with ⟨b, s1⟩ | ⟨e, s1⟩
      · cases b with
        | true =>
          simp only [if_true]
          rw [run_bind]
          rcases C.ga setObj nameUpdate s1 with ⟨upd, s2⟩ | ⟨e, s2⟩
          · simp only
            rw [run_bind]
            rcases C.call upd [.list s.sid] s2 with ⟨_, s3⟩ | ⟨e, s3⟩ <;> rfl
          · rfl
        | false =>
          simp only [Bool.false_eq_true, if_false]
          rw [run_bind]
          rcases C.ga setObj nameAdd s1 with ⟨add, s2⟩ | ⟨e, s2⟩ <;> rfl
      · rfl

/-- **`load()`** (`Lib/pickle.py:1320-1348`), for every user file, handler table (any
actions) and state: without `__init__` (`_file_read` missing) `UnpicklingError(
'Unpickler.__init__() was not called by C.__init__()')`; else the state is reset (no frame,
empty metastack, a new empty list as `self.stack` and `self.append`'s list, `proto` 0) and
the loop runs: each round `read(1)` (its exception propagates), an empty answer is
`EOFError` (no message), the first byte selects the handler, an unknown one raises
`KeyError(byte)` (not `UnpicklingError`), the handler's exception propagates, `_Stop`
returns its value, and otherwise the loop goes on. -/
def LoadSpec : Prop :=
  (∀ (F : File) (init : Bool) (clsName : String) (disp : Dispatch) (fuel : Nat) (s : US),
    uLoad F init clsName disp fuel s =
      if init then uLoadLoop F disp fuel (loadReset s)
      else .error (unpicklingError s!"Unpickler.__init__() was not called by {clsName}.__init__()") s) ∧
  (∀ (F : File) (disp : Dispatch) (fuel : Nat) (s : US), uLoadLoop F disp (fuel + 1) s =
    match uRead F 1 s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .error (eofError "") s1
    | .ok (b :: _) s1 =>
      match disp b.toNat with
      | none => .error (.keyError (toString b.toNat)) s1
      | some h =>
        match h s1 with
        | .error e s2 => .error e s2
        | .ok (some v) s2 => .ok v s2
        | .ok none s2 => uLoadLoop F disp fuel s2)

theorem loadSpec_proven : LoadSpec := by
  refine ⟨fun F init clsName disp fuel s => ?_, fun F disp fuel s => ?_⟩
  · unfold uLoad
    cases init with
    | false => rfl
    | true =>
      simp only [if_true]
      show (modify loadReset >>= fun _ => uLoadLoop F disp fuel) s = _
      rw [run_bind, run_modify]
  · show (do
      let key ← uRead F 1
      match key with
      | [] => throw (eofError "")
      | b :: _ =>
        match disp b.toNat with
        | none => throw (.keyError (toString b.toNat))
        | some h =>
          match ← h with
          | some v => pure v
          | none => uLoadLoop F disp fuel : UM UV) s = _
    rw [run_bind]
    rcases uRead F 1 s with ⟨d, s1⟩ | ⟨e, s1⟩
    · cases d with
      | nil => rfl
      | cons b r =>
        simp only
        cases disp b.toNat with
        | none => rfl
        | some h =>
          simp only
          rw [run_bind]
          rcases h s1 with ⟨o, s2⟩ | ⟨e, s2⟩
          · cases o <;> rfl
          · rfl
    · rfl

end PyLean.Pickle.U
