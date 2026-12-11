import PyLean.Pickle.UHand

/-!
Handlers that call user code (`Lib/pickle.py`, 3.15.2): `persistent_load`, `func(*args)`,
`cls.__new__`, `list.append`. Each callback is any action on the whole unpickler state: it
may raise, and it may re-enter the unpickler. For every callback and state, the exact
outcome; where the handler looked up `self.append` or bound `stack = self.stack` before the
call, the result goes to that list even if the callback rebound `self.stack` or
`self.append`.
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

theorem run_tryCatch {α : Type} (x : UM α) (h : PyExc → UM α) (s : US) :
    (tryCatch x h : UM α) s = match x s with
      | .ok a s' => .ok a s'
      | .error e s' => h e s' := by
  show EStateM.tryCatch x h s = _
  unfold EStateM.tryCatch
  cases x s <;> rfl

/-- `s` with the list that is `self.stack` in `s` set to `l`, the rest from `t`. -/
def withStack (s : US) (l : List UV) (t : US) : US := { t with lists := setList s.sid l s.lists }

theorem popFrom_sid (s : US) : popFrom s.sid s = match s.stack with
    | [] => .error (.indexError "pop from empty list") s
    | v :: r => .ok v (withStack s r s) := by
  unfold popFrom
  rw [run_bind, run_get]
  simp only [US.stack, withStack]
  generalize s.list s.sid = l
  cases l <;> rfl

theorem withStack_stack {s : US} {v : UV} {r : List UV} (h : s.stack = v :: r) (l : List UV) :
    (withStack s l s).stack = l := by
  simp only [withStack, US.stack, US.list]
  exact list_setList_self h l

theorem topOf_after_pop {s : US} {v : UV} {r : List UV} (h : s.stack = v :: r) :
    topOf s.sid (withStack s r s) = match r with
      | [] => .error (.indexError "list index out of range") (withStack s r s)
      | w :: _ => .ok w (withStack s r s) := by
  have hl := withStack_stack h r
  unfold topOf
  rw [run_bind, run_get]
  simp only [US.stack] at hl
  show (match (withStack s r s).list (withStack s r s).sid with
    | v :: _ => (pure v : UM UV)
    | [] => throw (PyExc.indexError "list index out of range")) (withStack s r s) = _
  rw [hl]
  cases r <;> rfl

/-- The default **`persistent_load`** raises; an override is called with the pid. -/
theorem persistentLoad_default (pid : UV) (s : US) :
    uPersistentLoad none pid s = .error (unpicklingError "unsupported persistent id encountered") s := rfl

/-- **`load_persid`** (`Lib/pickle.py:1376-1382`): `self.readline()[:-1].decode("ascii")`
inside `try`: an exception of `readline` that is a `UnicodeDecodeError` (`isUDE`, any
subclass), or a non-ASCII id, becomes `UnpicklingError`; any other exception of `readline`
propagates. Then `self.persistent_load(pid)` with the str (the default method raises,
:1357-1358), and its answer goes to the list `self.append` was bound to before the call
(`self.append` is evaluated before its argument), whatever the callback rebinds. -/
def LoadPersidSpec : Prop :=
  ∀ (F : File) (isUDE : PyExc → Bool) (pl : Option (UV → UM UV)) (s : US),
    uLoadPersid F isUDE pl s =
    match uReadline F s with
    | .error e s1 =>
      if isUDE e then .error (unpicklingError "persistent IDs in protocol 0 must be ASCII strings") s1
      else .error e s1
    | .ok line s1 =>
      if line.dropLast.all (· < 0x80) then
        match pl with
        | none => .error (unpicklingError "unsupported persistent id encountered") s1
        | some f =>
          match f (.str (line.dropLast.map (·.toNat))) s1 with
          | .error e s2 => .error e s2
          | .ok v s2 => .ok () { s2 with lists := setList s.aid (v :: s2.list s.aid) s2.lists }
      else .error (unpicklingError "persistent IDs in protocol 0 must be ASCII strings") s1

theorem loadPersidSpec_proven : LoadPersidSpec := by
  intro F isUDE pl s
  unfold uLoadPersid
  rw [run_bind, run_tryCatch]
  have hs1 := uReadline_same F s
  rcases h1 : uReadline F s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    by_cases ha : d.dropLast.all (· < 0x80) = true
    · simp only [decodeAscii, if_pos ha, run_bind, run_pure, run_get]
      rw [hS1.aid]
      cases pl with
      | none => rfl
      | some f =>
        simp only [uPersistentLoad]
        rcases f _ s1 with ⟨v, s2⟩ | ⟨e, s2⟩
        · rfl
        · rfl
    · simp only [decodeAscii, if_neg ha, run_bind, run_throw]
  · simp only
    by_cases hu : isUDE e = true
    · simp only [hu, if_true, run_throw]
    · simp only [hu, run_throw]
      rfl

/-- **`load_binpersid`** (`Lib/pickle.py:1385-1387`): `self.stack.pop()` (`IndexError` on an
empty stack, even above a mark), then `self.persistent_load(pid)`, its answer going to the
list `self.append` was bound to before the call. -/
def LoadBinpersidSpec : Prop :=
  ∀ (pl : Option (UV → UM UV)) (s : US), uLoadBinpersid pl s =
    match s.stack with
    | [] => .error (.indexError "pop from empty list") s
    | pid :: r =>
      match pl with
      | none => .error (unpicklingError "unsupported persistent id encountered") (withStack s r s)
      | some f =>
        match f pid (withStack s r s) with
        | .error e s2 => .error e s2
        | .ok v s2 => .ok () { s2 with lists := setList s.aid (v :: s2.list s.aid) s2.lists }

theorem loadBinpersidSpec_proven : LoadBinpersidSpec := by
  intro pl s
  unfold uLoadBinpersid
  rw [run_bind, run_get]
  simp only
  rw [run_bind, popFrom_sid]
  cases hst : s.stack with
  | nil => rfl
  | cons pid r =>
    simp only
    rw [run_bind, run_get]
    simp only
    rw [run_bind]
    cases pl with
    | none => rfl
    | some f =>
      simp only [uPersistentLoad]
      rcases f pid _ with ⟨v, s2⟩ | ⟨e, s2⟩ <;> rfl

/-- **`load_stop`** (`Lib/pickle.py:1884-1886`) with **`_Stop.__init__`** (:96-97): pops the
top of `self.stack` and stops with it (`IndexError` on an empty stack). -/
def LoadStopSpec : Prop :=
  ∀ s : US, uLoadStop s = match s.stack with
    | [] => .error (.indexError "pop from empty list") s
    | v :: r => .ok v (withStack s r s)

theorem loadStopSpec_proven : LoadStopSpec := by
  intro s
  unfold uLoadStop
  rw [run_bind, run_get]
  exact popFrom_sid s

/-- **`load_reduce`** (`Lib/pickle.py:1728-1732`): with `stack = self.stack` bound first,
pop `args`, read `func = stack[-1]` (`IndexError`s on an empty or one-item stack), call
`func(*args)`; an exception propagates leaving `func` on the stack; the answer replaces
`stack[-1]` of that same list (`IndexError` if the callback emptied it), whatever
`self.stack` is after the call. -/
def LoadReduceSpec : Prop :=
  ∀ (call : UV → UV → UM UV) (s : US), uLoadReduce call s =
    match s.stack with
    | [] => .error (.indexError "pop from empty list") s
    | args :: r =>
      match r with
      | [] => .error (.indexError "list index out of range") (withStack s r s)
      | func :: _ =>
        match call func args (withStack s r s) with
        | .error e s2 => .error e s2
        | .ok v s2 =>
          match s2.list s.sid with
          | [] => .error (.indexError "list assignment index out of range") s2
          | _ :: r2 => .ok () { s2 with lists := setList s.sid (v :: r2) s2.lists }

theorem loadReduceSpec_proven : LoadReduceSpec := by
  intro call s
  unfold uLoadReduce
  rw [run_bind, run_get]
  simp only
  rw [run_bind, popFrom_sid]
  cases hst : s.stack with
  | nil => rfl
  | cons args r =>
    simp only
    rw [run_bind, topOf_after_pop hst]
    cases r with
    | nil => rfl
    | cons func r' =>
      simp only
      rw [run_bind]
      rcases call func args _ with ⟨v, s2⟩ | ⟨e, s2⟩
      · simp only [setTopOf]
        rw [run_bind, run_get]
        simp only
        generalize s2.list s.sid = l
        cases l <;> rfl
      · rfl

/-- **`load_newobj`** (`Lib/pickle.py:1649-1653`): pop `args`, pop `cls` (`IndexError`s),
`cls.__new__(cls, *args)`; its answer is pushed with `self.append` looked up after the
call (onto whatever list `self.append` is bound to then, whether or not that is
`self.stack`). -/
def LoadNewobjSpec : Prop :=
  ∀ (nw : UV → UV → Option UV → UM UV) (s : US), uLoadNewobj nw s =
    match s.stack with
    | [] => .error (.indexError "pop from empty list") s
    | args :: r =>
      match r with
      | [] => .error (.indexError "pop from empty list") (withStack s r s)
      | cls :: r' =>
        match nw cls args none (withStack s r' s) with
        | .error e s2 => .error e s2
        | .ok v s2 => .ok () { s2 with lists := setList s2.aid (v :: s2.list s2.aid) s2.lists }

theorem withStack_twice (s : US) (r r' : List UV) :
    withStack (withStack s r s) r' (withStack s r s) = withStack s r' s := by
  simp only [withStack]
  congr 1
  unfold setList
  rw [List.map_map]
  congr 1
  funext p
  simp only [Function.comp]
  by_cases hp : p.1 = s.sid <;> simp [hp]

theorem loadNewobjSpec_proven : LoadNewobjSpec := by
  intro nw s
  unfold uLoadNewobj
  rw [run_bind, run_get]
  simp only
  rw [run_bind, popFrom_sid]
  cases hst : s.stack with
  | nil => rfl
  | cons args r =>
    simp only
    rw [run_bind, run_get]
    simp only
    have hsid : (withStack s r s).sid = s.sid := rfl
    have hl := withStack_stack hst r
    rw [run_bind, popFrom_sid, hl]
    cases r with
    | nil => rfl
    | cons cls r' =>
      simp only
      rw [withStack_twice s _ r', run_bind]
      rcases nw cls args none _ with ⟨v, s2⟩ | ⟨e, s2⟩
      · simp only [push, pushTo, run_bind, run_get, run_modify]
      · rfl

/-- **`load_newobj_ex`** (`Lib/pickle.py:1656-1661`): pop `kwargs`, `args`, `cls`
(`IndexError`s), `cls.__new__(cls, *args, **kwargs)`, its answer pushed with `self.append`
looked up after the call (the list it is bound to then). -/
def LoadNewobjExSpec : Prop :=
  ∀ (nw : UV → UV → Option UV → UM UV) (s : US), uLoadNewobjEx nw s =
    match s.stack with
    | [] => .error (.indexError "pop from empty list") s
    | kwargs :: r =>
      match r with
      | [] => .error (.indexError "pop from empty list") (withStack s r s)
      | args :: r' =>
        match r' with
        | [] => .error (.indexError "pop from empty list") (withStack s r' s)
        | cls :: r'' =>
          match nw cls args (some kwargs) (withStack s r'' s) with
          | .error e s2 => .error e s2
          | .ok v s2 => .ok () { s2 with lists := setList s2.aid (v :: s2.list s2.aid) s2.lists }

theorem loadNewobjExSpec_proven : LoadNewobjExSpec := by
  intro nw s
  unfold uLoadNewobjEx
  rw [run_bind, run_get]
  simp only
  rw [run_bind, popFrom_sid]
  cases hst : s.stack with
  | nil => rfl
  | cons kwargs r =>
    simp only
    rw [run_bind, run_get]
    simp only
    have hl := withStack_stack hst r
    rw [run_bind, popFrom_sid, hl]
    cases r with
    | nil => rfl
    | cons args r' =>
      simp only
      rw [withStack_twice s _ r', run_bind, run_get]
      simp only
      have hl2 := withStack_stack hst r'
      rw [run_bind, popFrom_sid, hl2]
      cases r' with
      | nil => rfl
      | cons cls r'' =>
        simp only
        rw [withStack_twice, run_bind]
        rcases nw cls args (some kwargs) _ with ⟨v, s2⟩ | ⟨e, s2⟩
        · simp only [push, pushTo, run_bind, run_get, run_modify]
        · rfl

/-- **`load_append`** (`Lib/pickle.py:1803-1807`): with `stack = self.stack` bound, pop the
value, read `stack[-1]` (`IndexError`s), then `list.append(value)` on that object: any
object's `append` (a user method may raise or re-enter), its answer dropped. -/
def LoadAppendSpec : Prop :=
  ∀ (app : UV → UV → UM UV) (s : US), uLoadAppend app s =
    match s.stack with
    | [] => .error (.indexError "pop from empty list") s
    | value :: r =>
      match r with
      | [] => .error (.indexError "list index out of range") (withStack s r s)
      | lst :: _ =>
        match app lst value (withStack s r s) with
        | .error e s2 => .error e s2
        | .ok _ s2 => .ok () s2

theorem loadAppendSpec_proven : LoadAppendSpec := by
  intro app s
  unfold uLoadAppend
  rw [run_bind, run_get]
  simp only
  rw [run_bind, popFrom_sid]
  cases hst : s.stack with
  | nil => rfl
  | cons value r =>
    simp only
    rw [run_bind, topOf_after_pop hst]
    cases r with
    | nil => rfl
    | cons lst r' =>
      simp only
      show (app lst value >>= fun _ => pure ()) _ = _
      rw [run_bind]
      rcases app lst value _ with ⟨v, s2⟩ | ⟨e, s2⟩ <;> rfl

end PyLean.Pickle.U
