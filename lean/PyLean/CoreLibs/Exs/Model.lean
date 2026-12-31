import PyLean.CoreLibs.Osv.Proofs
import PyLean.CoreLibs.Gal.Fix

/-! Python/errors.c, CPython 3.15.2, as it is written: the exception that is set and the ones that are handled in a thread; how they are made, set, taken, compared, normalized and chained -/

namespace PyLean.CoreLibs.Exs

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Gal (fix Grow Le)
open PyLean.CoreLibs.Osv (u8)

variable {O S α β : Type}

/-- What these functions read and write. NULL is `none`. -/
structure St (O S : Type) where
  /-- tstate->current_exception; tstate->exc_info->exc_value, and that of the items behind previous_item; tstate->recursion_headroom -/
  cur : Option O := none
  top : Option O := none
  below : List (Option O) := []
  headroom : Int := 0
  /-- `__context__`, `__cause__` and `__suppress_context__` of each exception -/
  ctx : O → Option O := fun _ => none
  cause : O → Option O := fun _ => none
  suppress : O → Bool := fun _ => false
  /-- the rest of the world -/
  out : S
/-- A call into the outside: an answer, or NULL with an exception that is set. It can change everything. -/
abbrev Fx (O S α : Type) := St O S → Except O α × St O S
/-- A piece of a format of PyErr_Format(): text, %s with the bytes of a C string, %d, %R, %S -/
inductive Pc (O : Type) | t (s : String) | s (b : List Nat) | d (n : Int) | R (x : O) | S (x : O)
  deriving DecidableEq

structure World (O S : Type) where
  none : O
  typeError : O
  systemError : O
  keyError : O
  recursionError : O
  memoryError : O
  /-- Py_TYPE(), tp_name of a class; PyExceptionClass_Check(), PyExceptionInstance_Check(), PyTuple_Check(), the items of a tuple, PyType_IsSubtype() -/
  typeOf : O → St O S → O
  tpName : O → St O S → String
  isExcClass : O → St O S → Bool
  isExc : O → St O S → Bool
  isTuple : O → St O S → Bool
  items : O → St O S → List O
  subtype : O → O → St O S → Bool
  /-- PyException_GetTraceback(), PyException_SetTraceback() -/
  tb : O → St O S → Option O
  setTb : O → O → Fx O S Unit
  /-- _PyObject_CallNoArgs(), PyObject_Call() with a tuple, PyObject_CallOneArg(); PyObject_IsSubclass(); PyObject_Repr(), of NULL too -/
  callNoArgs : O → Fx O S O
  callTuple : O → O → Fx O S O
  callOne : O → O → Fx O S O
  isSubclass : O → O → Fx O S Bool
  repr : Option O → Fx O S O
  /-- PyUnicode_FromFormatV(), PyUnicode_FromString(), PyUnicode_DecodeLocale() with "surrogateescape"; _PyException_AddNote() -/
  fmt : List (Pc O) → Fx O S O
  fromString : List Nat → Fx O S O
  fromLocale : List Nat → Fx O S O
  addNote : O → O → Fx O S Unit
  /-- a new tuple; get_memory_error(0, NULL, NULL), the MemoryError that is ready -/
  newTuple : List O → St O S → O × St O S
  memErr : St O S → O × St O S
  /-- _Py_ReachedRecursionLimitWithMargin(tstate, 2) at this depth of calls; PyErr_FormatUnraisable(), which takes the exception that is set -/
  reached : Nat → St O S → Bool
  unraisable : String → St O S → St O S

abbrev P (O S α : Type) := L Empty (St O S) α
/-- The process ends: by Py_FatalError() with this text, or by the use of NULL. -/
def fatal (m : String) : P O S α := fail "FATAL" m
def crash : P O S α := fail "CRASH" "NULL"
def call_ (f : Fx O S α) : P O S (Option α) := make fun s => match f s with | (.error e, s) => (none, { s with cur := some e }) | (.ok a, s) => (some a, s)

/-! ### The exception that is set -/
/-- _PyErr_SetRaisedException() (:24-30), PyErr_SetRaisedException() (:108-113) -/
def setRaised_ (_ : World O S) (e : Option O) : P O S Unit := step fun s => { s with cur := e }
/-- _PyErr_GetRaisedException() (:509-514), PyErr_GetRaisedException() (:516-521) -/
def getRaised_ (_ : World O S) : P O S (Option O) := make fun s => (s.cur, { s with cur := none })
/-- PyErr_Occurred() (:320-328), with _PyErr_Occurred() (pycore_pyerrors.h:75-82) -/
def occurred_ (W : World O S) (s : St O S) : Option O := s.cur.map fun e => W.typeOf e s
/-- _PyErr_GetTopmostException() (:115-127): the place of the item, and its exc_value -/
def topmost_ (_ : World O S) (s : St O S) : Nat × Option O := go s.top s.below
where go : Option O → List (Option O) → Nat × Option O
  | none, x :: l => ((go x l).1 + 1, (go x l).2)
  | v, _ => (0, v)

section
variable [DecidableEq O]
/-- One value of a field changes. -/
def upd (f : O → β) (x : O) (b : β) : O → β := fun a => if a = x then b else f a
def setCtx (x : O) (c : Option O) (s : St O S) : St O S := { s with ctx := upd s.ctx x c }

/-! ### The making and the setting of an exception. p is _PyErr_SetObject(), which these functions call and which calls them. -/
section
variable (W : World O S) (p : O × Option O → P O S Unit)
/-- _PyErr_FormatV() (:1217-1234) -/
def formatB (exc : O) (f : List (Pc O)) : P O S Unit := do
  setRaised_ W none
  match ← call_ (W.fmt f) with
  | none => return ()
  | some t => p (exc, some t)
/-- _PyErr_CreateException() (:32-56) -/
def createB (t : O) (v : Option O) : P O S (Option O) := withS fun s => do
  let r ← (match v with
    | none => call_ (W.callNoArgs t)
    | some x => if x = W.none then call_ (W.callNoArgs t) else if W.isTuple x s = true then call_ (W.callTuple t x) else call_ (W.callOne t x) : P O S (Option O))
  match r with
  | none => return none
  | some e => withS fun s => if W.isExc e s = true then return some e else do
    formatB W p W.typeError [.t "calling ", .R t, .t (" should have returned an instance of BaseException, not " ++ W.tpName (W.typeOf e s) s)]
    return none
/-- The end of _PyErr_Restore() (:86-98), for an exception v -/
def putB (v : O) (tb : Option O) : P O S Unit := match tb with
  | none => setRaised_ W (some v)
  | some b => do
    match ← call_ (W.setTb v b) with
    | none => return ()
    | some _ => setRaised_ W (some v)
/-- _PyErr_Restore() (:58-99) -/
def restoreB (t v tb : Option O) : P O S Unit := match t with
  | none => setRaised_ W none
  | some t => withS fun s => if v.map (fun x => W.typeOf x s) = some t then (match v with | none => return () | some v => putB W v tb) else do
    match ← createB W p t v with
    | none => return ()
    | some e => putB W e tb
/-- get_normalization_failure_note() (:129-149) -/
def note_ (exc : O) (val : Option O) : P O S (Option O) := do
  let args ← (do
    match ← call_ (W.repr val) with
    | none => do setRaised_ W none; call_ (W.fmt [.t "<unknown>"])
    | some a => return some a : P O S (Option O))
  withS fun s => match args with
    | none => do setRaised_ W none; call_ (W.fmt [.t ("Normalization failed: type=" ++ W.tpName exc s)])
    | some a => call_ (W.fmt [.t ("Normalization failed: type=" ++ W.tpName exc s ++ " args="), .S a])
/-- The loop over the contexts of the handled exception (:213-233): o, slow_o and slow_update_toggle -/
def cut_ (v c : O) : P O S Unit := loop (fun (a : O × O × Bool) => withS fun s => match s.ctx a.1 with
  | none => return .inr ()
  | some x => if x = v then do step (setCtx a.1 none); return .inr ()
    else if x = a.2.1 then return .inr ()
    else if a.2.2 = true then (match s.ctx a.2.1 with | none => crash | some y => return .inl (x, y, false)) else return .inl (x, a.2.1, true)) (c, c, false)
/-- The end of _PyErr_SetObject() (:197-240), for the exception v -/
def finishB (v : O) : P O S Unit := do
  withS fun s => match (topmost_ W s).2 with
    | none => return ()
    | some c => if c = W.none then return () else if c = v then return () else do
      cut_ v c
      step (setCtx v (some c))
  withS fun s => restoreB W p (some (W.typeOf v s)) (some v) (if W.isExc v s = true then W.tb v s else none)
/-- _PyErr_SetObject() (:151-241) -/
def setObjectB (a : O × Option O) : P O S Unit := withS fun s =>
  if W.isExcClass a.1 s = false then formatB W p W.systemError [.t "_PyErr_SetObject: exception ", .R a.1, .t " is not a BaseException subclass"] else do
    let sub ← (match a.2 with
      | none => pure (some false)
      | some v => if W.isExc v s = true then call_ (W.isSubclass (W.typeOf v s) a.1) else pure (some false) : P O S (Option Bool))
    match sub, a.2 with
    | none, _ => return ()
    | some true, some v => finishB W p v
    | _, _ => do
      setRaised_ W none
      match ← createB W p a.1 a.2 with
      | some v => finishB W p v
      | none => do
        let e ← getRaised_ W
        match ← note_ W a.1 a.2 with
        | none => setRaised_ W e
        | some n => match e with
          | none => crash
          | some x => do
            let _ ← call_ (W.addNote x n)
            setRaised_ W e
end
/-- The body calls the function and does nothing else with it. -/
macro "grow1" : tactic => `(tactic| first
  | exact Le.refl
  | assumption
  | intro _
  | apply Le.bind
  | apply Le.withS
  | apply Le.ite
  | split)
macro "grow" : tactic => `(tactic| repeat' grow1)
theorem format_le {W : World O S} {p q : O × Option O → P O S Unit} (h : ∀ a, Le (p a) (q a)) {e f} : Le (formatB W p e f) (formatB W q e f) := by
  unfold formatB; refine Le.bind Le.refl fun _ => Le.bind Le.refl fun r => ?_
  cases r; exact Le.refl; exact h _
theorem create_le {W : World O S} {p q : O × Option O → P O S Unit} (h : ∀ a, Le (p a) (q a)) {t v} : Le (createB W p t v) (createB W q t v) := by
  unfold createB; refine Le.withS fun s => Le.bind Le.refl fun r => ?_
  cases r with
  | none => exact Le.refl
  | some e => exact Le.withS fun s => Le.ite Le.refl (Le.bind (format_le h) fun _ => Le.refl)
theorem restore_le {W : World O S} {p q : O × Option O → P O S Unit} (h : ∀ a, Le (p a) (q a)) {t v b} : Le (restoreB W p t v b) (restoreB W q t v b) := by
  unfold restoreB
  cases t with
  | none => exact Le.refl
  | some t => exact Le.withS fun s => Le.ite Le.refl (Le.bind (create_le h) fun _ => Le.refl)
theorem finish_le {W : World O S} {p q : O × Option O → P O S Unit} (h : ∀ a, Le (p a) (q a)) {v} : Le (finishB W p v) (finishB W q v) :=
  Le.bind Le.refl fun _ => Le.withS fun _ => restore_le h
theorem setObject_grow (W : World O S) : Grow (setObjectB W) := by
  intro p q h a
  refine Le.withS fun s => Le.ite (format_le h) (Le.bind Le.refl fun sub => ?_)
  split
  · exact Le.refl
  · exact finish_le h
  · refine Le.bind Le.refl fun _ => Le.bind (create_le h) fun r => ?_
    cases r with
    | some v => exact finish_le h
    | none => exact Le.refl

variable (W : World O S)
/-- _PyErr_SetObject() (:151-241), PyErr_SetObject() (:243-248) -/
def setObject_ (exc : O) (val : Option O) : P O S Unit := fix (setObjectB W) (setObject_grow W) (exc, val)
/-- The function that the others call -/
def so (a : O × Option O) : P O S Unit := setObject_ W a.1 a.2
def create_ (t : O) (v : Option O) : P O S (Option O) := createB W (so W) t v
/-- _PyErr_Restore() (:58-99), PyErr_Restore() (:101-106) -/
def restore_ (t v tb : Option O) : P O S Unit := restoreB W (so W) t v tb
/-- _PyErr_Clear() (:548-552), PyErr_Clear() (:555-560) -/
def clear_ : P O S Unit := restore_ W none none none
/-- _PyErr_Fetch() (:523-537), PyErr_Fetch() (:540-545): the class, the exception, its traceback -/
def fetch_ : P O S (Option O × Option O × Option O) := do
  let e ← getRaised_ W
  match e with
  | none => return (none, none, none)
  | some e => withS fun s => return (some (W.typeOf e s), some e, W.tb e s)
/-- _PyErr_SetKeyError() (:257-275) -/
def setKeyError_ (arg : O) : P O S Unit := do
  clear_ W
  match ← call_ (W.callOne W.keyError arg) with
  | none => return ()
  | some e => withS fun s => setObject_ W (W.typeOf e s) (some e)
/-- _PyErr_SetNone() (:277-281), PyErr_SetNone() (:284-289) -/
def setNone_ (exc : O) : P O S Unit := setObject_ W exc none
/-- _PyErr_SetString() (:292-301), PyErr_SetString() (:303-308) -/
def setString_ (exc : O) (t : List Nat) : P O S Unit := do
  match ← call_ (W.fromString t) with
  | none => return ()
  | some v => setObject_ W exc (some v)
/-- _PyErr_SetLocaleString() (:310-318) -/
def setLocale_ (exc : O) (t : List Nat) : P O S Unit := do
  match ← call_ (W.fromLocale t) with
  | none => return ()
  | some v => setObject_ W exc (some v)
/-- _PyErr_FormatV() (:1217-1234), PyErr_FormatV() (:1237-1242), _PyErr_Format() (:1245-1254), PyErr_Format() (:1257-1266), which give NULL -/
def format_ (exc : O) (f : List (Pc O)) : P O S (Option O) := do formatB W (so W) exc f; return none
/-- PyErr_BadArgument() (:803-810) -/
def badArgument_ : P O S Int := do setString_ W W.typeError (u8 "bad argument type for built-in operation"); return 0
/-- PyErr_NoMemory() (:812-817), with _PyErr_NoMemory() (Objects/exceptions.c:4153-4167) -/
def noMemory_ : P O S (Option O) := do let e ← make W.memErr; setRaised_ W (some e); return none
/-- _PyErr_BadInternalCall() (:1195-1202), and PyErr_BadInternalCall() (:1207-1214) -/
def badCallAt_ (file : List Nat) (line : Int) : P O S Unit := do let _ ← format_ W W.systemError [.s file, .t ":", .d line, .t ": bad argument to internal function"]; return ()
def badCall_ : P O S Unit := setString_ W W.systemError (u8 "bad argument to internal function")

/-! ### The comparison -/
/-- `for (i = 0; i < n; i++)` (:352-358) -/
def anyOf (p : O → P O S Bool) : List O → P O S Bool
  | [] => return false
  | x :: l => do if ← p x then return true else anyOf p l
/-- PyErr_GivenExceptionMatches() (:331-370), at a depth of calls -/
def givenB (p : Nat × Option O × Option O → P O S Bool) (a : Nat × Option O × Option O) : P O S Bool := match a.2.1, a.2.2 with
  | some e, some x => withS fun s =>
    if W.isTuple x s = true then
      if W.reached a.1 s = true then do
        let old ← getRaised_ W
        setString_ W W.recursionError (u8 "maximum recursion depth exceeded while checking exception tuple")
        step (W.unraisable "Exception ignored while checking exception tuple")
        setRaised_ W old
        return false
      else anyOf (fun i => p (a.1 + 1, some e, some i)) (W.items x s)
    else
      let c := if W.isExc e s = true then W.typeOf e s else e
      if W.isExcClass c s = true ∧ W.isExcClass x s = true then return W.subtype c x s else return decide (c = x)
  | _, _ => return false
theorem any_le {p q : O → P O S Bool} (h : ∀ a, Le (p a) (q a)) : ∀ l, Le (anyOf p l) (anyOf q l)
  | [] => Le.refl
  | x :: l => by
    unfold anyOf
    refine Le.bind (h x) fun b => ?_
    cases b; exact any_le h l; exact Le.refl
theorem given_grow : Grow (givenB W) := by
  intro p q h a
  obtain ⟨d, e, x⟩ := a
  cases e with
  | none => exact Le.refl
  | some e => cases x with
    | none => exact Le.refl
    | some x => exact Le.withS fun s => Le.ite (Le.ite Le.refl (any_le (fun _ => h _) _)) Le.refl
def given_ (d : Nat) (e x : Option O) : P O S Bool := fix (givenB W) (given_grow W) (d, e, x)
/-- _PyErr_ExceptionMatches() (:373-377), PyErr_ExceptionMatches() (:380-385) -/
def matches_ (d : Nat) (x : Option O) : P O S Bool := withS fun s => given_ W d (occurred_ W s) x

/-! ### Normalization -/
/-- A turn of _PyErr_NormalizeException() (:405-497): recursion_depth, *exc, *val, *tb. The end gives the three. -/
def normTurn (d : Nat) (a : Nat × Option O × Option O × Option O) : P O S ((Nat × Option O × Option O × Option O) ⊕ (Option O × Option O × Option O)) :=
  let (n, exc, val, tb) := a
  match exc with
  | none => do step (fun s => { s with headroom := s.headroom - 1 }); return .inr (none, val, tb)
  | some t =>
    let v := val.getD W.none
    let done (t v : O) := (do step (fun s => { s with headroom := s.headroom - 1 }); return .inr (some t, some v, tb) : P O S ((Nat × Option O × Option O × Option O) ⊕ (Option O × Option O × Option O)))
    let error : P O S ((Nat × Option O × Option O × Option O) ⊕ (Option O × Option O × Option O)) := do
      let _ ← (if n + 1 = 32 then setString_ W W.recursionError (u8 "maximum recursion depth exceeded while normalizing an exception") else pure () : P O S Unit)
      let (t', v', tb') ← fetch_ W
      if n + 1 ≥ 34 then do
        if ← given_ W d t' (some W.memoryError) then fatal "Cannot recover from MemoryErrors while normalizing exceptions." else fatal "Cannot recover from the recursive normalization of an exception."
      else return .inl (n + 1, t', v', tb'.or tb)
    withS fun s => if W.isExcClass t s = false then done t v else
      let new := (do
        match ← create_ W t (some v) with
        | none => error
        | some e => done t e : P O S ((Nat × Option O × Option O × Option O) ⊕ (Option O × Option O × Option O)))
      if W.isExc v s = false then new else do
        let c := W.typeOf v s
        match ← call_ (W.isSubclass c t) with
        | none => error
        | some true => done c v
        | some false => new
/-- _PyErr_NormalizeException() (:398-498), PyErr_NormalizeException() (:501-506) -/
def normalize_ (d : Nat) (exc val tb : Option O) : P O S (Option O × Option O × Option O) := do
  step fun s => { s with headroom := s.headroom + 1 }
  loop (normTurn W d) (0, exc, val, tb)

/-! ### The exceptions that are handled -/
/-- get_exc_type() (:562-574), get_exc_traceback() (:576-587) -/
def excType_ (e : Option O) (s : St O S) : O := match e with | none => W.none | some e => if e = W.none then W.none else W.typeOf e s
def excTb_ (e : Option O) (s : St O S) : O := match e with | none => W.none | some e => if e = W.none then W.none else (W.tb e s).getD W.none
/-- _PyErr_GetExcInfo() (:589-598), PyErr_GetExcInfo() (:631-636) -/
def excInfo_ (s : St O S) : O × Option O × O := let e := (topmost_ W s).2; (excType_ W e s, e, excTb_ W e s)
/-- _PyErr_GetHandledException() (:600-609), PyErr_GetHandledException() (:611-616) -/
def handled_ (s : St O S) : Option O := match (topmost_ W s).2 with | none => none | some e => if e = W.none then none else some e
/-- _PyErr_SetHandledException() (:618-622), PyErr_SetHandledException() (:624-629) -/
def setHandled_ (e : Option O) : P O S Unit := step fun s => { s with top := if e = some W.none then none else e }
/-- PyErr_SetExcInfo() (:638-646) -/
def setExcInfo_ (_ v _ : Option O) : P O S Unit := setHandled_ W v
/-- _PyErr_StackItemToExcInfoTuple() (:649-671) of an item with this exc_value -/
def excTuple_ (e : Option O) : P O S O := withS fun s => make (W.newTuple [excType_ W e s, e.getD W.none, excTb_ W e s])

/-! ### Chains -/
/-- _PyErr_ChainExceptions1Tstate() (:716-730), _PyErr_ChainExceptions1() (:732-737) -/
def chain1_ (e : Option O) : P O S Unit := match e with
  | none => return ()
  | some e => withS fun s => if (occurred_ W s).isSome = true then do
      match ← getRaised_ W with
      | none => crash
      | some e2 => do step (setCtx e2 (some e)); setRaised_ W (some e2)
    else setRaised_ W (some e)
/-- _PyErr_ChainExceptions() (:679-709) -/
def chain_ (d : Nat) (t v tb : Option O) : P O S Unit := match t with
  | none => return ()
  | some t => withS fun s =>
    if W.isExcClass t s = false then do
      let _ ← format_ W W.systemError [.t "_PyErr_ChainExceptions: exception ", .R t, .t " is not a BaseException subclass"]
      return ()
    else if (occurred_ W s).isSome = true then do
      let (_, v, tb) ← normalize_ W d (some t) v tb
      let _ ← (match v, tb with
        | some v, some b => do let _ ← call_ (W.setTb v b); pure ()
        | none, some _ => crash
        | _, none => pure () : P O S Unit)
      match ← getRaised_ W with
      | none => crash
      | some e2 => do step (setCtx e2 v); setRaised_ W (some e2)
    else restore_ W (some t) v tb
/-- _PyErr_ChainStackItem() (:745-761) -/
def chainItem_ : P O S Unit := withS fun s =>
  if s.top = none ∨ s.top = some W.none then return () else do
    match ← getRaised_ W with
    | none => crash
    | some e => withS fun s => setObject_ W (W.typeOf e s) (some e)
/-- _PyErr_FormatVFromCause() (:763-777), _PyErr_FormatFromCauseTstate() (:779-788), _PyErr_FormatFromCause() (:790-799), which give NULL -/
def formatCause_ (exc : O) (f : List (Pc O)) : P O S (Option O) := do
  let e ← getRaised_ W
  let _ ← format_ W exc f
  let e2 ← getRaised_ W
  match e, e2 with
  | some e, some e2 => do
    step fun s => { s with cause := upd s.cause e2 (some e), suppress := upd s.suppress e2 true }
    step (setCtx e2 (some e))
    setRaised_ W (some e2)
    return none
  | _, _ => crash
/-- _PyErr_FormatNote() (:1269-1293) -/
def formatNote_ (f : List (Pc O)) : P O S Unit := do
  match ← getRaised_ W with
  | none => return ()
  | some e => do
    match ← call_ (W.fmt f) with
    | none => chain1_ W (some e)
    | some n => do
      match ← call_ (W.addNote e n) with
      | none => chain1_ W (some e)
      | some _ => setRaised_ W (some e)
end
end PyLean.CoreLibs.Exs
