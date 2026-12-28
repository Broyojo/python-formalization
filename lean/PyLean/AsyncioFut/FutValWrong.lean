import PyLean.AsyncioFut.FutVal

/-!
# Wrong bodies of the methods of `Future`, each refuted; and the closed statements

The instance: loops, results, callbacks and classes are numbers, the rest of the program is the list
of the calls of `call_soon`. The loop 9 is in debug mode, the callback 99 makes `call_soon` raise.
-/

namespace PyLean.AsyncioFut.Val.Wrong

open PyLean.AsyncioFut.Val

abbrev R := List (Nat × Ctx)
abbrev S := St Nat Int Nat R
abbrev P : Out Nat Int Nat Nat R where
  getEventLoop s := (s, .ok 5)
  getDebug l s := (s, .ok (l == 9 && s.fut.loop.isSome))
  callSoon fn ctx s := if fn = 99 then (s, .error 0) else ({ s with rest := s.rest ++ [(fn, ctx)] }, .ok ())
  ne f fn s := (s, .ok (f != fn))
  make c s := (s, .ok (.exn c))
  repr s := (s, .ok "<F>")

abbrev M0 := M S

def st (f : Fut Nat Int Nat) : S :=
  { fut := f, exns := [{ cls := "ValueError", tb := some 3 }, { cls := "StopIteration", isStop := true }], cur := 7, rest := [] }

def errs {α : Type} (r : S × Except Nat α) : List Exn × Option Nat :=
  (r.1.exns, match r.2 with | .ok _ => none | .error e => some e)

/-! `__init__` -/

/-- No check for a future that has a loop (the note's). -/
def initNoCheck (P : Out Nat Int Nat Nat R) (loop : Option Nat) : M0 Unit := do
  modFut fun f => { f with loop := none }
  init P loop
/-- `loop or get_event_loop()` with a loop whose truth is false: the default one is taken. -/
def initOr (P : Out Nat Int Nat Nat R) (loop : Option Nat) : M0 Unit := init P (if loop = some 0 then none else loop)
/-- The traceback is always taken. -/
def initTb (P : Out Nat Int Nat Nat R) (loop : Option Nat) : M0 Unit := do
  init P loop; modFut fun f => { f with srcTb := true }

theorem not_initNoCheck : ¬ InitSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) initNoCheck := fun h => by
  have := (h P (st { loop := some 1 }) (some 2)).1 rfl
  exact absurd (congrArg errs this) (by decide)
theorem not_initOr : ¬ InitSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) initOr := fun h => by
  have := (((h P (st {}) (some 0)).2 rfl).1 0 rfl).2.1 _ rfl
  exact absurd (congrArg (fun r => r.1.fut.loop) this) (by decide)
theorem not_initTb : ¬ InitSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) initTb := fun h => by
  have := (((h P (st {}) (some 1)).2 rfl).1 1 rfl).2.1 _ rfl
  exact absurd (congrArg (fun r => r.1.fut.srcTb) this) (by decide)

/-! `result` -/

/-- Always `None` (the note's). -/
def resNone : M0 (Option Int) := do let _ ← result; return none
/-- The flag stays: "exception was never retrieved" is reported for one that was. -/
def resLog : M0 (Option Int) := do
  let l := (← get).fut.logTb
  fun s => let r := result s; ({ r.1 with fut := { r.1.fut with logTb := l } }, r.2)
/-- `raise self._exception` without `with_traceback`. -/
def resTb : M0 (Option Int) := fun s =>
  let r := result s
  (if s.fut.state = .finished then { r.1 with exns := s.exns } else r.1, r.2)
/-- A pending future gives `None`. -/
def resPending : M0 (Option Int) := do
  if (← get).fut.state = .pending then return none
  result

theorem not_resNone : ¬ ResultSpec (L := Nat) (V := Int) (Fn := Nat) (R := R) resNone := fun h => by
  have := ((h (st { state := .finished, result := some 4 })).2.2 rfl).1 rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
theorem not_resLog : ¬ ResultSpec (L := Nat) (V := Int) (Fn := Nat) (R := R) resLog := fun h => by
  have := ((h (st { state := .finished, exception := some (.exn 0), logTb := true })).2.2 rfl).2.1 0 rfl
  exact absurd (congrArg (fun r => r.1.fut.logTb) this) (by decide)
theorem not_resTb : ¬ ResultSpec (L := Nat) (V := Int) (Fn := Nat) (R := R) resTb := fun h => by
  have := ((h (st { state := .finished, exception := some (.exn 0), excTb := some 8 })).2.2 rfl).2.1 0 rfl
  exact absurd (congrArg errs this) (by decide)
theorem not_resPending : ¬ ResultSpec (L := Nat) (V := Int) (Fn := Nat) (R := R) resPending := fun h => by
  have := (h (st {})).2.1 rfl
  exact absurd (congrArg errs this) (by decide)

/-! `add_done_callback` -/

/-- The callback of a future that is done is only added, and never called. -/
def addOnly (P : Out Nat Int Nat Nat R) (fn : Nat) (ctx : Ctx) : M0 Unit := do
  let c := (← get).cur
  modFut fun f => { f with callbacks := f.callbacks.map (· ++ [(fn, if ctx = .none then .copy c else ctx)]) }
/-- No copy of the context: `None` is stored, and the callback runs in the context of who completes. -/
def addNoCopy (P : Out Nat Int Nat Nat R) (fn : Nat) (ctx : Ctx) : M0 Unit := do
  if (← get).fut.state ≠ .pending then P.callSoon fn ctx
  else modFut fun f => { f with callbacks := f.callbacks.map (· ++ [(fn, ctx)]) }
/-- The new callback goes to the front. -/
def addFront (P : Out Nat Int Nat Nat R) (fn : Nat) (ctx : Ctx) : M0 Unit := do
  if (← get).fut.state ≠ .pending then P.callSoon fn ctx
  else
    let c := (← get).cur
    modFut fun f => { f with callbacks := f.callbacks.map ((fn, if ctx = .none then .copy c else ctx) :: ·) }

theorem not_addOnly : ¬ AddSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) addOnly := fun h => by
  have := (h P (st { state := .finished, loop := some 1, callbacks := some [] }) 1 .none).1 (by decide) rfl
  exact absurd (congrArg (fun r => r.1.rest) this) (by decide)
theorem not_addNoCopy : ¬ AddSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) addNoCopy := fun h => by
  have := ((h P (st { callbacks := some [] }) 1 .none).2.2 rfl [] rfl).1 rfl
  exact absurd (congrArg (fun r => r.1.fut.callbacks) this) (by decide)
theorem not_addFront : ¬ AddSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) addFront := fun h => by
  have := ((h P (st { callbacks := some [(2, .obj 0)] }) 1 (.obj 0)).2.2 rfl _ rfl).2 (by decide)
  exact absurd (congrArg (fun r => r.1.fut.callbacks) this) (by decide)

/-! `remove_done_callback` -/

/-- Every callback goes (the note's). -/
def remAll (P : Out Nat Int Nat Nat R) (_ : Nat) (_ : Nat) : M0 (Option Int) := do
  let n := ((← get).fut.callbacks.getD []).length
  modFut fun f => { f with callbacks := some [] }
  return some n
/-- `list.remove`: only the first one goes. -/
def remFirst (P : Out Nat Int Nat Nat R) (_ : Nat) (fn : Nat) : M0 (Option Int) := do
  let cbs := (← get).fut.callbacks.getD []
  let kept := cbs.eraseP fun c => c.1 = fn
  modFut fun f => { f with callbacks := some kept }
  return some (cbs.length - kept.length)
/-- The number of those that stay. -/
def remCount (P : Out Nat Int Nat Nat R) (n : Nat) (fn : Nat) : M0 (Option Int) := do
  let _ ← removeDone P n fn
  return some ((← get).fut.callbacks.getD []).length

theorem rem_ex {F : Out Nat Int Nat Nat R → Nat → Nat → S → S × Except Nat (Option Int)}
    (h : RemoveSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) F) :
    F P 9 1 (st { callbacks := some [(1, .none), (2, .none), (1, .none), (3, .none)] }) =
      (st { callbacks := some [(2, .none), (3, .none)] }, .ok (some 2)) :=
  (h P (st { callbacks := some [(1, .none), (2, .none), (1, .none), (3, .none)] }) 1 _ rfl).1 (· != 1) 9 (by decide)
    fun _ _ => rfl

def remObs (r : S × Except Nat (Option Int)) := (r.1.fut.callbacks, r.2.toOption)
theorem not_remAll : ¬ RemoveSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) remAll := fun h =>
  absurd (congrArg (fun r => r.1.fut.callbacks) (rem_ex h)) (by decide)
theorem not_remFirst : ¬ RemoveSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) remFirst := fun h =>
  absurd (congrArg (fun r => r.1.fut.callbacks) (rem_ex h)) (by decide)

/-- Three callbacks, one goes: two stay. -/
theorem not_remCount : ¬ RemoveSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) remCount := fun h => by
  have := (h P (st { callbacks := some [(1, .none), (2, .none), (3, .none)] }) 1 _ rfl).1 (· != 1) 9 (by decide)
    fun _ _ => rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)

/-! `set_result` -/

/-- The value is not stored (the note's). -/
def setLost (P : Out Nat Int Nat Nat R) (_ : Option Int) : M0 Unit := setResult P none
/-- A second `set_result` is taken. -/
def setTwice (P : Out Nat Int Nat Nat R) (v : Option Int) : M0 Unit := do
  modFut fun f => { f with state := .pending }
  setResult P v
/-- The callbacks are called last in, first out. -/
def setReverse (P : Out Nat Int Nat Nat R) (v : Option Int) : M0 Unit := do
  if (← get).fut.state = .pending then modFut fun f => { f with callbacks := f.callbacks.map List.reverse }
  setResult P v
/-- The callbacks stay in the list, and run again. -/
def setKeeps (P : Out Nat Int Nat Nat R) (v : Option Int) : M0 Unit := do
  let c := (← get).fut.callbacks
  setResult P v
  modFut fun f => { f with callbacks := c }

theorem not_setLost : ¬ SetResultSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) setLost := fun h => by
  have := calls_run ((h P (st { callbacks := some [] }) (some 4) _ rfl).2 rfl)
  exact absurd (congrArg (fun r => r.1.fut.result) this) (by decide)
theorem not_setTwice : ¬ SetResultSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) setTwice := fun h => by
  have := ((h P (st { state := .finished, callbacks := some [] }) (some 4) _ rfl).1 (by decide)).1 _ _ rfl
  exact absurd (congrArg errs this) (by decide)
theorem not_setReverse : ¬ SetResultSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) setReverse := fun h => by
  have := calls_run ((h P (st { callbacks := some [(1, .none), (2, .none)] }) (some 4) _ rfl).2 rfl)
  exact absurd (congrArg (fun r => r.1.rest) this) (by decide)
theorem not_setKeeps : ¬ SetResultSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) setKeeps := fun h => by
  have := calls_run ((h P (st { callbacks := some [(1, .none), (2, .none)] }) (some 4) _ rfl).2 rfl)
  exact absurd (congrArg (fun r => r.1.fut.callbacks) this) (by decide)

/-! `set_exception` -/

/-- `set_exception` with another treatment of the object, and a last step `fin`. -/
def seWith (change : Obj → M0 Obj) (fin : M0 Unit) (P : Out Nat Int Nat Nat R) (a : EArg Nat) : M0 Unit := do
  if (← get).fut.state ≠ .pending then raiseState P
  let o ← match a with
    | .cls c => P.make c
    | .inst o => (pure o : M0 Obj)
  let o ← change o
  modFut fun f => { f with exception := o.slot }
  match o with
  | .none => raiseNew "AttributeError" "'NoneType' object has no attribute '__traceback__'"
  | .other x => raiseNew "AttributeError" (x.noAttr "__traceback__")
  | .exn e => do
    let tb := ((← get).exns[e]?.map (·.tb)).getD none
    modFut fun f => { f with excTb := tb }
    modFut fun f => { f with state := .finished }
    schedule P
    fin

def setLog : M0 Unit := modFut fun f => { f with logTb := true }
/-- A `StopIteration` is stored as it is (the note's). -/
abbrev seStop := seWith pure setLog
/-- The flag is never set (the note's): an exception that nobody asks for is lost without a word. -/
abbrev seNoLog := seWith noStop (pure ())
/-- The `RuntimeError` has no cause: `raise RuntimeError(...)` without `from`. -/
abbrev seNoCause := seWith (fun o => do
  let o' ← noStop o
  if o' ≠ o then match o' with
    | .exn n => modExn n fun x => { x with cause := none, suppress := false }
    | _ => pure ()
  return o') setLog

/-- `None` is stored like another object, so that `result()` would not find the later result (the model until 2026-12-28). -/
def seNoneStored (P : Out Nat Int Nat Nat R) (a : EArg Nat) : M0 Unit := match a with
  | .inst .none => do
    if (← get).fut.state ≠ .pending then raiseState P
    modFut fun f => { f with exception := some .none }
    raiseNew "AttributeError" "'NoneType' object has no attribute '__traceback__'"
  | a => setException P a
/-- `None` finishes the future without an exception, as if it were `set_result(None)`. -/
def seNoneDone (P : Out Nat Int Nat Nat R) (a : EArg Nat) : M0 Unit := match a with
  | .inst .none => setResult P none
  | a => setException P a
/-- `None` is refused before anything is stored: an earlier object stays in `_exception`. -/
def seNoneRefused (P : Out Nat Int Nat Nat R) (a : EArg Nat) : M0 Unit := match a with
  | .inst .none => do
    if (← get).fut.state ≠ .pending then raiseState P
    raiseNew "AttributeError" "'NoneType' object has no attribute '__traceback__'"
  | a => setException P a

/-- What `Stored` says for the instance. -/
theorem se_ex {F : Out Nat Int Nat Nat R → EArg Nat → S → S × Except Nat Unit}
    (h : SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) F) (e : Nat) (x : Exn)
    (hx : (st { callbacks := some [] }).exns[e]? = some x) :
    (F P (.inst (.exn e)) (st { callbacks := some [] })).1.exns = (stored (st { callbacks := some [] }) e x).1.exns ∧
    (F P (.inst (.exn e)) (st { callbacks := some [] })).1.fut.exception =
      some (.exn (stored (st { callbacks := some [] }) e x).2) ∧
    (F P (.inst (.exn e)) (st { callbacks := some [] })).1.fut.logTb = true := by
  obtain ⟨s2, q, h1, h2, -⟩ := (((h P (st { callbacks := some [] }) (.inst (.exn e))).2 rfl).1 _ rfl trivial).1 e x [] rfl hx rfl
  cases h1
  rw [h2 rfl]
  exact ⟨rfl, rfl, rfl⟩

/-- What `Stored` says of `None`, for a future whose earlier `set_exception(0)` failed. -/
theorem se_none {F : Out Nat Int Nat Nat R → EArg Nat → S → S × Except Nat Unit}
    (h : SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) F) :
    let r := F P (.inst .none) (st { callbacks := some [], exception := some (.other { tn := "int" }) })
    r.1.fut.exception = none ∧ r.1.fut.state = .pending := by
  have := (((h P (st { callbacks := some [], exception := some (.other { tn := "int" }) }) (.inst .none)).2 rfl).1 _ rfl trivial).2.2 rfl
  dsimp only
  rw [this]
  exact ⟨rfl, rfl⟩
theorem not_seNoneStored : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) seNoneStored := fun h =>
  absurd (se_none h).1 (by decide)
theorem not_seNoneDone : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) seNoneDone := fun h =>
  absurd (se_none h).2 (by decide)
theorem not_seNoneRefused : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) seNoneRefused := fun h =>
  absurd (se_none h).1 (by decide)
theorem not_seStop : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) seStop := fun h =>
  absurd (se_ex h 1 _ rfl).2.1 (by decide)
theorem not_seNoLog : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) seNoLog := fun h =>
  absurd (se_ex h 0 _ rfl).2.2 (by decide)
theorem not_seNoCause : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) seNoCause := fun h =>
  absurd (se_ex h 1 _ rfl).1 (by decide)

/-- Every object that is no exception is refused (the statement until 2026-12-28, and the review's). -/
theorem not_seRefuses : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) (seWith noStop setLog) := fun h => by
  obtain ⟨s2, q, h1, h2, -⟩ := ((((h P (st { callbacks := some [] }) (.inst (.other { tn := "types.SimpleNamespace", tb := some none }))).2 rfl).1 _ rfl
    rfl).2.1 _ rfl).2 _ [] rfl rfl
  cases h1
  exact absurd (congrArg (fun r => r.1.fut.state) (h2 rfl)) (by decide)
/-- The object that has a `__traceback__` finishes the future, but the flag stays: nobody is told of it. -/
def seOtherQuiet (P : Out Nat Int Nat Nat R) (a : EArg Nat) : M0 Unit := match a with
  | .inst (.other x) => do setException P (.inst (.other x)); modFut fun f => { f with logTb := false }
  | a => setException P a
theorem not_seOtherQuiet : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) seOtherQuiet := fun h => by
  obtain ⟨s2, q, h1, h2, -⟩ := ((((h P (st { callbacks := some [] }) (.inst (.other { tn := "types.SimpleNamespace", tb := some none }))).2 rfl).1 _ rfl
    rfl).2.1 _ rfl).2 _ [] rfl rfl
  cases h1
  exact absurd (congrArg (fun r => r.1.fut.logTb) (h2 rfl)) (by decide)
/-- The name of the type is not cut. -/
def seUncut (P : Out Nat Int Nat Nat R) (a : EArg Nat) : M0 Unit := match a with
  | .inst (.other x) => do
    if (← get).fut.state ≠ .pending then raiseState P
    modFut fun f => { f with exception := some (.other x) }
    match x.tb with
    | none => raiseNew "AttributeError" ("'" ++ x.tn ++ "' object has no attribute '__traceback__'")
    | some tb => complete P tb
  | a => setException P a
theorem not_seUncut : ¬ SetExceptionSpec (L := Nat) (V := Int) (Fn := Nat) (C := Nat) (R := R) seUncut := fun h => by
  have := ((((h P (st { callbacks := some [] }) (.inst (.other { tn := String.ofList (List.replicate 101 'a') }))).2 rfl).1 _ rfl
    rfl).2.1 _ rfl).1 rfl
  exact absurd (congrArg errs this) (by decide +kernel)

/-! `__await__` -/

/-- No `_asyncio_future_blocking = True` (the note's): `Task` then raises "yield was used". -/
def awNoFlag : M0 (Step Int) := do
  if (← get).fut.state = .pending then return .yieldSelf
  return .done (← result)
/-- It yields once also if the future is done. -/
def awAlways : M0 (Step Int) := do modFut fun f => { f with blocking := true }; return .yieldSelf
/-- No second test: a future that is still pending gives the error of `result()`. -/
def awNoTest (exc : Option Nat) : M0 (Step Int) := do
  match exc with
  | some e => raise e
  | none => return .done (← result)

theorem not_awNoFlag : ¬ AwaitSpec (L := Nat) (V := Int) (Fn := Nat) (R := R) awNoFlag awaitResume := fun h =>
  absurd (congrArg (fun r => r.1.fut.blocking) ((h (st {})).1 rfl)) (by decide)
theorem not_awAlways : ¬ AwaitSpec (L := Nat) (V := Int) (Fn := Nat) (R := R) awAlways awaitResume := fun h =>
  absurd (congrArg (fun r => r.1.fut.blocking) (((h (st { state := .finished })).2.1 (by decide)).1 _ none rfl))
    (by decide)
theorem not_awNoTest : ¬ AwaitSpec (L := Nat) (V := Int) (Fn := Nat) (R := R) awaitStart awNoTest := fun h =>
  absurd (congrArg errs ((h (st {})).2.2.2.1 rfl)) (by decide)

end PyLean.AsyncioFut.Val.Wrong

namespace PyLean.AsyncioFut.Val

def FutInit : Prop := ∀ L V Fn C R : Type, InitSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) init
theorem futInit : FutInit := fun _ _ _ _ _ => init_spec
def FutResult : Prop := ∀ L V Fn R : Type, ResultSpec (L := L) (V := V) (Fn := Fn) (R := R) result
theorem futResult : FutResult := fun _ _ _ _ => result_spec
def FutCallbacks : Prop := ∀ L V Fn C R : Type, AddSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) addDone ∧
  RemoveSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) removeDone
theorem futCallbacks : FutCallbacks := fun _ _ _ _ _ => ⟨addDone_spec, removeDone_spec⟩
def FutSet : Prop := ∀ L V Fn C R : Type, SetResultSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) setResult ∧
  SetExceptionSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) setException
theorem futSet : FutSet := fun _ _ _ _ _ => ⟨setResult_spec, setException_spec⟩
def FutAwait : Prop := ∀ L V Fn R : Type, AwaitSpec (L := L) (V := V) (Fn := Fn) (R := R) awaitStart awaitResume ∧
  ResultSpec (L := L) (V := V) (Fn := Fn) (R := R) result
theorem futAwait : FutAwait := fun _ _ _ _ => ⟨await_spec, result_spec⟩
def FutDoneStays : Prop := ∀ L V Fn C R : Type, DoneStays (L := L) (V := V) (Fn := Fn) (C := C) (R := R) Call.run
theorem futDoneStays : FutDoneStays := fun _ _ _ _ _ => doneStays

end PyLean.AsyncioFut.Val
