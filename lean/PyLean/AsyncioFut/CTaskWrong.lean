import PyLean.AsyncioFut.CTaskMore

/-! Wrong functions that the statements of the C `Task` refuse, each by one instance. -/

namespace PyLean.AsyncioFut.CTask

open PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

abbrev T0 := T Nat (List Nat)
abbrev S0 := S Nat (List Nat)
abbrev O0 := Ops Nat (List Nat)

/-- A call out leaves its number. -/
def lg (n : Nat) : T0 Unit := fun s => ({ s with rest := { s.rest with rest := s.rest.rest ++ [n] } }, .ok ())

/-- `call_soon` leaves 100, or 101 and the number of the exception; coroutine 5 gives `None`, 6 returns 7, 7 raises exception 0, and all of them raise what is
thrown into them; the future 1 is exact, 2 is not; the object 9 is no coroutine; `cancel` of the object 8 is true. -/
def P0 : O0 where
  me := 0
  exact i := i = 1
  policyLoop := pure 1
  getDebug _ := pure false
  extractStack := pure none
  callSoon _ f _ _ := lg (match f with | .step _ none => 100 | .step _ (some e) => 101 + e | _ => 99)
  send c s := if c = 6 then (s, .ret (some (.other 7))) else if c = 7 then (s, .err 0) else (s, .next none)
  throw _ e := do lg (200 + e); CVal.raise e
  stopValue _ := none
  reprV _ := pure "r"
  reprE _ := pure "e"
  cancel v m := do lg (match m with | none => 300 | some _ => 301); return v = .other 8
  blockingAttr v := pure (if v = .other 9 then none else some 1)
  truth _ := pure true
  getLoopAttr _ := pure none
  call0 _ := pure (some 1)
  loopAttr _ := pure (some 1)
  clearBlocking _ := lg 400
  addDone _ _ _ := lg 401
  isGen _ := pure false
  resultOf _ := pure (some (.other 7))
  hash _ := pure ()
  isCoro c := c = 5
  typeOf c := c
  isCoroutine c := do lg 500; return c ≠ 9
  str _ := pure (.text "s")
  typeName _ := "t"
  isRunning _ := pure false
  ctxEnter _ := lg 600
  ctxExit _ := lg 601

def tk0 : Tk Nat := { coro := some 5, context := some (.obj 0) }
/-- A task that can run; exception 0 is a `ValueError`, 1 a `CancelledError`, 2 a `KeyboardInterrupt`. -/
def st (tk : Tk Nat := tk0) (fut : Fu Nat := {}) : S0 :=
  { fut := { fut with loop := some 1 }, exns := [{ cls := "ValueError" }, { cls := "CancelledError" }, { cls := "KeyboardInterrupt" }], cur := 0,
    rest := { tk, others := fun _ => { loop := some 1, blocking := true }, loop := some 1, rest := [] } }

/-- What can be compared of an outcome. -/
structure Seen where
  log : List Nat
  err : Option Nat
  tk : Bool × Bool × Bool × Int
  fut : Status × Bool
  tasks : List Nat
  exns : Nat
  current : Bool
  deriving DecidableEq

def seen {α : Type} (r : Res Nat (Ob Nat) (Cb Nat) (W Nat (List Nat)) α) : Seen :=
  ⟨r.1.rest.rest, (match r.2 with | .error e => some e | .ok _ => none), (r.1.rest.tk.mustCancel, r.1.rest.tk.futWaiter.isSome, r.1.rest.tk.coro.isSome, r.1.rest.tk.cancels),
    (r.1.fut.state, r.1.fut.cancelMsg.isSome), r.1.tasks, r.1.exns.length, r.1.rest.current.isSome⟩

/-! ### `cancel`, `uncancel` -/

/-- Always `False`, and nothing changes. -/
def cFalse (_ : O0) (_ : Option (String ⊕ Nat)) : T0 Bool := pure false
/-- The message is lost. -/
def cNoMsg (P : O0) (_ : Option (String ⊕ Nat)) : T0 Bool := cancel P none
/-- A cancel that the waiter took is delivered again at the next step. -/
def cTwice (P : O0) (m : Option (String ⊕ Nat)) : T0 Bool := do
  let b ← cancel P m
  modTk fun t => { t with mustCancel := t.mustCancel || b }
  return b
/-- It is not counted. -/
def cNoCount (P : O0) (m : Option (String ⊕ Nat)) : T0 Bool := do
  let n := (← get).rest.tk.cancels
  let b ← cancel P m
  modTk fun t => { t with cancels := n }
  return b

theorem not_cFalse : ¬ CancelOf cFalse := fun h => by
  have := ((h P0 none (st)).2 rfl).1 rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_cNoMsg : ¬ CancelOf cNoMsg := fun h => by
  have := ((h P0 (some (.inl "m")) (st)).2 rfl).1 rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_cTwice : ¬ CancelOf cTwice := fun h => by
  have := (((h P0 none (st { tk0 with futWaiter := some (.other 8) })).2 rfl).2 _ rfl).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_cNoCount : ¬ CancelOf cNoCount := fun h => by
  have := ((h P0 none (st)).2 rfl).1 rfl
  exact absurd (congrArg seen this) (by decide)

/-- Always 0, and nothing changes. -/
def uZero : T0 Int := pure 0
/-- The flag stays at zero. -/
def uKeeps : T0 Int := do
  let m := (← get).rest.tk.mustCancel
  let r ← uncancel
  modTk fun t => { t with mustCancel := m }
  return r
/-- The flag goes at every call. -/
def uDrops : T0 Int := do
  let r ← uncancel
  modTk fun t => { t with mustCancel := false }
  return r
/-- Below zero. -/
def uBelow : T0 Int := do
  modTk fun t => { t with cancels := t.cancels - 1 }
  return (← get).rest.tk.cancels

theorem not_uZero : ¬ UncancelOf uZero cancelling := fun h => by
  have := (h (st { tk0 with cancels := 2 })).2.2.1 (by decide)
  exact absurd (congrArg seen this) (by decide)
theorem not_uKeeps : ¬ UncancelOf uKeeps cancelling := fun h => by
  have := (h (st { tk0 with cancels := 1, mustCancel := true })).2.2.2 rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_uDrops : ¬ UncancelOf uDrops cancelling := fun h => by
  have := (h (st { tk0 with cancels := 2, mustCancel := true })).2.2.1 (by decide)
  exact absurd (congrArg seen this) (by decide)
theorem not_uBelow : ¬ UncancelOf uBelow cancelling := fun h => by
  have := (h (st)).2.1 (by decide)
  exact absurd (congrArg seen this) (by decide)

/-! ### The error of the next step -/

/-- Nothing is scheduled. -/
def eNothing (_ : O0) (_ : String) (_ : T0 String) : T0 (Option Bool) := pure none
/-- It is raised at once. -/
def eRaises (_ : O0) (cls : String) (text : T0 String) : T0 (Option Bool) := do raiseNew cls (← text)
/-- A step without the exception. -/
def ePlain (P : O0) (cls : String) (text : T0 String) : T0 (Option Bool) := do
  let _ ← new { cls, args := [.inl (← text)] }
  callStepSoon P none
  return none
/-- A `StopIteration` stays an exception. -/
def gNoStop (_ : O0) : S0 × Except Nat (Option (Ob Nat)) → S0 × Sent Nat
  | (s, .ok v) => (s, .next v)
  | (s, .error e) => (s, .err e)
/-- The exception is not given on. -/
def sPlain (P : O0) (_ : Option Nat) : T0 Unit := callStepSoon P none

theorem error_run {F so g} (h : ErrorSoonOf (U := Nat) (R := List Nat) F so g) :
    seen (F P0 "E" (pure "t") st) = ⟨[104], none, (false, false, true, 0), (.pending, false), [], 4, false⟩ := by
  have := (((h P0 st).1 "E" (pure "t")).2 _ _ rfl).2 _ _ rfl
  exact congrArg seen this
theorem not_eNothing {so g} : ¬ ErrorSoonOf eNothing so g := fun h => absurd (error_run h) (by decide)
theorem not_eRaises {so g} : ¬ ErrorSoonOf eRaises so g := fun h => absurd (error_run h) (by decide)
theorem not_ePlain {so g} : ¬ ErrorSoonOf ePlain so g := fun h => absurd (error_run h) (by decide)
theorem not_sPlain {F g} : ¬ ErrorSoonOf F sPlain g := fun h => by
  have := ((h P0 st).2.1 (some 1)).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_gNoStop {F so} : ¬ ErrorSoonOf F so gNoStop := fun h => by
  have := (h P0 { st with exns := [{ cls := "StopIteration", isStop := true }] }).2.2.2 0 _ rfl
  exact absurd (congrArg (fun r => r.2 matches .ret _) this) (by decide)

/-! ### The value that the coroutine gives -/

/-- An error for every value. -/
def hError (P : O0) (_ : Option (Ob Nat)) : T0 (Option Bool) := setErrorSoon P "RuntimeError" (pure "no")
/-- Nothing at all. -/
def hNothing (_ : O0) (_ : Option (Ob Nat)) : T0 (Option Bool) := pure none
/-- The flag of the future stays. -/
def hBlocks (P : O0) (v : Option (Ob Nat)) : T0 (Option Bool) := do
  let r ← handleResult P v
  onOther 1 (modFut fun f => { f with blocking := true })
  return r
/-- A cancel that came during the step waits for the next one, though something is awaited. -/
def hLate (P : O0) (v : Option (Ob Nat)) : T0 (Option Bool) := do
  let m := (← get).rest.tk.mustCancel
  modTk fun t => { t with mustCancel := false }
  let r ← handleResult P v
  modTk fun t => { t with mustCancel := m }
  return r
/-- A task that waits for itself waits. -/
def hSelf (P : O0) (v : Option (Ob Nat)) : T0 (Option Bool) := if v = some (.fut P.me) then waitFor P (.fut P.me) else handleResult P v

theorem none_run {F} (h : HandleOf (U := Nat) (R := List Nat) F) :
    seen (F P0 none st) = ⟨[100], none, (false, false, true, 0), (.pending, false), [], 3, false⟩ :=
  congrArg seen ((h P0 st).1.2 _ _ rfl)
theorem not_hError : ¬ HandleOf hError := fun h => absurd (none_run h) (by decide)
theorem not_hNothing : ¬ HandleOf hNothing := fun h => absurd (none_run h) (by decide)
theorem fut_run {F} (h : HandleOf (U := Nat) (R := List Nat) F) :
    ((F P0 (some (.fut 1)) st).1.rest.others 1).blocking = false := by
  have := ((((h P0 st).2.2.1 1 (by decide) (by decide)).2.2 rfl rfl).2 _ _ rfl).2 _ _ rfl
  exact (congrArg (fun r => (r.1.rest.others 1).blocking) (this.1 rfl)).trans rfl
theorem not_hBlocks : ¬ HandleOf hBlocks := fun h => absurd (fut_run h) (by decide)
theorem not_hLate : ¬ HandleOf hLate := fun h => by
  have := ((((h P0 (st { tk0 with mustCancel := true })).2.2.2 (.other 8) trivial).2 _ _ rfl).1 _ rfl).2 _ _ rfl |>.2 _ _ rfl
  have := (((this.2.2 rfl rfl).2 _ _ rfl).2 _ _ rfl).2 _ _ rfl
  have := (this.2 rfl).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_hSelf : ¬ HandleOf hSelf := fun h => by
  have := (((h P0 st).2.1).2 _ _ rfl).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)

/-! ### The step -/

/-- The coroutine never runs. -/
def iNever (_ : O0) (_ : Option Nat) : T0 (Option Bool) := pure none
/-- The flag stays, and the cancel is delivered again and again. -/
def iKeeps (P : O0) (exc : Option Nat) : T0 (Option Bool) := do
  let m := (← get).rest.tk.mustCancel
  let r ← stepImpl P exc
  modTk fun t => { t with mustCancel := m }
  return r
/-- The cancel is forgotten. -/
def iForgets (P : O0) (exc : Option Nat) : T0 (Option Bool) := do
  modTk fun t => { t with mustCancel := false }
  stepImpl P exc
/-- A `KeyboardInterrupt` ends the task, and nobody hears of it. -/
def iQuiet (P : O0) (exc : Option Nat) : T0 (Option Bool) := fun s => ((stepImpl P exc s).1, .ok none)
/-- The task has no result. -/
def iNoResult (P : O0) (exc : Option Nat) : T0 (Option Bool) := do
  let r ← stepImpl P exc
  modFut fun f => { f with result := none }
  return r

theorem plain_run {F} (h : StepImplOf (U := Nat) (R := List Nat) F) :
    seen (F P0 none st) = ⟨[100], none, (false, false, true, 0), (.pending, false), [], 3, false⟩ := by
  have := (((((h P0 none st).2 rfl).1 rfl).2 5 rfl).1 rfl _).1 none rfl
  exact (congrArg seen this).trans (by decide)
theorem cancel_run {F} (h : StepImplOf (U := Nat) (R := List Nat) F) :
    seen (F P0 none (st { tk0 with mustCancel := true })) = ⟨[203], none, (false, false, true, 0), (.cancelled, false), [], 4, false⟩ := by
  have := ((((h P0 none (st { tk0 with mustCancel := true })).2 rfl).2 rfl).2 (by intro e h; cases h)).2 _ _ rfl
  have := ((this.2 5 rfl).2 _ rfl _).2.2 3 rfl
  have := (this.1 (by decide)).2 _ _ rfl
  exact (congrArg seen this).trans (by decide)
theorem not_iNever : ¬ StepImplOf iNever := fun h => absurd (plain_run h) (by decide)
theorem not_iKeeps : ¬ StepImplOf iKeeps := fun h => absurd (cancel_run h) (by decide)
theorem not_iForgets : ¬ StepImplOf iForgets := fun h => absurd (cancel_run h) (by decide)
theorem not_iQuiet : ¬ StepImplOf iQuiet := fun h => by
  have := (((((h P0 (some 2) st).2 rfl).1 rfl).2 5 rfl).2 2 rfl _).2.2 2 rfl
  have := (this.2 (by decide)).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_iNoResult : ¬ StepImplOf iNoResult := fun h => by
  have := (((((h P0 none (st { tk0 with coro := some 6 })).2 rfl).1 rfl).2 6 rfl).1 rfl _).2.1 _ rfl
  have := (this.1 rfl).2 _ _ rfl
  exact absurd (congrArg (fun r => r.1.fut.result) this) (by decide)

/-- The task never becomes the current one. -/
def tOutside (P : O0) (exc : Option Nat) : T0 (Option Bool) := stepImpl P exc
/-- It stays the current one after a step that raises. -/
def tStays (P : O0) (exc : Option Nat) : T0 (Option Bool) := do
  enter P
  let r ← stepImpl P exc
  leave P
  return r
/-- It stays the current one. -/
def tNoLeave (P : O0) (exc : Option Nat) : T0 (Option Bool) := do
  enter P
  stepImpl P exc

theorem not_tOutside : ¬ StepOf tOutside := fun h => by
  have := (h P0 none { st with rest := { (st).rest with loop := none } }).1
  exact absurd (congrArg seen ((h P0 none { st with rest := { (st).rest with loop := none } }).1 _ _ rfl)) (by decide)
theorem not_tStays : ¬ StepOf tStays := fun h => by
  have := (((h P0 (some 2) st).2 _ _ rfl).2 _ 2 rfl).1 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_tNoLeave : ¬ StepOf tNoLeave := fun h => by
  have := (((h P0 none st).2 _ _ rfl).1 _ _ rfl).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)

/-- The object is not asked: always a step with `None`. -/
def wNone (P : O0) (o : Ob Nat) : T0 (Option Bool) := do
  match o with
  | .fut i => on P i (awaitedDiscard (fun j => on P i (P.hash j)) P.me)
  | .other _ => pure ()
  step P none
/-- The exception of the future is dropped. -/
def wNever (_ : O0) (_ : Ob Nat) : T0 (Option Bool) := pure none
/-- The task stays in the set of those that wait. -/
def wAwaits (P : O0) (o : Ob Nat) : T0 (Option Bool) := do
  let r ← wakeup P o
  match o with
  | .fut i => on P i (awaitedAdd (fun _ => pure ()) P.me)
  | .other _ => pure ()
  return r

def done1 (f : Fu Nat) : S0 := { st with rest := { (st).rest with others := fun _ => { f with loop := some 1 } } }
theorem not_wNone : ¬ WakeupOf wNone := fun h => by
  have := (((h P0 (done1 { state := .finished, exception := some 0 })).2 1).2 _ _ rfl).1 (by decide) |>.2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_wNever : ¬ WakeupOf wNever := fun h => by
  have := ((h P0 st).1 7).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_wAwaits : ¬ WakeupOf wAwaits := fun h => by
  have := (((h P0 (done1 { state := .finished, awBy := some (.inl 0) })).2 1).2 _ _ rfl).1 (by decide) |>.2 _ _ rfl
  exact absurd (congrArg (fun r => (r.1.rest.others 1).awBy.isSome) this) (by decide)

/-! ### The start -/

/-- The task that was current is not put back. -/
def gStays (P : O0) : T0 Unit := do
  eagerStart P
  setCurrent (some (some (.fut P.me)))
/-- The coroutine is kept after the end. -/
def gKeeps (P : O0) : T0 Unit := do
  let c := (← get).rest.tk.coro
  eagerStart P
  modTk fun t => { t with coro := c }
/-- The task is not registered. -/
def gHidden (P : O0) : T0 Unit := do
  eagerStart P
  fun s => ({ s with tasks := s.tasks.erase P.me }, .ok ())

theorem eager_run {F} (h : EagerOf (U := Nat) (R := List Nat) F) :
    seen (F P0 st) = ⟨[600, 100, 601], none, (false, false, true, 0), (.pending, false), [0], 3, false⟩ := by
  have := ((h P0 st).2 _ _ rfl).2 _ _ rfl _ _ rfl _ _ rfl _ _ rfl
  exact (congrArg seen this).trans (by decide)
theorem not_gStays : ¬ EagerOf gStays := fun h => absurd (eager_run h) (by decide)
theorem not_gHidden : ¬ EagerOf gHidden := fun h => absurd (eager_run h) (by decide)
theorem not_gKeeps : ¬ EagerOf gKeeps := fun h => by
  have := ((h P0 (st { tk0 with coro := some 6 })).2 _ _ rfl).2 _ _ rfl _ _ rfl _ _ rfl _ _ rfl
  exact absurd (congrArg seen this) (by decide)

/-- Nothing is scheduled. -/
def nIdle (P : O0) (c : Nat) (l : Option Nat) (n : NameArg Nat) (x : CtxArg Nat) (_ : Bool) : T0 Unit := fun s =>
  init { P with callSoon := fun _ _ _ _ => pure () } c l n x false s
/-- The task is not registered. -/
def nHidden (P : O0) (c : Nat) (l : Option Nat) (n : NameArg Nat) (x : CtxArg Nat) (e : Bool) : T0 Unit := do
  init P c l n x e
  fun s => ({ s with tasks := s.tasks.erase P.me }, .ok ())
/-- Any object is taken as a coroutine. -/
def nAny (P : O0) (c : Nat) (l : Option Nat) (n : NameArg Nat) (x : CtxArg Nat) (e : Bool) : T0 Unit :=
  init { P with isCoro := fun _ => true } c l n x e
/-- The flags of an earlier `__init__` stay. -/
def nOld (P : O0) (c : Nat) (l : Option Nat) (n : NameArg Nat) (x : CtxArg Nat) (e : Bool) : T0 Unit := do
  let k := (← get).rest.tk.cancels
  init P c l n x e
  modTk fun t => { t with cancels := k }

/-- A task that has no loop yet. -/
def new0 (k : Int) : S0 := { st { tk0 with cancels := k } with fut := {} }
theorem init_run {F} (h : InitOf (U := Nat) (R := List Nat) F) (k : Int) :
    seen (F P0 5 (some 1) (.text "n") (.ctx (.obj 0)) false (new0 k)) = ⟨[100], none, (false, false, true, 0), (.pending, false), [0], 3, false⟩ := by
  have := ((((h P0 5 (some 1) (.text "n") (.ctx (.obj 0)) false (new0 k)).2 _ _ rfl).2 _ _ rfl).2 rfl).2 (.obj 0) (.inr rfl) |>.2.1 _ rfl
  exact (congrArg seen ((this.1 rfl).2 _ _ rfl)).trans rfl
theorem not_nIdle : ¬ InitOf nIdle := fun h => absurd (init_run h 0) (by decide)
theorem not_nHidden : ¬ InitOf nHidden := fun h => absurd (init_run h 0) (by decide)
theorem not_nOld : ¬ InitOf nOld := fun h => absurd (init_run h 1) (by decide)
theorem not_nAny : ¬ InitOf nAny := fun h => by
  have := ((((h P0 9 (some 1) (.text "n") (.ctx (.obj 0)) false (new0 0)).2 _ _ rfl).2 _ _ rfl).1 rfl).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)

/-- The answer false is kept too. -/
def qAll (P : O0) (u : Nat) : T0 Bool := do
  let b ← isCoroutine P u
  fun s => ({ s with rest := { s.rest with coroTypes := insertNew (P.typeOf u) s.rest.coroTypes } }, .ok b)
/-- No answer is kept. -/
def qNone (P : O0) (u : Nat) : T0 Bool := if P.isCoro u then pure true else P.isCoroutine u
/-- `True` for anything. -/
def qTrue (_ : O0) (_ : Nat) : T0 Bool := pure true
def types {α : Type} (r : Res Nat (Ob Nat) (Cb Nat) (W Nat (List Nat)) α) : List Nat := r.1.rest.coroTypes
theorem not_qAll {G} : ¬ AsksOf qAll G := fun h => by
  have := (((h P0 st).1 9).2 (by decide) (by decide)).2 _ _ rfl
  exact absurd (congrArg types this) (by decide)
theorem not_qNone {G} : ¬ AsksOf qNone G := fun h => by
  have := (((h P0 st).1 6).2 (by decide) (by decide)).2 _ _ rfl
  exact absurd (congrArg types this) (by decide)
theorem not_qTrue {G} : ¬ AsksOf qTrue G := fun h => by
  have := (((h P0 st).1 9).2 (by decide) (by decide)).2 _ _ rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
/-- Always the loop of the task itself. -/
def lMine (_ : O0) (_ : Ob Nat) : T0 (Option Nat) := do return (← get).fut.loop
/-- `_loop` also where there is `get_loop`. -/
def lField (P : O0) (v : Ob Nat) : T0 (Option Nat) := match v with
  | .fut i => if P.exact i then futureLoop P v else P.loopAttr v
  | v => P.loopAttr v
theorem not_lMine {F} : ¬ AsksOf F lMine := fun h => by
  have := (h P0 { st with rest := { (st).rest with others := fun _ => { loop := some 2 } } }).2.1 1 (by decide)
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
theorem not_lField {F} : ¬ AsksOf F lField := fun h => by
  have := ((h { P0 with getLoopAttr := fun _ => pure (some 1), loopAttr := fun _ => pure none } st).2.2 (.other 7) (by intro i h; cases h)).2 _ _ rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)

/-! ### Current task, ends -/

/-- Entered whatever is current. -/
def rEnter (P : O0) : T0 Unit := setCurrent (some (some (.fut P.me)))
/-- Left whatever is current. -/
def rLeave (_ : O0) : T0 Unit := setCurrent none
/-- The new task, not the one before. -/
def rSwap (P : O0) (t : Option (Ob Nat)) : T0 (Option (Ob Nat)) := do let _ ← swapCurrent P t; return t
def cur7 : S0 := { st with rest := { (st).rest with current := some (some (.other 7)) } }
theorem not_rEnter {G H} : ¬ CurrentOf rEnter G H := fun h => by
  have := ((((h P0 cur7).2 rfl).2.1 _ rfl).2 _ _ rfl).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_rLeave {F H} : ¬ CurrentOf F rLeave H := fun h => by
  have := ((((h P0 cur7).2 rfl).2.2.2.1 (by decide)).2 _ _ rfl).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_rSwap {F G} : ¬ CurrentOf F G rSwap := fun h => by
  have := ((h P0 cur7).2 rfl).2.2.2.2 none
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)

/-- The callbacks are not scheduled, and the task stays registered. -/
def xSilent (_ : O0) (m : Option (String ⊕ Nat)) : T0 Bool := do
  modFut fun f => { f with logTb := false }
  if (← get).fut.state ≠ .pending then return false
  modFut fun f => { f with state := .cancelled, cancelMsg := m }
  return true
/-- `True` for a done task. -/
def xTrue (P : O0) (m : Option (String ⊕ Nat)) : T0 Bool := do let _ ← futureCancel P m; return true
/-- A done task takes the new exception. -/
def yAgain (P : O0) (e : Nat) : T0 Unit := finish (P.out P.me) (.exn e)
theorem not_xSilent {G} : ¬ EndsOf xSilent G := fun h => by
  have := (((h P0 { st tk0 { task := some 0 } with tasks := [0] }).1 none).2 rfl).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)
theorem not_xTrue {G} : ¬ EndsOf xTrue G := fun h => by
  have := ((h P0 (st tk0 { state := .finished })).1 none).1 (by decide)
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
theorem not_yAgain {F} : ¬ EndsOf F yAgain := fun h => by
  have := ((h P0 (st tk0 { state := .finished })).2 0).1 (by decide)
  exact absurd (congrArg seen this) (by decide)

/-! ### The finalizers, the wrapper, the fields -/

def H0 : Handler Nat (List Nat) where
  attr _ := do lg 1; return 60
  call _ l := do lg (10 + l.length); CVal.raise 0
  unraisable e _ := lg (20 + e)
/-- Nobody is told. -/
def fSilent (_ : Handler Nat (List Nat)) (_ : Nat) (_ : String) : T0 Unit := modFut fun f => { f with logTb := false }
/-- The exception of the handler comes out. -/
def fRaises (H : Handler Nat (List Nat)) (me : Nat) (cls : String) : T0 Unit := do
  finalizeFut H me cls
  if (← get).rest.rest ≠ [] then CVal.raise 0
/-- A task that is done is told of too. -/
def zAlways (H : Handler Nat (List Nat)) (me : Nat) (cls : String) : T0 Unit := do
  report H [("message", .text "Task was destroyed but it is pending!"), ("task", .obj (some (.fut me)))]
  finalizeFut H me cls
/-- The exception of the task is not looked at. -/
def zNoFut (H : Handler Nat (List Nat)) (me : Nat) (_ : String) : T0 Unit := do
  let s ← get
  if s.fut.state = .pending ∧ s.rest.tk.logDestroy = true then
    report H ([("message", .text "Task was destroyed but it is pending!"), ("task", .obj (some (.fut me)))] ++ source s)
def bad : S0 := st tk0 { state := .finished, exception := some 0, logTb := true }
theorem not_fSilent {G} : ¬ FinalizeOf fSilent G := fun h => by
  have := (((h H0 0 "Task" bad (by decide) (by decide)).2.2.2.1 rfl 0 rfl).2 _ _ rfl).2 _ _ rfl
  exact absurd (congrArg (fun s => s.rest.rest) this) (by decide)
theorem not_fRaises {G} : ¬ FinalizeOf fRaises G := fun h => absurd (congrArg Except.toOption (h H0 0 "Task" bad (by decide) (by decide)).1) (by decide)
theorem not_zAlways : ¬ FinalizeOf finalizeFut zAlways := fun h => by
  have := (h H0 0 "Task" bad (by decide) (by decide)).2.2.2.2.2 (by decide)
  exact absurd (congrArg seen this) (by decide)
theorem not_zNoFut : ¬ FinalizeOf finalizeFut zNoFut := fun h => by
  have := (h H0 0 "Task" bad (by decide) (by decide)).2.2.2.2.2 (by decide)
  exact absurd (congrArg seen this) (by decide)

/-- Arguments are not looked at. -/
def kAny (P : O0) (exc : Option Nat) (_ _ : Nat) : T0 (Option Bool) := step P exc
/-- The positional arguments are looked at first. -/
def kSwapped (P : O0) (exc : Option Nat) (n k : Nat) : T0 (Option Bool) := do
  if n ≠ 0 then raiseNew "TypeError" "function takes no positional arguments"
  wrapperCall P exc n k
/-- The exception is lost. -/
def kPlain (P : O0) (_ : Option Nat) (n k : Nat) : T0 (Option Bool) := wrapperCall P none n k
/-- The argument is lost. -/
def kNoArg (meth : Option Nat → List (Arg Nat) → Ctx → T0 Nat) (l : Option Nat) (f : Cb Nat) (_ : Option (Ob Nat)) (c : Ctx) : T0 Unit := callSoon meth l f none c
theorem not_kAny {G} : ¬ WrapperOf wrapperNew wrapperSelf kAny G := fun h => by
  have := (h.2 P0 none st).2.1 1 (by decide)
  exact absurd (congrArg seen this) (by decide)
theorem not_kSwapped {G} : ¬ WrapperOf wrapperNew wrapperSelf kSwapped G := fun h => by
  have := (h.2 P0 none st).1 1 1 (by decide)
  exact absurd (congrArg (fun r => r.1.exns.map (·.args)) this) (by decide)
theorem not_kPlain {G} : ¬ WrapperOf wrapperNew wrapperSelf kPlain G := fun h => by
  have := (h.2 P0 (some 2) st).2.2.1
  exact absurd (congrArg seen this) (by decide)
theorem not_kNoArg {F} : ¬ WrapperOf wrapperNew wrapperSelf F kNoArg := fun h => by
  have := (((h.2 P0 none st).2.2.2 (fun _ l _ => do lg l.length; return 0) none (.user 1) .none).2 (.other 1)).2 _ _ rfl
  exact absurd (congrArg seen this) (by decide)

/-- The number itself. -/
def dNum : T0 (Option (Name Nat)) := do return (← get).rest.tk.name
/-- `None` leaves the name as it is. -/
def dKeep (P : O0) (v : NameArg Nat) : T0 Unit := match v with | .none => pure () | v => nameSet P v
/-- The exception that is kept is given out again and again. -/
def dAgain : T0 Nat := do
  match (← get).fut.cancelledExc with
  | some e => return e
  | none => makeCancelled
theorem not_dNum {a b c d e f g h i} : ¬ FieldsOf (U := Nat) (R := List Nat) a b c d e f dNum g h i := fun hh => by
  have := (hh (st { tk0 with name := some (.num 3) })).2.2.2.2.2.2.1 3 rfl
  exact absurd (congrArg (fun r => r.1.rest.tk.name) this) (by decide)
theorem not_dKeep {a b c d e f g h i} : ¬ FieldsOf (U := Nat) (R := List Nat) a b c d e f g h dKeep i := fun hh => by
  have := ((hh st).2.2.2.2.2.2.2.2.2.2.1 P0).2 _ _ rfl
  exact absurd (congrArg (fun r => r.1.rest.tk.name) this) (by decide)
theorem not_dAgain {a b c d e f g h i} : ¬ FieldsOf (U := Nat) (R := List Nat) a b c d e f g h i dAgain := fun hh => by
  have := (hh (st tk0 { cancelledExc := some 1 })).2.2.2.2.2.2.2.2.2.2.2.2.1 1 rfl
  exact absurd (congrArg (fun r => r.1.fut.cancelledExc) this) (by decide)

end PyLean.AsyncioFut.CTask
