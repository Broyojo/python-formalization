import PyLean.AsyncioFut.CValIter
import PyLean.AsyncioFut.CValRemove

/-!
Wrong bodies of the methods of the C `Future`, each refuted. The instance: loops, results, callbacks and classes are numbers, and the rest of the
program is the list of the calls of `call_soon`; the callback 99 makes `call_soon` raise the exception 0; the class 5 finishes the future.
-/

namespace PyLean.AsyncioFut.CVal.Wrong

open PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Status Ctx Exn Obj)

abbrev R := List (Nat × Ctx)
abbrev S := St Nat Int Nat R
abbrev O0 := Out Nat Int Nat Nat R
abbrev M0 := Val.M S
def P : O0 where
  getEventLoop s := (s, .ok 5)
  getDebug l s := (s, .ok (l == 9))
  extractStack s := (s, .ok (some 77))
  callSoon _ fn ctx s := if fn = 99 then (s, .error 0) else ({ s with rest := s.rest ++ [(fn, ctx)] }, .ok ())
  eq f fn s := (s, .ok (f % 10 == fn % 10))
  make c s := (if c = 5 then { s with fut := { s.fut with state := .finished } } else s, .ok (.exn c))

def st (f : Fut Nat Int Nat) : S :=
  { fut := { f with loop := some 1 }, exns := [{ cls := "ValueError", tb := some 3 }, { cls := "StopIteration", isStop := true }], cur := 7, rest := [] }

abbrev exnsOf {α : Type} (r : Res Nat Int Nat R α) := r.1.exns
abbrev restOf {α : Type} (r : Res Nat Int Nat R α) := r.1.rest

/-! `set_result` -/

/-- Only the first callback is called. -/
def srFirst (P : O0) (v : Option Int) : M0 Unit := do
  ensureAlive
  if (← get).fut.state ≠ .pending then raiseNew "InvalidStateError" "invalid state"
  modFut fun f => { f with result := v, state := .finished, cbs := none }
  schedule P
/-- The list before the first callback. -/
def srListFirst (P : O0) (v : Option Int) : M0 Unit := do
  ensureAlive
  if (← get).fut.state ≠ .pending then raiseNew "InvalidStateError" "invalid state"
  modFut fun f => { f with result := v, state := .finished }
  scheduleList P
  schedule P
/-- A second `set_result` is taken. -/
def srTwice (P : O0) (v : Option Int) : M0 Unit := do
  ensureAlive
  modFut fun f => { f with result := v, state := .finished }
  schedule P
/-- After an exception of the first `call_soon` the others stay in the list. -/
def srKeeps (P : O0) (v : Option Int) : M0 Unit := fun s =>
  let r := setResult P v s
  ({ r.1 with fut := { r.1.fut with cbs := s.fut.cbs } }, r.2)

/-- A finished `Task` stays among the registered ones. -/
def srStays (P : O0) (v : Option Int) : M0 Unit := do
  let t := (← get).fut.task
  modFut fun f => { f with task := none }
  setResult P v
  modFut fun f => { f with task := t }
/-- The `Task` goes out after the callbacks, so that the first `call_soon` still finds it. -/
def srLate (P : O0) (v : Option Int) : M0 Unit := do
  let t := (← get).fut.task
  modFut fun f => { f with task := none }
  setResult P v
  modFut fun f => { f with task := t }
  match t with
  | some t => unregister t
  | none => pure ()

theorem two (F : O0 → Option Int → M0 Unit) (h : SetResultSpec F) :
    restOf (F P none (st { cb0 := some (1, .none), cbs := some [(2, .none)] })) = [(1, .none), (2, .none)] := by
  have := ((((h P none).2 (st { cb0 := some (1, .none), cbs := some [(2, .none)] }) rfl).2 rfl).2 1 .none rfl).2 _ rfl
  have := this.2 _ rfl
  exact (congrArg (fun r => r.1.rest) (calls_run this)).symm.trans rfl

theorem not_srFirst : ¬ SetResultSpec srFirst := fun h => absurd (two _ h) (by decide)
theorem not_srListFirst : ¬ SetResultSpec srListFirst := fun h => absurd (two _ h) (by decide)
theorem not_srTwice : ¬ SetResultSpec srTwice := fun h => by
  have := ((h P none).2 (st { state := .cancelled }) rfl).1 (by decide)
  exact absurd (congrArg exnsOf this) (by decide)
theorem not_srStays : ¬ SetResultSpec srStays := fun h => by
  have : _ = _ := (((h P none).2 { st { task := some 4 } with tasks := [3, 4, 5] } rfl).2 rfl).1 rfl |>.1 rfl
  exact absurd (congrArg (fun r => r.1.tasks) this) (by decide)
theorem not_srLate : ¬ SetResultSpec srLate := fun h => by
  have := ((((h P none).2 { st { task := some 4, cb0 := some (99, .none) } with tasks := [3, 4, 5] } rfl).2 rfl).2 99 .none rfl).1 _ _ rfl
  exact absurd (congrArg (fun r => r.1.tasks) this) (by decide)
theorem not_srKeeps : ¬ SetResultSpec srKeeps := fun h => by
  have := ((((h P none).2 (st { cb0 := some (99, .none), cbs := some [(2, .none)] }) rfl).2 rfl).2 99 .none rfl).1 _ _ rfl
  exact absurd (congrArg (fun r => r.1.fut.cbs) this) (by decide)

/-! `set_exception` -/

/-- `StopIteration` is stored as it is. -/
def seStop (P : O0) (a : EArg Nat) : M0 Unit := fun s =>
  let s' := { s with exns := s.exns.map fun x => { x with isStop := false } }
  setException P a s'
/-- The state is not looked at again after the class was called, as in Python. -/
def seNoRecheck (P : O0) (a : EArg Nat) : M0 Unit :=
  match a with
  | .inst o => setException P (.inst o)
  | .cls k => do
    let o ← P.make k
    modFut fun f => { f with state := .pending }
    setException P (.inst o)
/-- An object that is no exception finishes the future. -/
def seAny (P : O0) (a : EArg Nat) : M0 Unit :=
  match a with
  | .inst .none => setResult P none
  | a => setException P a
/-- The flag is never set. -/
def seNoLog (P : O0) (a : EArg Nat) : M0 Unit := do
  setException P a
  modFut fun f => { f with logTb := false }

theorem not_seStop : ¬ SetExceptionSpec seStop := fun h => by
  obtain ⟨q, h1, h2, h3⟩ := ((((h P (.inst (.exn 1))).2 (st {}) rfl).2 rfl).1 _ rfl).2 1 rfl
  have hq := (h1.1 rfl).1 rfl
  subst hq
  exact absurd (congrArg (fun r => r.1.fut.exception) (h3 rfl)) (by decide)
theorem not_seNoRecheck : ¬ SetExceptionSpec seNoRecheck := fun h => by
  have := ((((h P (.cls 5)).2 (st {}) rfl).2 rfl).2 5 rfl).2 _ _ rfl
  exact absurd (congrArg (fun r => r.1.fut.exception) (this.1 (by decide))) (by decide)
theorem not_seAny : ¬ SetExceptionSpec seAny := fun h => by
  have := (((h P (.inst .none)).2 (st {}) rfl).2 rfl).1 _ rfl
  exact absurd (congrArg exnsOf (this.1 (by intro e; simp))) (by decide)
theorem not_seNoLog : ¬ SetExceptionSpec seNoLog := fun h => by
  obtain ⟨q, h1, h2, h3⟩ := ((((h P (.inst (.exn 0))).2 (st {}) rfl).2 rfl).1 _ rfl).2 0 rfl
  have hq := (h1.1 rfl).1 rfl
  subst hq
  exact absurd (congrArg (fun r => r.1.fut.logTb) (h3 rfl)) (by decide)

/-! `cancel` -/

/-- The message is lost. -/
def caNoMsg (P : O0) (_ : Option (String ⊕ Nat)) : M0 Bool := cancel P none
/-- `True` for a future that is done. -/
def caTrue (P : O0) (m : Option (String ⊕ Nat)) : M0 Bool := do let _ ← cancel P m; return true
/-- The flag stays set for a future that is done. -/
def caLog (P : O0) (m : Option (String ⊕ Nat)) : M0 Bool := do
  if (← get).fut.state ≠ .pending ∧ (← get).fut.loop.isSome then return false
  cancel P m
theorem not_caNoMsg : ¬ CancelSpec caNoMsg := fun h => by
  obtain ⟨q, h1, h2, h3⟩ := ((h P (some (.inr 4))).2 (st {}) rfl).2 rfl
  have hq := (h1.1 rfl).1 rfl
  subst hq
  exact absurd (congrArg (fun r => r.1.fut.cancelMsg) (h3 rfl)) (by decide)
theorem not_caTrue : ¬ CancelSpec caTrue := fun h => by
  have := ((h P none).2 (st { state := .finished }) rfl).1 (by decide)
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
theorem not_caLog : ¬ CancelSpec caLog := fun h => by
  have := ((h P none).2 (st { state := .finished, logTb := true }) rfl).1 (by decide)
  exact absurd (congrArg (fun r => r.1.fut.logTb) this) (by decide)

/-! `result`, `exception` -/

/-- The traceback is kept for the next call, as in Python. -/
def reKeeps : M0 (Option Int) := fun s => let r := result s; ({ r.1 with fut := { r.1.fut with excTb := s.fut.excTb } }, r.2)
/-- `None` for a pending future. -/
def rePending : M0 (Option Int) := do if (← get).fut.state = .pending then return none else result
/-- The traceback of the object is left as it is. -/
def reNoTb : M0 (Option Int) := fun s => let r := result s; (if s.fut.state = .finished then { r.1 with exns := s.exns } else r.1, r.2)
theorem not_reKeeps : ¬ ResultSpec reKeeps := fun h => by
  have := (((h (st { state := .finished, exception := some 0, excTb := some 8 })).2 rfl).2.2 rfl).2 0 rfl
  exact absurd (congrArg (fun r => r.1.fut.excTb) this) (by decide)
theorem not_rePending : ¬ ResultSpec rePending := fun h => by
  have := ((h (st {})).2 rfl).2.1 rfl
  exact absurd (congrArg exnsOf this) (by decide)
theorem not_reNoTb : ¬ ResultSpec reNoTb := fun h => by
  have := (((h (st { state := .finished, exception := some 0, excTb := some 8 })).2 rfl).2.2 rfl).2 0 rfl
  exact absurd (congrArg exnsOf this) (by decide)

/-- The exception is raised. -/
def exRaises : M0 (Option Nat) := do let _ ← result; return none
/-- The flag stays, so that an exception that was asked for is reported. -/
def exLog : M0 (Option Nat) := fun s => let r := exception s; ({ r.1 with fut := { r.1.fut with logTb := s.fut.logTb } }, r.2)
/-- `None` for a cancelled future. -/
def exCancelled : M0 (Option Nat) := do if (← get).fut.state = .cancelled then return none else exception
theorem not_exRaises : ¬ ExceptionSpec exRaises := fun h => by
  have := ((h (st { state := .finished, exception := some 0 })).2 rfl).2.2 rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
theorem not_exLog : ¬ ExceptionSpec exLog := fun h => by
  have := ((h (st { state := .finished, exception := some 0, logTb := true })).2 rfl).2.2 rfl
  exact absurd (congrArg (fun r => r.1.fut.logTb) this) (by decide)
theorem not_exCancelled : ¬ ExceptionSpec exCancelled := fun h => by
  have : _ = _ := ((h (st { state := .cancelled })).2 rfl).1 rfl
  exact absurd (congrArg exnsOf this) (by decide)

/-! `__init__`, `add_done_callback` -/

/-- The loop is taken again. -/
def inAgain (P : O0) (l : Option Nat) : M0 Unit := do modFut fun f => { f with loop := none }; init P l
/-- The traceback is always taken. -/
def inTb (P : O0) (l : Option Nat) : M0 Unit := do init P l; modFut fun f => { f with srcTb := some (some 77) }
/-- The loop given is not used. -/
def inDefault (P : O0) (_ : Option Nat) : M0 Unit := init P none
def fresh : S := { fut := {}, exns := [], cur := 0, rest := [] }
/-- `True` is stored in place of the stack. -/
def inTrue (P : O0) (l : Option Nat) : M0 Unit := do
  init P l
  if (← get).fut.srcTb.isSome then modFut fun f => { f with srcTb := some (some 1) }
theorem not_inTrue : ¬ InitSpec inTrue := fun h => by
  have := ((((h P fresh (some 9)).2 rfl).1 9 rfl).2.2 _ rfl).2 _ _ rfl
  exact absurd (congrArg (fun r => r.1.fut.srcTb) this) (by decide)
theorem not_inAgain : ¬ InitSpec inAgain := fun h => absurd (congrArg exnsOf ((h P (st {}) (some 2)).1 rfl)) (by decide)
theorem not_inTb : ¬ InitSpec inTb := fun h => by
  have := (((h P fresh (some 1)).2 rfl).1 1 rfl).2.1 _ rfl
  exact absurd (congrArg (fun r => r.1.fut.srcTb) this) (by decide)
theorem not_inDefault : ¬ InitSpec inDefault := fun h => by
  have := (((h P fresh (some 1)).2 rfl).1 1 rfl).2.1 _ rfl
  exact absurd (congrArg (fun r => r.1.fut.loop) this) (by decide)

/-- `None` is stored for a context left out. -/
def adNone (P : O0) (fn : Nat) (c : Option Ctx) : M0 Unit := addDone P fn (some (c.getD .none))
/-- `context=None` is taken as left out, as in Python. -/
def adCopy (P : O0) (fn : Nat) (c : Option Ctx) : M0 Unit := addDone P fn (if c = some .none then none else c)
/-- A new callback goes into the empty slot although there is a list. -/
def adSlot (P : O0) (fn : Nat) (c : Option Ctx) : M0 Unit := do
  let s ← get
  if s.fut.state = .pending ∧ s.fut.cb0 = none ∧ s.fut.loop.isSome then modFut fun f => { f with cb0 := some (fn, c.getD (.copy s.cur)) }
  else addDone P fn c
theorem not_adNone : ¬ AddSpec adNone := fun h => by
  have := ((h P (st { state := .finished }) 1 none).2 rfl).1 (by decide)
  exact absurd (congrArg restOf this) (by decide)
theorem not_adCopy : ¬ AddSpec adCopy := fun h => by
  have := ((h P (st { state := .finished }) 1 (some .none)).2 rfl).1 (by decide)
  exact absurd (congrArg restOf this) (by decide)
theorem not_adSlot : ¬ AddSpec adSlot := fun h => by
  obtain ⟨a, b, h1, -, h3⟩ := ((h P (st { cbs := some [(2, .none)] }) 1 none).2 rfl).2 rfl
  have h3 : a = none := h3
  subst h3
  exact absurd (show some (1, Ctx.copy 7) = none from congrArg (fun r => r.1.fut.cb0) h1) (by decide)

/-! `remove_done_callback` -/

/-- The first callback is not looked at. -/
def rmList (P : O0) (n : Nat) (fn : Nat) : M0 (Option Int) := do ensureAlive; removeList P n fn 0
/-- Only those that are `fn` itself go. -/
def rmSame (P : O0) (n : Nat) (fn : Nat) : M0 (Option Int) := removeDone { P with eq := fun _ _ s => (s, .ok false) } n fn
/-- Everything goes. -/
def rmAll (_ : O0) (_ : Nat) (_ : Nat) : M0 (Option Int) := do
  ensureAlive
  let n := (← get).fut.all.length
  modFut fun f => { f with cb0 := none, cbs := none }
  return some n
/-- The number of those that stay. -/
def rmCount (P : O0) (n : Nat) (fn : Nat) : M0 (Option Int) := do
  let _ ← removeDone P n fn
  return some (← get).fut.all.length
def four : S := st { cb0 := some (1, .none), cbs := some [(2, .none), (11, .none), (3, .none), (4, .none)] }
theorem rem_ex {F : O0 → Nat → Nat → M0 (Option Int)} (h : RemoveSpec F) :
    F P 9 1 four = (st { cbs := some [(2, .none), (3, .none), (4, .none)] }, .ok (some 2)) :=
  ((h P 1).2 four rfl).1 (· % 10 == 1) 9 (by decide) (by
    intro c _ _ s1 _
    rfl)
theorem not_rmList : ¬ RemoveSpec rmList := fun h => absurd (congrArg (fun r => r.2.toOption) (rem_ex h)) (by decide)
theorem not_rmSame : ¬ RemoveSpec rmSame := fun h => absurd (congrArg (fun r => r.2.toOption) (rem_ex h)) (by decide)
theorem not_rmAll : ¬ RemoveSpec rmAll := fun h => absurd (congrArg (fun r => r.2.toOption) (rem_ex h)) (by decide)
theorem not_rmCount : ¬ RemoveSpec rmCount := fun h => absurd (congrArg (fun r => r.2.toOption) (rem_ex h)) (by decide)

/-! The iterator and the attributes -/

/-- The flag is not looked at: the future is given again. -/
def seAgain (live : Bool) : M0 (Send Int) := do
  modFut fun f => { f with blocking := false }
  amSend live
/-- `None` for every future that is done. -/
def seNone (live : Bool) : M0 (Send Int) := do
  match ← amSend live with
  | .ret _ => return .ret none
  | r => return r
/-- A closed iterator is as one that holds the future. -/
def seClosed (_ : Bool) : M0 (Send Int) := amSend true
theorem not_seAgain : ¬ IterSpec newIter seAgain iternext iterClose := fun h => by
  have := ((h (st { blocking := true })).2.2.2.2.2.1 rfl rfl).1
  exact absurd (congrArg exnsOf this) (by decide)
theorem not_seNone : ¬ IterSpec newIter seNone iternext iterClose := fun h => by
  have := (((h (st { state := .finished, result := some 4 })).2.2.2.2.2.2 (by decide)).1 _ _ rfl).1
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
theorem not_seClosed : ¬ IterSpec newIter seClosed iternext iterClose := fun h => by
  have := (h (st {})).2.2.2.1.1
  exact absurd (congrArg exnsOf this) (by decide)

/-- Any other object in place of the stack. -/
def srcTrue : M0 (Option Int) := do return (← srcTbGet).map fun _ => 1
theorem not_srcTrue : ¬ GettersOf (L := Nat) (V := Int) (Fn := Nat) (R := R) cancelled done blockingGet srcTrue := fun h =>
  absurd (congrArg (fun r => r.2.toOption) ((h.2.2.2 (st { srcTb := some (some 77) })).2 rfl)) (by decide)
theorem not_cancelledDone : ¬ GettersOf (L := Nat) (V := Int) (Fn := Nat) (R := R) done done blockingGet srcTbGet := fun h => by
  have := (h.1 (st { state := .finished })).2 rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
/-- `done()` that is `not cancelled()`. -/
def notCancelled : M0 Bool := do return !(← cancelled)
theorem not_doneNot : ¬ GettersOf (L := Nat) (V := Int) (Fn := Nat) (R := R) cancelled notCancelled blockingGet srcTbGet := fun h => by
  have := (h.2.1 (st { state := .cancelled })).2 rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)
/-- A true value for `_log_traceback` is taken. -/
def logAny (t : M0 Bool) : M0 Unit := do let b ← t; modFut fun f => { f with logTb := b }
theorem not_logTrue : ¬ SettersOf (L := Nat) (V := Int) (Fn := Nat) (R := R) blockingSet logAny :=
  fun h => by
    have := (((h (fun s => (s, .ok true))).2 (st {})).2 _ _ rfl).2
    exact absurd (congrArg exnsOf this) (by decide)

end PyLean.AsyncioFut.CVal.Wrong
