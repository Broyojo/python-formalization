import PyLean.AsyncioFut.HRepr
import PyLean.AsyncioFut.TaskOps

/-!
# `Task` methods and the task registry functions (`Lib/asyncio/tasks.py`), whole bodies

As in `HMod.lean`: for every `Ops` (every receiver class, override, raising or re-entrant user
code), the exact sequence of calls and how each outcome is used, with every world change spelled
out; then, for the difftest's classes (`opsT`), results and new worlds in primitive terms for the
cases that distinguish the body from plausible wrong ones.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

@[simp] theorem opsT_meth (n : Nat) : (opsT (n + 1)).meth = methT (opsT n) := rfl
@[simp] theorem opsT_callF (n : Nat) : (opsT (n + 1)).callF = callF0 (opsT n) := rfl
@[simp] theorem opsT_repr (n : Nat) : (opsT (n + 1)).repr = reprT (opsT n) := rfl
@[simp] theorem opsT_truth (n : Nat) : (opsT n).truth = truth0 := by cases n <;> rfl
@[simp] theorem opsT_getA (n : Nat) : (opsT n).getA = getA0 := by cases n <;> rfl
@[simp] theorem opsT_setA (n : Nat) : (opsT n).setA = setAT := by cases n <;> rfl

/-- Close the pointwise goals `simp [upd, funext_iff]` leaves: split every `if` and simplify. -/
macro "tfin" : tactic => `(tactic| (all_goals first
  | rfl
  | (intro x; repeat' split) <;> simp_all
  | (refine ⟨fun x => ?_, fun x => ?_⟩ <;> repeat' split) <;> simp_all
  | (refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> repeat' split) <;> simp_all))

/-- The world with task attributes `t` for object `i`. -/
def CW.setTK (w : CW) (i : Nat) (t : TK) : CW := { w with tk := upd w.tk i t }

@[simp] theorem getTK_run (i : Nat) (w : CW) : getTK i w = (w, .ok (w.tk i)) := rfl
@[simp] theorem modTK_run (i : Nat) (g : TK → TK) (w : CW) :
    modTK i g w = (w.setTK i (g (w.tk i)), .ok ()) := rfl
@[simp] theorem setTK_tk_same (w : CW) (i : Nat) (t : TK) : (w.setTK i t).tk i = t := by
  simp [CW.setTK]
@[simp] theorem setTK_af (w : CW) (i : Nat) (t : TK) : (w.setTK i t).af = w.af := rfl
@[simp] theorem setAF_tk (w : CW) (i : Nat) (x : AF) : (w.setAF i x).tk = w.tk := rfl
@[simp] theorem setTK_setTK (w : CW) (i : Nat) (t u : TK) : (w.setTK i t).setTK i u = w.setTK i u := by
  simp only [CW.setTK, upd_upd]

/-! ## `Task.set_result`, `Task.set_exception` -/

/-- **`Task.set_result`** (`tasks.py:152-153`) and **`Task.set_exception`** (`:155-156`). For
every world and argument: a fresh `RuntimeError` with exactly the source's message is raised and
nothing else changes (in particular the task's state, result and exception are untouched, which
`Future.set_result`, the method these override, would change). Checked on 3.15.2 for every
dispatch through `opsT`: the argument is ignored. -/
def SetResultT : Prop :=
  (∀ w : CW, taskSetResult w = raisedNew w .runtime [.str "Task does not support set_result operation"]) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (v : V), (w.tk i).isTask = true →
    (opsT (n + 1)).meth (.afut i) .setResult [v] w =
      raisedNew w .runtime [.str "Task does not support set_result operation"])

def SetExceptionT : Prop :=
  (∀ w : CW, taskSetException w =
    raisedNew w .runtime [.str "Task does not support set_exception operation"]) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (v : V), (w.tk i).isTask = true →
    (opsT (n + 1)).meth (.afut i) .setException [v] w =
      raisedNew w .runtime [.str "Task does not support set_exception operation"])

theorem setResultT_proven : SetResultT := by
  refine ⟨fun w => rfl, fun n w i v h => ?_⟩
  simp [methT, h, taskSetResult, bind]

theorem setExceptionT_proven : SetExceptionT := by
  refine ⟨fun w => rfl, fun n w i v h => ?_⟩
  simp [methT, h, taskSetException, bind]

/-! ## `Task.cancel` -/

/-- **`Task.cancel(msg)`** (`tasks.py:192-232`). For every `Ops`, world, task and message: the
future flag `_log_traceback` is cleared first (the property setter of `futures.py:120-124`, given
`False`); then `self.done()` (through `type(self)`) and its truth; if true, `False` is returned;
otherwise `_num_cancels_requested` grows by 1 before anything else runs; if `_fut_waiter` is not
`None`, `_fut_waiter.cancel(msg=msg)` and the truth of its result are computed (either may
raise, leaving the count raised; either may change any part of the world); a true result returns
`True` and touches nothing more; otherwise (no waiter, or a false result) `_must_cancel` is set,
`_cancel_message` becomes `msg` and `True` is returned.

For the difftest's classes (`opsT`): a done task (`FINISHED` or `CANCELLED`) only clears the flag
and returns `False`; a pending task with no waiter returns `True` with the count raised,
`_must_cancel` set and the message stored; a pending task waiting on a pending plain future `j`
with no callbacks cancels it (`CANCELLED`, message `msg`) and returns `True` without setting
`_must_cancel` or its own message; waiting on a done plain future `j`, whose `cancel()` returns
`False` (and clears `j`'s flag), it sets `_must_cancel` and the message. -/
def CancelT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (msg : V),
    taskCancel P i msg w =
      bindR (P.meth (.afut i) .done [] (w.setAF i { w.af i with logTb := false })) fun d w2 =>
      bindR (P.truth d w2) fun b w3 =>
      if b then (w3, .ok (.bool false)) else
      let w4 := w3.setTK i { w3.tk i with ncancel := (w3.tk i).ncancel + 1 }
      bindR (if (w4.tk i).waiter ≠ .none then
          bindR (P.meth (w4.tk i).waiter .cancel [msg] w4) fun r w5 => P.truth r w5
        else (w4, .ok false)) fun c w6 =>
      if c then (w6, .ok (.bool true))
      else ((w6.setTK i { w6.tk i with mustCancel := true }).setAF i
              { w6.af i with cancelMsg := msg }, .ok (.bool true))) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (msg : V), (w.tk i).isTask = true → (w.af i).st ≠ .pending →
    (opsT (n + 2)).meth (.afut i) .cancel [msg] w =
      (w.setAF i { w.af i with logTb := false }, .ok (.bool false))) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (msg : V), (w.tk i).isTask = true → (w.af i).st = .pending →
    (w.tk i).waiter = .none →
    (opsT (n + 2)).meth (.afut i) .cancel [msg] w =
      ((w.setTK i { w.tk i with ncancel := (w.tk i).ncancel + 1, mustCancel := true }).setAF i
        { w.af i with logTb := false, cancelMsg := msg }, .ok (.bool true))) ∧
  (∀ (n : Nat) (w : CW) (i j r : Nat) (msg : V), (w.tk i).isTask = true → (w.af i).st = .pending →
    (w.tk i).waiter = .afut j → j ≠ i → (w.tk j).isTask = false → (w.af j).st = .pending →
    (w.af j).cbs = some r → w.cbl r = [] →
    (opsT (n + 3)).meth (.afut i) .cancel [msg] w =
      (((w.setAF i { w.af i with logTb := false }).setTK i
          { w.tk i with ncancel := (w.tk i).ncancel + 1 }).setAF j
        { w.af j with logTb := false, st := .cancelled, cancelMsg := msg }, .ok (.bool true))) ∧
  (∀ (n : Nat) (w : CW) (i j : Nat) (msg : V), (w.tk i).isTask = true → (w.af i).st = .pending →
    (w.tk i).waiter = .afut j → j ≠ i → (w.tk j).isTask = false → (w.af j).st ≠ .pending →
    (opsT (n + 3)).meth (.afut i) .cancel [msg] w =
      ((((w.setAF i { w.af i with logTb := false }).setTK i
          { w.tk i with ncancel := (w.tk i).ncancel + 1, mustCancel := true }).setAF j
        { w.af j with logTb := false }).setAF i
        { w.af i with logTb := false, cancelMsg := msg }, .ok (.bool true)))

theorem cancelT_proven : CancelT := by
  refine ⟨fun P w i msg => ?_, fun n w i msg ht hs => ?_, fun n w i msg ht hs hw => ?_,
    fun n w i j r msg ht hs hw hji hj hjs hc hr => ?_, fun n w i j msg ht hs hw hji hj hjs => ?_⟩
  · simp only [taskCancel, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, modAF_run,
      modTK_run, getTK_run, setTK_tk_same, Bool.false_eq_true, ↓reduceIte, bindR_assoc, setTK_af]
  · simp [taskCancel, methT, ht, meth0, afDone, hs, truth0, bind, pure, CW.setAF, CW.setTK]
  · simp [taskCancel, methT, ht, meth0, afDone, hs, hw, truth0, bind, pure, CW.setAF, CW.setTK,
      upd, funext_iff]
    tfin
  · simp [taskCancel, methT, ht, hj, hji, hji.symm, meth0, afDone, hs, hjs, hw, truth0, bind, pure,
      afCancel, afSchedule, hc, hr, CW.setAF, CW.setTK, upd, funext_iff]
    tfin
  · simp [taskCancel, methT, ht, hj, hji, hji.symm, meth0, afDone, hs, hjs, hw, truth0, bind, pure,
      afCancel, CW.setAF, CW.setTK, upd, funext_iff]
    tfin

/-! ## `Task.set_name` -/

/-- **`Task.set_name(value)`** (`tasks.py:149-150`): `self._name = str(value)`, with `str()` as
`PyObject_Str` (`Objects/object.c:801-838`). For every `Ops`, world and value: an exact `str` is
stored as is, running nothing; otherwise `type(value).__str__(value)` runs (it may raise, which
leaves the name unchanged, or change the world); a `str` result is stored, any other result
raises `TypeError('<type>.__str__() must return a str, not <type>')` without storing; `None` is
returned.

For the difftest's classes (`opsT`): an `int` is stored as its decimal text; `CB(k)` whose
`__str__` raises leaves the name; `Co(k)`, whose `__str__` returns the `int` `k`, raises
`TypeError('Co.__str__() must return a str, not int')`. -/
def SetNameT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (v : V),
    taskSetName P i v w =
      match v with
      | .str s => (w.setTK i { w.tk i with name := .str s }, .ok .none)
      | _ => bindR (P.meth v .toStr [] w) fun r w1 =>
        match r with
        | .str s => (w1.setTK i { w1.tk i with name := .str s }, .ok .none)
        | r => raisedNew w1 .typeE
            [.str s!"{qualTypeName w1 v}.__str__() must return a str, not {qualTypeName w1 r}"]) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (k : Int), intReprRaises w.maxStrDigits k = false →
    taskSetName (opsT (n + 1)) i (.int k) w =
      (w.setTK i { w.tk i with name := .str (toString k) }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i k : Nat) (c : ECls), w.raisers.lookup k = some c →
    taskSetName (opsT (n + 1)) i (.ucb k) w = raisedNew w c []) ∧
  (∀ (n : Nat) (w : CW) (i k : Nat),
    taskSetName (opsT (n + 1)) i (.coro k) w =
      raisedNew w .typeE [.str "Co.__str__() must return a str, not int"])

theorem setNameT_proven : SetNameT := by
  refine ⟨fun P w i v => ?_, fun n w i k hk => ?_, fun n w i k c hc => ?_, fun n w i k => ?_⟩
  · cases v <;> simp only [taskSetName, pyStr, run_bind, M.pure_run, bindR_ok, modTK_run] <;>
      (try rfl) <;>
      (rcases P.meth _ .toStr [] w with ⟨w1, e | r⟩ <;> (try rfl) <;> cases r <;> rfl)
  · simp [taskSetName, pyStr, methT, str0, hk, bind, pure]
  · simp [taskSetName, pyStr, methT, str0, hc, bind, pure, raisedNew]
  · simp [taskSetName, pyStr, methT, str0, bind, pure, raisedNew, qualTypeName, typeModule,
      typeName]

/-! ## `Task.__del__` -/

/-- **`Task.__del__`** (`tasks.py:124-133`). For every `Ops`, world and task: when the state is
`PENDING` and `_log_destroy_pending` is true, `self._loop.call_exception_handler(context)` runs
with the dict `{'task': self, 'message': 'Task was destroyed but it is pending!'}` plus
`'source_traceback'` when `_source_traceback` is non-empty (its exception propagates and skips the
rest); then `Future.__del__` (`super().__del__()`, `futures.py:98-112`) runs on the world left.

For the difftest's classes (`opsT`): a pending task whose `_log_destroy_pending` is true and whose
`_log_traceback` is false, on loop `l`, hands exactly that dict (without `'source_traceback'` when
there is none) to its loop and returns `None`; a pending task with `_log_destroy_pending` false
and a done one with `_log_traceback` false do nothing; a done task with `_log_traceback` true
hands the loop only `Future.__del__`'s dict (`'T exception was never retrieved'`). -/
def DelT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat),
    taskDel P i w =
      bindR (if (w.af i).st = .pending ∧ (w.tk i).logDestroy = true then
          bindR (P.meth (w.af i).loop .callExceptionHandler
            [.tdctx (.afut i) (if (w.af i).srcTb.isEmpty then none else some (w.af i).srcTb)] w)
            fun _ w1 => (w1, .ok ())
        else (w, .ok ())) fun _ w2 => afDel P i w2) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat), (w.af i).loop = .loop l → (w.af i).st = .pending →
    (w.tk i).logDestroy = true → (w.af i).logTb = false →
    taskDel (opsT (n + 1)) i w =
      ({ w with lp := upd w.lp l { w.lp l with handled := (w.lp l).handled ++
          [.tdctx (.afut i) (if (w.af i).srcTb.isEmpty then none else some (w.af i).srcTb)] } },
       .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), (w.af i).logTb = false →
    ((w.af i).st ≠ .pending ∨ (w.tk i).logDestroy = false) →
    taskDel (opsT (n + 1)) i w = (w, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat), (w.af i).loop = .loop l → (w.af i).st ≠ .pending →
    (w.af i).logTb = true →
    taskDel (opsT (n + 1)) i w =
      ({ w with lp := upd w.lp l { w.lp l with handled := (w.lp l).handled ++
          [.ehctx s!"{(w.af i).name} exception was never retrieved" (w.af i).exc (.afut i)
            (if (w.af i).srcTb.isEmpty then none else some (w.af i).srcTb)] } },
       .ok .none))

theorem delT_proven : DelT := by
  refine ⟨fun P w i => ?_, fun n w i l hl hs hd hlt => ?_, fun n w i hlt h => ?_,
    fun n w i l hl hs hlt => ?_⟩
  · simp only [taskDel, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, getAF_run, getTK_run,
      bindR_assoc]
  · simp [taskDel, hl, hs, hd, hlt, methT, meth0, afDel, bind, pure, getLp, modLp]
  · rcases h with h | h
    · simp [taskDel, h, hlt, afDel, bind, pure]
    · simp [taskDel, h, hlt, afDel, bind, pure]
  · simp [taskDel, hl, hs, hlt, methT, meth0, afDel, bind, pure, getLp, modLp]

/-! ## `_register_task`, `_unregister_task`, `_register_eager_task`, `_unregister_eager_task` -/

/-- The `TypeError`s of `ref(item)` and of hashing the reference
(`Objects/weakrefobject.c:414-419`, `Objects/setobject.c:345-358`). -/
def wsErr (w : CW) (t : V) : Option String :=
  if !weakrefable t then some s!"cannot create weak reference to '{typeName w t}' object"
  else match unhashOf t with
    | some (_, s) => some s!"cannot use 'weakref.ReferenceType' as a set element (unhashable type: '{s}')"
    | none => none

/-- **`_register_task(task)`** (`tasks.py:1083-1085`, `_scheduled_tasks.add(task)`,
`Lib/_weakrefset.py:45-46`) and **`_unregister_task(task)`** (`tasks.py:1118-1120`,
`_scheduled_tasks.discard(task)`, `_weakrefset.py:67-68`). For every world and object: an object
that does not support weak references (`None`, `int`, `str`, exceptions, tuples, dicts) raises
`TypeError("cannot create weak reference to '<type>' object")`; one whose hash fails (`set`,
`Context`) raises `TypeError("cannot use 'weakref.ReferenceType' as a set element (unhashable
type: '<type>')")`; nothing else changes then. Otherwise `add` appends the object unless an equal
one is present and `discard` removes the equal one; `None` is returned. The difftest checks a
task is added once and removed (any order of the set). -/
def RegisterTaskT : Prop :=
  ∀ (w : CW) (t : V),
    (registerTask t w = match wsErr w t with
      | some m => raisedNew w .typeE [.str m]
      | none => (if w.sched.any (keyEq w · t) then w else { w with sched := w.sched ++ [t] }, .ok ())) ∧
    ((∀ i, t = .afut i → wsErr w t = none) ∧ wsErr w (.int 0) = some "cannot create weak reference to 'int' object" ∧
      ∀ s, wsErr w (.set s) = some "cannot use 'weakref.ReferenceType' as a set element (unhashable type: 'set')")

def UnregisterTaskT : Prop :=
  ∀ (w : CW) (t : V),
    unregisterTask t w = match wsErr w t with
      | some m => raisedNew w .typeE [.str m]
      | none => ({ w with sched := w.sched.filter fun x => !keyEq w x t }, .ok ())

theorem registerTaskT_proven : RegisterTaskT := by
  intro w t
  refine ⟨?_, fun i h => by subst h; rfl, rfl, fun s => rfl⟩
  simp only [registerTask, wsChk, wsErr, run_bind, getW_run, bindR_ok]
  by_cases hw : weakrefable t = true
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases unhashOf t with
    | some p => rfl
    | none => simp only [M.pure_run, bindR_ok, getW_run]; split <;> rfl
  · simp only [Bool.not_eq_true] at hw
    simp [hw, raisedNew, bindR]

theorem unregisterTaskT_proven : UnregisterTaskT := by
  intro w t
  simp only [unregisterTask, wsChk, wsErr, run_bind, getW_run, bindR_ok]
  by_cases hw : weakrefable t = true
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases unhashOf t with
    | some p => rfl
    | none => rfl
  · simp only [Bool.not_eq_true] at hw
    simp [hw, raisedNew, bindR]

/-- **`_register_eager_task(task)`** (`tasks.py:1088-1090`, `_eager_tasks.add(task)`) and
**`_unregister_eager_task(task)`** (`tasks.py:1123-1125`, `_eager_tasks.discard(task)`). For every
world and object: an unhashable object raises `TypeError("cannot use '<type>' as a set element
(unhashable type: '<type>')")` (`Objects/setobject.c:345-358`) and changes nothing, except that
`discard` of a `set` looks up the `frozenset` of its contents instead
(`Objects/setobject.c:2681-2700`) and removes it; `add` appends a hashable object unless an
equal one is present (`True` equals `1`), `discard` removes the equal one. Unlike the
`WeakSet`, an `int` is accepted. -/
def RegisterEagerT : Prop :=
  ∀ (w : CW) (t : V),
    registerEager t w = match unhashOf t with
      | some (q, s) => raisedNew w .typeE [.str s!"cannot use '{q}' as a set element (unhashable type: '{s}')"]
      | none => (if w.eager.any (keyEq w · t) then w else { w with eager := w.eager ++ [t] }, .ok ())

def UnregisterEagerT : Prop :=
  ∀ (w : CW) (t : V),
    unregisterEager t w = match t with
      | .set i => ({ w with eager := w.eager.filter fun x => match x with
          | .fset j => !((w.sets i).all (· ∈ w.sets j) && (w.sets j).all (· ∈ w.sets i))
          | _ => true }, .ok ())
      | _ => match unhashOf t with
        | some (q, s) => raisedNew w .typeE [.str s!"cannot use '{q}' as a set element (unhashable type: '{s}')"]
        | none => ({ w with eager := w.eager.filter fun x => !keyEq w x t }, .ok ())

theorem registerEagerT_proven : RegisterEagerT := by
  intro w t
  simp only [registerEager, setElemChk, run_bind, getW_run, bindR_ok]
  cases unhashOf t with
  | some p => rfl
  | none => simp only [M.pure_run, bindR_ok]; split <;> rfl

theorem unregisterEagerT_proven : UnregisterEagerT := by
  intro w t
  cases t <;> simp only [unregisterEager, setElemChk, run_bind, bindR_ok] <;> try rfl
  all_goals (cases unhashOf _ <;> rfl)

/-! ## `current_task`, `create_task` -/

/-- `_current_tasks.get(key)` (`Objects/dictobject.c:2440-2459` for the hash failure). -/
def CurGetSpec : Prop :=
  ∀ (w : CW) (k : V),
    curGet k w = match unhashOf k with
      | some (q, s) => raisedNew w .typeE [.str s!"cannot use '{q}' as a dict key (unhashable type: '{s}')"]
      | none => (w, .ok (match w.cur.find? (fun p => keyEq w p.1 k) with
          | some p => p.2
          | none => .none))

theorem curGetSpec_proven : CurGetSpec := by
  intro w k
  simp only [curGet, dictKeyChk, run_bind]
  cases unhashOf k with
  | some p => rfl
  | none =>
    simp only [M.pure_run, bindR_ok, getW_run]
    cases hf : List.find? (fun p => keyEq w p.1 k) w.cur <;> simp [hf, pure]

/-- **`current_task(loop=None)`** (`tasks.py:37-41`, the pure-Python `_py_current_task`). For
every world and argument: with `loop` `None`, `events.get_running_loop()` (the C function,
`_asynciomodule.c:3684-3697`) raises `RuntimeError('no running event loop')` when no loop is
running, else the running loop is used; then `_current_tasks.get(loop)` (`CurGetSpec`): the task
recorded for an equal key, `None` when there is none, `TypeError` for an unhashable key (e.g. a
`set`); nothing changes but the exception table. -/
def CurrentTaskT : Prop :=
  (∀ (w : CW) (loop : V),
    currentTask loop w =
      if loop = .none then
        (if w.running = .none then raisedNew w .runtime [.str "no running event loop"]
         else curGet w.running w)
      else curGet loop w) ∧ CurGetSpec ∧
  (∀ (w : CW) (l : Nat) (t : V) (rest : List (V × V)), w.cur = (.loop l, t) :: rest →
    currentTask (.loop l) w = (w, .ok t) ∧
    (w.running = .loop l → currentTask .none w = (w, .ok t))) ∧
  (∀ (w : CW) (l : Nat), w.cur = [] → currentTask (.loop l) w = (w, .ok .none)) ∧
  (∀ (w : CW) (s : Nat), currentTask (.set s) w =
    raisedNew w .typeE [.str "cannot use 'set' as a dict key (unhashable type: 'set')"])

theorem currentTaskT_proven : CurrentTaskT := by
  refine ⟨fun w loop => ?_, curGetSpec_proven, fun w l t rest h => ⟨?_, fun hr => ?_⟩,
    fun w l h => ?_, fun w s => ?_⟩
  · simp only [currentTask, getRunningLoop, run_bind, run_ite, getW_run, bindR_ok]
    split
    · split <;> rfl
    · rfl
  · simp [currentTask, curGet, dictKeyChk, unhashOf, unhash1, h, keyEq, numV, bind, pure]
  · simp [currentTask, getRunningLoop, hr, curGet, dictKeyChk, unhashOf, unhash1, h, keyEq, numV,
      bind, pure]
  · simp [currentTask, curGet, dictKeyChk, unhashOf, unhash1, h, bind, pure]
  · simp [currentTask, curGet, dictKeyChk, unhashOf, unhash1, bind, raisedNew]

/-- **`create_task(coro, **kwargs)`** (`tasks.py:398-404`). For every `Ops`, world, coroutine and
keyword arguments: `events.get_running_loop()` raises `RuntimeError('no running event loop')`
when no loop is running (the coroutine is not touched); otherwise `loop.create_task(coro,
**kwargs)` is called on the running loop with the same keywords, in order, and its result or
exception is the outcome. -/
def CreateTaskT : Prop :=
  ∀ (P : Ops) (w : CW) (coro : V) (kws : List (String × V)),
    createTask P coro kws w =
      if w.running = .none then raisedNew w .runtime [.str "no running event loop"]
      else P.meth w.running (.createTask (kws.map (·.1))) (coro :: kws.map (·.2)) w

theorem createTaskT_proven : CreateTaskT := by
  intro P w coro kws
  simp only [createTask, getRunningLoop, run_bind, getW_run, bindR_ok]
  split <;> rfl

/-! ## `all_tasks` -/

/-- **`all_tasks(loop=None)`** (`tasks.py:44-53`, the pure-Python `_py_all_tasks`). For every
`Ops`, world and argument: `loop` `None` becomes the running loop (`RuntimeError('no running
event loop')` without one); then the candidates are the members of `_scheduled_tasks` (the
`WeakSet` iterates over a copy, `Lib/_weakrefset.py:24-30`) followed by the members of
`_eager_tasks` (copied first by `list(...)`); for each in order, `futures._get_loop(t)` runs (any
exception propagates) and, only when it is `loop` itself, `t.done()` and its truth; `t` is kept
when not done, once; the result is a new `set` of the kept tasks.

For the difftest's classes (`opsT`), with loop `l` running and three tasks `a`, `b`, `c` on loops
`l`, `l`, `m ≠ l`, where `a` and `c` are pending and `b` is done, `_scheduled_tasks = [a, b, c]`
and `_eager_tasks = [a]`: `all_tasks()` is the new set `{a}` and nothing else changes. -/
def AllTasksT : Prop :=
  (∀ (P : Ops) (w : CW) (loop : V),
    allTasks P loop w =
      bindR (if loop = .none then
          (if w.running = .none then raisedNew w .runtime [.str "no running event loop"]
           else (w, .ok w.running))
        else (w, .ok loop)) fun l w1 =>
      bindR (allLoop P l (w1.sched ++ w1.eager) [] w1) fun ts w2 => newSetOf ts w2) ∧
  (∀ (P : Ops) (loop : V) (acc : List V) (w : CW), allLoop P loop [] acc w = (w, .ok acc)) ∧
  (∀ (P : Ops) (loop t : V) (ts acc : List V) (w : CW),
    allLoop P loop (t :: ts) acc w =
      bindR (getLoopH P t w) fun l w1 =>
      bindR (if l = loop then
          bindR (P.meth t .done [] w1) fun d w2 => bindR (P.truth d w2) fun b w3 => (w3, .ok !b)
        else (w1, .ok false)) fun keep w4 =>
      allLoop P loop ts (if keep && !acc.any (keyEq w4 · t) then acc ++ [t] else acc) w4) ∧
  (∀ (n : Nat) (w : CW) (a b c l m : Nat),
    a ≠ b → a ≠ c → b ≠ c → m ≠ l →
    (w.tk a).isTask = true → (w.tk b).isTask = true → (w.tk c).isTask = true →
    (w.af a).loop = .loop l → (w.af b).loop = .loop l → (w.af c).loop = .loop m →
    (w.af a).st = .pending → (w.af b).st ≠ .pending → (w.af c).st = .pending →
    w.sched = [.afut a, .afut b, .afut c] → w.eager = [.afut a] → w.running = .loop l →
    allTasks (opsT (n + 3)) .none w =
      ({ w with sets := upd w.sets w.nset [.afut a], nset := w.nset + 1 }, .ok (.set w.nset)))

theorem allTasksT_proven : AllTasksT := by
  refine ⟨fun P w loop => ?_, fun P loop acc w => rfl, fun P loop t ts acc w => ?_,
    fun n w a b c l m hab hac hbc hml ha hb hc hla hlb hlc hsa hsb hsc hs he hr => ?_⟩
  · simp only [allTasks, getRunningLoop, run_bind, run_ite, getW_run, bindR_ok, bindR_ite,
      M.pure_run, bindR_assoc]
    split
    · split <;> rfl
    · rfl
  · simp only [allLoop, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, bindR_assoc, getW_run]
  · have hba : b ≠ a := Ne.symm hab
    have hca : c ≠ a := Ne.symm hac
    have hcb : c ≠ b := Ne.symm hbc
    simp [allTasks, getRunningLoop, hr, hs, he, allLoop, getLoopH, capture, getA0, callF0, methT,
      ha, hb, hc, meth0, afGetLoop, hla, hlb, hlc, afDone, hsa, hsb, hsc, truth0, hml, keyEq, numV,
      newSetOf, bind, pure, isAttrErr]

end PyLean.AsyncioFut.H
