import PyLean.AsyncioFut.TaskG5Spec1
import PyLean.AsyncioFut.TaskG6Diff

/-!
# `tasks.py` group 6: `wait_for` with `timeouts.Timeout`, whole bodies

For every `Ops` (every loop, future, task, handle and iterator class, raising or re-entrant user
code) and every `Env`: the exact sequence of calls of `wait_for` from its first line to its first
suspension and from each suspension point on, and of the `Timeout` methods its `async with`
runs (`timeout()`, `reschedule`, `__aenter__`, `__aexit__`, `_on_timeout`,
`_insert_timeout_error`), with how every outcome is used, every attribute re-read, and every
failure path. Then, for the difftest's classes (`opsG6`), results and new worlds in primitive terms
for the cases that tell the bodies from plausible wrong ones.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

open PyLean.Binary64

@[simp] theorem getTO_run (n : Nat) (w : CW) : getTO n w = (w, .ok (w.tos n)) := rfl
@[simp] theorem modTO_run (n : Nat) (g : TO → TO) (w : CW) :
    modTO n g w = ({ w with tos := upd w.tos n (g (w.tos n)) }, .ok ()) := rfl
@[simp] theorem newTO_run (when : V) (w : CW) :
    newTO when w = ({ w with tos := upd w.tos w.ntos { when := when }, ntos := w.ntos + 1 }, .ok w.ntos) := rfl

/-- The world with `Timeout` `n`'s attributes replaced. -/
def CW.setTO (w : CW) (n : Nat) (t : TO) : CW := { w with tos := upd w.tos n t }

/-- `e.__context__ = c` on the world. -/
def CW.setCtx (w : CW) (e c : V) : CW :=
  match e with
  | .exc j => { w with ex := upd w.ex j { w.ex j with ctx := c } }
  | _ => w

/-- `raise TimeoutError from e` (inside the handler of `e`) from world `w`. -/
def raisedTimeout {α : Type} (w : CW) (e : V) : CW × Except V α :=
  (w.withExc { cls := .timeoutE, cause := e, ctx := e }, .error (.exc w.nex))

/-- The rewriting that turns a body into its `bindR` chain. -/
macro "g6n" : tactic => `(tactic| simp only [run_bind, run_ite, bindR_ok, bindR_assoc, bindR_ite, bindR_raisedNew,
  getTO_run, modTO_run, newTO_run, getRunningLoop_run, raiseNew_run, raiseNew0_run, H.M.pure_run, CW.setTO,
  upd_same, upd_upd, getW_run, newExc_run, raisedTimeout, raiseTimeoutFrom, raise_run, ne_eq])

macro "g6s" : tactic => `(tactic| simp only [run_bind, run_ite, bindR_ok, H.M.pure_run, H.M.bind_run,
  getTO_run, modTO_run, newTO_run, getW_run, upd_same, upd_upd, newExc_run, modW_run, bindR_assoc,
  getRunningLoop_run, raiseNew_run, raiseNew0_run, CW.setTO, raisedTimeout, raiseTimeoutFrom, raise_run])

/-! ## `Timeout` -/

/-- **`timeouts.timeout(delay)`** (`timeouts.py:144-161`), for every `Ops` and world: no running
loop gives `RuntimeError('no running event loop')`; otherwise, only for a `delay` that is not
`None`, `loop.time()` and `loop.time() + delay` (`addV`: exact for the builtin numbers, the `+`
protocol otherwise), then a new `Timeout` whose attributes are `_state = CREATED`,
`_timeout_handler = None`, `_task = None`, `_when = when` (`None` for a `None` delay). Every
exception propagates at once. -/
def TONewG6 : Prop :=
  ∀ (P : Ops) (w : CW) (delay : V),
    toNew P delay w =
      if w.running = .none then raisedNew w .runtime [.str "no running event loop"] else
      bindR (if delay ≠ .none then bindR (P.meth w.running .time [] w) fun t w1 => addV P t delay w1
             else (w, .ok .none)) fun when w2 =>
      ({ w2 with tos := upd w2.tos w2.ntos { when := when }, ntos := w2.ntos + 1 }, .ok w2.ntos)

theorem toNewG6_proven : TONewG6 := by
  intro P w delay
  simp only [toNew]
  by_cases hr : w.running = .none
  · simp [hr, getRunningLoop_run, run_bind, bindR, raisedNew, H.M.bind_run, getW_run]
  · simp only [hr, ↓reduceIte, run_bind, getRunningLoop_run, bindR_ok, run_ite]
    by_cases hd : delay = .none
    · simp [hd, bindR, H.M.pure_run]
    · simp only [hd, ne_eq, not_false_eq_true, ↓reduceIte, run_bind, bindR_assoc]
      rfl

/-- **`Timeout.reschedule(when)`** (`timeouts.py:49-70`) of `Timeout` `n`, for every `Ops`, world
and `when`: a state other than `ENTERED` raises `RuntimeError('Timeout has not been entered')` for
`CREATED` and `RuntimeError('Cannot change state of <value> Timeout')` otherwise (`<value>` the
state's `value`: `expiring`, `expired`, `finished`), changing nothing; then `_when = when`; the
handler, when not `None`, gets `cancel()` (the attribute read after `_when` was stored); then for
`when is None` the handler becomes `None` and nothing else happens (no loop is looked up);
otherwise `events.get_running_loop()` (none: `RuntimeError('no running event loop')`, the handler
left as it was), `loop.time()`, the truth of `when <= loop.time()` (`leV`), and
`loop.call_soon(self._on_timeout)` when true, `loop.call_at(when, self._on_timeout)` when false,
whose result becomes the handler. Returns `None`. Every exception propagates at once. -/
def ReschedG6 : Prop :=
  ∀ (P : Ops) (w : CW) (n : Nat) (when : V),
    toReschedule P n when w =
      if (w.tos n).st ≠ .entered then
        (if (w.tos n).st = .created then raisedNew w .runtime [.str "Timeout has not been entered"]
         else raisedNew w .runtime [.str s!"Cannot change state of {(w.tos n).st.value} Timeout"])
      else
        let w1 : CW := w.setTO n { w.tos n with when := when }
        bindR (if (w1.tos n).handler ≠ .none then
            bindR (P.meth (w1.tos n).handler .cancel [] w1) fun _ w2 => (w2, .ok ())
          else (w1, .ok ())) fun _ w2 =>
        if when = .none then (w2.setTO n { w2.tos n with handler := .none }, .ok .none)
        else if w2.running = .none then raisedNew w2 .runtime [.str "no running event loop"]
        else
          bindR (P.meth w2.running .time [] w2) fun t w3 =>
          bindR (leV P when t w3) fun c w4 =>
          bindR (P.truth c w4) fun b w5 =>
          bindR (if b then P.meth w2.running .callSoon [.bound (.tmo n) .onTimeout] w5
                 else P.meth w2.running .callAt [when, .bound (.tmo n) .onTimeout] w5) fun h w6 =>
          (w6.setTO n { w6.tos n with handler := h }, .ok .none)

theorem reschedG6_proven : ReschedG6 := by
  intro P w n when
  simp only [toReschedule]
  g6n
  repeat' split
  all_goals first | rfl | done

/-- **`Timeout.__aenter__()`** (`timeouts.py:84-94`) of `Timeout` `n`, run to its end, for every
`Ops`, `Env` and world: a state other than `CREATED` raises `RuntimeError('Timeout has already been
entered')` and changes nothing; then `tasks.current_task()` (`Env.cur`), `None` raising
`RuntimeError('Timeout should be used inside a task')` with the state still `CREATED`; then
`_state = ENTERED`, `_task = task`, `self._task.cancelling()` (the attribute read again), its
result stored as `_cancelling`, then `self.reschedule(self._when)` (`ReschedG6`; `_when` read
after `cancelling()` ran), and `self` (`V.tmo n`) is returned. Every exception propagates at
once. -/
def AenterG6 : Prop :=
  ∀ (P : Ops) (E : Env) (w : CW) (n : Nat),
    toAenter P E n w =
      if (w.tos n).st ≠ .created then raisedNew w .runtime [.str "Timeout has already been entered"] else
      bindR (E.cur w) fun task w1 =>
      if task = .none then raisedNew w1 .runtime [.str "Timeout should be used inside a task"] else
      let w2 : CW := w1.setTO n { { w1.tos n with st := .entered } with task := task }
      bindR (P.meth (w2.tos n).task .cancelling [] w2) fun c w3 =>
      let w4 : CW := w3.setTO n { w3.tos n with cancelling := some c }
      bindR (toReschedule P n (w4.tos n).when w4) fun _ w5 => (w5, .ok (.tmo n))

theorem aenterG6_proven : AenterG6 := by
  intro P E w n
  simp only [toAenter]
  g6n
  repeat' split
  all_goals first | rfl | done

/-- **`Timeout._on_timeout()`** (`timeouts.py:126-131`), for every `Ops` and world: a state other
than `ENTERED` fails the `assert` (`AssertionError()`), changing nothing; else
`self._task.cancel()` (its exception propagating with the state still `ENTERED`), then
`_state = EXPIRING` and `_timeout_handler = None` (on the attributes as `cancel()` left them), and
`None` is returned. -/
def OnTimeoutG6 : Prop :=
  ∀ (P : Ops) (w : CW) (n : Nat),
    toOnTimeout P n w =
      if (w.tos n).st ≠ .entered then raisedNew w .assertion [] else
      bindR (P.meth (w.tos n).task .cancel [] w) fun _ w1 =>
      (w1.setTO n { { w1.tos n with st := .expiring } with handler := .none }, .ok .none)

theorem onTimeoutG6_proven : OnTimeoutG6 := by
  intro P w n
  simp only [toOnTimeout]
  g6n
  repeat' split
  all_goals first | rfl | done

/-- **`Timeout._insert_timeout_error(exc_val)`** (`timeouts.py:133-141`), for every world: a link
whose `__context__` is `None` ends the walk; one whose `__context__` `c` is a `CancelledError`
gets a new `TimeoutError()` with `__context__ = __cause__ = c` as its `__context__`, and the walk
ends; otherwise the walk goes on from `c`. (Out of fuel, a cyclic chain, where CPython never
ends: the model's fuel marker.) -/
def InsertTEG6 : Prop :=
  (∀ (w : CW) (e : V), insertTE 0 e w = raisedNew w .modelFuel []) ∧
  (∀ (k : Nat) (w : CW) (e : V),
    insertTE (k + 1) e w =
      if ctxOf w e = .none then (w, .ok ())
      else if isCancelledIn w (ctxOf w e) then
        ((w.withExc { cls := .timeoutE, ctx := ctxOf w e, cause := ctxOf w e }).setCtx e (.exc w.nex), .ok ())
      else insertTE k (ctxOf w e) w)

theorem insertTEG6_proven : InsertTEG6 := by
  refine ⟨fun w e => rfl, fun k w e => ?_⟩
  simp only [insertTE]
  g6n
  repeat' split
  all_goals first | rfl | (cases e <;> rfl) | skip

/-- The rest of `__aexit__`'s `EXPIRING` branch, after `_state = EXPIRED` (`timeouts.py:111-120`):
`self._task.uncancel()` (`_task` read now), then `self._cancelling` (missing: `AttributeError`),
`uncancel() <= _cancelling` (`leV`) and its truth; when true and there is an exception `e`: a
`CancelledError` raises `TimeoutError` from `e`; any other `e` other than `None` gets
`_insert_timeout_error(e)`; `None` is returned otherwise. -/
def expR (P : Ops) (n : Nat) (exc : Option V) (w : CW) : CW × Except V V :=
  bindR (P.meth (w.tos n).task .uncancel [] w) fun u w1 =>
  bindR (match (w1.tos n).cancelling with
    | some c => (w1, .ok c)
    | none => raisedNew w1 .attribute [.str "'Timeout' object has no attribute '_cancelling'"]) fun c w2 =>
  bindR (leV P u c w2) fun r w3 =>
  bindR (P.truth r w3) fun b w4 =>
  match b, exc with
  | true, some e =>
    if isCancelledIn w4 e then raisedTimeout w4 e
    else if e ≠ .none then bindR (insertTE ctxFuel e w4) fun _ w5 => (w5, .ok .none)
    else (w4, .ok .none)
  | _, _ => (w4, .ok .none)

/-- **`Timeout.__aexit__(exc_type, exc_val, exc_tb)`** (`timeouts.py:96-124`) of `Timeout` `n`, run
to its end, for every `Ops`, world and exception (`none`: `(None, None, None)`; `some e`: the
`with`'s exception `e`): a state other than `ENTERED`/`EXPIRING` fails the `assert`
(`AssertionError()`), changing nothing; a handler other than `None` gets `cancel()` and then the
attribute is set to `None` (a raising `cancel()` propagates and leaves it); the state read again:
`EXPIRING` becomes `EXPIRED` and `expR` runs; `ENTERED` becomes `EXITED`; any other state is left.
Returns `None` (so the `with` never suppresses). -/
def AexitG6 : Prop :=
  ∀ (P : Ops) (w : CW) (n : Nat) (exc : Option V),
    toAexit P n exc w =
      if ¬((w.tos n).st = .entered ∨ (w.tos n).st = .expiring) then raisedNew w .assertion [] else
      bindR (if (w.tos n).handler ≠ .none then
          bindR (P.meth (w.tos n).handler .cancel [] w) fun _ w1 =>
          (w1.setTO n { w1.tos n with handler := .none }, .ok ())
        else (w, .ok ())) fun _ w2 =>
      if (w2.tos n).st = .expiring then
        bindR (expR P n exc (w2.setTO n { w2.tos n with st := .expired })) fun _ w3 => (w3, .ok .none)
      else if (w2.tos n).st = .entered then (w2.setTO n { w2.tos n with st := .exited }, .ok .none)
      else (w2, .ok .none)

theorem toExpired_eq (P : Ops) (n : Nat) (exc : Option V) (w : CW) :
    (do toExpired P n exc; pure V.none : M V) w = bindR (expR P n exc w) fun _ w3 => (w3, .ok .none) := by
  simp only [toExpired, expR, toCancelling]
  g6n
  rcases P.meth (w.tos n).task .uncancel [] w with ⟨w1, e | u⟩
  · rfl
  simp only [bindR_ok]
  rcases hc : (w1.tos n).cancelling with _ | c
  · simp [hc, bindR, attrErr, H.M.bind_run, getW_run, raisedNew, typeName, attrMsg]
  simp only [hc, bindR_ok, H.M.pure_run, H.M.bind_run]
  rcases leV P u c w1 with ⟨w2, e | r⟩
  · rfl
  simp only [bindR_ok]
  rcases P.truth r w2 with ⟨w3, e | b⟩
  · rfl
  cases b <;> cases exc <;> simp [bindR, H.M.pure_run, H.M.bind_run, getW_run]
  rename_i e
  by_cases h1 : isCancelledIn w3 e = true
  · simp [h1, raisedTimeout, raiseTimeoutFrom, newExc_run, raise_run, H.M.bind_run]
  · by_cases h2 : e = .none
    · subst h2; simp [isCancelledIn, H.M.pure_run, H.M.bind_run]
    · simp [h1, h2, H.M.pure_run, H.M.bind_run]
      rcases insertTE ctxFuel e w3 with ⟨w4, e' | u⟩ <;> rfl

theorem toExpired_bind (P : Ops) (n : Nat) (exc : Option V) (w : CW) :
    bindR (toExpired P n exc w) (fun _ w3 => (w3, .ok V.none)) =
      bindR (expR P n exc w) fun _ w3 => (w3, .ok .none) := toExpired_eq P n exc w

theorem aexitG6_proven : AexitG6 := by
  intro P w n exc
  simp only [toAexit]
  g6n
  simp only [toExpired_bind]
  repeat' split
  all_goals first | rfl | done

/-! ## `wait_for` -/

/-- `try: return fut.result() except CancelledError as exc: raise TimeoutError from exc`. -/
def wfResR (P : Ops) (f : V) (w : CW) : CW × Except V Step :=
  match P.meth f .result [] w with
  | (w1, .ok v) => (w1, .ok (.ret v))
  | (w1, .error e) => if isCancelledIn w1 e then raisedTimeout w1 e else (w1, .error e)

/-- From the outcome of `await fut` inside the `async with`: suspended in it; finished with `v`
(`__aexit__(None, None, None)`, then `v` returned); raised `e` (`__aexit__` with `e`, then `e`). -/
def wfAwR (P : Ops) (n : Nat) : CW × Except V (V × Sum V V) → CW × Except V Step
  | (w1, .ok (it, .inl y)) => (w1, .ok (.yld y (.wfAw it n)))
  | (w1, .ok (_, .inr v)) => bindR (toAexit P n none w1) fun _ w2 => (w2, .ok (.ret v))
  | (w1, .error e) => bindR (toAexit P n (some e) w1) fun _ w2 => (w2, .error e)

/-- **`wait_for(fut, timeout)`** (`tasks.py:449-495`), whole body, for every `Ops`, `Env` and world.

From the first line: only for a `timeout` other than `None`, `timeout <= 0` (`le0`: exact for
`int`, `bool`, `float`, the `<=` protocol otherwise) and its truth. True: `fut = ensure_future(fut)`
(`ensureFuture`, no loop), the truth of `fut.done()`, and when true `return fut.result()`; else
`_cancel_and_wait(fut)` makes a new coroutine frame (not started) which the `await` resumes with
`send(None)` at once (`subResume`): a yield suspends `wait_for` in that `await`; a return gives
`fut.result()`, whose `CancelledError` becomes `TimeoutError` from it (`__cause__` and
`__context__` the `CancelledError`) and whose other exceptions propagate; an exception of the
`await` propagates (it is outside the `try`). False: `timeouts.timeout(timeout)` (`TONewG6`),
`__aenter__` (`AenterG6`; its exception propagates and `__aexit__` is not called), then `await
fut` on the original argument (`awaitFirst`) and `wfAwR` of its outcome (`__aexit__`, `AexitG6`, on
every path but a suspension). Resumed in either `await` with `r`: the iterator is resumed with `r`
(`subResume`) and the same continuation runs. -/
def WaitForG6 : Prop :=
  (∀ (P : Ops) (E : Env) (w : CW) (fut timeout : V),
    wfStart P E fut timeout w =
      bindR (if timeout ≠ .none then bindR (le0 P timeout w) fun c w1 => P.truth c w1
             else (w, .ok false)) fun small w1 =>
      if small then
        bindR (ensureFuture P fut .none w1) fun f w2 =>
        bindR (P.meth f .done [] w2) fun d w3 =>
        bindR (P.truth d w3) fun b w4 =>
        if b then bindR (P.meth f .result [] w4) fun v w5 => (w5, .ok (.ret v)) else
        let w5 : CW := { w4 with frames := upd w4.frames w4.nframe { fn := .cancelAndWait f },
                                 nframe := w4.nframe + 1 }
        match subResume P (.frame w4.nframe false) (.send .none) w5 with
        | (w6, .ok (.inl y)) => (w6, .ok (.yld y (.wfCaw (.frame w4.nframe false) f)))
        | (w6, .ok (.inr _)) => wfResR P f w6
        | (w6, .error e) => (w6, .error e)
      else
        bindR (toNew P timeout w1) fun n w2 =>
        bindR (toAenter P E n w2) fun _ w3 =>
        wfAwR P n (awaitFirst P fut w3)) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (it f : V) (r : Res),
    wfResume P E (.wfCaw it f) r w =
      match subResume P it r w with
      | (w1, .ok (.inl y)) => (w1, .ok (.yld y (.wfCaw it f)))
      | (w1, .ok (.inr _)) => wfResR P f w1
      | (w1, .error e) => (w1, .error e)) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (it : V) (n : Nat) (r : Res),
    wfResume P E (.wfAw it n) r w =
      wfAwR P n (match subResume P it r w with
        | (w1, .ok x) => (w1, .ok (it, x))
        | (w1, .error e) => (w1, .error e)))

theorem wfResR_eq (P : Ops) (f : V) (w : CW) : wfRes P f w = wfResR P f w := by
  simp only [wfRes, wfResR, capture, H.M.bind_run]
  rcases hm : P.meth f .result [] w with ⟨w1, e | v⟩
  · by_cases h : isCancelledIn w1 e = true <;>
      simp [hm, h, getW_run, H.M.bind_run, raisedTimeout, raiseTimeoutFrom, newExc_run, raise_run]
  · simp [hm, H.M.pure_run]

theorem wfAwR_eq (P : Ops) (E : Env) (n : Nat) (r : CW × Except V (V × Sum V V)) :
    wfAwAfter P E n r.2 r.1 = wfAwR P n r := by
  rcases r with ⟨w1, e | ⟨it, y | v⟩⟩
  · simp only [wfAwAfter, wfAwR, H.M.bind_run]
    rcases toAexit P n (some e) w1 with ⟨w2, e' | u⟩ <;> rfl
  · rfl
  · simp only [wfAwAfter, wfAwR, H.M.bind_run]
    rcases toAexit P n none w1 with ⟨w2, e' | u⟩ <;> rfl

theorem capture_bindR {α β : Type} (m : M α) (w : CW) (k : Except V α → CW → CW × Except V β) :
    bindR (capture m w) k = k (m w).2 (m w).1 := rfl

theorem awaitFirst_new (P : Ops) (f : CoFn) (hg : f.isGen = false) (w : CW) :
    awaitFirst P (.frame w.nframe false)
        { w with frames := upd w.frames w.nframe { fn := f }, nframe := w.nframe + 1 } =
      bindR (subResume P (.frame w.nframe false) (.send .none)
          { w with frames := upd w.frames w.nframe { fn := f }, nframe := w.nframe + 1 })
        fun s w' => (w', .ok (.frame w.nframe false, s)) := by
  simp [awaitFirst, getAwaitable, getFrame_run, FrSt.delegating, run_bind, H.M.bind_run, bindR, H.M.pure_run]
  rfl

theorem awaitFirst_caw (P : Ops) (a : V) (w : CW) :
    awaitFirst P (.frame w.nframe false)
        { w with frames := upd w.frames w.nframe { fn := .cancelAndWait a }, nframe := w.nframe + 1 } =
      bindR (subResume P (.frame w.nframe false) (.send .none)
          { w with frames := upd w.frames w.nframe { fn := .cancelAndWait a }, nframe := w.nframe + 1 })
        fun s w' => (w', .ok (.frame w.nframe false, s)) := awaitFirst_new P _ rfl w

theorem wfCaw_eq (P : Ops) (f g : V) (r : CW × Except V (Sum V V)) :
    wfCawAfter P f (bindR r fun s w' => (w', .ok (g, s))).2 (bindR r fun s w' => (w', .ok (g, s))).1 =
      match r with
      | (w6, .ok (.inl y)) => (w6, .ok (.yld y (.wfCaw g f)))
      | (w6, .ok (.inr _)) => wfResR P f w6
      | (w6, .error e) => (w6, .error e) := by
  rcases r with ⟨w6, e | y | v⟩
  · rfl
  · rfl
  · exact wfResR_eq P f w6

theorem waitForG6_proven : WaitForG6 := by
  refine ⟨fun P E w fut timeout => ?_, fun P E w it f r => ?_, fun P E w it n r => ?_⟩
  · simp only [wfStart, wfSmall]
    g6n
    simp only [capture_bindR, wfAwR_eq, newFrame_run, CoFn.isGen, bindR_ok]
    simp only [awaitFirst_caw, wfCaw_eq]
    repeat' split
    all_goals first | rfl | done
  · simp only [wfResume, wfCawAfter, awaitAgain, capture, H.M.bind_run]
    rcases h : subResume P it r w with ⟨w1, e | ⟨y | v⟩⟩
    · rfl
    · rfl
    · exact wfResR_eq P f w1
  · simp only [wfResume, capture_bind, awaitAgain, run_bind]
    rw [← wfAwR_eq P E n]
    rcases h : subResume P it r w with ⟨w1, e | x⟩ <;> simp [capture, H.M.bind_run, h, H.M.pure_run, bindR]

/-! ## Concrete runs, for the difftest's classes (`opsG6`) -/

@[simp] theorem opsG6_meth (k : Nat) : (opsG6 (k + 1)).meth = methG6 (opsG6 k) := rfl
@[simp] theorem opsG6_truth (k : Nat) : (opsG6 (k + 1)).truth = truthG4 := rfl
@[simp] theorem opsG6_getA (k : Nat) : (opsG6 (k + 1)).getA = getA5 := rfl

theorem methG6_af (P : Ops) (i : Nat) (m : Meth) (args : List V) (hm : m ≠ .plus ∧ m ≠ .le) :
    methG6 P (.afut i) m args = methG3 P (.afut i) m args := by
  funext w
  unfold methG6
  simp only [H.M.bind_run, getW_run]
  rcases m <;> simp_all <;> rcases args with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

theorem methG6_timer (P : Ops) (k : Nat) : methG6 P (.timer k) .cancel [] = timerCancel k := rfl

@[simp] theorem methG6_time (P : Ops) (l : Nat) (w : CW) :
    methG6 P (.loop l) .time [] w = (w, .ok (.flt w.clock)) := rfl

@[simp] theorem methG6_callAt (P : Ops) (l : Nat) (wh fn : V) (rest : List V) :
    methG6 P (.loop l) .callAt (wh :: fn :: rest) = loopCallAt l wh fn rest := rfl

theorem g6_cancelling (P : Ops) (w : CW) (t : Nat) (hg : (w.gf t).isGF = false) (ht : (w.tk t).isTask = true) :
    methG6 P (.afut t) .cancelling [] w = (w, .ok (.int (w.tk t).ncancel)) := by
  rw [methG6_af _ _ _ _ (by simp), methG3_plain _ _ _ _ _ hg (by simp)]
  simp [methT, ht, H.M.bind_run, getW_run, H.M.pure_run]

theorem g6_uncancel (P : Ops) (w : CW) (t : Nat) (hg : (w.gf t).isGF = false) (ht : (w.tk t).isTask = true) :
    methG6 P (.afut t) .uncancel [] w = taskUncancel t w := by
  rw [methG6_af _ _ _ _ (by simp), methG3_plain _ _ _ _ _ hg (by simp)]
  simp [methT, ht, H.M.bind_run, getW_run]

/-- **`wait_for(fut, timeout)` with `timeout <= 0` on a finished future** (`tasks.py:483-487`), on
the difftest's classes, for every `Env`, world and `int` `k ≤ 0` (so `0` too, not only negative
values), `fut` a plain `Future` (not a `Task`, not a `_GatheringFuture`; its
`_asyncio_future_blocking` a bool, never `None`) that is finished with a result (no exception):
`fut.result()` is returned at once (its `_log_traceback` cleared): no `Timeout` is made, no
`_cancel_and_wait` frame, no loop or task is looked at. -/
def WaitForC : Prop :=
  ∀ (m : Nat) (E : Env) (w : CW) (i : Nat) (k : Int), k ≤ 0 →
    (w.af i).st = .finished → (w.af i).exc = .none → (w.af i).blocking ≠ .none →
    (w.gf i).isGF = false → (w.tk i).isTask = false →
    wfStart (opsG6 (m + 3)) E (.afut i) (.int k) w =
      (w.setAF i { w.af i with logTb := false }, .ok (.ret (w.af i).result))

theorem waitForC_proven : WaitForC := by
  intro m E w i k hk hs he hb hg ht
  have hr := fun P => methG_result_fin P w i hg ht hs he
  simp only [wfStart, wfSmall, le0, ensureFuture, isfuture, clsHasBlocking, run_bind, run_ite, bindR_ok,
    H.M.pure_run, opsG6_getA, opsG6_meth, opsG6_truth]
  simp [getA5, getA0, getAF_run, hb, hk, truthG4_bool, bindR, H.M.bind_run, H.M.pure_run, getW_run,
    methG6_af, methG3_done, methG_done, hs, methG3_result, hr]

/-- `Task.uncancel()` (`taskUncancel`) on the world: the count less one, and `_must_cancel`
cleared when it reaches `0`. -/
def CW.uncancelled (w : CW) (t : Nat) : CW :=
  let k := (w.tk t).ncancel - 1
  w.setTK t { w.tk t with ncancel := k, mustCancel := (if k = 0 then false else (w.tk t).mustCancel) }

/-- **`Timeout.__aexit__` on the difftest's classes** (`timeouts.py:96-124`), for every world and
`Timeout` `n` whose task is a `Task` `t` (not a `_GatheringFuture`), its handler `None`, and its
`_cancelling` snapshot the `int` `c ≥ 0`:

1. `EXPIRING`, the task's count `c + 1` (only the timeout's own `cancel()` since `__aenter__`), and
   a `CancelledError` `e` (the `with`'s exception): the state becomes `EXPIRED`, `uncancel()` brings
   the count back to `c` (clearing `_must_cancel` at `0`), and a new `TimeoutError()` is raised whose
   `__cause__` and `__context__` are `e`;
2. `EXPIRING`, the count `c + 2` (another cancellation was requested meanwhile): the state becomes
   `EXPIRED`, the count `c + 1`, and `None` is returned (so `wait_for` re-raises the
   `CancelledError`: the outer cancellation is not swallowed);
3. `ENTERED` with no exception and a handler that is a scheduled, not cancelled `TimerHandle` `h`
   of loop `l`: the timer is cancelled (`_timer_cancelled_count` of `l` incremented), the handler
   becomes `None`, the state `EXITED`, and the task is not touched. -/
def AexitC : Prop :=
  (∀ (m : Nat) (w : CW) (n t j : Nat) (c : Int), 0 ≤ c →
    (w.tos n).st = .expiring → (w.tos n).handler = .none → (w.tos n).task = .afut t →
    (w.tos n).cancelling = some (.int c) →
    (w.tk t).isTask = true → (w.gf t).isGF = false → (w.tk t).ncancel = c + 1 → (w.ex j).cls = .cancelled →
    toAexit (opsG6 (m + 2)) n (some (.exc j)) w =
      raisedTimeout ((w.setTO n { w.tos n with st := .expired }).uncancelled t) (.exc j)) ∧
  (∀ (m : Nat) (w : CW) (n t j : Nat) (c : Int), 0 ≤ c →
    (w.tos n).st = .expiring → (w.tos n).handler = .none → (w.tos n).task = .afut t →
    (w.tos n).cancelling = some (.int c) →
    (w.tk t).isTask = true → (w.gf t).isGF = false → (w.tk t).ncancel = c + 2 → (w.ex j).cls = .cancelled →
    toAexit (opsG6 (m + 2)) n (some (.exc j)) w =
      ((w.setTO n { w.tos n with st := .expired }).uncancelled t, .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n k l : Nat),
    (w.tos n).st = .entered → (w.tos n).handler = .timer k →
    (w.timers k).cancelled = false → (w.timers k).sched = true → (w.timers k).loop = .loop l →
    toAexit (opsG6 (m + 2)) n none w =
      ((w.cancelTimer k l).setTO n { w.tos n with handler := .none, st := .exited }, .ok .none))

set_option maxRecDepth 100000 in
theorem aexitC_proven : AexitC := by
  refine ⟨fun m w n t j c hc hs hh hk hcl ht hg hn hj => ?_, fun m w n t j c hc hs hh hk hcl ht hg hn hj => ?_,
    fun m w n k l hs hh htc hts htl => ?_⟩
  · have hu : (c + 1 > 0) := by omega
    rw [aexitG6_proven]
    simp only [hs, hh, expR, CW.setTO, upd_same, ne_eq, not_true_eq_false, ↓reduceIte, bindR_ok, true_or,
      not_false_eq_true, opsG6_meth, hk, hcl]
    simp [g6_uncancel, hg, ht, taskUncancel, run_bind, bindR, H.M.bind_run, H.M.pure_run, hn, hu, leV, truthG4_bool, isCancelledIn,
      hj, raisedTimeout, CW.uncancelled, CW.setTK, CW.setTO, upd_same, upd_upd]
    by_cases hc0 : c = 0 <;> simp [hc0, run_ite, run_bind, bindR, H.M.bind_run, H.M.pure_run, modTK_run,
      getTK_run, CW.setTK, upd_same, upd_upd, leV, truthG4_bool, isCancelledIn, hj, hcl, CW.withExc]
  · have hu : (c + 2 > 0) := by omega
    have h1 : ¬ (c + 2 - 1 = 0) := by omega
    have h2 : ¬ (c + 2 - 1 ≤ c) := by omega
    rw [aexitG6_proven]
    simp only [hs, hh, expR, CW.setTO, upd_same, ne_eq, not_true_eq_false, ↓reduceIte, bindR_ok, true_or,
      not_false_eq_true, opsG6_meth, hk, hcl]
    simp [g6_uncancel, hg, ht, taskUncancel, run_bind, bindR, H.M.bind_run, H.M.pure_run, hn, hu, h1, h2, leV,
      truthG4_bool, run_ite, modTK_run, getTK_run, CW.uncancelled, CW.setTK, CW.setTO, upd_same, upd_upd, hcl]
  · have hne : TOSt.entered ≠ TOSt.expiring := by decide
    rw [aexitG6_proven]
    simp only [hs, hh, CW.setTO, upd_same, ne_eq, true_or, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      reduceCtorEq, opsG6_meth, methG6_timer]
    simp [timerCancel, htc, hts, htl, run_bind, bindR, H.M.bind_run, H.M.pure_run, getW_run, modW_run, modLp,
      getLp, CW.cancelTimer, CW.setTO, upd_same, upd_upd, hs]

theorem g6_newCtx_run (w : CW) : newCtx w = ({ w with nctx := w.nctx + 1 }, .ok (.ctx w.nctx)) := rfl

theorem g6_loopCallAt (l : Nat) (x : F64) (fn : V) (args : List V) (w : CW) (hc : (w.lp l).closed = false) :
    loopCallAt l (.flt x) fn args w =
      ({ w with nctx := w.nctx + 1,
                timers := upd w.timers w.ntimer { when := .flt x, fn := fn, args := some args, ctx := .ctx w.nctx,
                                                  loop := .loop l, sched := true },
                ntimer := w.ntimer + 1 }, .ok (.timer w.ntimer)) := by
  unfold loopCallAt
  simp only [reduceCtorEq, ↓reduceIte, H.M.bind_run, getLp, hc, Bool.false_eq_true]
  rfl

@[simp] theorem methG6_callSoon1 (P : Ops) (l : Nat) (cb : V) :
    methG6 P (.loop l) .callSoon [cb] = loopCallSoon l false cb [] .none := rfl

/-- **`Timeout._on_timeout` on the difftest's classes** (`timeouts.py:126-131`), for every world and
`Timeout` `n`:

1. `ENTERED`, its task a `Task` `t` that is already done: `task.cancel()` clears the task's
   `_log_traceback` and returns `False` (no cancellation is requested: the count is unchanged), the
   state becomes `EXPIRING` and the handler `None`;
2. any other state: `AssertionError()`, nothing changed (the task is not cancelled). -/
def OnTimeoutC : Prop :=
  (∀ (m : Nat) (w : CW) (n t : Nat),
    (w.tos n).st = .entered → (w.tos n).task = .afut t → (w.tk t).isTask = true → (w.gf t).isGF = false →
    (w.af t).st ≠ .pending →
    toOnTimeout (opsG6 (m + 2)) n w =
      ((w.setAF t { w.af t with logTb := false }).setTO n { w.tos n with st := .expiring, handler := .none },
        .ok .none)) ∧
  (∀ (P : Ops) (w : CW) (n : Nat), (w.tos n).st ≠ .entered → toOnTimeout P n w = raisedNew w .assertion [])

theorem onTimeoutC_proven : OnTimeoutC := by
  refine ⟨fun m w n t hs hk ht hg hd => ?_, fun P w n hs => ?_⟩
  · rw [onTimeoutG6_proven]
    have hc : methG6 (opsG6 (m + 1)) (.afut t) .cancel [] w = taskCancel (opsG6 (m + 1)) t .none w := by
      rw [methG6_af _ _ _ _ (by simp), methG3_plain _ _ _ _ _ hg (by simp)]
      simp [methT, ht, H.M.bind_run, getW_run]
    simp only [hs, hk, ne_eq, not_true_eq_false, ↓reduceIte, opsG6_meth, hc]
    simp [taskCancel, run_bind, bindR, H.M.bind_run, H.M.pure_run, modAF_run, opsG6_meth, opsG6_truth,
        methG6_af, methG3_done, methG_done, CW.setAF, hd, truthG4_bool, CW.setTO, upd_same, upd_upd, hk]
  · rw [onTimeoutG6_proven]
    simp [hs]

/-- **`Timeout.__aenter__` on the difftest's classes** (`timeouts.py:84-94` with `reschedule`,
`:49-70`), with the `_asyncio` helpers' `current_task()` giving a `Task` `t` (`envC`), for every
world whose running loop is `l` (open) and `Timeout` `n` that is `CREATED` with no handler and
`_when` the `float` `x`:

1. `x` later than `loop.time()` (`not x <= clock`): the state becomes `ENTERED`, `_task = t`,
   `_cancelling` the task's count at entry, and the handler a new `TimerHandle` (a new context) for
   `x` calling `self._on_timeout` with no arguments, scheduled on `l`; `self` is returned;
2. `x <= loop.time()`: the same, but `loop.call_soon(self._on_timeout)` puts a handle with no
   arguments and no context on `l`'s ready queue, and the handler is that call's result (`None` for
   the difftest's loop); no timer is made. -/
def AenterC : Prop :=
  (∀ (m : Nat) (w : CW) (n t l : Nat) (x : F64),
    (w.tos n).st = .created → (w.tos n).handler = .none → (w.tos n).when = .flt x →
    (w.tk t).isTask = true → (w.gf t).isGF = false → w.running = .loop l → (w.lp l).closed = false →
    x.le w.clock = false →
    toAenter (opsG6 (m + 2)) (envC (.afut t)) n w =
      ({ (w.setTO n { w.tos n with st := .entered, task := .afut t, cancelling := some (.int (w.tk t).ncancel),
                                    handler := .timer w.ntimer }) with
          nctx := w.nctx + 1,
          timers := upd w.timers w.ntimer { when := .flt x, fn := .bound (.tmo n) .onTimeout, args := some [],
                                            ctx := .ctx w.nctx, loop := .loop l, sched := true },
          ntimer := w.ntimer + 1 }, .ok (.tmo n))) ∧
  (∀ (m : Nat) (w : CW) (n t l : Nat) (x : F64),
    (w.tos n).st = .created → (w.tos n).handler = .none → (w.tos n).when = .flt x →
    (w.tk t).isTask = true → (w.gf t).isGF = false → w.running = .loop l → (w.lp l).closed = false →
    x.le w.clock = true →
    toAenter (opsG6 (m + 2)) (envC (.afut t)) n w =
      ({ (w.setTO n { w.tos n with st := .entered, task := .afut t, cancelling := some (.int (w.tk t).ncancel),
                                    handler := .none }) with
          lp := upd w.lp l { w.lp l with ready := (w.lp l).ready ++
            [{ fn := .bound (.tmo n) .onTimeout, args := [], ctx := .none, ts := false }] } }, .ok (.tmo n)))

theorem aenterC_proven : AenterC := by
  refine ⟨fun m w n t l x hs hh hw ht hg hr hc hx => ?_, fun m w n t l x hs hh hw ht hg hr hc hx => ?_⟩
  · have hA := aenterG6_proven; unfold AenterG6 at hA
    have hR := reschedG6_proven; unfold ReschedG6 at hR
    simp [hA, hR, hs, hh, hw, hr, hc, hx, envC, CW.setTO, upd_same, upd_upd, bindR, H.M.pure_run, opsG6_meth,
      opsG6_truth, g6_cancelling, ht, hg, leV, truthG4_bool, g6_loopCallAt, H.M.bind_run,
      getW_run]
  · have hA := aenterG6_proven; unfold AenterG6 at hA
    have hR := reschedG6_proven; unfold ReschedG6 at hR
    simp [hA, hR, hs, hh, hw, hr, hc, hx, envC, CW.setTO, upd_same, upd_upd, bindR, H.M.pure_run, opsG6_meth,
      opsG6_truth, g6_cancelling, ht, hg, leV, truthG4_bool, loopCallSoon, getLp, modLp, H.M.bind_run,
      getW_run]

/-- Row `wait_for` (`tasks.py:449-495`): the whole body for every `Ops` and `Env` (`WaitForG6`)
with the `Timeout` methods its `async with` runs (`TONewG6`, `ReschedG6`, `AenterG6`,
`OnTimeoutG6`, `InsertTEG6`, `AexitG6`), and the cases on the difftest's classes (`WaitForC`,
`AexitC`, `OnTimeoutC`, `AenterC`). -/
def WaitForRowG6 : Prop :=
  WaitForG6 ∧ TONewG6 ∧ ReschedG6 ∧ AenterG6 ∧ OnTimeoutG6 ∧ InsertTEG6 ∧ AexitG6 ∧
  WaitForC ∧ AexitC ∧ OnTimeoutC ∧ AenterC

theorem waitForRowG6_proven : WaitForRowG6 :=
  ⟨waitForG6_proven, toNewG6_proven, reschedG6_proven, aenterG6_proven, onTimeoutG6_proven,
   insertTEG6_proven, aexitG6_proven, waitForC_proven, aexitC_proven, onTimeoutC_proven, aenterC_proven⟩

end PyLean.AsyncioFut.H
