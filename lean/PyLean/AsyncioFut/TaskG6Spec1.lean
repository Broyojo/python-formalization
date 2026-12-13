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

end PyLean.AsyncioFut.H
