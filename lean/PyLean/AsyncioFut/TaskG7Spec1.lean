import PyLean.AsyncioFut.TaskG6Spec1
import PyLean.AsyncioFut.TaskG7Diff

/-!
# `tasks.py` group 7: `run_coroutine_threadsafe`, `create_eager_task_factory`, whole bodies

For every `Ops` (every loop, future and callable class, raising or re-entrant user code): the exact
sequence of calls of `run_coroutine_threadsafe` and of its closure `callback`, with every cell read
in the world of its use and every failure path; `create_eager_task_factory` and its closure
`factory`, with its argument binding. Then, for the difftest's classes (`opsG7`) and
`concurrent.futures.Future`, results and new worlds in primitive terms for the cases that tell the
bodies from plausible wrong ones.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

@[simp] theorem getRCl_run (n : Nat) (w : CW) : getRCl n w = (w, .ok (w.rcl n)) := rfl
@[simp] theorem newRCl_run (c : RCl) (w : CW) :
    newRCl c w = ({ w with rcl := upd w.rcl w.nrcl c, nrcl := w.nrcl + 1 }, .ok w.nrcl) := rfl
@[simp] theorem getECl_run (n : Nat) (w : CW) : getECl n w = (w, .ok (w.ecl n)) := rfl
@[simp] theorem newECl_run (c : V) (w : CW) :
    newECl c w = ({ w with ecl := upd w.ecl w.necl c, necl := w.necl + 1 }, .ok w.necl) := rfl
@[simp] theorem newCFut_run (w : CW) :
    newCFut w = ({ w with cf := upd w.cf w.ncf {}, ncf := w.ncf + 1 }, .ok (.cfut w.ncf)) := rfl

/-! ## `run_coroutine_threadsafe` -/

/-- **`run_coroutine_threadsafe(coro, loop)`** (`tasks.py:1019-1039`), whole body, for every `Ops`,
world and arguments: an object that `coroutines.iscoroutine` rejects raises
`TypeError('A coroutine object is required')` before anything else (no future, no closure, no
call); otherwise a new `concurrent.futures.Future` `cf` (state `PENDING`, no result, exception or
callbacks), a new closure `callback` (`V.rctsCb n`, `n` the next cell record) whose cells hold
`coro`, `loop`, `cf`, then `loop.call_soon_threadsafe(callback)` (its exception propagates, the
future and closure left allocated), and the cell `future` as that call left it is returned. -/
def RctsG7 : Prop :=
  ∀ (P : Ops) (w : CW) (coro loop : V),
    rcts P coro loop w =
      if isCoroutine coro = false then raisedNew w .typeE [.str "A coroutine object is required"] else
      let n := w.nrcl
      let w1 : CW := { w with cf := upd w.cf w.ncf {}, ncf := w.ncf + 1,
                              rcl := upd w.rcl n { coro := coro, loop := loop, future := .cfut w.ncf },
                              nrcl := n + 1 }
      bindR (P.meth loop .callSoonThreadsafe [.rctsCb n] w1) fun _ w2 => (w2, .ok (w2.rcl n).future)

theorem rctsG7_proven : RctsG7 := by
  intro P w coro loop
  simp only [rcts]
  cases h : isCoroutine coro
  · simp [h, raisedNew, raiseNew_run, run_ite]
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind, newCFut_run, bindR_ok,
      newRCl_run, getRCl_run, upd_same, H.M.pure_run]
    rfl

/-- The `except` part of `callback` (`tasks.py:1031-1035`) for the exception `e`, from world `w`. -/
def rctsExcR (P : Ops) (n : Nat) (e : V) (w : CW) : CW × Except V V :=
  if passesThrough w e then (w, .error e) else
  bindR (P.meth (w.rcl n).future .setRunningOrNotifyCancel [] w) fun r w2 =>
  bindR (P.truth r w2) fun b w3 =>
  if b then bindR (P.meth (w3.rcl n).future .setException [e] w3) fun _ w4 => (w4, .error e)
  else (w3, .error e)

/-- **`callback()`** (`tasks.py:1027-1035`) of `run_coroutine_threadsafe` call `n`, whole body, for
every `Ops` and world: `ensure_future(coro, loop=loop)` (the `ensure_future` of `TaskG2Model.lean`)
with the cells `coro` and `loop` as they are now, then `futures._chain_future(task, future)` (the
`_chain_future` of `HModel.lean`) with the cell `future` read after `ensure_future` returned; when
both succeed, `None`. An exception `e` of either (`rctsExcR`): a `SystemExit` or
`KeyboardInterrupt` propagates at once; any other `e`: `future.set_running_or_notify_cancel()` (the
cell read now) and its truth; true: `future.set_exception(e)` (the cell read again); then `e`
itself is re-raised. An exception of `set_running_or_notify_cancel`, of its truth or of
`set_exception` propagates instead of `e`. -/
def RctsCbG7 : Prop :=
  ∀ (P : Ops) (w : CW) (n : Nat),
    rctsCallback P n w =
      match bindR (ensureFuture P (w.rcl n).coro (w.rcl n).loop w) fun t w1 =>
              chainFuture P t (w1.rcl n).future w1 with
      | (w1, .ok _) => (w1, .ok .none)
      | (w1, .error e) => rctsExcR P n e w1

theorem rctsCbG7_proven : RctsCbG7 := by
  intro P w n
  have hm : (do
      let c ← getRCl n
      let t ← ensureFuture P c.coro c.loop
      chainFuture P t (← getRCl n).future : M V) w =
      bindR (ensureFuture P (w.rcl n).coro (w.rcl n).loop w) fun t w1 => chainFuture P t (w1.rcl n).future w1 := by
    simp only [run_bind, getRCl_run, bindR_ok]
  unfold rctsCallback
  rw [capture_bind, hm]
  rcases bindR (ensureFuture P (w.rcl n).coro (w.rcl n).loop w)
      (fun t w1 => chainFuture P t (w1.rcl n).future w1) with ⟨w1, e | v⟩
  · simp only [rctsExcR, run_bind, getW_run, bindR_ok]
    by_cases hp : passesThrough w1 e = true
    · simp [hp, raise_run]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, run_bind, getRCl_run, bindR_ok]
      rcases P.meth (w1.rcl n).future .setRunningOrNotifyCancel [] w1 with ⟨w2, x | r⟩
      · rfl
      · simp only [bindR]
        rcases P.truth r w2 with ⟨w3, x | b⟩
        · rfl
        · cases b
          · simp [H.M.pure_run, raise_run]
          · simp only [↓reduceIte, run_bind, getRCl_run, bindR_ok]
            rcases P.meth (w3.rcl n).future .setException [e] w3 with ⟨w4, x | u⟩ <;> rfl
  · rfl

/-! ## `create_eager_task_factory` -/

/-- **`create_eager_task_factory(custom_task_constructor)`** (`tasks.py:1042-1066`) and **`factory`**
(`:1062-1064`), whole bodies, for every `Ops` and world: the outer call makes a new closure
`V.eagerFac n` (`n` the next cell record) whose cell holds the constructor, runs nothing else, and
returns it; a call of closure `n` with positional arguments `pos` and keyword arguments `kws` first
binds them (`facBind`: its `TypeError`s propagate, nothing else is changed), then calls the cell
`custom_task_constructor` as it is now with `coro` positionally and the keywords `loop`,
`eager_start`, then the `**kwargs` entries in order (`Meth.callKw`), and returns that call's result
(its exception propagates). -/
def EagerG7 : Prop :=
  (∀ (w : CW) (ctor : V),
    eagerNew ctor w = ({ w with ecl := upd w.ecl w.necl ctor, necl := w.necl + 1 }, .ok (.eagerFac w.necl))) ∧
  (∀ (P : Ops) (w : CW) (n : Nat) (pos : List V) (kws : List (String × V)),
    eagerCall P n pos kws w =
      bindR (facBind pos kws w) fun b w1 =>
      P.meth (w1.ecl n) (.callKw ("loop" :: "eager_start" :: b.2.2.2.map Prod.fst))
        (b.2.1 :: b.1 :: b.2.2.1 :: b.2.2.2.map Prod.snd) w1)

theorem eagerG7_proven : EagerG7 := by
  refine ⟨fun w ctor => rfl, fun P w n pos kws => ?_⟩
  simp only [eagerCall, run_bind, getECl_run, bindR_ok]

/-- `facBind`'s exception: `TypeError(msg)`, nothing else changed. -/
def facErr (w : CW) (msg : String) : CW × Except V (V × V × V × List (String × V)) :=
  raisedNew w .typeE [.str msg]

/-- **`factory`'s argument binding** (`initialize_locals`, `Python/ceval.c:1738-1966`) on the cases
that tell it apart, for every world and values: two positional arguments bind `loop` and `coro`
and `eager_start` defaults to `True`; keywords other than the parameters go to `**kwargs` in order
and `eager_start=` binds it; `coro=` with one positional argument binds `coro`; a keyword naming a
parameter already bound raises `got multiple values for argument` (the keyword pass runs before the
count of positional arguments, so it wins over a surplus); three positional arguments raise
`takes 2 positional arguments but 3 were given`, or `but 3 positional arguments (and 1
keyword-only argument) were given` when `eager_start` was passed; none, only `coro=`, or only
`loop`, raise the `missing … required positional argument(s)` messages. -/
def FacBindC : Prop :=
  (∀ (w : CW) (l c : V), facBind [l, c] [] w = (w, .ok (l, c, .bool true, []))) ∧
  (∀ (w : CW) (l c e x y : V),
    facBind [l, c] [("name", x), ("eager_start", e), ("context", y)] w =
      (w, .ok (l, c, e, [("name", x), ("context", y)]))) ∧
  (∀ (w : CW) (l c : V), facBind [l] [("coro", c)] w = (w, .ok (l, c, .bool true, []))) ∧
  (∀ (w : CW) (l c x : V), facBind [l, c] [("loop", x)] w =
    facErr w "create_eager_task_factory.<locals>.factory() got multiple values for argument 'loop'") ∧
  (∀ (w : CW) (a b c x : V), facBind [a, b, c] [("coro", x)] w =
    facErr w "create_eager_task_factory.<locals>.factory() got multiple values for argument 'coro'") ∧
  (∀ (w : CW) (a b c : V), facBind [a, b, c] [] w =
    facErr w "create_eager_task_factory.<locals>.factory() takes 2 positional arguments but 3 were given") ∧
  (∀ (w : CW) (a b c e : V), facBind [a, b, c] [("eager_start", e)] w =
    facErr w ("create_eager_task_factory.<locals>.factory() takes 2 positional arguments but 3 positional " ++
      "arguments (and 1 keyword-only argument) were given")) ∧
  (∀ (w : CW), facBind [] [] w =
    facErr w "create_eager_task_factory.<locals>.factory() missing 2 required positional arguments: 'loop' and 'coro'") ∧
  (∀ (w : CW) (c : V), facBind [] [("coro", c)] w =
    facErr w "create_eager_task_factory.<locals>.factory() missing 1 required positional argument: 'loop'") ∧
  (∀ (w : CW) (l : V), facBind [l] [] w =
    facErr w "create_eager_task_factory.<locals>.factory() missing 1 required positional argument: 'coro'")

set_option maxRecDepth 20000 in
theorem facBindC_proven : FacBindC := by
  have h3 : toString (3 : Nat) = "3" := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first
    | rfl
    | (simp only [facBind, facKws, facKw, facErr, facQual, H.M.bind_run, H.M.pure_run, List.length_cons,
         List.length_nil]
       simp only [h3]
       rfl)

/-! ## Concrete runs, for the difftest's classes (`opsG7`) -/

@[simp] theorem opsG7_meth (k : Nat) : (opsG7 (k + 1)).meth = methG7 (opsG7 k) := rfl
@[simp] theorem opsG7_truth (k : Nat) : (opsG7 (k + 1)).truth = truthG4 := rfl
@[simp] theorem opsG7_callF (k : Nat) : (opsG7 (k + 1)).callF = callG7 (opsG7 k) := rfl

theorem methG7_cfsr (P : Ops) (j : Nat) :
    methG7 P (.cfut j) .setRunningOrNotifyCancel [] = cfSetRunning j := rfl
theorem methG7_cfse (P : Ops) (j : Nat) (v : V) : methG7 P (.cfut j) .setException [v] = cfSet P j false v := rfl
theorem methG7_lcst (P : Ops) (l : Nat) (cb : V) :
    methG7 P (.loop l) .callSoonThreadsafe [cb] =
      (do if (← getLp l).noCst then attrErr (.loop l) "call_soon_threadsafe"
          else loopCallSoon l true cb [] .none) := rfl

/-- **`run_coroutine_threadsafe` on the difftest's classes** (`tasks.py:1019-1039`), for every world,
`Co(k)` coroutine and open loop `l` of a class with `call_soon_threadsafe` (`HLoop`): the result is
a new `concurrent.futures.Future` (`PENDING`), and `l`'s ready queue gets one handle running the new
closure `callback` (cells `Co(k)`, `l`, that future) with no arguments and no context; nothing else
changes (in particular `Co(k)` is not run and no task is made yet). -/
def RctsC : Prop :=
  ∀ (m : Nat) (w : CW) (k l : Nat), (w.lp l).closed = false → (w.lp l).noCst = false →
    rcts (opsG7 (m + 1)) (.coro k) (.loop l) w =
      ({ w with cf := upd w.cf w.ncf {}, ncf := w.ncf + 1,
                rcl := upd w.rcl w.nrcl { coro := .coro k, loop := .loop l, future := .cfut w.ncf },
                nrcl := w.nrcl + 1,
                lp := upd w.lp l { w.lp l with ready := (w.lp l).ready ++
                  [{ fn := .rctsCb w.nrcl, args := [], ctx := .none, ts := true }] } },
       .ok (.cfut w.ncf))

theorem rctsC_proven : RctsC := by
  intro m w k l hc hn
  rw [rctsG7_proven]
  simp only [isCoroutine, Bool.true_eq_false, ↓reduceIte, opsG7_meth, methG7_lcst]
  simp [H.M.bind_run, getLp, modLp, loopCallSoon, hc, hn, bindR, H.M.pure_run, upd_same]

/-- **`callback`'s failure path on `concurrent.futures.Future`** (`tasks.py:1031-1035` with
`_base.py:495-564`), for every world in which `ensure_future(coro, loop=loop)` raised `e` (an
exception object that is not `SystemExit`/`KeyboardInterrupt`), the cell `future` being
`concurrent.futures.Future` `j`:

1. `PENDING` with no done callbacks: it becomes `RUNNING` then `FINISHED` with exception `e`, and `e`
   itself is re-raised;
2. `CANCELLED`: it becomes `CANCELLED_AND_NOTIFIED`, no exception is set, and `e` is re-raised;
3. `FINISHED` (its result set by someone else): `set_running_or_notify_cancel` logs a critical
   message and raises `RuntimeError('Future in unexpected state')`, which propagates instead of
   `e`; the future is unchanged;
4. for every `Ops`, a `SystemExit` `e`: re-raised at once, nothing else done. -/
def RctsCbC : Prop :=
  (∀ (m : Nat) (w w1 : CW) (n j : Nat) (e : V),
    ensureFuture (opsG7 (m + 1)) (w.rcl n).coro (w.rcl n).loop w = (w1, .error e) →
    passesThrough w1 e = false → (w1.rcl n).future = .cfut j → (w1.cf j).st = .pending → (w1.cf j).cbs = [] →
    rctsCallback (opsG7 (m + 1)) n w =
      ({ w1 with cf := upd w1.cf j { w1.cf j with st := .finished, exc := e } }, .error e)) ∧
  (∀ (m : Nat) (w w1 : CW) (n j : Nat) (e : V),
    ensureFuture (opsG7 (m + 1)) (w.rcl n).coro (w.rcl n).loop w = (w1, .error e) →
    passesThrough w1 e = false → (w1.rcl n).future = .cfut j → (w1.cf j).st = .cancelled →
    rctsCallback (opsG7 (m + 1)) n w = ({ w1 with cf := upd w1.cf j { w1.cf j with st := .notified } }, .error e)) ∧
  (∀ (m : Nat) (w w1 : CW) (n j : Nat) (e : V),
    ensureFuture (opsG7 (m + 1)) (w.rcl n).coro (w.rcl n).loop w = (w1, .error e) →
    passesThrough w1 e = false → (w1.rcl n).future = .cfut j → (w1.cf j).st = .finished →
    rctsCallback (opsG7 (m + 1)) n w =
      raisedNew { w1 with logged := w1.logged + 1 } .runtime [.str "Future in unexpected state"]) ∧
  (∀ (P : Ops) (w w1 : CW) (n x : Nat),
    ensureFuture P (w.rcl n).coro (w.rcl n).loop w = (w1, .error (.exc x)) → (w1.ex x).cls = .systemExit →
    rctsCallback P n w = (w1, .error (.exc x)))

theorem rctsCbC_proven : RctsCbC := by
  refine ⟨fun m w w1 n j e he hp hf hs hc => ?_, fun m w w1 n j e he hp hf hs => ?_,
    fun m w w1 n j e he hp hf hs => ?_, fun P w w1 n x he hx => ?_⟩
  · rw [rctsCbG7_proven]
    simp only [he, bindR, rctsExcR, hp, hf, Bool.false_eq_true, ↓reduceIte, opsG7_meth, opsG7_truth]
    simp [hf, methG7_cfsr, methG7_cfse, cfSetRunning, getCF, modCF, hs, H.M.bind_run, H.M.pure_run,
      truthG4_bool, cfSet, cfInvoke, cfInvokeLoop, upd_same, upd_upd, hc, bind, pure]
  · rw [rctsCbG7_proven]
    simp only [he, bindR, rctsExcR, hp, hf, Bool.false_eq_true, ↓reduceIte, opsG7_meth, opsG7_truth]
    simp [hf, methG7_cfsr, methG7_cfse, cfSetRunning, getCF, modCF, hs, H.M.bind_run, H.M.pure_run,
      truthG4_bool, upd_same, upd_upd]
  · rw [rctsCbG7_proven]
    simp only [he, bindR, rctsExcR, hp, hf, Bool.false_eq_true, ↓reduceIte, opsG7_meth]
    simp [hf, methG7_cfsr, methG7_cfse, cfSetRunning, getCF, modCF, hs, H.M.bind_run, H.M.pure_run,
      raisedNew, CW.withExc]
  · rw [rctsCbG7_proven]
    simp [he, bindR, rctsExcR, passesThrough, hx]

/-- **`factory` on the difftest's constructor** (`tasks.py:1062-1064`), for every world, closure `n`
whose cell is `CB(k)` (not a raiser), and values: `factory(loop, coro)` calls `CB(k)(coro,
loop=loop, eager_start=True)`, and `factory(loop, coro, name=x, eager_start=e)` calls `CB(k)(coro,
loop=loop, eager_start=e, name=x)` (the keyword order of the source's call, not of the arguments):
each result is the new list of the positional arguments, the keyword names, then their values. -/
def EagerC : Prop :=
  (∀ (m : Nat) (w : CW) (n k : Nat) (l c : V), w.ecl n = .ucb k → w.raisers.lookup k = none →
    eagerCall (opsG7 (m + 1)) n [l, c] [] w =
      ({ w with lists := upd w.lists w.nlists [c, .str "loop", .str "eager_start", l, .bool true],
                nlists := w.nlists + 1 }, .ok (.lst w.nlists))) ∧
  (∀ (m : Nat) (w : CW) (n k : Nat) (l c x e : V), w.ecl n = .ucb k → w.raisers.lookup k = none →
    eagerCall (opsG7 (m + 1)) n [l, c] [("name", x), ("eager_start", e)] w =
      ({ w with lists := upd w.lists w.nlists [c, .str "loop", .str "eager_start", .str "name", l, e, x],
                nlists := w.nlists + 1 }, .ok (.lst w.nlists)))

theorem eagerC_proven : EagerC := by
  refine ⟨fun m w n k l c he hr => ?_, fun m w n k l c x e he hr => ?_⟩
  · rw [eagerG7_proven.2]
    simp [facBind, facKws, run_bind, bindR, H.M.pure_run, opsG7_meth, methG7, he, hr, kwSplit, H.M.bind_run,
      getW_run, newLst]
  · rw [eagerG7_proven.2]
    simp [facBind, facKws, facKw, kwSet, run_bind, bindR, H.M.pure_run, opsG7_meth, methG7, he, hr, kwSplit,
      H.M.bind_run, getW_run, newLst]

/-- Row `run_coroutine_threadsafe` (`tasks.py:1019-1039`): the whole body and its closure for every
`Ops` (`RctsG7`, `RctsCbG7`), and the cases on the difftest's classes and
`concurrent.futures.Future` (`RctsC`, `RctsCbC`). -/
def RctsRowG7 : Prop := RctsG7 ∧ RctsCbG7 ∧ RctsC ∧ RctsCbC

theorem rctsRowG7_proven : RctsRowG7 := ⟨rctsG7_proven, rctsCbG7_proven, rctsC_proven, rctsCbC_proven⟩

/-- Row `create_eager_task_factory` (`tasks.py:1042-1066`): the outer function and the closure for
every `Ops` (`EagerG7`), the argument binding's cases (`FacBindC`), and the dispatch on the
difftest's constructor (`EagerC`). -/
def EagerRowG7 : Prop := EagerG7 ∧ FacBindC ∧ EagerC

theorem eagerRowG7_proven : EagerRowG7 := ⟨eagerG7_proven, facBindC_proven, eagerC_proven⟩

end PyLean.AsyncioFut.H
