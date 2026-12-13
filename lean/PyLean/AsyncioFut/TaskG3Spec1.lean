import PyLean.AsyncioFut.TaskG2Spec1
import PyLean.AsyncioFut.TaskG3Diff
import PyLean.Binary64.Lemmas

/-!
# `tasks.py` group 3, coroutines: whole bodies

`__sleep0`, `sleep` and `_cancel_and_wait` (`TaskG3Model.lean`). For each body, for every `Ops`
(every loop, future, handle and iterator class, raising or re-entrant user code) and every `Env`
(the C or Python module helpers): the exact sequence of calls from the first line to the first
suspension, and from each suspension point to the next, with how every outcome is used, the
`finally` on every path. Then, for the difftest's classes (`opsG3`), driven through the coroutine
object protocol (`frameResume`), results and new worlds in primitive terms for the cases that tell
the body from plausible wrong ones.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

open PyLean.Binary64

@[simp] theorem getFrame_run (n : Nat) (w : CW) : getFrame n w = (w, .ok (w.frames n)) := rfl
@[simp] theorem setFrSt_run (n : Nat) (s : FrSt) (w : CW) :
    setFrSt n s w = ({ w with frames := upd w.frames n { w.frames n with st := s } }, .ok ()) := rfl
@[simp] theorem newFrame_run (f : CoFn) (w : CW) :
    newFrame f w = ({ w with frames := upd w.frames w.nframe { fn := f }, nframe := w.nframe + 1 },
      .ok (.frame w.nframe f.isGen)) := rfl
@[simp] theorem newPartial_run (x : V) (w : CW) :
    newPartial x w = ({ w with npart := w.npart + 1 }, .ok (.partialRW x w.npart)) := rfl
@[simp] theorem getRunningLoop_run (w : CW) :
    getRunningLoop w = if w.running = .none then raisedNew w .runtime [.str "no running event loop"]
      else (w, .ok w.running) := by
  unfold getRunningLoop; by_cases h : w.running = .none <;> simp [h, getW_run, H.M.bind_run, raisedNew]

/-! ## The `await` step -/

/-- **`await`'s resumption of its iterator** (`subResume`). For every `Ops`, world, iterator and
resumption: `it.send(v)` (for `send(v)`) or `it.throw(e)` (for `throw(e)`); a value it returns is
yielded (`inl`); a `StopIteration` it raises ends the `await` with the exception's value (`inr`,
`StopIteration.value`, its first argument or `None`); any other exception propagates. -/
def SubResumeG3 : Prop :=
  ∀ (P : Ops) (w : CW) (it : V) (r : Res),
    subResume P it r w =
      match (match r with | .send v => P.meth it .send [v] | .throw e => P.meth it .throw [e]) w with
      | (w1, .ok y) => (w1, .ok (.inl y))
      | (w1, .error e) =>
        if excCls w1 e = some .stopIteration then (w1, .ok (.inr (stopValue w1 e))) else (w1, .error e)

theorem subResumeG3_proven : SubResumeG3 := by
  intro P w it r
  cases r with
  | send v =>
    unfold subResume
    simp only [capture_bind]
    rcases h : P.meth it .send [v] w with ⟨w1, e | y⟩
    · simp only [h, H.M.bind_run, getW_run]; split <;> rfl
    · rfl
  | throw x =>
    unfold subResume
    simp only [capture_bind]
    rcases h : P.meth it .throw [x] w with ⟨w1, e | y⟩
    · simp only [h, H.M.bind_run, getW_run]; split <;> rfl
    · rfl

/-- `awaitFirst` on an object that is not a modelled frame: `type(x).__await__(x)`, then the
first resumption of the iterator it returned. -/
theorem awaitFirst_obj (P : Ops) (w : CW) (x : V) (hx : ∀ n g, x ≠ .frame n g) :
    awaitFirst P x w = bindR (P.meth x .await_ [] w) fun it w1 =>
      bindR (subResume P it (.send .none) w1) fun s w2 => (w2, .ok (it, s)) := by
  cases x <;> simp_all [awaitFirst, getAwaitable, run_bind, bindR, H.M.bind_run]
  all_goals (rcases P.meth _ .await_ [] w with ⟨w1, e | it⟩ <;> simp [bindR] <;>
    rcases subResume P it (.send .none) w1 with ⟨w2, e | s⟩ <;> rfl)

/-! ## `__sleep0` -/

/-- **`__sleep0()`** (`tasks.py:698-707`, a generator: `@types.coroutine` on a function whose body
is a bare `yield`), driven through the generator protocol, for every `Ops`, `Env` and world, frame
`n` holding `__sleep0`:

1. not started, `send(None)`: yields `None` and is suspended at the `yield`; nothing else changes;
2. not started, `send(v)` for `v` not `None`: `TypeError("can't send non-None value to a just-started
   generator")`, the frame stays not started;
3. at the `yield`, `send(v)` (any `v`): the body ends; `StopIteration()` (no arguments, a fresh
   object) is raised and the frame is finished;
4. at the `yield`, `throw(e)` for an exception `e` that is not a `StopIteration`: `e` itself is
   raised (a `CancelledError` from a task's cancellation included) and the frame is finished;
5. at the `yield`, `throw(e)` for a `StopIteration` `e`: `RuntimeError('generator raised
   StopIteration')` with `__cause__` `e` (PEP 479);
6. at the `yield`, `throw(o)` for a non-exception `o`: `TypeError('exceptions must be classes or
   instances deriving from BaseException, not <type>')`, the frame still at the `yield`. -/
def Sleep0G3 : Prop :=
  (∀ (P : Ops) (E : Env) (w : CW) (n : Nat), w.frames n = { fn := .sleep0, st := .fresh } →
    frameResume P E n (.send .none) w =
      ({ w with frames := upd w.frames n { fn := .sleep0, st := .s0Yield } }, .ok .none)) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (v : V), w.frames n = { fn := .sleep0, st := .fresh } →
    v ≠ .none →
    frameResume P E n (.send v) w =
      raisedNew w .typeE [.str "can't send non-None value to a just-started generator"]) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (v : V), w.frames n = { fn := .sleep0, st := .s0Yield } →
    frameResume P E n (.send v) w =
      raisedNew { w with frames := upd w.frames n { fn := .sleep0, st := .done } } .stopIteration []) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (n j : Nat), w.frames n = { fn := .sleep0, st := .s0Yield } →
    (w.ex j).cls ≠ .stopIteration →
    frameResume P E n (.throw (.exc j)) w =
      ({ w with frames := upd w.frames n { fn := .sleep0, st := .done } }, .error (.exc j))) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (n j : Nat), w.frames n = { fn := .sleep0, st := .s0Yield } →
    (w.ex j).cls = .stopIteration →
    frameResume P E n (.throw (.exc j)) w =
      ({ w with frames := upd w.frames n { fn := .sleep0, st := .done } }.withExc
          { cls := .runtime, args := [.str "generator raised StopIteration"], cause := .exc j },
        .error (.exc w.nex))) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (z : Int), w.frames n = { fn := .sleep0, st := .s0Yield } →
    frameResume P E n (.throw (.int z)) w =
      raisedNew w .typeE [.str "exceptions must be classes or instances deriving from BaseException, not int"])

theorem upd_upd_frames (f : Nat → Frame) (n : Nat) (a b : Frame) : upd (upd f n a) n b = upd f n b :=
  upd_upd f n a b

theorem sleep0G3_proven : Sleep0G3 := by
  refine ⟨fun P E w n h => ?_, fun P E w n v h hv => ?_, fun P E w n v h => ?_,
    fun P E w n j h hc => ?_, fun P E w n j h hc => ?_, fun P E w n z h => ?_⟩
  · simp [frameResume, runBody, bodyStart, sleep0Start, h, CoFn.isGen, run_bind, bindR, capture,
      H.M.bind_run, H.M.pure_run, getW_run, upd_upd]
  · simp [frameResume, h, hv, CoFn.isGen, H.M.bind_run, raisedNew]
  · simp [frameResume, runBody, bodyResume, sleep0Resume, h, CoFn.isGen, capture, stopExc,
      H.M.bind_run, H.M.pure_run, getW_run, upd_upd, raisedNew, CW.withExc]
  · simp [frameResume, runBody, bodyResume, sleep0Resume, throwChk, h, hc, CoFn.isGen,
      FrSt.delegating, capture, excCls, H.M.bind_run, H.M.pure_run, getW_run, upd_upd, raise_run]
  · simp [frameResume, runBody, bodyResume, sleep0Resume, throwChk, h, hc, CoFn.isGen,
      FrSt.delegating, capture, excCls, H.M.bind_run, H.M.pure_run, getW_run, upd_upd, raise_run]
  · simp [frameResume, throwChk, h, CoFn.isGen, FrSt.delegating, typeName, H.M.bind_run, getW_run,
      raisedNew]

/-! ## `sleep` -/

/-- **`sleep(delay, result=None)`** (`tasks.py:710-727`), whole body, for every `Ops` and world.

`delay <= 0` is computed exactly for an `int` (`k ≤ 0`), a `bool` (`not b`) and a `float` (binary64
`≤ 0`, false for a NaN), and is `type(delay)`'s rich comparison (`Meth.le`) for anything else;
`math.isnan(delay)` is the `float`'s NaN test, false for a `bool`, for an `int` false or
`OverflowError('int too large to convert to float')` when it rounds past `DBL_MAX`, and
`Meth.asDouble` for anything else.

From the first line: the truth of `delay <= 0` (`bool()` of the comparison's result, which may be
any object); if true, a new `__sleep0()` generator (a new frame, not started), resumed with
`send(None)`: what it yields is yielded with the frame suspended in `await __sleep0()` (keeping
`result`), and when it returns, `result` is returned. Otherwise `math.isnan(delay)` (true: a fresh
`ValueError('Invalid delay: NaN (not a number)')`), then `events.get_running_loop()` (none: a fresh
`RuntimeError('no running event loop')`), `loop.create_future()`, `loop.call_later(delay,
futures._set_result_unless_cancelled, future, result)` (each exception propagating, no `finally`
yet), then `await future` inside `try/finally`: a value its iterator yields is yielded, the frame
suspended in `await future` with the iterator and the handle; when the `await` ends with `v`,
`h.cancel()` runs, then `v` is returned; when it raises `e` (in `__await__`, the first resumption,
or anything those run), `h.cancel()` runs and `e` propagates (an exception from `h.cancel()`
replacing it).

Resumed in `await __sleep0()` with `r`: the generator is resumed with `r`, and yields again or
ends the `await`, after which `result` is returned. Resumed in `await future` with `r` (a task's
`send(None)` after the future completed, or `throw(CancelledError)` when it is cancelled): the
iterator is resumed with `r`, and the same `try/finally` applies. -/
def SleepG3 : Prop :=
  (∀ (P : Ops) (w : CW) (k : Int), le0 P (.int k) w = (w, .ok (.bool (decide (k ≤ 0))))) ∧
  (∀ (P : Ops) (w : CW) (b : Bool), le0 P (.bool b) w = (w, .ok (.bool !b))) ∧
  (∀ (P : Ops) (w : CW) (x : F64), le0 P (.flt x) w = (w, .ok (.bool (x.le (F64.zero false))))) ∧
  (∀ (P : Ops) (w : CW) (o : V), (∀ k, o ≠ .int k) → (∀ b, o ≠ .bool b) → (∀ x, o ≠ .flt x) →
    le0 P o w = P.meth o .le [.int 0] w) ∧
  (∀ (P : Ops) (w : CW) (x : F64), isnanV P (.flt x) w = (w, .ok x.isNaN)) ∧
  (∀ (P : Ops) (w : CW) (b : Bool), isnanV P (.bool b) w = (w, .ok false)) ∧
  (∀ (P : Ops) (w : CW) (k : Int), isnanV P (.int k) w =
    if (F64.ofInt k).isInf then raisedNew w .overflow [.str "int too large to convert to float"]
    else (w, .ok false)) ∧
  (∀ (P : Ops) (w : CW) (o : V), (∀ k, o ≠ .int k) → (∀ b, o ≠ .bool b) → (∀ x, o ≠ .flt x) →
    isnanV P o w = match P.meth o .asDouble [] w with
      | (w1, .ok (.flt x)) => (w1, .ok x.isNaN)
      | (w1, .ok _) => raisedNew w1 .modelFuel []
      | (w1, .error e) => (w1, .error e)) ∧
  (∀ (P : Ops) (w : CW) (delay result : V),
    sleepStart P delay result w =
      bindR (le0 P delay w) fun c w1 =>
      bindR (P.truth c w1) fun b w2 =>
      if b then
        bindR (subResume P (.frame w2.nframe true) (.send .none)
            { w2 with frames := upd w2.frames w2.nframe { fn := .sleep0 }, nframe := w2.nframe + 1 })
          fun s w3 => (w3, .ok (match s with
            | .inl y => .yld y (.slZero (.frame w2.nframe true) result)
            | .inr _ => .ret result))
      else
        bindR (isnanV P delay w2) fun nan w3 =>
        if nan then raisedNew w3 .valueE [.str "Invalid delay: NaN (not a number)"]
        else if w3.running = .none then raisedNew w3 .runtime [.str "no running event loop"]
        else
          bindR (P.meth w3.running .createFuture [] w3) fun fut w4 =>
          bindR (P.meth w3.running .callLater [delay, .srUnlessFn, fut, result] w4) fun h w5 =>
          match awaitFirst P fut w5 with
          | (w6, .ok (it, .inl y)) => (w6, .ok (.yld y (.slFut it h)))
          | (w6, .ok (_, .inr v)) => bindR (P.meth h .cancel [] w6) fun _ w7 => (w7, .ok (.ret v))
          | (w6, .error e) => bindR (P.meth h .cancel [] w6) fun _ w7 => (w7, .error e)) ∧
  (∀ (P : Ops) (w : CW) (g result : V) (r : Res),
    sleepResume P (.slZero g result) r w =
      bindR (subResume P g r w) fun s w1 => (w1, .ok (match s with
        | .inl y => .yld y (.slZero g result)
        | .inr _ => .ret result))) ∧
  (∀ (P : Ops) (w : CW) (it h : V) (r : Res),
    sleepResume P (.slFut it h) r w =
      match subResume P it r w with
      | (w1, .ok (.inl y)) => (w1, .ok (.yld y (.slFut it h)))
      | (w1, .ok (.inr v)) => bindR (P.meth h .cancel [] w1) fun _ w2 => (w2, .ok (.ret v))
      | (w1, .error e) => bindR (P.meth h .cancel [] w1) fun _ w2 => (w2, .error e))

theorem pyR_asDouble (w : CW) (k : Int) :
    (do let x ← pyR (PyLong_AsDouble k); pure x.isNaN : M Bool) w =
      if (F64.ofInt k).isInf then raisedNew w .overflow [.str "int too large to convert to float"]
      else (w, .ok false) := by
  by_cases h : (F64.ofInt k).isInf = true
  · simp [PyLong_AsDouble, pyR, h, H.M.bind_run, raisedNew]
  · have hn : (F64.ofInt k).isNaN = false := F64.ofRat_isNaN _
    simp [PyLong_AsDouble, pyR, h, hn, H.M.bind_run, H.M.pure_run]

/-- The simp set for `sleep`'s generic clause. -/
macro "ss" : tactic => `(tactic| simp [sleepStart, slZeroAfter, slAfter, capture, H.M.bind_run,
  H.M.pure_run, bindR, run_bind, getW_run, raise_run, raisedNew, CoFn.isGen, *])

theorem sleepG3_proven : SleepG3 := by
  refine ⟨fun P w k => rfl, fun P w b => rfl, fun P w x => rfl, fun P w o h1 h2 h3 => ?_,
    fun P w x => rfl, fun P w b => rfl, fun P w k => pyR_asDouble w k, fun P w o h1 h2 h3 => ?_,
    fun P w delay result => ?_, fun P w g result r => ?_, fun P w it h r => ?_⟩
  · cases o <;> simp_all [le0]
  · cases o <;> simp_all [isnanV]
    all_goals (rcases P.meth _ .asDouble [] w with ⟨w1, e | v⟩ <;> simp only [H.M.bind_run] <;>
      (try cases v) <;> simp [fuel, H.M.pure_run, raisedNew])
  · rcases h1 : le0 P delay w with ⟨w1, e | c⟩
    · ss
    rcases h2 : P.truth c w1 with ⟨w2, e | b⟩
    · ss
    cases b
    · rcases h3 : isnanV P delay w2 with ⟨w3, e | nan⟩
      · ss
      cases nan
      · by_cases hr : w3.running = .none
        · ss
        rcases h4 : P.meth w3.running .createFuture [] w3 with ⟨w4, e | fut⟩
        · ss
        rcases h5 : P.meth w3.running .callLater [delay, .srUnlessFn, fut, result] w4 with ⟨w5, e | hh⟩
        · ss
        rcases h6 : awaitFirst P fut w5 with ⟨w6, e | ⟨it, s⟩⟩
        · rcases h7 : P.meth hh .cancel [] w6 with ⟨w7, e' | u⟩ <;> ss
        · cases s
          · ss
          · rcases h7 : P.meth hh .cancel [] w6 with ⟨w7, e' | u⟩ <;> ss
      · ss
    · rcases h3 : subResume P (.frame w2.nframe true) (.send .none)
          { w2 with frames := upd w2.frames w2.nframe { fn := .sleep0 }, nframe := w2.nframe + 1 } with ⟨w3, e | s⟩
      · ss
      · cases s <;> ss
  · simp only [sleepResume, slZeroAfter, H.M.bind_run, bindR]
    rcases subResume P g r w with ⟨w1, e | s⟩
    · rfl
    · cases s <;> rfl
  · simp only [sleepResume, slAfter, awaitAgain, H.M.bind_run, capture, bindR]
    rcases subResume P it r w with ⟨w1, e | s⟩
    · rfl
    · cases s <;> rfl

end PyLean.AsyncioFut.H
