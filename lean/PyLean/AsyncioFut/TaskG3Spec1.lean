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
resumption: for `send(v)`, `it.send(v)` when `it` is a generator or coroutine object (a modelled
frame), and otherwise `it.__next__()` for `v` `None` (`Meth.next`) and `it.send(v)` for any other
`v`; for `throw(e)`, `it.throw(e)`; for the `throw` method `m` that `_gen_throw` found, `m(e)`; when
it found none, `e` itself, raised at the `await`. A value the call returns is yielded (`inl`); a
`StopIteration` it raises ends the `await` with the exception's value (`inr`,
`StopIteration.value`, its first argument or `None`); any other exception propagates. -/
def SubResumeG3 : Prop :=
  ∀ (P : Ops) (w : CW) (it : V) (r : Res),
    subResume P it r w =
      match (match r with
        | .send v => (match it with
          | .frame .. => P.meth it .send [v]
          | _ => if v = V.none then P.meth it .next [] else P.meth it .send [v])
        | .throw e => P.meth it .throw [e]
        | .throwM m e => P.callF m [e]
        | .raiseAt e => (raise e : M V)) w with
      | (w1, .ok y) => (w1, .ok (.inl y))
      | (w1, .error e) =>
        if excCls w1 e = some ECls.stopIteration then (w1, .ok (.inr (stopValue w1 e))) else (w1, .error e)

theorem capRes (m : M V) (w : CW) :
    (do
      let o ← capture m
      match o with
      | .ok y => pure (Sum.inl y)
      | .error e => do
        let w ← getW
        if excCls w e = some ECls.stopIteration then pure (Sum.inr (stopValue w e)) else raise e : M (Sum V V)) w =
    match m w with
    | (w1, .ok y) => (w1, .ok (Sum.inl y))
    | (w1, .error e) =>
      if excCls w1 e = some ECls.stopIteration then (w1, .ok (.inr (stopValue w1 e))) else (w1, .error e) := by
  rcases h : m w with ⟨w1, e | y⟩
  · simp only [capture, H.M.bind_run, h, getW_run]; split <;> rfl
  · simp only [capture, H.M.bind_run, h]; rfl

theorem subResumeG3_proven : SubResumeG3 := by
  intro P w it r
  exact capRes _ w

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

/-! ### `sleep` through the coroutine protocol, for the difftest's classes -/

@[simp] theorem opsG3_meth (n : Nat) : (opsG3 (n + 1)).meth = methG3 (opsG3 n) := rfl
@[simp] theorem opsG3_callF (n : Nat) : (opsG3 (n + 1)).callF = callG3 (opsG3 n) := rfl
@[simp] theorem opsG3_truth (n : Nat) : (opsG3 n).truth = truth0 := by cases n <;> rfl
@[simp] theorem opsG3_setA (n : Nat) : (opsG3 n).setA = setAT := by cases n <;> rfl

theorem upd_shadow {α : Type} (f : Nat → α) (i j : Nat) (a b c : α) (h : i ≠ j) :
    upd (upd (upd f i a) j b) i c = upd (upd f j b) i c := by
  funext k; by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all [upd]

/-- The world with frame `n` set to `f`. -/
def CW.setFr (w : CW) (n : Nat) (f : Frame) : CW := { w with frames := upd w.frames n f }

/-- `delay <= 0` for the numbers (`le0` without user code): `none` for any other object. -/
def numLe0 : V → Option Bool
  | .int k => some (decide (k ≤ 0))
  | .bool b => some !b
  | .flt x => some (x.le (F64.zero false))
  | _ => none

theorem le0_num (P : Ops) (w : CW) (d : V) (b : Bool) (h : numLe0 d = some b) :
    le0 P d w = (w, .ok (.bool b)) := by
  cases d <;> simp_all [numLe0, le0]

/-- The world after one more frame was allocated (`nframe + 1`). -/
def CW.incFr (w : CW) : CW := { w with nframe := w.nframe + 1 }

/-- **`sleep(delay, result)` driven by `send`/`throw`** (`tasks.py:710-727` with the frame protocol),
for the difftest's classes (`opsG3`), any `Env`, any world, frame `n` (an existing frame,
`n < nframe`) made by `sleep(delay, result)`:

1. `delay <= 0` true (an `int` `k ≤ 0`, `False`, a `float` `≤ 0`): the first `send(None)` yields
   `None`; a new `__sleep0` generator (frame `nframe`) is suspended at its `yield` and frame `n`
   in `await __sleep0()`; nothing else changes (no loop, future or timer is touched);
2. from there, `send(v)`: `StopIteration(result)` (`StopIteration()` for `None`), both frames
   finished;
3. from there, `throw(e)` of a non-`StopIteration` exception (`CancelledError` included): `e`
   propagates, both frames finished;
4. a NaN `float`: a fresh `ValueError('Invalid delay: NaN (not a number)')` whatever the loop (no
   loop is looked up), the frame finished;
5. a `str`: `TypeError("'<=' not supported between instances of 'str' and 'int'")`;
6. an `int` that rounds past `DBL_MAX` (positive): `OverflowError('int too large to convert to
   float')`;
7. a positive delay with no running loop: `RuntimeError('no running event loop')`. -/
def SleepG3c : Prop :=
  (∀ (m : Nat) (E : Env) (w : CW) (n : Nat) (d r : V), w.frames n = { fn := .sleep d r } →
    n < w.nframe → numLe0 d = some true →
    frameResume (opsG3 (m + 2)) E n (.send .none) w =
      (((w.setFr w.nframe { fn := .sleep0, st := .s0Yield }).setFr n
          { fn := .sleep d r, st := .slZero (.frame w.nframe true) r }).incFr, .ok .none)) ∧
  (∀ (m : Nat) (E : Env) (w : CW) (n g : Nat) (d r v : V),
    w.frames n = { fn := .sleep d r, st := .slZero (.frame g true) r } →
    w.frames g = { fn := .sleep0, st := .s0Yield } → g ≠ n →
    frameResume (opsG3 (m + 2)) E n (.send v) w =
      ((((w.setFr g { fn := .sleep0, st := .done }).setFr n { fn := .sleep d r, st := .done }).withExc
          { cls := .stopIteration }).withExc (stopExc r), .error (.exc (w.nex + 1)))) ∧
  (∀ (m : Nat) (E : Env) (w : CW) (n g j : Nat) (d r : V),
    w.frames n = { fn := .sleep d r, st := .slZero (.frame g true) r } →
    w.frames g = { fn := .sleep0, st := .s0Yield } → g ≠ n → (w.ex j).cls ≠ .stopIteration →
    frameResume (opsG3 (m + 2)) E n (.throw (.exc j)) w =
      ((w.setFr g { fn := .sleep0, st := .done }).setFr n { fn := .sleep d r, st := .done },
        .error (.exc j))) ∧
  (∀ (m : Nat) (E : Env) (w : CW) (n : Nat) (x : F64) (r : V), w.frames n = { fn := .sleep (.flt x) r } →
    x.isNaN = true →
    frameResume (opsG3 (m + 2)) E n (.send .none) w =
      raisedNew (w.setFr n { fn := .sleep (.flt x) r, st := .done }) .valueE
        [.str "Invalid delay: NaN (not a number)"]) ∧
  (∀ (m : Nat) (E : Env) (w : CW) (n : Nat) (t : String) (r : V), w.frames n = { fn := .sleep (.str t) r } →
    frameResume (opsG3 (m + 2)) E n (.send .none) w =
      raisedNew (w.setFr n { fn := .sleep (.str t) r, st := .done }) .typeE
        [.str "'<=' not supported between instances of 'str' and 'int'"]) ∧
  (∀ (m : Nat) (E : Env) (w : CW) (n : Nat) (k : Int) (r : V), w.frames n = { fn := .sleep (.int k) r } →
    0 < k → (F64.ofInt k).isInf = true →
    frameResume (opsG3 (m + 2)) E n (.send .none) w =
      raisedNew (w.setFr n { fn := .sleep (.int k) r, st := .done }) .overflow
        [.str "int too large to convert to float"]) ∧
  (∀ (m : Nat) (E : Env) (w : CW) (n : Nat) (d r : V), w.frames n = { fn := .sleep d r } →
    w.running = .none → numLe0 d = some false → (∀ x, d = .flt x → x.isNaN = false) →
    (∀ k, d = .int k → (F64.ofInt k).isInf = false) →
    frameResume (opsG3 (m + 2)) E n (.send .none) w =
      raisedNew (w.setFr n { fn := .sleep d r, st := .done }) .runtime [.str "no running event loop"])


macro "sg" : tactic => `(tactic| simp [frameResume, runBody, bodyStart, bodyResume, sleepStart, sleepResume,
  slZeroAfter, slAfter, awaitFirst, awaitAgain, getAwaitable, subResume, sleep0Start, sleep0Resume,
  faStart, faTail, faResume, le0, isnanV, throwChk, methG3, CoFn.isGen, FrSt.delegating, capture,
  excCls, stopValue, stopExc, H.M.bind_run, H.M.pure_run, getW_run, raise_run, raisedNew, CW.withExc,
  CW.setFr, CW.incFr, upd_upd, typeName, truth0, *])


theorem F64.le_nan (x y : F64) (h : x.isNaN = true) : x.le y = false := by
  simp [F64.le, F64.lt, F64.eq, h]

theorem frameResume_fresh_none (P : Ops) (E : Env) (w : CW) (n : Nat) (f : CoFn)
    (h : w.frames n = { fn := f, st := .fresh }) :
    frameResume P E n (.send .none) w =
      runBody n (if f.isGen then "generator" else "coroutine") (bodyStart P E f) w := by
  simp [frameResume, h, H.M.bind_run, getW_run]

/-- `runBody` in primitive terms. -/
theorem runBody_eq (n : Nat) (k : String) (b : M Step) (w : CW) :
    runBody n k b w =
      match b (w.setFr n { w.frames n with st := .running }) with
      | (w1, .ok (.yld y s)) => (w1.setFr n { w1.frames n with st := s }, .ok y)
      | (w1, .ok (.ret v)) =>
        ((w1.setFr n { w1.frames n with st := .done }).withExc (stopExc v), .error (.exc w1.nex))
      | (w1, .error e) =>
        if excCls w1 e = some .stopIteration then
          ((w1.setFr n { w1.frames n with st := .done }).withExc
            { cls := .runtime, args := [.str s!"{k} raised StopIteration"], cause := e }, .error (.exc w1.nex))
        else (w1.setFr n { w1.frames n with st := .done }, .error e) := by
  unfold runBody
  have e0 : ({ w with frames := upd w.frames n { w.frames n with st := .running } } : CW) =
      w.setFr n { w.frames n with st := .running } := rfl
  simp only [H.M.bind_run, setFrSt_run, capture, e0]
  rcases h : b (w.setFr n { w.frames n with st := .running }) with ⟨w1, e | st⟩
  · cases e with
    | exc j =>
      by_cases hc : (w1.ex j).cls = ECls.stopIteration <;>
        simp [hc, CW.setFr, getW_run, H.M.bind_run, excCls, raise_run, newExc_run, setFrSt_run, CW.withExc]
    | _ => simp [CW.setFr, getW_run, H.M.bind_run, excCls, raise_run, setFrSt_run]
  · cases st <;> simp [CW.setFr, H.M.pure_run, raise_run, newExc_run, CW.withExc, setFrSt_run]

theorem methG3_send (P : Ops) (n : Nat) (g : Bool) (v : V) :
    methG3 P (.frame n g) .send [v] = frameResume P (envPy P) n (.send v) := rfl
theorem methG3_throw (P : Ops) (n : Nat) (g : Bool) (v : V) :
    methG3 P (.frame n g) .throw [v] = frameResume P (envPy P) n (.throw v) := rfl

theorem setFr_frames (w : CW) (n : Nat) (f : Frame) : (w.setFr n f).frames = upd w.frames n f := rfl
theorem setFr_nframe (w : CW) (n : Nat) (f : Frame) : (w.setFr n f).nframe = w.nframe := rfl
theorem setFr_nex (w : CW) (n : Nat) (f : Frame) : (w.setFr n f).nex = w.nex := rfl
theorem setFr_ex (w : CW) (n : Nat) (f : Frame) : (w.setFr n f).ex = w.ex := rfl
theorem setFr_setFr (w : CW) (n : Nat) (f g : Frame) : (w.setFr n f).setFr n g = w.setFr n g := by
  simp [CW.setFr, upd_upd]

set_option maxHeartbeats 4000000 in
theorem sleepG3c_proven : SleepG3c := by
  refine ⟨fun m E w n d r hf hn hd => ?_, fun m E w n g d r v hf hg hne => ?_,
    fun m E w n g j d r hf hg hne hc => ?_, fun m E w n x r hf hx => ?_, fun m E w n t r hf => ?_,
    fun m E w n k r hf hk hi => ?_, fun m E w n d r hf hr hd hnan hinf => ?_⟩
  · have hne : n ≠ w.nframe := by omega
    rw [frameResume_fresh_none _ _ _ _ _ hf, runBody_eq]
    have h0 := sleep0G3_proven.1 (opsG3 (m + 1)) (envPy (opsG3 (m + 1)))
      { (w.setFr n { w.frames n with st := .running }) with
        frames := upd (upd w.frames n { w.frames n with st := .running }) w.nframe { fn := .sleep0 },
        nframe := w.nframe + 1 } w.nframe (by simp)
    simp only [bodyStart, sleepStart, H.M.bind_run, le0_num _ _ _ _ hd, opsG3_truth, truth0, getW_run,
      H.M.pure_run, ↓reduceIte, newFrame_run, CoFn.isGen, subResume, capture_bind, opsG3_meth,
      methG3_send, CW.setFr, capture] at h0 ⊢
    rw [h0]
    simp [slZeroAfter, H.M.pure_run, CW.setFr, CW.incFr, hf, hne, upd_upd, upd_shadow _ _ _ _ _ _ hne]
  · have hfr : frameResume (opsG3 (m + 2)) E n (.send v) w =
        runBody n "coroutine" (sleepResume (opsG3 (m + 2)) (.slZero (.frame g true) r) (.send v)) w := by
      simp [frameResume, hf, H.M.bind_run, getW_run, bodyResume, CoFn.isGen]
    rw [hfr, runBody_eq]
    have h0 := sleep0G3_proven.2.2.1 (opsG3 (m + 1)) (envPy (opsG3 (m + 1)))
      (w.setFr n { w.frames n with st := .running }) g v (by simp [CW.setFr, upd, hg, hne])
    simp only [sleepResume, H.M.bind_run, subResume, capture, opsG3_meth, methG3_send] at ⊢
    rw [h0]
    simp [slZeroAfter, raisedNew, CW.withExc, excCls, stopValue, CW.setFr, upd_upd, hf, hg, hne,
      upd_shadow _ _ _ _ _ _ (Ne.symm hne), Ne.symm hne, getW_run, H.M.pure_run]
  · have hfr : frameResume (opsG3 (m + 2)) E n (.throw (.exc j)) w =
        runBody n "coroutine" (sleepResume (opsG3 (m + 2)) (.slZero (.frame g true) r) (.throw (.exc j))) w := by
      simp [frameResume, hf, H.M.bind_run, getW_run, bodyResume, CoFn.isGen, FrSt.delegating, FrSt.awIt, V.isFrameV]
    rw [hfr, runBody_eq]
    have h0 := sleep0G3_proven.2.2.2.1 (opsG3 (m + 1)) (envPy (opsG3 (m + 1)))
      (w.setFr n { w.frames n with st := .running }) g j (by simp [CW.setFr, upd, hg, hne])
      (by simpa [CW.setFr] using hc)
    simp only [sleepResume, H.M.bind_run, subResume, capture, opsG3_meth, methG3_throw] at ⊢
    rw [h0]
    simp [slZeroAfter, excCls, CW.setFr, upd_upd, hf, hg, hne, hc,
      upd_shadow _ _ _ _ _ _ (Ne.symm hne), Ne.symm hne, getW_run, H.M.pure_run, raise_run]
  · simp [frameResume_fresh_none _ _ _ _ _ hf, runBody_eq, bodyStart, sleepStart, le0, isnanV,
      F64.le_nan _ _ hx, hx, truth0, H.M.bind_run, H.M.pure_run, getW_run, raisedNew, CW.withExc,
      excCls, hf, CoFn.isGen, CW.setFr, upd_upd]
  · simp [frameResume_fresh_none _ _ _ _ _ hf, runBody_eq, bodyStart, sleepStart, le0, opsG3_meth,
      methG3, H.M.bind_run, H.M.pure_run, getW_run, raisedNew, CW.withExc, excCls, hf, CoFn.isGen,
      typeName, CW.setFr, upd_upd]
  · have hn : (F64.ofInt k).isNaN = false := F64.ofRat_isNaN _
    have hk' : ¬ k ≤ 0 := by omega
    simp [frameResume_fresh_none _ _ _ _ _ hf, runBody_eq, bodyStart, sleepStart, le0, isnanV, pyR,
      PyLong_AsDouble, hi, hk', truth0, H.M.bind_run, H.M.pure_run, getW_run, raisedNew, CW.withExc,
      excCls, hf, CoFn.isGen, CW.setFr, upd_upd]
  · have hd' := fun w' => le0_num (opsG3 (m + 2)) w' d false hd
    have hn' : ∀ w', isnanV (opsG3 (m + 2)) d w' = (w', .ok false) := by
      intro w'
      cases d <;> simp_all [numLe0, isnanV, pyR, PyLong_AsDouble, F64.ofInt, F64.ofRat_isNaN, H.M.bind_run,
        H.M.pure_run]
    simp [frameResume_fresh_none _ _ _ _ _ hf, runBody_eq, bodyStart, sleepStart, hd', hn', truth0,
      H.M.bind_run, H.M.pure_run, getW_run, getRunningLoop_run, hr, raisedNew, CW.withExc, excCls, hf,
      CoFn.isGen, CW.setFr, upd_upd]

theorem methG3_tcancel (P : Ops) (k : Nat) : methG3 P (.timer k) .cancel [] = timerCancel k := rfl
theorem methG3_done (P : Ops) (i : Nat) : methG3 P (.afut i) .done [] = methG P (.afut i) .done [] := rfl
theorem methG3_result (P : Ops) (i : Nat) : methG3 P (.afut i) .result [] = methG P (.afut i) .result [] := rfl

theorem methG_result_fin (P : Ops) (w : CW) (i : Nat) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = false) (hs : (w.af i).st = .finished) (he : (w.af i).exc = .none) :
    methG P (.afut i) .result [] w = (w.setAF i { w.af i with logTb := false }, .ok (w.af i).result) := by
  rw [methG_plain _ _ _ _ _ hg]
  simp [methT, meth0, afResult, ht, hs, he, H.M.bind_run, getW_run, getAF_run, modAF_run, H.M.pure_run,
    CW.setAF]

/-- The world after `TimerHandle.cancel()` of a scheduled, not cancelled timer `t` of loop `l`:
`_timer_cancelled_count + 1`, `_cancelled`, `_callback = _args = None`. -/
def CW.cancelTimer (w : CW) (t l : Nat) : CW :=
  { w with lp := upd w.lp l { w.lp l with tcc := (w.lp l).tcc + 1 },
           timers := upd w.timers t { w.timers t with cancelled := true, fn := .none, args := none } }

/-- **`sleep` in `return await future`, resumed** (`tasks.py:724-727`), for the difftest's classes:
frame `n` suspended in `await future` with the iterator of `Future.__await__` (frame `g`, at its
`yield`) for future `i`, and timer `t` (scheduled, not cancelled, of loop `l`):

1. `throw(e)` (a task's cancellation: `CancelledError`, or any exception that is not a
   `StopIteration`): `Future.__await__` raises `e` at its `yield`, the `finally` cancels the timer
   (`h.cancel()`), `e` propagates; both frames finished, nothing else changes;
2. `send(None)` once the future is finished with result `v` (no exception): `Future.__await__`
   returns `v` (`future.result()`, which clears `_log_traceback`), the timer is cancelled, and
   `StopIteration(v)` is raised; both frames finished. -/
def SleepG3t : Prop :=
  (∀ (m : Nat) (E : Env) (w : CW) (n g t l i j : Nat) (d r : V),
    w.frames n = { fn := .sleep d r, st := .slFut (.frame g true) (.timer t) } →
    w.frames g = { fn := .futAwait (.afut i), st := .faYield (.afut i) } → g ≠ n →
    (w.timers t).cancelled = false → (w.timers t).sched = true → (w.timers t).loop = .loop l →
    (w.ex j).cls ≠ .stopIteration →
    frameResume (opsG3 (m + 2)) E n (.throw (.exc j)) w =
      ((((w.setFr g { fn := .futAwait (.afut i), st := .done }).cancelTimer t l).setFr n
          { fn := .sleep d r, st := .done }), .error (.exc j))) ∧
  (∀ (m : Nat) (E : Env) (w : CW) (n g t l i : Nat) (d r v : V),
    w.frames n = { fn := .sleep d r, st := .slFut (.frame g true) (.timer t) } →
    w.frames g = { fn := .futAwait (.afut i), st := .faYield (.afut i) } → g ≠ n →
    (w.timers t).cancelled = false → (w.timers t).sched = true → (w.timers t).loop = .loop l →
    (w.af i).st = .finished → (w.af i).exc = .none → (w.af i).result = v →
    (w.tk i).isTask = false → (w.gf i).isGF = false →
    frameResume (opsG3 (m + 3)) E n (.send .none) w =
      (((((w.setAF i { w.af i with logTb := false }).setFr g { fn := .futAwait (.afut i), st := .done }).withExc
          (stopExc v)).cancelTimer t l).setFr n { fn := .sleep d r, st := .done } |>.withExc (stopExc v),
        .error (.exc (w.nex + 1))))

set_option maxHeartbeats 4000000 in
theorem sleepG3t_proven : SleepG3t := by
  refine ⟨fun m E w n g t l i j d r hf hg hne htc hts htl hc => ?_,
    fun m E w n g t l i d r v hf hg hne htc hts htl hst hex hres htk hgf => ?_⟩
  · have hfr : frameResume (opsG3 (m + 2)) E n (.throw (.exc j)) w =
        runBody n "coroutine" (sleepResume (opsG3 (m + 2)) (.slFut (.frame g true) (.timer t))
          (.throw (.exc j))) w := by
      simp [frameResume, hf, H.M.bind_run, getW_run, bodyResume, CoFn.isGen, FrSt.delegating, FrSt.awIt, V.isFrameV]
    rw [hfr, runBody_eq]
    have hin : frameResume (opsG3 (m + 1)) (envPy (opsG3 (m + 1))) g (.throw (.exc j))
        (w.setFr n { w.frames n with st := .running }) =
        ((w.setFr n { w.frames n with st := .running }).setFr g { fn := .futAwait (.afut i), st := .done },
          .error (.exc j)) := by
      have hg' : (w.setFr n { w.frames n with st := .running }).frames g =
          { fn := .futAwait (.afut i), st := .faYield (.afut i) } := by simp [CW.setFr, upd, hg, hne]
      simp only [frameResume, getFrame_run, hg', H.M.bind_run, CoFn.isGen, FrSt.delegating, throwChk,
        Bool.false_eq_true, ↓reduceIte, getW_run]
      rw [runBody_eq]
      simp [bodyResume, faResume, raise_run, excCls, hc, CW.setFr, upd_upd, upd, hne, hg, CoFn.isGen]
    simp only [sleepResume, slAfter, awaitAgain, H.M.bind_run, subResume, capture, opsG3_meth,
      methG3_throw]
    rw [hin]
    simp [excCls, hc, methG3_tcancel, timerCancel, htc, hts, htl, CW.setFr, CW.cancelTimer, upd_upd,
      hf, hg, hne, Ne.symm hne, upd_shadow _ _ _ _ _ _ (Ne.symm hne), getW_run, H.M.pure_run,
      H.M.bind_run, raise_run, modW_run, modLp, getLp]
  · have hfr : frameResume (opsG3 (m + 3)) E n (.send .none) w =
        runBody n "coroutine" (sleepResume (opsG3 (m + 3)) (.slFut (.frame g true) (.timer t))
          (.send .none)) w := by
      simp [frameResume, hf, H.M.bind_run, getW_run, bodyResume, CoFn.isGen]
    rw [hfr, runBody_eq]
    have hg' : (w.setFr n { w.frames n with st := .running }).frames g =
        { fn := .futAwait (.afut i), st := .faYield (.afut i) } := by simp [CW.setFr, upd, hg, hne]
    have hin : frameResume (opsG3 (m + 2)) (envPy (opsG3 (m + 2))) g (.send .none)
        (w.setFr n { w.frames n with st := .running }) =
        ((((w.setFr n { w.frames n with st := .running }).setAF i { w.af i with logTb := false }).setFr g
          { fn := .futAwait (.afut i), st := .done }).withExc (stopExc v), .error (.exc w.nex)) := by
      simp only [frameResume, getFrame_run, hg', H.M.bind_run, CoFn.isGen, getW_run]
      rw [runBody_eq]
      simp [bodyResume, faResume, faTail, opsG3_meth, methG3_done, methG3_result, methG_done,
        hst, truth0, CoFn.isGen, H.M.bind_run, H.M.pure_run, getW_run, CW.setFr, upd, hne, hg]
      rw [methG_result_fin (opsG3 (m + 1))]
      all_goals simp [htk, hst, hex, hres, hgf, CW.setFr, CW.setAF, upd_upd, upd, hne, hg, excCls, stopExc,
        H.M.pure_run, CW.withExc]
    simp only [sleepResume, slAfter, awaitAgain, H.M.bind_run, subResume, capture, opsG3_meth,
      methG3_send]
    rw [hin]
    by_cases hv : v = .none <;>
    simp [hv, excCls, stopExc, stopValue, methG3_tcancel, timerCancel, htc, hts, htl, CW.setFr, CW.setAF,
      CW.withExc, CW.cancelTimer, upd_upd, hf, hg, hne, Ne.symm hne, upd_shadow _ _ _ _ _ _ (Ne.symm hne),
      getW_run, H.M.pure_run, H.M.bind_run, raise_run, modW_run, modLp, getLp]

/-! ## `_cancel_and_wait` -/

/-- **`_cancel_and_wait(fut)`** (`tasks.py:545-564`), whole body, for every `Ops`, `Env` and
world. From the first line: `events.get_running_loop()` (none: a fresh `RuntimeError('no running
event loop')`), `loop.create_future()` (the waiter), a new `functools.partial(_release_waiter,
waiter)` `cb`, `fut.add_done_callback(cb)`, `current_task()`, `futures.future_add_to_awaited_by(fut,
cur_task)` (each exception propagating with no `finally` yet), then inside `try/finally`:
`fut.cancel()` (result dropped) and `await waiter`. A value the waiter's iterator yields is yielded,
the frame suspended in `await waiter`; when the `await` ends, the `finally` runs
(`fut.remove_done_callback(cb)`, then `futures.future_discard_from_awaited_by(fut, cur_task)`) and
`None` is returned; when `fut.cancel()` or the `await` raises `e`, the `finally` runs and `e`
propagates (an exception from the `finally` replacing it). Resumed in `await waiter` with `r` (a
task's `send(None)` once the waiter is done, or `throw(CancelledError)`): the iterator is resumed
with `r`, and the same `try/finally` applies. -/
def CawG3 : Prop :=
  (∀ (P : Ops) (E : Env) (w : CW) (fut : V),
    cawStart P E fut w =
      if w.running = .none then raisedNew w .runtime [.str "no running event loop"] else
      bindR (P.meth w.running .createFuture [] w) fun waiter w1 =>
      bindR (P.meth fut .addDoneCallback [.partialRW waiter w1.npart] { w1 with npart := w1.npart + 1 })
        fun _ w2 =>
      bindR (E.cur w2) fun cur w3 =>
      bindR (E.add fut cur w3) fun _ w4 =>
      match bindR (P.meth fut .cancel [] w4) (fun _ w5 => awaitFirst P waiter w5) with
      | (w6, .ok (it, .inl y)) => (w6, .ok (.yld y (.caw it fut (.partialRW waiter w1.npart) cur)))
      | (w6, .ok (_, .inr _)) =>
        bindR (P.meth fut .removeDoneCallback [.partialRW waiter w1.npart] w6) fun _ w7 =>
        bindR (E.disc fut cur w7) fun _ w8 => (w8, .ok (.ret .none))
      | (w6, .error e) =>
        bindR (P.meth fut .removeDoneCallback [.partialRW waiter w1.npart] w6) fun _ w7 =>
        bindR (E.disc fut cur w7) fun _ w8 => (w8, .error e)) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (it fut cb cur : V) (r : Res),
    cawResume P E (.caw it fut cb cur) r w =
      match subResume P it r w with
      | (w1, .ok (.inl y)) => (w1, .ok (.yld y (.caw it fut cb cur)))
      | (w1, .ok (.inr _)) =>
        bindR (P.meth fut .removeDoneCallback [cb] w1) fun _ w2 =>
        bindR (E.disc fut cur w2) fun _ w3 => (w3, .ok (.ret .none))
      | (w1, .error e) =>
        bindR (P.meth fut .removeDoneCallback [cb] w1) fun _ w2 =>
        bindR (E.disc fut cur w2) fun _ w3 => (w3, .error e))

macro "cs" : tactic => `(tactic| simp [cawStart, cawResume, cawAfter, cawFinally, awaitAgain, capture,
  H.M.bind_run, H.M.pure_run, bindR, run_bind, getW_run, raise_run, raisedNew, getRunningLoop, newPartial, raiseNew, *])

theorem cawG3_proven : CawG3 := by
  refine ⟨fun P E w fut => ?_, fun P E w it fut cb cur r => ?_⟩
  · by_cases hr : w.running = .none
    · cs
    rcases h1 : P.meth w.running .createFuture [] w with ⟨w1, e | waiter⟩
    · cs
    rcases h2 : P.meth fut .addDoneCallback [.partialRW waiter w1.npart] { w1 with npart := w1.npart + 1 }
      with ⟨w2, e | u2⟩
    · cs
    rcases h3 : E.cur w2 with ⟨w3, e | cur⟩
    · cs
    rcases h4 : E.add fut cur w3 with ⟨w4, e | u4⟩
    · cs
    rcases h5 : P.meth fut .cancel [] w4 with ⟨w5, e | u5⟩
    · rcases h7 : P.meth fut .removeDoneCallback [.partialRW waiter w1.npart] w5 with ⟨w7, e' | u7⟩
      · cs
      rcases h8 : E.disc fut cur w7 with ⟨w8, e'' | u8⟩ <;> cs
    rcases h6 : awaitFirst P waiter w5 with ⟨w6, e | ⟨it, s⟩⟩
    · rcases h7 : P.meth fut .removeDoneCallback [.partialRW waiter w1.npart] w6 with ⟨w7, e' | u7⟩
      · cs
      rcases h8 : E.disc fut cur w7 with ⟨w8, e'' | u8⟩ <;> cs
    · cases s
      · cs
      · rcases h7 : P.meth fut .removeDoneCallback [.partialRW waiter w1.npart] w6 with ⟨w7, e' | u7⟩
        · cs
        rcases h8 : E.disc fut cur w7 with ⟨w8, e'' | u8⟩ <;> cs
  · rcases h1 : subResume P it r w with ⟨w1, e | s⟩
    · rcases h7 : P.meth fut .removeDoneCallback [cb] w1 with ⟨w7, e' | u7⟩
      · cs
      rcases h8 : E.disc fut cur w7 with ⟨w8, e'' | u8⟩ <;> cs
    · cases s
      · cs
      · rcases h7 : P.meth fut .removeDoneCallback [cb] w1 with ⟨w7, e' | u7⟩
        · cs
        rcases h8 : E.disc fut cur w7 with ⟨w8, e'' | u8⟩ <;> cs

/-- The `sleep` row: the `await` step, the whole body for every `Ops`, and the concrete runs. -/
def SleepRowG3 : Prop := SubResumeG3 ∧ SleepG3 ∧ SleepG3c ∧ SleepG3t

theorem sleepRowG3_proven : SleepRowG3 :=
  ⟨subResumeG3_proven, sleepG3_proven, sleepG3c_proven, sleepG3t_proven⟩

/-- The `_cancel_and_wait` row: the `await` step and the whole body for every `Ops` and `Env`. -/
def CawRowG3 : Prop := SubResumeG3 ∧ CawG3

theorem cawRowG3_proven : CawRowG3 := ⟨subResumeG3_proven, cawG3_proven⟩

end PyLean.AsyncioFut.H
