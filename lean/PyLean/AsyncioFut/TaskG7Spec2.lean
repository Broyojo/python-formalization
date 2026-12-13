import PyLean.AsyncioFut.TaskG7Spec1

/-!
# `tasks.py` group 7: `as_completed` and `_AsCompletedIterator`, whole bodies

For every `Ops` (every future, loop and awaitable class, raising or re-entrant user code) and
every `Env` (the C or the Python awaited-by helpers and `current_task`): each method's exact
sequence of calls, attribute reads in the world of their use, and failure paths
(`TaskG7ACModel.lean`), in primitive terms; then cases on concrete worlds.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

@[simp] theorem getAC_run (n : Nat) (w : CW) : getAC n w = (w, .ok (w.acs n)) := rfl
@[simp] theorem modAC_run (n : Nat) (g : AC → AC) (w : CW) :
    modAC n g w = ({ w with acs := upd w.acs n (g (w.acs n)) }, .ok ()) := rfl
@[simp] theorem newAC_run (w : CW) :
    newAC w = ({ w with acs := upd w.acs w.nacs {}, nacs := w.nacs + 1 }, .ok w.nacs) := rfl
@[simp] theorem newSetOf_run (xs : List V) (w : CW) :
    newSetOf xs w = ({ w with sets := upd w.sets w.nset xs, nset := w.nset + 1 }, .ok (.set w.nset)) := rfl

/-- `CW` with iterator `n`'s attributes replaced. -/
def CW.setAC (w : CW) (n : Nat) (a : AC) : CW := { w with acs := upd w.acs n a }

@[simp] theorem acLeft_run (n : Nat) (w : CW) :
    acLeft n w = match (w.acs n).left with
      | some l => (w, .ok l)
      | none => attrErr (.aci n) "_todo_left" w := by
  unfold acLeft; simp only [run_bind, getAC_run, bindR_ok]; cases (w.acs n).left <;> rfl
@[simp] theorem acTodo_run (n : Nat) (w : CW) :
    acTodo n w = match (w.acs n).todo with
      | some t => (w, .ok t)
      | none => attrErr (.aci n) "_todo" w := by
  unfold acTodo; simp only [run_bind, getAC_run, bindR_ok]; cases (w.acs n).todo <;> rfl

/-- The rewriting that turns the bodies into `bindR` chains. -/
macro "g7a" : tactic => `(tactic| try simp only [run_bind, run_ite, bindR_ok, bindR_assoc, bindR_ite, bindR_raisedNew,
  H.M.pure_run, getW_run, modW_run, getAC_run, modAC_run, newAC_run, newSetOf_run, newFrame_run, raiseNew_run,
  raiseNew0_run, raise_run, capture_run, setElems_set, upd_same, upd_upd, attrErr_run, CoFn.isGen,
  acLeft_run, acTodo_run,
  Bool.false_eq_true, ↓reduceIte, modQ])

theorem awaitFirst_fresh (P : Ops) (k : Nat) (w : CW) (hk : (w.frames k).st.delegating = false) :
    awaitFirst P (.frame k false) w =
      bindR (subResume P (.frame k false) (.send .none) w) fun s w' => (w', .ok (.frame k false, s)) := by
  simp [awaitFirst, getAwaitable, getFrame_run, hk, run_bind, H.M.bind_run, bindR, H.M.pure_run]
  rfl

/-- `self._todo_left` read in `w`, then `k` of it (`AttributeError` while unbound). -/
def leftR {α : Type} (w : CW) (n : Nat) (k : Int → CW × Except V α) : CW × Except V α :=
  match (w.acs n).left with
  | some l => k l
  | none => attrErr (.aci n) "_todo_left" w

/-! ## `as_completed` and `__init__` -/

/-- **`as_completed(fs, *, timeout=None)`** (`tasks.py:642-695`), whole body, for every `Ops`,
`Env`, world and arguments: an awaitable `fs` (`inspect.isawaitable`) raises `TypeError(f"expects
an iterable of awaitables, not {type(fs).__name__}")` and nothing else happens; otherwise a new
`_AsCompletedIterator` `n` (empty queue, `_timeout_handle = None`, `_todo`/`_todo_left` unbound),
its `__init__(fs, timeout)` (`acInit`; its exception propagates, the half-initialised object
dropped), and the object is returned. -/
def AscG7 : Prop :=
  ∀ (P : Ops) (E : Env) (w : CW) (fs timeout : V),
    asCompleted P E fs timeout w =
      if isAwaitableIn w fs then raisedNew w .typeE [.str s!"expects an iterable of awaitables, not {typeName w fs}"]
      else bindR (acInit P E w.nacs fs timeout { w with acs := upd w.acs w.nacs {}, nacs := w.nacs + 1 })
        fun _ w1 => (w1, .ok (.aci w.nacs))

theorem ascG7_proven : AscG7 := by
  intro P E w fs timeout
  simp only [asCompleted]
  g7a
  all_goals rfl

/-- **The set comprehension `{ensure_future(aw, loop=loop) for aw in set(aws)}`** (`tasks.py:580`),
for every `Ops` and world: for each member `aw` in order, `ensure_future(aw, loop=loop)` (its
exception propagates at once), then `todo.add(f)` (`setAdd`: hashing `f`, `==` against the
members of equal hash, their exceptions propagating); a new member is appended (and the set's
layout changes), an equal one leaves the set as it is. -/
def AcTodoLG7 : Prop :=
  (∀ (P : Ops) (w : CW) (loop : V) (acc : List V), acTodoL P loop acc [] w = (w, .ok acc)) ∧
  (∀ (P : Ops) (w : CW) (loop aw : V) (acc rest : List V),
    acTodoL P loop acc (aw :: rest) w =
      bindR (ensureFuture P aw loop w) fun f w1 =>
      bindR (setAdd P .res acc f w1) fun o w2 =>
      match o with
      | some ys => acTodoL P loop ys rest { w2 with lay := w2.lay + 1 }
      | none => acTodoL P loop acc rest w2)

theorem acTodoLG7_proven : AcTodoLG7 := by
  refine ⟨fun P w loop acc => rfl, fun P w loop aw acc rest => ?_⟩
  simp only [acTodoL]
  g7a
  congr 1; funext f w1; congr 1; funext o w2
  cases o <;> rfl

/-- **`for f in todo: f.add_done_callback(self._handle_completion);
futures.future_add_to_awaited_by(f, self._cur_task)`** (`tasks.py:581-583`), for every `Ops`,
`Env` and world: per member in order, `add_done_callback` with the bound method, then the
awaited-by helper with `_cur_task` read at that step; an exception stops the loop. -/
def AcAddEachG7 : Prop :=
  (∀ (P : Ops) (E : Env) (w : CW) (n : Nat), acAddEach P E n [] w = (w, .ok ())) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (f : V) (fs : List V),
    acAddEach P E n (f :: fs) w =
      bindR (P.meth f .addDoneCallback [.bound (.aci n) .handleCompletion] w) fun _ w1 =>
      bindR (E.add f (w1.acs n).cur w1) fun _ w2 => acAddEach P E n fs w2)

theorem acAddEachG7_proven : AcAddEachG7 := by
  refine ⟨fun P E w n => rfl, fun P E w n f fs => ?_⟩
  simp only [acAddEach]
  g7a

/-- **`_AsCompletedIterator.__init__(aws, timeout)`** of the new object `n` (`tasks.py:574-589`),
whole body, for every `Ops`, `Env`, world and arguments: `events.get_event_loop()`, then
`current_task()` stored as `_cur_task`; then `set(aws)` (`setMemR`: iteration, hashing, `==`, with
the new set stored in its iteration order and `CW.nit` advanced) and the comprehension over its
members (`AcTodoLG7`), the result `todo` a new set in the order of its first iteration (`nit`
advanced again); then the loop over `todo` (`AcAddEachG7`); then, only when `todo` is not empty
and `timeout is not None`, `loop.call_later(timeout, self._handle_timeout)` stored as
`_timeout_handle`; then `_todo = todo` and `_todo_left = len(todo)`. Every exception propagates at
once, leaving the attributes set so far (so `_todo`/`_todo_left` stay unbound). -/
def AcInitG7 : Prop :=
  ∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (aws timeout : V),
    acInit P E n aws timeout w =
      bindR (P.getEventLoop w) fun loop w1 =>
      bindR (E.cur w1) fun cur w2 =>
      bindR (setMemR P aws (w2.setAC n { w2.acs n with cur := cur })) fun xs w3 =>
      let w4 : CW := { w3 with nit := w3.nit + 1, sets := upd w3.sets w3.nset (iterOrder w3 w3.nit xs),
                               nset := w3.nset + 1 }
      bindR (acTodoL P loop [] (iterOrder w3 w3.nit xs) w4) fun zs w5 =>
      let ys := iterOrder w5 w5.nit zs
      let t := w5.nset
      let w6 : CW := { w5 with nit := w5.nit + 1, sets := upd w5.sets t ys, nset := t + 1 }
      bindR (acAddEach P E n ys w6) fun _ w7 =>
      bindR (if ys ≠ [] ∧ timeout ≠ .none then
               bindR (P.meth loop .callLater [timeout, .bound (.aci n) .handleTimeout] w7) fun h w8 =>
               (w8.setAC n { w8.acs n with th := h }, .ok ())
             else (w7, .ok ())) fun _ w9 =>
      (w9.setAC n { w9.acs n with todo := some t, left := some ys.length }, .ok ())

theorem acInitG7_proven : AcInitG7 := by
  intro P E w n aws timeout
  simp only [acInit, CW.setAC]
  g7a
  simp only [setOf_eq]
  g7a
  all_goals rfl

/-! ## `__next__`, `__anext__`, `_wait_for_one` -/

/-- **`__next__()`** (`tasks.py:604-609`), whole body, for every world (no user code runs):
`_todo_left` unbound raises `AttributeError`; `0` raises `StopIteration()`; negative fails the
`assert`; otherwise `_todo_left` becomes one less and a new, not started coroutine frame of
`_wait_for_one(resolve=True)` is returned. -/
def AcNextG7 : Prop :=
  ∀ (w : CW) (n : Nat),
    acNext n w = leftR w n fun l =>
      if l = 0 then raisedNew w .stopIteration [] else
      if ¬(l > 0) then raisedNew w .assertion [] else
      let w1 := w.setAC n { w.acs n with left := some (l - 1) }
      ({ w1 with frames := upd w1.frames w1.nframe { fn := .acWait n true }, nframe := w1.nframe + 1 },
       .ok (.frame w1.nframe false))

theorem acNextG7_proven : AcNextG7 := by
  intro w n
  simp only [acNext, leftR]
  g7a
  cases h : (w.acs n).left
  · simp only [bindR_raisedNew]
  · simp only [bindR_ok, CW.setAC]
    g7a
    all_goals rfl

/-- The rest of `__anext__` from the outcome of `await self._wait_for_one()`. -/
def anR : CW × Except V (V × Sum V V) → CW × Except V Step
  | (w1, .ok (it, .inl y)) => (w1, .ok (.yld y (.anAw it)))
  | (w1, .ok (_, .inr v)) => (w1, .ok (.ret v))
  | (w1, .error e) => (w1, .error e)

/-- **`__anext__()`** (`tasks.py:597-602`), whole body, for every `Ops` and world: `_todo_left`
unbound raises `AttributeError`; `0` raises `StopAsyncIteration()`; negative fails the `assert`;
otherwise `_todo_left` becomes one less and a new coroutine frame of `_wait_for_one()`
(`resolve=False`) is resumed at once with `send(None)` by the `await`; a yield suspends
`__anext__` there, a return is returned, an exception propagates. Resumed with `r`, the frame is
resumed with `r` and the same continuation runs. -/
def AnextG7 : Prop :=
  (∀ (P : Ops) (w : CW) (n : Nat),
    anStart P n w = leftR w n fun l =>
      if l = 0 then raisedNew w .stopAsyncIteration [] else
      if ¬(l > 0) then raisedNew w .assertion [] else
      let w1 := w.setAC n { w.acs n with left := some (l - 1) }
      let w2 : CW := { w1 with frames := upd w1.frames w1.nframe { fn := .acWait n false },
                               nframe := w1.nframe + 1 }
      anR (bindR (subResume P (.frame w1.nframe false) (.send .none) w2)
        fun s w' => (w', .ok (.frame w1.nframe false, s)))) ∧
  (∀ (P : Ops) (w : CW) (it : V) (r : Res),
    anResume P (.anAw it) r w = anR (bindR (subResume P it r w) fun s w' => (w', .ok (it, s))))

theorem anR_eq (r : CW × Except V (V × Sum V V)) : anAfter r.2 r.1 = anR r := by
  rcases r with ⟨w1, e | ⟨it, y | v⟩⟩ <;> rfl

theorem anextG7_proven : AnextG7 := by
  refine ⟨fun P w n => ?_, fun P w it r => ?_⟩
  · simp only [anStart, leftR]
    g7a
    cases h : (w.acs n).left
    · simp only [bindR_raisedNew]
    · simp only [bindR_ok, CW.setAC]
      g7a
      rw [awaitFirst_fresh]
      · simp only [anR_eq]
      · simp [upd_same, FrSt.delegating]
  · simp only [anResume, awaitAgain]
    g7a
    simp only [anR_eq]

/-- The rest of `_wait_for_one` from the outcome of `f = await self._done.get()`. -/
def acwR (P : Ops) (n : Nat) (resolve : Bool) : CW × Except V (V × Sum V V) → CW × Except V Step
  | (w1, .ok (it, .inl y)) => (w1, .ok (.yld y (.awAw it n resolve)))
  | (w1, .ok (_, .inr f)) =>
    if f = .none then raisedNew w1 .timeoutE [] else
    if resolve then bindR (P.meth f .result [] w1) fun v w2 => (w2, .ok (.ret v))
    else (w1, .ok (.ret f))
  | (w1, .error e) => leftR w1 n fun l => (w1.setAC n { w1.acs n with left := some (l + 1) }, .error e)

/-- **`_wait_for_one(resolve=False)`** (`tasks.py:627-639`), whole body, for every `Ops` and world:
a new coroutine frame of `self._done.get()` (`Queue.get`) resumed at once with `send(None)` by the
`await`; a yield suspends there; a finished `get` gives `f`: `None` (the timeout sentinel) raises
`TimeoutError()`; else, with `resolve`, `f.result()` is returned (its exception propagating with
`_todo_left` unchanged), without, `f` itself. An exception of the `await` (a `CancelledError` thrown
in, a failing getter) adds one back to `_todo_left` (read then, `AttributeError` when unbound) and
is re-raised. Resumed with `r`, the inner frame is resumed with `r` and the same continuation runs. -/
def AcwG7 : Prop :=
  (∀ (P : Ops) (w : CW) (n : Nat) (resolve : Bool),
    acwStart P n resolve w =
      let w1 : CW := { w with frames := upd w.frames w.nframe { fn := .qGet n }, nframe := w.nframe + 1 }
      acwR P n resolve (bindR (subResume P (.frame w.nframe false) (.send .none) w1)
        fun s w' => (w', .ok (.frame w.nframe false, s)))) ∧
  (∀ (P : Ops) (w : CW) (it : V) (n : Nat) (resolve : Bool) (r : Res),
    acwResume P (.awAw it n resolve) r w =
      acwR P n resolve (bindR (subResume P it r w) fun s w' => (w', .ok (it, s))))

theorem acwR_eq (P : Ops) (n : Nat) (resolve : Bool) (r : CW × Except V (V × Sum V V)) :
    acwAfter P n resolve r.2 r.1 = acwR P n resolve r := by
  rcases r with ⟨w1, e | ⟨it, y | f⟩⟩
  · simp only [acwAfter, acwR, leftR]
    g7a
    cases h : (w1.acs n).left
    · simp only [bindR_raisedNew]
    · simp only [bindR_ok, CW.setAC]
      g7a
  · rfl
  · simp only [acwAfter, acwR]
    g7a
    all_goals rfl

theorem acwG7_proven : AcwG7 := by
  refine ⟨fun P w n resolve => ?_, fun P w it n resolve r => ?_⟩
  · simp only [acwStart]
    g7a
    rw [awaitFirst_fresh]
    · simp only [acwR_eq]
    · simp [upd_same, FrSt.delegating]
  · simp only [acwResume, awaitAgain]
    g7a
    simp only [acwR_eq]

/-! ## The callbacks -/

/-- **`Queue.put_nowait(item)`** (`queues.py:156-170`) on iterator `n`'s queue and
**`_wakeup_next(self._getters)`** (`:70-76`), for every `Ops` and world: the item is appended,
`_unfinished_tasks` incremented and `_finished` cleared, then the getters are popped from the left
one at a time (the deque's state advancing), each tested with `done()` and its truth, until the
first not done, which gets `set_result(None)`; an exception stops the loop with the popped getter
gone. -/
def PutNowaitG7 : Prop :=
  (∀ (P : Ops) (w : CW) (n : Nat) (item : V),
    qPutNowait P n item w =
      wakeupNext P n listFuel (w.setAC n { w.acs n with q := { (w.acs n).q with
        items := (w.acs n).q.items ++ [item], unf := (w.acs n).q.unf + 1, finished := false } })) ∧
  (∀ (P : Ops) (w : CW) (n k : Nat),
    wakeupNext P n (k + 1) w =
      match (w.acs n).q.getters with
      | [] => (w, .ok ())
      | g :: rest =>
        let w1 := w.setAC n { w.acs n with q := { (w.acs n).q with getters := rest, gst := (w.acs n).q.gst + 1 } }
        bindR (P.meth g .done [] w1) fun d w2 =>
        bindR (P.truth d w2) fun b w3 =>
        if b = false then bindR (P.meth g .setResult [.none] w3) fun _ w4 => (w4, .ok ())
        else wakeupNext P n k w3)

theorem putNowaitG7_proven : PutNowaitG7 := by
  refine ⟨fun P w n item => ?_, fun P w n k => ?_⟩
  · simp only [qPutNowait, CW.setAC]
    g7a
    all_goals rfl
  · simp only [wakeupNext, CW.setAC]
    g7a
    cases h : (w.acs n).q.getters
    · rfl
    · simp only
      g7a
      congr 1; funext d w2; congr 1; funext b w3
      cases b <;> simp

/-- **`_handle_completion(f)`** (`tasks.py:618-625`), whole body, for every `Ops`, `Env` and world:
`_todo` unbound raises `AttributeError`; an empty `_todo` (the timeout ran first) returns `None`
with nothing done; else `self._todo.remove(f)` (`setRemove`: hash, `==`, `KeyError(f)` when
absent), the awaited-by edge removed with `_cur_task` read then, `self._done.put_nowait(f)`
(`PutNowaitG7`), and, when `_todo` is now empty and `_timeout_handle` (read then) is not `None`,
`_timeout_handle.cancel()`; `None` is returned. Every exception propagates at once. -/
def HandleCompletionG7 : Prop :=
  ∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (f : V),
    acHandleCompletion P E n f w =
      match (w.acs n).todo with
      | none => attrErr (.aci n) "_todo" w
      | some t =>
        if w.sets t = [] then (w, .ok .none) else
        bindR (setRemove P t f w) fun _ w1 =>
        bindR (E.disc f (w1.acs n).cur w1) fun _ w2 =>
        bindR (qPutNowait P n f w2) fun _ w3 =>
        if w3.sets t = [] ∧ (w3.acs n).th ≠ .none then
          bindR (P.meth (w3.acs n).th .cancel [] w3) fun _ w4 => (w4, .ok .none)
        else (w3, .ok .none)

theorem handleCompletionG7_proven : HandleCompletionG7 := by
  intro P E w n f
  simp only [acHandleCompletion]
  g7a
  cases h : (w.acs n).todo
  · simp only [bindR_raisedNew]
  · simp only [bindR_ok]
    g7a
    all_goals rfl

/-- **`_handle_timeout()`** (`tasks.py:611-616`), whole body, for every `Ops`, `Env` and world:
`_todo` unbound raises `AttributeError`; else, with `s0` the members of `_todo` now, the loop
`for f in self._todo` (`setIterLoop` over `s0`, each step checking the set's size first:
`RuntimeError('Set changed size during iteration')`) runs for each `f`
`f.remove_done_callback(self._handle_completion)`, the awaited-by edge removed with `_cur_task`
read then, and `self._done.put_nowait(None)`; then `_todo` (read again) is cleared; `None` is
returned. Every exception propagates at once. -/
def HandleTimeoutG7 : Prop :=
  (∀ (P : Ops) (E : Env) (w : CW) (n : Nat),
    acHandleTimeout P E n w =
      match (w.acs n).todo with
      | none => attrErr (.aci n) "_todo" w
      | some t =>
        bindR (setIterLoop t (w.sets t) (htBody P E n) 0 ((w.sets t).length + 1) w) fun _ w1 =>
        match (w1.acs n).todo with
        | none => attrErr (.aci n) "_todo" w1
        | some t' => ({ w1 with sets := upd w1.sets t' [], lay := w1.lay + 1 }, .ok .none)) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (f : V),
    htBody P E n f w =
      bindR (P.meth f .removeDoneCallback [.bound (.aci n) .handleCompletion] w) fun _ w1 =>
      bindR (E.disc f (w1.acs n).cur w1) fun _ w2 => qPutNowait P n .none w2) ∧
  (∀ (w : CW) (t : Nat) (s0 : List V) (body : V → M Unit) (i k : Nat),
    setIterLoop t s0 body i (k + 1) w =
      if (w.sets t).length ≠ s0.length then raisedNew w .runtime [.str "Set changed size during iteration"]
      else if w.sets t ≠ s0 then fuel w
      else match s0[i]? with
        | some f => bindR (body f w) fun _ w1 => setIterLoop t s0 body (i + 1) k w1
        | none => (w, .ok ()))

theorem handleTimeoutG7_proven : HandleTimeoutG7 := by
  refine ⟨fun P E w n => ?_, fun P E w n f => ?_, fun w t s0 body i k => ?_⟩
  · simp only [acHandleTimeout]
    g7a
    cases h : (w.acs n).todo
    · simp only [bindR_raisedNew]
    · simp only [bindR_ok]
      g7a
      congr 1; funext u w1
      cases (w1.acs n).todo <;> rfl
  · simp only [htBody]
    g7a
  · simp only [setIterLoop]
    g7a
    all_goals first | rfl | (cases s0[i]? <;> rfl)

/-! ## Cases and rows -/

/-- **`as_completed` refusing an awaitable** (`tasks.py:690-693`), for every `Ops`, `Env`, world and
timeout: a coroutine of the difftest's class `Co`, a coroutine frame (`async def`), and a
`_PyFuture` each raise `TypeError` naming their type (`Co`, `coroutine`, `Future`) with no object
made; a `list` is accepted (a new iterator `n`, then `__init__`). -/
def AscC : Prop :=
  (∀ (P : Ops) (E : Env) (w : CW) (k : Nat) (t : V), asCompleted P E (.coro k) t w =
    raisedNew w .typeE [.str "expects an iterable of awaitables, not Co"]) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (k : Nat) (t : V), asCompleted P E (.frame k false) t w =
    raisedNew w .typeE [.str "expects an iterable of awaitables, not coroutine"]) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (i : Nat) (t : V), asCompleted P E (.afut i) t w =
    raisedNew w .typeE [.str s!"expects an iterable of awaitables, not {(w.af i).name}"]) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (c : Nat) (t : V), asCompleted P E (.lst c) t w =
    bindR (acInit P E w.nacs (.lst c) t { w with acs := upd w.acs w.nacs {}, nacs := w.nacs + 1 })
      fun _ w1 => (w1, .ok (.aci w.nacs)))

theorem ascC_proven : AscC := by
  refine ⟨fun P E w k t => ?_, fun P E w k t => ?_, fun P E w i t => ?_, fun P E w c t => ?_⟩ <;>
    rw [ascG7_proven] <;> simp [isAwaitableIn, isAwaitable, typeName]

/-- **`__next__` cases** (`tasks.py:604-609`), for every world: `_todo_left = 0` raises
`StopIteration()` and changes nothing else; `_todo_left = k + 1` leaves `k` and returns a new
coroutine frame, not started. -/
def AcNextC : Prop :=
  (∀ (w : CW) (n : Nat), (w.acs n).left = some 0 → acNext n w = raisedNew w .stopIteration []) ∧
  (∀ (w : CW) (n k : Nat), (w.acs n).left = some ((k : Int) + 1) →
    acNext n w =
      let w1 := w.setAC n { w.acs n with left := some k }
      ({ w1 with frames := upd w1.frames w1.nframe { fn := .acWait n true }, nframe := w1.nframe + 1 },
       .ok (.frame w1.nframe false)))

theorem acNextC_proven : AcNextC := by
  refine ⟨fun w n h => ?_, fun w n k h => ?_⟩
  · rw [acNextG7_proven]; simp [leftR, h]
  · rw [acNextG7_proven]
    have h1 : ¬ ((k : Int) + 1 = 0) := by omega
    have h2 : ((k : Int) + 1 > 0) := by omega
    simp [leftR, h, h1, h2]

/-- Row `as_completed` (`tasks.py:642-695`) and `_AsCompletedIterator.__init__` (`:574-589`). -/
def AscRowG7 : Prop := AscG7 ∧ AcInitG7 ∧ AcTodoLG7 ∧ AcAddEachG7 ∧ AscC
theorem ascRowG7_proven : AscRowG7 :=
  ⟨ascG7_proven, acInitG7_proven, acTodoLG7_proven, acAddEachG7_proven, ascC_proven⟩

/-- Row `_AsCompletedIterator.__next__` (`tasks.py:604-609`). -/
def AcNextRowG7 : Prop := AcNextG7 ∧ AcNextC
theorem acNextRowG7_proven : AcNextRowG7 := ⟨acNextG7_proven, acNextC_proven⟩

/-- Row `_AsCompletedIterator._handle_completion` (`tasks.py:618-625`), with the queue's
`put_nowait`. -/
def HandleCompletionRowG7 : Prop := HandleCompletionG7 ∧ PutNowaitG7
theorem handleCompletionRowG7_proven : HandleCompletionRowG7 := ⟨handleCompletionG7_proven, putNowaitG7_proven⟩

/-- Row `_AsCompletedIterator._handle_timeout` (`tasks.py:611-616`), with the queue's
`put_nowait`. -/
def HandleTimeoutRowG7 : Prop := HandleTimeoutG7 ∧ PutNowaitG7
theorem handleTimeoutRowG7_proven : HandleTimeoutRowG7 := ⟨handleTimeoutG7_proven, putNowaitG7_proven⟩

end PyLean.AsyncioFut.H
