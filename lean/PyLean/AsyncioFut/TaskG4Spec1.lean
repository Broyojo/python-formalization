import PyLean.AsyncioFut.TaskG3Spec1
import PyLean.AsyncioFut.TaskG4Diff

/-!
# `tasks.py` group 4, coroutines: `wait` and `_wait`, whole bodies

For every `Ops` (every loop, future, handle and iterator class, raising or re-entrant user code)
and every `Env` (the C or Python module helpers): the exact sequence of calls of `_on_completion`,
of `_wait` from its first line to its first suspension and from there to the next, and of `wait`,
with how every outcome is used and the `finally` on every path. Then, for the difftest's classes
(`opsG4`), results and new worlds in primitive terms for the cases that tell the bodies from
plausible wrong ones.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

open PyLean.Binary64

@[simp] theorem getWCl_run (n : Nat) (w : CW) : getWCl n w = (w, .ok (w.wcl n)) := rfl
@[simp] theorem modWCl_run (n : Nat) (g : WCl → WCl) (w : CW) :
    modWCl n g w = ({ w with wcl := upd w.wcl n (g (w.wcl n)) }, .ok ()) := rfl
@[simp] theorem newWCl_run (c : WCl) (w : CW) :
    newWCl c w = ({ w with wcl := upd w.wcl w.nwcl c, nwcl := w.nwcl + 1 }, .ok w.nwcl) := rfl
@[simp] theorem setElems_set (s : Nat) (w : CW) : setElems (.set s) w = (w, .ok (w.sets s)) := rfl
@[simp] theorem allocSet_run (w : CW) :
    allocSet w = ({ w with sets := upd w.sets w.nset [], nset := w.nset + 1 }, .ok w.nset) := rfl

/-! ## `_on_completion` -/

/-- What `_on_completion` does once it knows whether to wake the waiter (`fire`): if so,
`timeout_handle.cancel()` when the cell holds an object other than `None`, then `waiter.done()`
and, when its truth is false, `waiter.set_result(None)`; in every case
`futures.future_discard_from_awaited_by(f, cur_task)`, then `None` is returned. Each name is read
from cell `n` in the world of its use. -/
def ocTail (P : Ops) (E : Env) (n : Nat) (f : V) (fire : Bool) (w1 : CW) : CW × Except V V :=
  bindR (if fire then
      bindR (if (w1.wcl n).h ≠ .none then bindR (P.meth (w1.wcl n).h .cancel [] w1) fun _ w2 => (w2, .ok ())
             else (w1, .ok ())) fun _ w2 =>
      bindR (P.meth (w2.wcl n).waiter .done [] w2) fun d w3 =>
      bindR (P.truth d w3) fun b w4 =>
      if b then (w4, .ok ())
      else bindR (P.meth (w4.wcl n).waiter .setResult [.none] w4) fun _ w5 => (w5, .ok ())
    else (w1, .ok ())) fun _ w6 =>
  bindR (E.disc f (w6.wcl n).cur w6) fun _ w7 => (w7, .ok .none)

/-- **`_on_completion(f)`** (`tasks.py:510-521`), the closure of a `_wait` call whose cells are
`CW.wcl n`, for every `Ops`, `Env` and world: the cell `counter` is decremented; then, in Python's
order and stopping as soon as the answer is known, `counter <= 0` (the new value), the truth of
`return_when == 'FIRST_COMPLETED'` (`PyObject_RichCompare`, `richCmp`; `return_when` read from the
cell), the truth of `return_when == 'FIRST_EXCEPTION'`, and only then the truth of `f.cancelled()`
(true: no wake-up) and `f.exception() is not None` (identity with `None`); then `ocTail` with the
answer. Every exception of a comparison, a `bool()`, a method or the helper propagates at once,
leaving the rest undone (the counter stays decremented). -/
def OnComplG4 : Prop :=
  ∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (f : V),
    onCompletion P E n f w =
      let w0 : CW := { w with wcl := upd w.wcl n { w.wcl n with counter := (w.wcl n).counter - 1 } }
      bindR (if (w.wcl n).counter - 1 ≤ 0 then (w0, .ok true) else
        bindR (richCmp P (cmpBool P cmpFuel) (w.wcl n).rw (.str "FIRST_COMPLETED") w0) fun r1 w1 =>
        bindR (P.truth r1 w1) fun b1 w2 =>
        if b1 then (w2, .ok true) else
        bindR (richCmp P (cmpBool P cmpFuel) (w2.wcl n).rw (.str "FIRST_EXCEPTION") w2) fun r2 w3 =>
        bindR (P.truth r2 w3) fun b2 w4 =>
        if b2 then
          bindR (P.meth f .cancelled [] w4) fun x w5 =>
          bindR (P.truth x w5) fun b3 w6 =>
          if b3 then (w6, .ok false) else
          bindR (P.meth f .exception [] w6) fun ex w7 => (w7, .ok (decide (ex ≠ .none)))
        else (w4, .ok false))
      (fun fire w' => ocTail P E n f fire w')

macro "os" : tactic => `(tactic| simp [ocWake, ocTail, ocCond, rwIs, onCompletion, run_bind, bindR,
  getWCl_run, modWCl_run, H.M.pure_run, H.M.bind_run, upd_same, *])

theorem ocWake_eq (P : Ops) (E : Env) (n : Nat) (f : V) (fire : Bool) (w : CW) :
    ocWake P E n f fire w = ocTail P E n f fire w := by
  cases fire
  · rcases h4 : E.disc f (w.wcl n).cur w with ⟨w6, e | u⟩ <;> os
  by_cases hh : (w.wcl n).h = .none
  · rcases h1 : P.meth (w.wcl n).waiter .done [] w with ⟨w3, e | d⟩
    · os
    rcases h2 : P.truth d w3 with ⟨w4, e | b⟩
    · os
    cases b
    · rcases h3 : P.meth (w4.wcl n).waiter .setResult [.none] w4 with ⟨w5, e | u⟩
      · os
      rcases h4 : E.disc f (w5.wcl n).cur w5 with ⟨w6, e | u⟩ <;> os
    · rcases h4 : E.disc f (w4.wcl n).cur w4 with ⟨w6, e | u⟩ <;> os
  · rcases h0 : P.meth (w.wcl n).h .cancel [] w with ⟨w2, e | u⟩
    · os
    rcases h1 : P.meth (w2.wcl n).waiter .done [] w2 with ⟨w3, e | d⟩
    · os
    rcases h2 : P.truth d w3 with ⟨w4, e | b⟩
    · os
    cases b
    · rcases h3 : P.meth (w4.wcl n).waiter .setResult [.none] w4 with ⟨w5, e | u⟩
      · os
      rcases h4 : E.disc f (w5.wcl n).cur w5 with ⟨w6, e | u⟩ <;> os
    · rcases h4 : E.disc f (w4.wcl n).cur w4 with ⟨w6, e | u⟩ <;> os

theorem onComplG4_proven : OnComplG4 := by
  intro P E w n f
  have hw : ∀ fire w', ocWake P E n f fire w' = ocTail P E n f fire w' := ocWake_eq P E n f
  simp only [onCompletion, run_bind, modWCl_run, bindR_ok, hw]
  congr 1
  generalize hw0 : ({ w with wcl := upd w.wcl n { w.wcl n with counter := (w.wcl n).counter - 1 } } : CW) = w0
  have hc0 : (w0.wcl n) = { w.wcl n with counter := (w.wcl n).counter - 1 } := by rw [← hw0]; simp
  by_cases hc : (w.wcl n).counter - 1 ≤ 0
  · os
  rcases h1 : richCmp P (cmpBool P cmpFuel) (w.wcl n).rw (.str "FIRST_COMPLETED") w0 with ⟨w1, e | r1⟩
  · os
  rcases h2 : P.truth r1 w1 with ⟨w2, e | b1⟩
  · os
  cases b1
  · rcases h3 : richCmp P (cmpBool P cmpFuel) (w2.wcl n).rw (.str "FIRST_EXCEPTION") w2 with ⟨w3, e | r2⟩
    · os
    rcases h4 : P.truth r2 w3 with ⟨w4, e | b2⟩
    · os
    cases b2
    · os
    rcases h5 : P.meth f .cancelled [] w4 with ⟨w5, e | x⟩
    · os
    rcases h6 : P.truth x w5 with ⟨w6, e | b3⟩
    · os
    cases b3
    · rcases h7 : P.meth f .exception [] w6 with ⟨w7, e | ex⟩ <;> os
    · os
  · os

/-! ## `_wait` -/

section
variable (P : Ops) (E : Env)

/-- `for f in fs: f.add_done_callback(_on_completion); futures.future_add_to_awaited_by(f,
cur_task)` over the members `xs`, `cur_task` read from cell `n` at each step. -/
def addR (n : Nat) : List V → CW → CW × Except V Unit
  | [], w => (w, .ok ())
  | f :: fs, w =>
    bindR (P.meth f .addDoneCallback [.onCompl n] w) fun _ w1 =>
    bindR (E.add f (w1.wcl n).cur w1) fun _ w2 => addR n fs w2

/-- `for f in fs: f.remove_done_callback(_on_completion); futures.future_discard_from_awaited_by(f,
cur_task)`. -/
def remR (n : Nat) : List V → CW → CW × Except V Unit
  | [], w => (w, .ok ())
  | f :: fs, w =>
    bindR (P.meth f .removeDoneCallback [.onCompl n] w) fun _ w1 =>
    bindR (E.disc f (w1.wcl n).cur w1) fun _ w2 => remR n fs w2

/-- `S.add(f)` on the `set` object `S` (`setAdd`: hash, then the lookup; inserted only when no
equal member is found). -/
def addToR (d : Nat) (f : V) (w : CW) : CW × Except V Unit :=
  bindR (setAdd P .res (w.sets d) f w) fun r w1 => match r with
    | some xs => ({ w1 with sets := upd w1.sets d xs, lay := w1.lay + 1 }, .ok ())
    | none => (w1, .ok ())

/-- `for f in fs: if f.done(): done.add(f) else: pending.add(f)`. -/
def partR (d p : Nat) : List V → CW → CW × Except V Unit
  | [], w => (w, .ok ())
  | f :: fs, w =>
    bindR (P.meth f .done [] w) fun x w1 =>
    bindR (P.truth x w1) fun b w2 =>
    bindR (if b then addToR P d f w2 else addToR P p f w2) fun _ w3 => partR d p fs w3

/-- The `finally` (`tasks.py:529-534`) for `fs` the `set` object `s`. -/
def finR (s n : Nat) (w : CW) : CW × Except V Unit :=
  bindR (if (w.wcl n).h ≠ .none then bindR (P.meth (w.wcl n).h .cancel [] w) fun _ w1 => (w1, .ok ())
         else (w, .ok ())) fun _ w1 =>
  remR P E n (w1.sets s) w1

/-- From the outcome of `await waiter` to the next suspension or the end (`tasks.py:527-542`). -/
def wtTail (s n : Nat) : CW × Except V (V × Sum V V) → CW × Except V Step
  | (w1, .ok (it, .inl y)) => (w1, .ok (.yld y (.wtWait it (.set s) n)))
  | (w1, .ok (_, .inr _)) =>
    bindR (finR P E s n w1) fun _ w2 =>
    let w3 : CW := { w2 with sets := upd w2.sets w2.nset [], nset := w2.nset + 1 }
    let w4 : CW := { w3 with sets := upd w3.sets w3.nset [], nset := w3.nset + 1 }
    bindR (partR P w2.nset w3.nset (w4.sets s) w4) fun _ w5 =>
    (w5, .ok (.ret (.tup2 (.set w2.nset) (.set w3.nset))))
  | (w1, .error e) => bindR (finR P E s n w1) fun _ w2 => (w2, .error e)

end

/-- **`_wait(fs, timeout, return_when, loop)`** (`tasks.py:497-542`), whole body, for every `Ops`,
`Env` and world, `fs` a `set` object `s` (its members `CW.sets s` in iteration order).

From the first line: the truth of `fs` (`assert fs`: false gives a fresh `AssertionError('Set of
Futures is empty.')`); `loop.create_future()` (the waiter); when `timeout` is not `None`,
`loop.call_later(timeout, _release_waiter, waiter)` (the function `_release_waiter` itself, the
handle bound to `timeout_handle`; otherwise `timeout_handle` is `None`); `len(fs)`; `current_task()`;
the closure `_on_completion`, a new function object `V.onCompl n` whose cells hold the counter
`len(fs)`, `return_when`, `timeout_handle`, `waiter` and `cur_task`; then for each member, in order,
`f.add_done_callback(_on_completion)` and `futures.future_add_to_awaited_by(f, cur_task)` (each
exception propagating, no `finally` yet); then `await waiter` (the waiter read from its cell) inside
the `try`, and `wtTail` of its outcome: suspended in the `await`; or the `finally`
(`timeout_handle.cancel()` when the cell holds an object other than `None`, then for each member
`f.remove_done_callback(_on_completion)` and `futures.future_discard_from_awaited_by(f, cur_task)`),
then two new sets `done` and `pending`, each member put in `done` when the truth of `f.done()` is
true and in `pending` otherwise (`set.add` with its hash and lookup), and `(done, pending)`
returned; or, when the `await` raises `e`, the `finally` and `e` (an exception from the `finally`
replacing it).

Resumed in `await waiter` with `r`: the iterator is resumed with `r` (`subResume`), and `wtTail` of
that outcome. The loops are `addR`, `remR` and `partR`. -/
def WaitIG4 : Prop :=
  (∀ (P : Ops) (E : Env) (w : CW) (s : Nat) (timeout rw loop : V),
    wtStart P E (.set s) timeout rw loop w =
      bindR (P.truth (.set s) w) fun b w1 =>
      if !b then raisedNew w1 .assertion [.str "Set of Futures is empty."] else
      bindR (P.meth loop .createFuture [] w1) fun waiter w2 =>
      bindR (if timeout ≠ .none then P.meth loop .callLater [timeout, .releaseWaiterFn, waiter] w2
             else (w2, .ok .none)) fun h w3 =>
      bindR (E.cur w3) fun cur w4 =>
      let c : WCl := { counter := (w3.sets s).length, rw := rw, h := h, waiter := waiter, cur := cur }
      let w5 : CW := { w4 with wcl := upd w4.wcl w4.nwcl c, nwcl := w4.nwcl + 1 }
      bindR (addR P E w4.nwcl (w5.sets s) w5) fun _ w6 =>
      wtTail P E s w4.nwcl (awaitFirst P (w6.wcl w4.nwcl).waiter w6)) ∧
  (∀ (P : Ops) (E : Env) (w : CW) (it : V) (s n : Nat) (r : Res),
    wtResume P E (.wtWait it (.set s) n) r w =
      wtTail P E s n (match subResume P it r w with
        | (w1, .ok x) => (w1, .ok (it, x))
        | (w1, .error e) => (w1, .error e)))

theorem addR_eq (P : Ops) (E : Env) (n : Nat) : ∀ (xs : List V) (w : CW),
    wtAddEach P E n xs w = addR P E n xs w
  | [], w => rfl
  | f :: fs, w => by
    simp only [wtAddEach, addR, run_bind, getWCl_run, bindR_ok]
    rcases P.meth f .addDoneCallback [.onCompl n] w with ⟨w1, e | u⟩
    · rfl
    simp only [bindR]
    rcases E.add f (w1.wcl n).cur w1 with ⟨w2, e | u⟩
    · rfl
    exact addR_eq P E n fs w2

theorem remR_eq (P : Ops) (E : Env) (n : Nat) : ∀ (xs : List V) (w : CW),
    wtRemEach P E n xs w = remR P E n xs w
  | [], w => rfl
  | f :: fs, w => by
    simp only [wtRemEach, remR, run_bind, getWCl_run, bindR_ok]
    rcases P.meth f .removeDoneCallback [.onCompl n] w with ⟨w1, e | u⟩
    · rfl
    simp only [bindR]
    rcases E.disc f (w1.wcl n).cur w1 with ⟨w2, e | u⟩
    · rfl
    exact remR_eq P E n fs w2

theorem addToR_eq (P : Ops) (d : Nat) (f : V) (w : CW) : setAddTo P d f w = addToR P d f w := by
  simp only [setAddTo, addToR, run_bind, getW_run, bindR_ok]
  rcases setAdd P .res (w.sets d) f w with ⟨w1, e | r⟩
  · rfl
  cases r <;> rfl

theorem partR_eq (P : Ops) (d p : Nat) : ∀ (xs : List V) (w : CW),
    wtPart P d p xs w = partR P d p xs w
  | [], w => rfl
  | f :: fs, w => by
    simp only [wtPart, partR, run_bind]
    rcases P.meth f .done [] w with ⟨w1, e | x⟩
    · rfl
    simp only [bindR]
    rcases P.truth x w1 with ⟨w2, e | b⟩
    · rfl
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, run_bind, addToR_eq]
      rcases addToR P p f w2 with ⟨w3, e | u⟩
      · rfl
      exact partR_eq P d p fs w3
    · simp only [↓reduceIte, run_bind, addToR_eq]
      rcases addToR P d f w2 with ⟨w3, e | u⟩
      · rfl
      exact partR_eq P d p fs w3

theorem finR_eq (P : Ops) (E : Env) (s n : Nat) (w : CW) : wtFinally P E (.set s) n w = finR P E s n w := by
  simp only [wtFinally, finR, run_bind, getWCl_run, bindR_ok, setElems_set]
  by_cases hh : (w.wcl n).h = .none
  · simp [hh, bindR, run_bind, H.M.pure_run, remR_eq]
  · simp only [hh, ne_eq, not_false_eq_true, ↓reduceIte, run_bind, getWCl_run, bindR_ok]
    rcases P.meth (w.wcl n).h .cancel [] w with ⟨w1, e | u⟩
    · rfl
    simp [bindR, H.M.pure_run, run_bind, remR_eq]

theorem wtTail_eq (P : Ops) (E : Env) (s n : Nat) (r : CW × Except V (V × Sum V V)) :
    (wtAfter P E (.set s) n r.2) r.1 = wtTail P E s n r := by
  rcases r with ⟨w1, e | ⟨it, y | v⟩⟩
  · simp only [wtAfter, wtTail, run_bind, finR_eq]
    rcases finR P E s n w1 with ⟨w2, e' | u⟩ <;> rfl
  · rfl
  · simp only [wtAfter, wtTail, run_bind, finR_eq, allocSet_run, setElems_set, bindR_ok]
    rcases finR P E s n w1 with ⟨w2, e' | u⟩
    · rfl
    simp only [bindR, partR_eq]
    split <;> rfl

theorem waitIG4_proven : WaitIG4 := by
  refine ⟨fun P E w s timeout rw loop => ?_, fun P E w it s n r => ?_⟩
  · simp only [wtStart, run_bind]
    rcases P.truth (.set s) w with ⟨w1, e | b⟩
    · rfl
    cases b
    · simp [bindR, raisedNew, CW.withExc]
    simp only [bindR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind]
    rcases P.meth loop .createFuture [] w1 with ⟨w2, e | waiter⟩
    · rfl
    simp only [bindR]
    have tail : ∀ (h : V) (w3 : CW), (do
          let __do_lift ← setElems (V.set s)
          let cur ← E.cur
          let n ← newWCl { counter := ↑__do_lift.length, rw := rw, h := h, waiter := waiter, cur := cur }
          let __do_lift ← setElems (V.set s)
          wtAddEach P E n __do_lift
          let __do_lift ← getWCl n
          let __do_lift ← capture (awaitFirst P __do_lift.waiter)
          wtAfter P E (V.set s) n __do_lift : M Step) w3 =
        bindR (E.cur w3) fun cur w4 =>
        let c : WCl := { counter := (w3.sets s).length, rw := rw, h := h, waiter := waiter, cur := cur }
        let w5 : CW := { w4 with wcl := upd w4.wcl w4.nwcl c, nwcl := w4.nwcl + 1 }
        bindR (addR P E w4.nwcl (w5.sets s) w5) fun _ w6 =>
        wtTail P E s w4.nwcl (awaitFirst P (w6.wcl w4.nwcl).waiter w6) := by
      intro h w3
      simp only [setElems_set, run_bind, bindR_ok]
      rcases E.cur w3 with ⟨w4, e | cur⟩
      · rfl
      simp only [newWCl_run, bindR, run_bind, setElems_set, addR_eq, getWCl_run, capture_bind]
      rcases addR P E w4.nwcl _ _ with ⟨w6, e | u⟩
      · rfl
      exact wtTail_eq P E s w4.nwcl _
    by_cases ht : timeout = .none
    · subst ht
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, run_bind, H.M.pure_run, bindR_ok]
      exact tail .none w2
    · simp only [ht, ne_eq, not_false_eq_true, ↓reduceIte, run_bind]
      rcases P.meth loop .callLater [timeout, .releaseWaiterFn, waiter] w2 with ⟨w3, e | h⟩
      · rfl
      exact tail h w3
  · simp only [wtResume, capture_bind, awaitAgain, run_bind]
    rw [← wtTail_eq]
    rcases h : subResume P it r w with ⟨w1, e | x⟩ <;> simp [capture, H.M.bind_run, h, H.M.pure_run, bindR]

/-! ## `wait` -/

/-- `return_when in (FIRST_COMPLETED, FIRST_EXCEPTION, ALL_COMPLETED)` (`tuple_contains`): each item,
in order, `PyObject_RichCompareBool(item, return_when, Py_EQ)` (`cmpBool`), stopping at the first
true one. -/
def inRWR (P : Ops) (rw : V) (w : CW) : CW × Except V Bool :=
  bindR (cmpBool P cmpFuel (.str "FIRST_COMPLETED") rw w) fun c1 w1 => if c1 then (w1, .ok true) else
  bindR (cmpBool P cmpFuel (.str "FIRST_EXCEPTION") rw w1) fun c2 w2 => if c2 then (w2, .ok true) else
  cmpBool P cmpFuel (.str "ALL_COMPLETED") rw w2

/-- The members `set(fs)` collects (`set_update_local`): a `set` or `frozenset`'s entries, copied
without user code; otherwise each element of the iteration (`forEach`: the list iterator for a
`list`) is added with `set.add`'s hash and lookup (`setAdd`). -/
def setMemR (P : Ops) (fs : V) (w : CW) : CW × Except V (List V) :=
  match fs with
  | .set j | .fset j => (w, .ok (w.sets j))
  | fs => forEach P fs [] (fun x acc => do
      match ← setAdd P .res acc x with
      | some ys => do
        modW fun w => { w with lay := w.lay + 1 }
        pure ys
      | none => pure acc) w

/-- **`wait(fs, *, timeout=None, return_when=ALL_COMPLETED)`** (`tasks.py:414-441`), whole body, for
every `Ops` and world. From the first line, in source order: `futures.isfuture(fs)` (`isfuture`),
and only when false `coroutines.iscoroutine(fs)`: either true gives a fresh `TypeError('expect a list
of futures, not <type(fs).__name__>')`; then the truth of `fs` (false: `ValueError('Set of
Tasks/Futures is empty.')`); then `return_when in (FIRST_COMPLETED, FIRST_EXCEPTION, ALL_COMPLETED)`
(`inRWR`; false: `str(return_when)` and `ValueError('Invalid return_when value: <it>')`); then
`set(fs)` (`setMemR`), a new set whose members are stored in the order of its first iteration
(`iterOrder` with the world's next iteration rank); if one of them is a coroutine, `TypeError('Passing
coroutines is forbidden, use tasks explicitly.')`; then `events.get_running_loop()` (none:
`RuntimeError('no running event loop')`); then the call `_wait(fs, timeout, return_when, loop)`
makes a new coroutine frame, not started, which `await` resumes with `send(None)` at once
(`subResume`): what it yields is yielded, `wait` suspended in that `await`; what it returns is
returned. Every exception of a step propagates at once. Resumed in the `await`, the `_wait`
coroutine is resumed the same way. -/
def WaitG4 : Prop :=
  (∀ (P : Ops) (w : CW) (fs timeout rw : V),
    waitStart P fs timeout rw w =
      bindR (isfuture P fs w) fun isf w1 =>
      if isf || isCoroutine fs then raisedNew w1 .typeE [.str s!"expect a list of futures, not {typeName w1 fs}"] else
      bindR (P.truth fs w1) fun b w2 =>
      if !b then raisedNew w2 .valueE [.str "Set of Tasks/Futures is empty."] else
      bindR (inRWR P rw w2) fun ok w3 =>
      if !ok then bindR (pyStr P rw w3) fun str w4 => raisedNew w4 .valueE [.str s!"Invalid return_when value: {str}"] else
      bindR (setMemR P fs w3) fun xs w4 =>
      let ys := iterOrder w4 w4.nit xs
      let w5 : CW := { w4 with nit := w4.nit + 1, sets := upd w4.sets w4.nset ys, nset := w4.nset + 1 }
      if ys.any isCoroutine then raisedNew w5 .typeE [.str "Passing coroutines is forbidden, use tasks explicitly."]
      else if w5.running = .none then raisedNew w5 .runtime [.str "no running event loop"]
      else
        let fr : Frame := { fn := .waitI (.set w4.nset) timeout rw w5.running }
        let w6 : CW := { w5 with frames := upd w5.frames w5.nframe fr, nframe := w5.nframe + 1 }
        bindR (subResume P (.frame w5.nframe false) (.send .none) w6) fun x w7 =>
        (w7, .ok (match x with
          | .inl y => .yld y (.wtAw (.frame w5.nframe false))
          | .inr v => .ret v))) ∧
  (∀ (P : Ops) (w : CW) (it : V) (r : Res),
    waitResume P (.wtAw it) r w =
      bindR (subResume P it r w) fun x w1 => (w1, .ok (match x with
        | .inl y => .yld y (.wtAw it)
        | .inr v => .ret v)))

theorem setOf_eq (P : Ops) (fs : V) (w : CW) :
    setOf P fs w = bindR (setMemR P fs w) fun xs w4 =>
      ({ w4 with nit := w4.nit + 1, sets := upd w4.sets w4.nset (iterOrder w4 w4.nit xs), nset := w4.nset + 1 },
        .ok (.set w4.nset)) := by
  have hm : setMem P fs w = setMemR P fs w := by cases fs <;> rfl
  simp only [setOf, run_bind, hm]
  rcases setMemR P fs w with ⟨w4, e | xs⟩
  · rfl
  · rfl

theorem inRWR_eq (P : Ops) (rw : V) (w : CW) : inReturnWhens P rw w = inRWR P rw w := by
  simp only [inReturnWhens, inRWR, run_bind]
  rcases cmpBool P cmpFuel (.str "FIRST_COMPLETED") rw w with ⟨w1, e | c1⟩
  · rfl
  cases c1
  · simp only [bindR, Bool.false_eq_true, ↓reduceIte, run_bind]
    rcases cmpBool P cmpFuel (.str "FIRST_EXCEPTION") rw w1 with ⟨w2, e | c2⟩
    · rfl
    cases c2 <;> rfl
  · rfl

theorem waitG4_proven : WaitG4 := by
  refine ⟨fun P w fs timeout rw => ?_, fun P w it r => ?_⟩
  · simp only [waitStart, run_bind]
    rcases isfuture P fs w with ⟨w1, e | isf⟩
    · rfl
    simp only [bindR]
    by_cases hc : (isf || isCoroutine fs) = true
    · simp [hc, getW_run, H.M.bind_run, raisedNew, CW.withExc]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, run_bind]
    rcases P.truth fs w1 with ⟨w2, e | b⟩
    · rfl
    cases b
    · simp [bindR, raisedNew, CW.withExc]
    simp only [bindR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind, inRWR_eq]
    rcases inRWR P rw w2 with ⟨w3, e | ok⟩
    · rfl
    cases ok
    · simp only [bindR, Bool.not_false, ↓reduceIte, run_bind]
      rcases pyStr P rw w3 with ⟨w4, e | str⟩
      · rfl
      · simp [bindR, raisedNew, CW.withExc]
    simp only [bindR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind, setOf_eq]
    rcases setMemR P fs w3 with ⟨w4, e | xs⟩
    · rfl
    simp only [bindR, setElems_set, upd_same]
    by_cases hco : (iterOrder w4 w4.nit xs).any isCoroutine = true
    · simp only [hco, ↓reduceIte, raiseNew_run]
    simp only [hco, Bool.false_eq_true, ↓reduceIte, run_bind, getW_run, bindR_ok, getRunningLoop]
    by_cases hr : w4.running = .none
    · simp only [hr, ↓reduceIte, raiseNew_run, bindR, run_bind, getW_run, bindR_ok]; rfl
    simp only [hr, ↓reduceIte, H.M.pure_run, bindR_ok, newFrame_run, awaitFirst, getAwaitable,
      getFrame_run, run_bind, upd_same, FrSt.delegating, Bool.false_eq_true, CoFn.isGen]
    rcases subResume P _ (.send .none) _ with ⟨w7, e | x⟩
    · rfl
    · cases x <;> rfl
  · simp only [waitResume, awaitAgain, run_bind]
    rcases subResume P it r w with ⟨w1, e | x⟩
    · rfl
    · cases x <;> rfl

/-! ## Concrete runs, for the difftest's classes (`opsG4`) -/

/-- The module helpers with `_asyncio` (`Modules/_asynciomodule.c:4162-4204`): the C
`future_add_to_awaited_by`/`future_discard_from_awaited_by` do nothing unless both arguments are C
futures or tasks (none here); `current_task()` gives `cur`. -/
def envC (cur : V) : Env := { add := fun _ _ => pure .none, disc := discC, cur := pure cur }

/-- The world with cell record `n` replaced. -/
def CW.setWcl (w : CW) (n : Nat) (c : WCl) : CW := { w with wcl := upd w.wcl n c }

@[simp] theorem opsG4_meth (k : Nat) : (opsG4 (k + 1)).meth = methG3 (opsG4 k) := rfl
@[simp] theorem opsG4_callF (k : Nat) : (opsG4 (k + 1)).callF = callG4 (opsG4 k) := rfl
@[simp] theorem opsG4_truth (k : Nat) : (opsG4 (k + 1)).truth = truthG4 := rfl
@[simp] theorem opsG4_getA (k : Nat) : (opsG4 (k + 1)).getA = getA0 := rfl
@[simp] theorem truthG4_bool (b : Bool) (w : CW) : truthG4 (.bool b) w = (w, .ok b) := by
  simp [truthG4, truth0, H.M.bind_run, getW_run]

theorem methG3_plain (P : Ops) (w : CW) (i : Nat) (m : Meth) (args : List V) (hg : (w.gf i).isGF = false)
    (hm : m ≠ .await_ ∧ m ≠ .removeDoneCallback ∧ m ≠ .le ∧ m ≠ .asDouble) :
    methG3 P (.afut i) m args w = methT P (.afut i) m args w := by
  have : methG3 P (.afut i) m args w = methG P (.afut i) m args w := by
    unfold methG3
    simp only [H.M.bind_run, getW_run]
    rcases m <;> simp_all <;> rcases args with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl
  rw [this, methG_plain _ _ _ _ _ hg]

theorem g4_cancelled (P : Ops) (w : CW) (i : Nat) (hg : (w.gf i).isGF = false) :
    methG3 P (.afut i) .cancelled [] w = (w, .ok (.bool ((w.af i).st = .cancelled))) := by
  rw [methG3_plain _ _ _ _ _ hg (by simp)]
  by_cases ht : (w.tk i).isTask = true <;>
    simp [methT, ht, meth0, afCancelled, H.M.bind_run, getW_run, getAF_run, H.M.pure_run]

theorem g4_done (P : Ops) (w : CW) (i : Nat) :
    methG3 P (.afut i) .done [] w = (w, .ok (.bool ((w.af i).st ≠ .pending))) := by
  rw [methG3_done]; exact methG_done P w i

theorem g4_exception_fin (P : Ops) (w : CW) (i : Nat) (hg : (w.gf i).isGF = false)
    (hs : (w.af i).st = .finished) :
    methG3 P (.afut i) .exception [] w = (w.setAF i { w.af i with logTb := false }, .ok (w.af i).exc) := by
  rw [methG3_plain _ _ _ _ _ hg (by simp)]
  by_cases ht : (w.tk i).isTask = true <;>
    simp [methT, ht, meth0, afException, hs, H.M.bind_run, getW_run, getAF_run, modAF_run, H.M.pure_run,
      CW.setAF]

/-- `waiter.set_result(None)` on a plain pending future whose callbacks list is empty: the result,
then the state, then `__schedule_callbacks` with nothing to schedule. -/
theorem g4_setResult_empty (k : Nat) (w : CW) (i r : Nat) (v : V) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = false) (hs : (w.af i).st = .pending) (hc : (w.af i).cbs = some r)
    (hl : w.cbl r = []) :
    methG3 (opsG4 (k + 1)) (.afut i) .setResult [v] w =
      (w.setAF i { w.af i with result := v, st := .finished }, .ok .none) := by
  rw [methG3_plain _ _ _ _ _ hg (by simp)]
  simp [methT, ht, meth0, afSetResult, hs, H.M.bind_run, getW_run, getAF_run, modAF_run, H.M.pure_run,
    CW.setAF, upd_upd]
  rw [methG3_plain _ _ _ _ _ (by simpa [CW.setAF] using hg) (by simp)]
  simp [methT, CW.setAF, ht, meth0, afSchedule, hc, hl, H.M.bind_run, getW_run, getAF_run, getCbl,
    H.M.pure_run, upd_upd]

theorem g4_setResult_empty2 (m : Nat) (w : CW) (i r : Nat) (v : V) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = false) (hs : (w.af i).st = .pending) (hc : (w.af i).cbs = some r)
    (hl : w.cbl r = []) :
    methG3 (opsG4 (m + 2)) (.afut i) .setResult [v] w =
      (w.setAF i { w.af i with result := v, st := .finished }, .ok .none) :=
  g4_setResult_empty (m + 1) w i r v hg ht hs hc hl

/-- **`_on_completion` on the difftest's classes** (`tasks.py:510-521`), with the `_asyncio` helpers
(`envC`), for every world and closure `n` whose waiter is a plain `Future` `i` (not a `Task` or a
`_GatheringFuture`) and whose counter is `k` before the call:

1. `FIRST_COMPLETED`, `k > 1`, no timeout handle, a pending waiter with no callbacks: the counter
   becomes `k - 1` and the waiter is finished with result `None`;
2. `ALL_COMPLETED`, `k > 1`: only the counter changes, whatever `f` is;
3. `ALL_COMPLETED`, `k = 1` (the last member), a timeout handle (a scheduled, not cancelled
   `TimerHandle` of loop `l`): the counter becomes `0`, the timer is cancelled, the waiter finished;
4. `FIRST_EXCEPTION`, `k > 1`, `f` a cancelled plain future: only the counter changes
   (`f.exception()` is never called, which would raise `CancelledError`);
5. `FIRST_EXCEPTION`, `k > 1`, `f` a finished plain future holding an exception: `f.exception()`
   clears its `_log_traceback`, and the waiter is finished;
6. `FIRST_COMPLETED`, `k > 1`, a waiter already done: only the counter changes (no second
   `set_result`, which would raise `InvalidStateError`). -/
def OnComplC : Prop :=
  (∀ (m : Nat) (w : CW) (n i r : Nat) (k : Int) (c f : V),
    w.wcl n = { counter := k, rw := .str "FIRST_COMPLETED", h := .none, waiter := .afut i, cur := c } →
    1 < k → (w.af i).st = .pending → (w.af i).cbs = some r → w.cbl r = [] →
    (w.tk i).isTask = false → (w.gf i).isGF = false →
    onCompletion (opsG4 (m + 3)) (envC c) n f w =
      (((w.setWcl n { w.wcl n with counter := k - 1 }).setAF i
        { w.af i with result := .none, st := .finished }), .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n : Nat) (k : Int) (h wt c f : V),
    w.wcl n = { counter := k, rw := .str "ALL_COMPLETED", h := h, waiter := wt, cur := c } → 1 < k →
    onCompletion (opsG4 (m + 3)) (envC c) n f w = (w.setWcl n { w.wcl n with counter := k - 1 }, .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n i r t l : Nat) (c f : V),
    w.wcl n = { counter := 1, rw := .str "ALL_COMPLETED", h := .timer t, waiter := .afut i, cur := c } →
    (w.timers t).cancelled = false → (w.timers t).sched = true → (w.timers t).loop = .loop l →
    (w.af i).st = .pending → (w.af i).cbs = some r → w.cbl r = [] →
    (w.tk i).isTask = false → (w.gf i).isGF = false →
    onCompletion (opsG4 (m + 3)) (envC c) n f w =
      ((((w.setWcl n { w.wcl n with counter := 0 }).cancelTimer t l).setAF i
        { w.af i with result := .none, st := .finished }), .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n j : Nat) (k : Int) (h wt c : V),
    w.wcl n = { counter := k, rw := .str "FIRST_EXCEPTION", h := h, waiter := wt, cur := c } → 1 < k →
    (w.af j).st = .cancelled → (w.gf j).isGF = false →
    onCompletion (opsG4 (m + 3)) (envC c) n (.afut j) w =
      (w.setWcl n { w.wcl n with counter := k - 1 }, .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n i j r x : Nat) (k : Int) (c : V),
    w.wcl n = { counter := k, rw := .str "FIRST_EXCEPTION", h := .none, waiter := .afut i, cur := c } →
    1 < k → i ≠ j → (w.af j).st = .finished → (w.af j).exc = .exc x → (w.gf j).isGF = false →
    (w.af i).st = .pending → (w.af i).cbs = some r → w.cbl r = [] →
    (w.tk i).isTask = false → (w.gf i).isGF = false →
    onCompletion (opsG4 (m + 3)) (envC c) n (.afut j) w =
      ((((w.setWcl n { w.wcl n with counter := k - 1 }).setAF j { w.af j with logTb := false }).setAF i
        { w.af i with result := .none, st := .finished }), .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n i : Nat) (k : Int) (c f : V),
    w.wcl n = { counter := k, rw := .str "FIRST_COMPLETED", h := .none, waiter := .afut i, cur := c } →
    1 < k → (w.af i).st ≠ .pending →
    onCompletion (opsG4 (m + 3)) (envC c) n f w = (w.setWcl n { w.wcl n with counter := k - 1 }, .ok .none))

macro "oc" : tactic => `(tactic| simp [onCompletion, ocCond, ocWake, rwIs, richCmp, slotEqI, builtinEq,
  numV, subRev, envC, discC, CW.setWcl, CW.setAF, CW.cancelTimer, run_bind, bindR, H.M.bind_run, H.M.pure_run,
  getW_run, getWCl_run, modWCl_run, upd_same, upd_upd, opsG4_meth, opsG4_truth, truthG4_bool, *])

theorem onComplC_proven : OnComplC := by
  refine ⟨fun m w n i r k c f hw hk hs hc hl ht hg => ?_, fun m w n k h wt c f hw hk => ?_,
    fun m w n i r t l c f hw htc hts htl hs hc hl ht hg => ?_, fun m w n j k h wt c hw hk hs hg => ?_,
    fun m w n i j r x k c hw hk hij hs he hg hsi hci hli hti hgi => ?_, fun m w n i k c f hw hk hs => ?_⟩
  · have hk' : ¬ k - 1 ≤ 0 := by omega
    have hsr := g4_setResult_empty (m + 1) (w.setWcl n { w.wcl n with counter := k - 1 }) i r .none
      (by simpa [CW.setWcl] using hg) (by simpa [CW.setWcl] using ht) (by simpa [CW.setWcl] using hs)
      (by simpa [CW.setWcl] using hc) (by simpa [CW.setWcl] using hl)
    simp only [CW.setWcl, hw] at hsr
    simp [onCompletion, ocCond, ocWake, rwIs, richCmp, slotEqI, builtinEq, numV, subRev, run_bind, run_ite,
      bindR, H.M.pure_run, getW_run, getWCl_run, modWCl_run, upd_same, hw, hk', hs, g4_done, truthG4_bool,
      opsG4_meth, opsG4_truth, hsr, envC, discC, CW.setWcl, CW.setAF]
  · have hk' : ¬ k - 1 ≤ 0 := by omega
    simp [onCompletion, ocCond, ocWake, rwIs, richCmp, slotEqI, builtinEq, numV, subRev, run_bind, run_ite,
      bindR, H.M.pure_run, getW_run, getWCl_run, modWCl_run, upd_same, hw, hk', truthG4_bool,
      opsG4_meth, opsG4_truth, envC, discC, CW.setWcl]
  · simp [onCompletion, ocCond, ocWake, rwIs, run_bind, run_ite, bindR, H.M.pure_run, getW_run, getWCl_run,
      modWCl_run, upd_same, hw, hs, g4_done, truthG4_bool, opsG4_meth, opsG4_truth, methG3_tcancel,
      timerCancel, htc, hts, htl, modLp, getLp, modW_run, envC, discC, CW.setWcl, CW.cancelTimer]
    rw [g4_setResult_empty2 m _ i r .none ?_ ?_ ?_ ?_ ?_]
    all_goals simp [CW.setAF, CW.setWcl, CW.cancelTimer, envC, discC, bindR, run_bind, getWCl_run,
      H.M.pure_run, hw, hts, htl, hg, ht, hs, hc, hl]
  · have hk' : ¬ k - 1 ≤ 0 := by omega
    have hcn := g4_cancelled (opsG4 (m + 2)) (w.setWcl n { w.wcl n with counter := k - 1 }) j
      (by simpa [CW.setWcl] using hg)
    simp only [CW.setWcl, hw] at hcn
    simp [onCompletion, ocCond, ocWake, rwIs, richCmp, slotEqI, builtinEq, numV, subRev, run_bind, run_ite,
      bindR, H.M.pure_run, getW_run, getWCl_run, modWCl_run, upd_same, hw, hk', hs, truthG4_bool,
      opsG4_meth, opsG4_truth, hcn, envC, discC, CW.setWcl]
  · have hk' : ¬ k - 1 ≤ 0 := by omega
    have hji : j ≠ i := Ne.symm hij
    simp [onCompletion, ocCond, ocWake, rwIs, richCmp, slotEqI, builtinEq, numV, subRev, run_bind, run_ite,
      bindR, H.M.pure_run, getW_run, getWCl_run, modWCl_run, upd_same, hw, hk', truthG4_bool,
      opsG4_meth, opsG4_truth, envC, discC, CW.setWcl]
    rw [g4_cancelled _ _ j ?_]
    rotate_left
    · simp [hg]
    simp [hs, bindR, run_bind, H.M.pure_run, getWCl_run, upd_same]
    rw [g4_exception_fin _ _ j ?_ ?_]
    rotate_left
    · simp [hg]
    · simp [hs]
    simp [he, bindR, run_bind, H.M.pure_run, getWCl_run, upd_same, CW.setAF, getW_run, g4_done, upd, hij,
      hji, hsi, truthG4_bool, opsG4_meth]
    rw [g4_setResult_empty2 m _ i r .none ?_ ?_ ?_ ?_ ?_]
    all_goals simp [CW.setAF, CW.setWcl, envC, discC, bindR, run_bind, getWCl_run, H.M.pure_run, hw, upd,
      hij, hji, hgi, hti, hsi, hci, hli, hs]
  · have hk' : ¬ k - 1 ≤ 0 := by omega
    simp [onCompletion, ocCond, ocWake, rwIs, richCmp, slotEqI, builtinEq, numV, subRev, run_bind, run_ite,
      bindR, H.M.pure_run, getW_run, getWCl_run, modWCl_run, upd_same, hw, hk', hs, g4_done, truthG4_bool,
      opsG4_meth, opsG4_truth, envC, discC, CW.setWcl]

/-- **`wait`'s argument checks on the difftest's classes** (`tasks.py:428-433`), for every world,
timeout and `return_when`:

1. a `Future` (whose `_asyncio_future_blocking` is a bool, never `None`: a type invariant, the class
   attribute is `False` and only bools are stored) is refused with `TypeError`, naming its type, before
   anything else is looked at (an invalid `return_when` makes no difference);
2. an empty list is refused with `ValueError('Set of Tasks/Futures is empty.')`, before
   `return_when` is checked (so `return_when='bogus'` still gives this message);
3. a non-empty list with `return_when='bogus'` is refused with
   `ValueError('Invalid return_when value: bogus')`, before `set(fs)` is built. -/
def WaitC : Prop :=
  (∀ (m : Nat) (w : CW) (i : Nat) (t rw : V), (w.af i).blocking ≠ .none →
    waitStart (opsG4 (m + 2)) (.afut i) t rw w =
      raisedNew w .typeE [.str ("expect a list of futures, not " ++ typeName w (.afut i))]) ∧
  (∀ (m : Nat) (w : CW) (l : Nat) (t rw : V), w.lists l = [] →
    waitStart (opsG4 (m + 2)) (.lst l) t rw w = raisedNew w .valueE [.str "Set of Tasks/Futures is empty."]) ∧
  (∀ (m : Nat) (w : CW) (l : Nat) (t : V), w.lists l ≠ [] →
    waitStart (opsG4 (m + 2)) (.lst l) t (.str "bogus") w =
      raisedNew w .valueE [.str "Invalid return_when value: bogus"])

theorem waitC_proven : WaitC := by
  refine ⟨fun m w i t rw hb => ?_, fun m w l t rw hl => ?_, fun m w l t hl => ?_⟩
  · simp [waitStart, isfuture, clsHasBlocking, getA0, getAF_run, hb, run_bind, bindR, H.M.bind_run,
      H.M.pure_run, getW_run, opsG4_getA]
  · simp [waitStart, isfuture, clsHasBlocking, isCoroutine, truthG4, hl, run_bind, bindR, H.M.bind_run,
      H.M.pure_run, getW_run, opsG4_truth]
  · simp [waitStart, isfuture, clsHasBlocking, isCoroutine, truthG4, hl, run_bind, bindR, H.M.bind_run,
      H.M.pure_run, getW_run, opsG4_truth, inReturnWhens, cmpBool, cmpFuel, richCmp, cmpTruth, pyStr,
      slotEqI, builtinEq, truth0, subRev, numV]

theorem isAttrErr_run (x : V) (w : CW) : isAttrErr x w = (w, .ok (isAttrErrIn w x)) := by
  cases x <;> rfl

/-- **`throw()` into a frame suspended in an `await` on an iterator that is not a coroutine frame**
(`_gen_throw`, `Objects/genobject.c:689-725`), for every Ops, Env, world and frame `n` suspended at an
await point (`st.delegating`) on iterator `it`: the frame is marked executing and `it.throw` is
looked up (`PyObject_GetOptionalAttr`, `:692`);

1. the lookup raises `x` that is not an `AttributeError`: the frame goes back to `st` (still
   suspended in the same await, its `finally` blocks not run) and `x` propagates (`:692-696`);
2. the lookup finds `m`: the body is resumed with `m(e)`'s outcome (`:701-716`; `subResume` calls
   `P.callF m [e]`, see `SubResumeG3`);
3. there is no `throw` (an `AttributeError`) and `e` is an exception instance: `e` is raised at the
   await point inside the body (`throw_here`, `:719-725`), so its `except`/`finally` run. -/
def FrameThrowG4 : Prop :=
  ∀ (P : Ops) (E : Env) (w : CW) (n : Nat) (e it : V),
    (w.frames n).st.delegating = true → (w.frames n).st.awIt = it → (∀ a g, it ≠ .frame a g) →
    let fr := w.frames n
    let kind := if fr.fn.isGen then "generator" else "coroutine"
    let w1 : CW := { w with frames := upd w.frames n { fr with st := .running } }
    (∀ w2 x, P.getA it .throw w1 = (w2, .error x) → isAttrErrIn w2 x = false →
      frameResume P E n (.throw e) w =
        ({ w2 with frames := upd w2.frames n { w2.frames n with st := fr.st } }, .error x)) ∧
    (∀ w2 m, P.getA it .throw w1 = (w2, .ok m) →
      frameResume P E n (.throw e) w = runBody n kind (bodyResume P E fr.fn fr.st (.throwM m e)) w2) ∧
    (∀ w2 x j, P.getA it .throw w1 = (w2, .error x) → isAttrErrIn w2 x = true → e = .exc j →
      frameResume P E n (.throw e) w = runBody n kind (bodyResume P E fr.fn fr.st (.raiseAt e)) w2)

theorem frameThrowG4_proven : FrameThrowG4 := by
  intro P E w n e it hd ha hf
  have hfr : ∀ a g, (w.frames n).st.awIt ≠ .frame a g := by rw [ha]; exact hf
  have hnf : (w.frames n).st.awIt.isFrameV = false := by
    rw [ha]; cases it <;> simp_all [V.isFrameV]
  have key : frameResume P E n (.throw e) w = throwDeleg P E n (w.frames n) e it w := by
    unfold frameResume
    simp only [H.M.bind_run, getFrame_run]
    cases hs : (w.frames n).st <;> simp_all [FrSt.delegating, FrSt.awIt]
  refine ⟨fun w2 x hx hna => ?_, fun w2 m hm => ?_, fun w2 x j hx hy he => ?_⟩
  · rw [key]
    simp only [throwDeleg, H.M.bind_run, setFrSt_run, capture_run, hx, isAttrErr_run, hna]
    simp [raise_run, H.M.bind_run]
  · rw [key]
    simp only [throwDeleg, H.M.bind_run, setFrSt_run, capture_run, hm]
  · rw [key]
    subst he
    simp only [throwDeleg, H.M.bind_run, setFrSt_run, capture_run, hx, isAttrErr_run, hy]
    simp

/-- Row `_wait`: the whole body for every Ops and Env (`WaitIG4`), the closure `_on_completion`
(`OnComplG4` generic, `OnComplC` on the difftest's classes). -/
def WaitIRowG4 : Prop := WaitIG4 ∧ OnComplG4 ∧ OnComplC

theorem waitIRowG4_proven : WaitIRowG4 := ⟨waitIG4_proven, onComplG4_proven, onComplC_proven⟩

/-- Row `wait`: the whole body for every Ops (`WaitG4`), its argument checks on the difftest's
classes (`WaitC`). -/
def WaitRowG4 : Prop := WaitG4 ∧ WaitC

theorem waitRowG4_proven : WaitRowG4 := ⟨waitG4_proven, waitC_proven⟩

end PyLean.AsyncioFut.H
