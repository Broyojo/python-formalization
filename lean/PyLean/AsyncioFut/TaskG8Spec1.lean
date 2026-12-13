import PyLean.AsyncioFut.TaskG8Diff
import PyLean.AsyncioFut.TaskG7Spec2

/-!
# `tasks.py` group 8: `Task.__repr__`, `get_stack`, `print_stack`, whole bodies for every `Ops`/`G8`

For every `Ops` and every `G8` (every attribute lookup, `format`, comparison, `write`, `linecache`
and `traceback` answer: raising, re-entrant or changing between two lookups) and every world: each
function of the group as the exact sequence of the calls it makes, with their arguments, the world
each one sees, every branch and every failure path (an exception of any call propagates at once,
with the world that call left). The helpers' unfoldings come first; every row's theorem uses only
them and the operations.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

/-! ## Helpers -/

theorem bindR_ite' {α β : Type} {c : Prop} [Decidable c] (x y : CW × Except V α)
    (k : α → CW → CW × Except V β) :
    bindR (if c then x else y) k = if c then bindR x k else bindR y k := by split <;> rfl

/-- `hasattr(o, name)`: the lookup's value gives `True`; an `AttributeError` gives `False` (the world
the lookup left); any other exception propagates. -/
def HasattrG8 : Prop :=
  ∀ (G : G8) (w : CW) (o : V) (name : String),
    hasattr8 G o name w =
      match G.ga o name w with
      | (w1, .ok _) => (w1, .ok true)
      | (w1, .error e) => if isAttrErrIn w1 e then (w1, .ok false) else (w1, .error e)

theorem hasattrG8_proven : HasattrG8 := by
  intro G w o name
  simp only [hasattr8, run_bind, capture_run, bindR_ok, run_ite, getW_run, H.M.pure_run]
  rcases G.ga o name w with ⟨w1, e | v⟩
  · simp only [run_bind, isAttrErr_run, bindR_ok, run_ite, getW_run, H.M.pure_run]
    cases isAttrErrIn w1 e <;> rfl
  · rfl

/-- `hasattr(o, name) and o.name` as a condition: `hasattr`, then (when true) a second lookup and
its truth. -/
def HasTruthyG8 : Prop :=
  ∀ (P : Ops) (G : G8) (w : CW) (o : V) (name : String),
    hasTruthy P G o name w =
      bindR (hasattr8 G o name w) fun b w1 =>
      if b then bindR (G.ga o name w1) fun v w2 => P.truth v w2 else (w1, .ok false)

theorem hasTruthyG8_proven : HasTruthyG8 := by
  intro P G w o name
  simp only [hasTruthy, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, bindR_assoc, Bool.true_eq_false]

/-- `get_name(coro)` (`coroutines.py:60-72`): `__qualname__` (looked up a third time) when
`hasattr` and true, else `__name__` the same way, else `<type name without __name__>`; the result
`f'{coro_name}()'`, with `format()` only for a value that is not exactly a `str`. -/
def GetNameG8 : Prop :=
  ∀ (P : Ops) (G : G8) (w : CW) (coro : V),
    fcGetName P G coro w =
      bindR (bindR (hasTruthy P G coro "__qualname__" w) fun b w1 =>
        if b then G.ga coro "__qualname__" w1 else
        bindR (hasTruthy P G coro "__name__" w1) fun b2 w2 =>
        if b2 then G.ga coro "__name__" w2 else
        (w2, .ok (.str s!"<{typeName w2 coro} without __name__>"))) fun nm w3 =>
      bindR (match nm with
        | .str s => (w3, .ok s)
        | v => G.fmt v w3) fun s w4 => (w4, .ok s!"{s}()")

theorem getNameG8_proven : GetNameG8 := by
  intro P G w coro
  simp only [fcGetName, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok]
  rcases hasTruthy P G coro "__qualname__" w with ⟨w1, e | b⟩
  · rfl
  · cases b
    · simp only [bindR_ok, Bool.false_eq_true, ↓reduceIte, run_ite, run_bind, getW_run, H.M.pure_run]
      rcases hasTruthy P G coro "__name__" w1 with ⟨w2, e | b2⟩
      · rfl
      · cases b2
        · simp only [bindR_ok, Bool.false_eq_true, ↓reduceIte, getW_run, H.M.pure_run, fmtS, run_bind, run_ite]
        · simp only [bindR_ok, ↓reduceIte, run_bind, run_ite, getW_run, H.M.pure_run]
          rcases G.ga coro "__name__" w2 with ⟨w3, e | v⟩
          · rfl
          · cases v <;> rfl
    · simp only [bindR_ok, ↓reduceIte, run_bind, run_ite, getW_run, H.M.pure_run]
      rcases G.ga coro "__qualname__" w1 with ⟨w3, e | v⟩
      · rfl
      · cases v <;> rfl

/-- `is_running(coro)` (`coroutines.py:74-81`). -/
def IsRunningG8 : Prop :=
  ∀ (G : G8) (w : CW) (coro : V),
    fcIsRunning G coro w =
      match G.ga coro "cr_running" w with
      | (w1, .ok v) => (w1, .ok v)
      | (w1, .error e) =>
        if isAttrErrIn w1 e then
          match G.ga coro "gi_running" w1 with
          | (w2, .ok v) => (w2, .ok v)
          | (w2, .error e2) => if isAttrErrIn w2 e2 then (w2, .ok (.bool false)) else (w2, .error e2)
        else (w1, .error e)

theorem isRunningG8_proven : IsRunningG8 := by
  intro G w coro
  simp only [fcIsRunning, run_bind, capture_run, bindR_ok, run_ite, getW_run, H.M.pure_run]
  rcases G.ga coro "cr_running" w with ⟨w1, e | v⟩
  · simp only [run_bind, isAttrErr_run, bindR_ok, run_ite, getW_run, H.M.pure_run]
    cases isAttrErrIn w1 e
    · rfl
    · simp only [↓reduceIte, run_bind, capture_run, bindR_ok, run_ite, getW_run, H.M.pure_run]
      rcases G.ga coro "gi_running" w1 with ⟨w2, e2 | v2⟩
      · simp only [run_bind, isAttrErr_run, bindR_ok, run_ite, getW_run, H.M.pure_run]
        cases isAttrErrIn w2 e2 <;> rfl
      · rfl
  · rfl

/-- The `if hasattr(coro, a) and coro.a: x = coro.a / elif hasattr(coro, b) and coro.b: x = coro.b`
selections of `_format_coroutine` (`coroutines.py:83-87, 98-102`): `None` when neither holds. -/
def sel2 (P : Ops) (G : G8) (coro : V) (a b : String) (w : CW) : CW × Except V V :=
  bindR (hasTruthy P G coro a w) fun t w1 =>
  if t then G.ga coro a w1 else
  bindR (hasTruthy P G coro b w1) fun t2 w2 =>
  if t2 then G.ga coro b w2 else (w2, .ok .none)

/-- **`_format_coroutine(coro)`** (`coroutines.py:57-118`), whole body: an object `iscoroutine`
rejects fails the `assert` (`AssertionError()`, nothing looked up); `coro_code` is `cr_code`, else
`gi_code`, else `None` (`sel2`); `coro_name = get_name(coro)`; a false `coro_code`: `is_running` and
its truth give `'<name> running'` or `'<name>'`; otherwise `coro_frame` is `gi_frame`, else
`cr_frame`, else `None`, then `coro_code.co_filename` and its truth (false: `'<empty co_filename>'`),
then with a frame (`is not None`) `coro_frame.f_lineno` and `'<name> running at <filename>:<lineno>'`,
without one `coro_code.co_firstlineno` and `'<name> done, defined at <filename>:<lineno>'` (each field
`format()`ted unless an exact `str`, filename first). -/
def FormatCoroG8 : Prop :=
  ∀ (P : Ops) (G : G8) (w : CW) (coro : V),
    formatCoro P G coro w =
      if isCoroutine coro = false then raisedNew w .assertion [] else
      bindR (sel2 P G coro "cr_code" "gi_code" w) fun code w1 =>
      bindR (fcGetName P G coro w1) fun name w2 =>
      bindR (P.truth code w2) fun tc w3 =>
      if !tc then
        bindR (fcIsRunning G coro w3) fun r w4 =>
        bindR (P.truth r w4) fun tr w5 =>
        if tr then (w5, .ok s!"{name} running") else (w5, .ok name)
      else
        bindR (sel2 P G coro "gi_frame" "cr_frame" w3) fun frame w4 =>
        bindR (G.ga code "co_filename" w4) fun fv w5 =>
        bindR (P.truth fv w5) fun tf w6 =>
        let filename := if tf then fv else .str "<empty co_filename>"
        if frame ≠ .none then
          bindR (G.ga frame "f_lineno" w6) fun ln w7 =>
          bindR (fmtS G filename w7) fun a w8 =>
          bindR (fmtS G ln w8) fun b w9 =>
          (w9, .ok s!"{name} running at {a}:{b}")
        else
          bindR (G.ga code "co_firstlineno" w6) fun ln w7 =>
          bindR (fmtS G filename w7) fun a w8 =>
          bindR (fmtS G ln w8) fun b w9 =>
          (w9, .ok s!"{name} done, defined at {a}:{b}")


theorem formatCoroG8_proven : FormatCoroG8 := by
  intro P G w coro
  cases hc : isCoroutine coro
  · simp [formatCoro, assertT, hc, raisedNew, raiseNew0_run, run_bind]
  · simp only [formatCoro, assertT, hc, sel2, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, bindR_assoc, Bool.true_eq_false]

/-! ## `Task.__repr__` -/

/-- `'name=%r' % v`. -/
def PctNameG8 : Prop :=
  ∀ (P : Ops) (w : CW) (v : V),
    pctName P v w =
      match v with
      | .tup2 a _ =>
        bindR (P.repr a w) fun _ w1 =>
          raisedNew w1 .typeE [.str "not all arguments converted during string formatting (required 1, got 2)"]
      | .tup4 a _ _ _ =>
        bindR (P.repr a w) fun _ w1 =>
          raisedNew w1 .typeE [.str "not all arguments converted during string formatting (required 1, got 4)"]
      | v => bindR (P.repr v w) fun r w1 => (w1, .ok s!"name={r}")

theorem pctNameG8_proven : PctNameG8 := by
  intro P w v
  cases v <;> simp only [pctName, run_bind, raiseNew_run, H.M.pure_run] <;> rfl

/-- **`_task_repr_info(task)`** (`base_tasks.py:9-25`), whole body: `_future_repr_info(task)`
(`reprInfo`); `task.cancelling()` and its truth, and only when true `task.done()` and its truth
(false: `info[0] = 'cancelling'`); `task.get_name()` and `'name=%r' %` of it, inserted at 1;
`task._fut_waiter` not `None`: its `repr` inserted at 2 as `wait_for=`; `task._coro` (read now) and
its truth; true: `_format_coroutine(task._coro)` (the attribute read again after the truth test),
inserted at 2 as `coro=<...>`. -/
def TaskReprInfoG8 : Prop :=
  ∀ (P : Ops) (G : G8) (w : CW) (i : Nat),
    taskReprInfo P G i w =
      bindR (reprInfo P i w) fun info w1 =>
      bindR (P.meth (.afut i) .cancelling [] w1) fun c w2 =>
      bindR (P.truth c w2) fun tc w3 =>
      bindR (if tc then
          bindR (P.meth (.afut i) .done [] w3) fun d w4 =>
          bindR (P.truth d w4) fun td w5 => if td then (w5, .ok info) else (w5, .ok (info.set 0 "cancelling"))
        else (w3, .ok info)) fun info w4 =>
      bindR (P.meth (.afut i) .getName [] w4) fun nm w5 =>
      bindR (pctName P nm w5) fun ns w6 =>
      let info := pyInsert info 1 ns
      bindR (if (w6.tk i).waiter ≠ .none then
          bindR (P.repr (w6.tk i).waiter w6) fun r w7 => (w7, .ok (pyInsert info 2 s!"wait_for={r}"))
        else (w6, .ok info)) fun info w7 =>
      bindR (P.truth (w7.tk i).coro w7) fun tco w8 =>
      if tco then
        bindR (formatCoro P G (w8.tk i).coro w8) fun cs w9 => (w9, .ok (pyInsert info 2 s!"coro=<{cs}>"))
      else (w8, .ok info)

theorem taskReprInfoG8_proven : TaskReprInfoG8 := by
  intro P G w i
  simp only [taskReprInfo, getTK, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, bindR_assoc, Bool.true_eq_false]

/-- **`Task.__repr__`** (`tasks.py:137-138`; `base_tasks._task_repr`, `base_tasks.py:28-31`, under
`reprlib.recursive_repr()`, `Lib/reprlib.py:12-30`), whole body: a task whose `repr` is already
running gives `'...'` and changes nothing; otherwise the key is added, `_task_repr_info(task)` runs,
the key is removed whatever happened (`finally`), and the result is
`'<' + type(task).__name__ + ' ' + ' '.join(info) + '>'` (the class name read after the info) or
the exception of `_task_repr_info`. -/
def TaskReprG8 : Prop :=
  ∀ (P : Ops) (G : G8) (w : CW) (i : Nat),
    taskRepr P G i w =
      if i ∈ w.trOn then (w, .ok "...") else
      match taskReprInfo P G i { w with trOn := i :: w.trOn } with
      | (w1, .ok info) =>
        ({ w1 with trOn := w1.trOn.erase i }, .ok s!"<{typeName w1 (.afut i)} {" ".intercalate info}>")
      | (w1, .error e) => ({ w1 with trOn := w1.trOn.erase i }, .error e)

theorem taskReprG8_proven : TaskReprG8 := by
  intro P G w i
  simp only [taskRepr, run_bind, getW_run, bindR_ok, run_ite, H.M.pure_run]
  by_cases h : i ∈ w.trOn
  · simp [h]
  · simp only [h, ↓reduceIte, run_bind, modW_run, bindR_ok, capture_run, rethrow_run, run_ite, getW_run, H.M.pure_run]
    rcases taskReprInfo P G i { w with trOn := i :: w.trOn } with ⟨w1, e | info⟩ <;> rfl

/-- Row `Task.__repr__`: the wrapper, `_task_repr_info`, `'name=%r' %`, and `_format_coroutine` with
its helpers, each a whole body for every `Ops`, `G8` and world. -/
def TaskReprRowG8 : Prop :=
  TaskReprG8 ∧ TaskReprInfoG8 ∧ PctNameG8 ∧ FormatCoroG8 ∧ GetNameG8 ∧ IsRunningG8 ∧ HasTruthyG8 ∧
  HasattrG8

theorem taskReprRowG8_proven : TaskReprRowG8 :=
  ⟨taskReprG8_proven, taskReprInfoG8_proven, pctNameG8_proven, formatCoroG8_proven, getNameG8_proven,
   isRunningG8_proven, hasTruthyG8_proven, hasattrG8_proven⟩

end PyLean.AsyncioFut.H
