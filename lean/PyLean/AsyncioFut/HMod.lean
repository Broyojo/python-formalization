import PyLean.AsyncioFut.HFut2

/-!
# Module functions of `Lib/asyncio/futures.py` (`:311-466`), whole bodies

Each entry states, for every `Ops` (every receiver class, any override, any raising or
re-entrant method, `__bool__`, attribute), the exact sequence of calls the body makes and how
each outcome is used; then, for CPython's own classes (`ops0`), the result and the new world in
primitive terms. `bindR r k` is "run `r`; on success continue with `k`; an exception
propagates with the world it left".
-/

namespace PyLean.AsyncioFut.H

def bindR {α β : Type} (r : CW × Except V α) (k : α → CW → CW × Except V β) : CW × Except V β :=
  match r with
  | (w, .ok a) => k a w
  | (w, .error e) => (w, .error e)

@[simp] theorem capture_bind {α β : Type} (m : M α) (k : Except V α → M β) (w : CW) :
    (capture m >>= k) w = k (m w).2 (m w).1 := rfl

/-- `isinstance(e, AttributeError)` in world `w`. -/
def isAttrErrIn (w : CW) : V → Bool
  | .exc j => (w.ex j).cls = .attribute
  | _ => false

theorem setAF_self (w : CW) (i : Nat) : w.setAF i (w.af i) = w := by
  simp only [CW.setAF, upd_self]

theorem afSchedule_open (n : Nat) (w : CW) (i l : Nat) (cbs : List (V × V))
    (hl : (w.af i).loop = .loop l) (hc : (w.af i).cbs = some cbs) (ho : (w.lp l).closed = false) :
    afSchedule (ops0 (n + 1)) i w =
      ((w.setAF i { w.af i with cbs := some [] }).addReady l (cbs.map (hdOf i)), .ok .none) := by
  cases cbs with
  | nil =>
    have : { w.af i with cbs := some [] } = w.af i := by
      cases h : w.af i; simp_all
    simp [afSchedule, hc, this, setAF_self, CW.addReady, upd_self, pure]
  | cons c rest =>
    simp only [afSchedule, M.bind_run, getAF_run, hc, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, modAF_run]
    rw [schedEach_open n i l _ _ (by simp [hl]) (by simpa [CW.setAF] using ho)]
    rfl

/-! ## `_get_loop` -/

/-- **`_get_loop`** (`futures.py:311-320`). For every `Ops` and every object `fut`: the
attribute `fut.get_loop` is looked up first; if that raises an `AttributeError` (and only
then) the result is the lookup `fut._loop`, otherwise the lookup's exception propagates; if the
lookup succeeds, the bound object is called with no arguments and its result or exception is
the outcome (an `AttributeError` raised inside `get_loop()` is not caught: it is in the `else`
branch). For CPython's classes (`ops0`): a `_PyFuture` goes through `Future.get_loop` (its loop,
or `RuntimeError` when uninitialised); a `concurrent.futures.Future` has neither attribute, so
the second `AttributeError` (for `_loop`) is raised, after the first was created and caught. -/
def GetLoopHSpec : Prop :=
  (∀ (P : Ops) (w : CW) (fut : V),
    getLoopH P fut w =
      match P.getA fut .getLoop w with
      | (w1, .ok g) => P.callF g [] w1
      | (w1, .error e) => if isAttrErrIn w1 e then P.getA fut .loop w1 else (w1, .error e)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), getLoopH (ops0 (n + 2)) (.afut i) w = afGetLoop i w) ∧
  (∀ (n : Nat) (w : CW) (j : Nat),
    getLoopH (ops0 (n + 2)) (.cfut j) w =
      raisedNew (w.withExc { cls := .attribute, args := [.str (attrMsg "Future" "get_loop")] })
        .attribute [.str (attrMsg "Future" "_loop")])

theorem getLoopHSpec_proven : GetLoopHSpec := by
  refine ⟨fun P w fut => ?_, fun n w i => ?_, fun n w j => ?_⟩
  · simp only [getLoopH, capture_bind]
    rcases h : P.getA fut .getLoop w with ⟨w1, e | g⟩
    · simp only [isAttrErr, M.bind_run, getW_run]
      cases e <;> simp [isAttrErrIn, pure] <;> split <;> rfl
    · rfl
  · simp [getLoopH, capture, getA0, callF0, meth0, bind, pure]
  · simp [getLoopH, capture, getA0, attrErr, typeName, Attr.pyName, isAttrErr, bind, pure,
      raisedNew, CW.withExc]

/-! ## `_set_result_unless_cancelled` -/

/-- **`_set_result_unless_cancelled`** (`futures.py:323-327`). For every `Ops` and objects
`fut`, `result`: `fut.cancelled()` is called and its result's truth taken (either may raise);
if true, `None` is returned and `set_result` is not called; otherwise `fut.set_result(result)`
is called, its exception propagates and its return value is dropped (`None` is returned).
For a `_PyFuture` (`ops0`): a cancelled future is untouched; a pending one bound to an open
loop gets the result, `FINISHED`, and its callbacks scheduled in order. -/
def SetResultUnlessCancelledSpec : Prop :=
  (∀ (P : Ops) (w : CW) (fut result : V),
    setResultUnlessCancelled P fut result w =
      bindR (P.meth fut .cancelled [] w) fun c w1 =>
      bindR (P.truth c w1) fun b w2 =>
      if b then (w2, .ok .none)
      else bindR (P.meth fut .setResult [result] w2) fun _ w3 => (w3, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (v : V),
    (w.af i).st = .cancelled →
      setResultUnlessCancelled (ops0 (n + 3)) (.afut i) v w = (w, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat) (v : V) (cbs : List (V × V)),
    (w.af i).st = .pending → (w.af i).loop = .loop l → (w.af i).cbs = some cbs →
    (w.lp l).closed = false →
      setResultUnlessCancelled (ops0 (n + 3)) (.afut i) v w =
        ((w.setAF i { w.af i with result := v, st := .finished, cbs := some [] }).addReady l
          (cbs.map (hdOf i)), .ok .none))

theorem setResultUnlessCancelledSpec_proven : SetResultUnlessCancelledSpec := by
  refine ⟨fun P w fut result => ?_, fun n w i v h => ?_, fun n w i l v cbs hp hl hc ho => ?_⟩
  · simp only [setResultUnlessCancelled, M.bind_run, bindR]
    rcases P.meth fut .cancelled [] w with ⟨w1, e | c⟩
    · rfl
    · simp only
      rcases P.truth c w1 with ⟨w2, e | b⟩
      · rfl
      · cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, M.bind_run]
          rcases P.meth fut .setResult [result] w2 with ⟨w3, e | _⟩ <;> rfl
        · rfl
  · simp [setResultUnlessCancelled, meth0, afCancelled, truth0, h, bind, pure]
  · simp only [setResultUnlessCancelled, M.bind_run, ops0_meth, meth0, afCancelled, getAF_run, hp,
      M.pure_run, ops0_truth, truth0, getW_run, reduceCtorEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, afSetResult, ne_eq, not_true_eq_false, modAF_run, setAF_af_same, setAF_setAF]
    rw [afSchedule_open n _ i l cbs (by simpa using hl) (by simpa using hc) (by simpa [CW.setAF] using ho)]
    simp [setAF_setAF]

/-! ## `_convert_future_exc` -/

/-- **`_convert_future_exc`** (`futures.py:330-337`). For every world and every object `exc`:
an exception whose class is exactly `concurrent.futures.CancelledError` becomes a fresh
`asyncio.CancelledError` with the same `args` and `__traceback__`; exactly
`concurrent.futures.InvalidStateError` becomes a fresh `asyncio.InvalidStateError` likewise;
every other object, a subclass of those two included, is returned itself and nothing changes.
-/
def ConvertSpec : Prop :=
  ∀ (w : CW) (exc : V),
    (∀ j, exc = .exc j → (w.ex j).cls = .cfCancelled →
      convertFutureExc exc w =
        (w.withExc { cls := .cancelled, args := (w.ex j).args, tb := (w.ex j).tb }, .ok (.exc w.nex))) ∧
    (∀ j, exc = .exc j → (w.ex j).cls = .cfInvalidState →
      convertFutureExc exc w =
        (w.withExc { cls := .invalidState, args := (w.ex j).args, tb := (w.ex j).tb },
         .ok (.exc w.nex))) ∧
    ((∀ j, exc = .exc j → (w.ex j).cls ≠ .cfCancelled ∧ (w.ex j).cls ≠ .cfInvalidState) →
      convertFutureExc exc w = (w, .ok exc))

theorem convertSpec_proven : ConvertSpec := by
  intro w exc
  refine ⟨fun j hj hc => ?_, fun j hj hc => ?_, fun h => ?_⟩
  · subst hj; simp [convertFutureExc, hc, bind]
  · subst hj; simp [convertFutureExc, hc, bind]
  · cases exc with
    | exc j =>
      obtain ⟨h1, h2⟩ := h j rfl
      simp [convertFutureExc, h1, h2, bind, pure]
    | _ => simp [convertFutureExc, bind, pure]

end PyLean.AsyncioFut.H
