import PyLean.AsyncioFut.HOps

/-!
# `Future` accessors (`Lib/asyncio/futures.py:95-228`), whole bodies

Each statement gives the exact result and the exact new world for every world and every
argument; where the body calls into `type(self)` or user code, for every `Ops` (any override,
any re-entrant or raising behaviour), and then for CPython's own classes (`ops0`) in primitive
terms.
-/

namespace PyLean.AsyncioFut.H

@[simp] theorem ops0_meth (n : Nat) : (ops0 (n + 1)).meth = meth0 (ops0 n) := rfl
@[simp] theorem ops0_callF (n : Nat) : (ops0 (n + 1)).callF = callF0 (ops0 n) := rfl
@[simp] theorem ops0_repr (n : Nat) : (ops0 (n + 1)).repr = repr0 (ops0 n) := rfl
@[simp] theorem ops0_truth (n : Nat) : (ops0 n).truth = truth0 := by cases n <;> rfl
@[simp] theorem ops0_getA (n : Nat) : (ops0 n).getA = getA0 := by cases n <;> rfl
@[simp] theorem ops0_setA (n : Nat) : (ops0 n).setA = setA0 := by cases n <;> rfl
@[simp] theorem ops0_iterL (n : Nat) : (ops0 n).iterL = iterL0 := by cases n <;> rfl
@[simp] theorem ops0_unpack4 (n : Nat) : (ops0 n).unpack4 = unpack0 := by cases n <;> rfl
@[simp] theorem ops0_fmtCb (n : Nat) : (ops0 n).fmtCb = fmtCb0 := by cases n <;> rfl
@[simp] theorem ops0_gel (n : Nat) : (ops0 n).getEventLoop = gel0 := by cases n <;> rfl

/-- The world after allocating exception `r` (`newExc`). -/
def CW.withExc (w : CW) (r : ExcR) : CW := { w with ex := upd w.ex w.nex r, nex := w.nex + 1 }

/-- The world with future `i` replaced. -/
def CW.setAF (w : CW) (i : Nat) (x : AF) : CW := { w with af := upd w.af i x }

/-- `raise C(msg)` from world `w`: the fresh exception object and the world that holds it. -/
def raisedNew {α : Type} (w : CW) (c : ECls) (args : List V) : CW × Except V α :=
  (w.withExc { cls := c, args }, .error (.exc w.nex))

@[simp] theorem raiseNew_run {α} (c : ECls) (m : String) (w : CW) :
    (raiseNew c m : M α) w = raisedNew w c [.str m] := rfl
@[simp] theorem raiseNew0_run {α} (c : ECls) (w : CW) :
    (raiseNew0 c : M α) w = raisedNew w c [] := rfl
@[simp] theorem newExc_run (r : ExcR) (w : CW) :
    newExc r w = (w.withExc r, .ok (.exc w.nex)) := rfl
@[simp] theorem getAF_run (i : Nat) (w : CW) : getAF i w = (w, .ok (w.af i)) := rfl
@[simp] theorem modAF_run (i : Nat) (g : AF → AF) (w : CW) :
    modAF i g w = (w.setAF i (g (w.af i)), .ok ()) := rfl
@[simp] theorem setAF_af_same (w : CW) (i : Nat) (x : AF) : (w.setAF i x).af i = x := by
  simp [CW.setAF]
@[simp] theorem setAF_setAF (w : CW) (i : Nat) (x y : AF) : (w.setAF i x).setAF i y = w.setAF i y := by
  simp only [CW.setAF, CW.mk.injEq, and_true, true_and]
  funext j; by_cases h : j = i <;> simp [upd, h]

/-- The world with list object `r` holding `l` (an in-place change of that list). -/
def CW.setCbl (w : CW) (r : Nat) (l : List (V × V)) : CW := { w with cbl := upd w.cbl r l }

@[simp] theorem getCbl_run (r : Nat) (w : CW) : getCbl r w = (w, .ok (w.cbl r)) := rfl
@[simp] theorem modCbl_run (r : Nat) (g : List (V × V) → List (V × V)) (w : CW) :
    modCbl r g w = (w.setCbl r (g (w.cbl r)), .ok ()) := rfl
@[simp] theorem setCbl_af (w : CW) (r : Nat) (l : List (V × V)) : (w.setCbl r l).af = w.af := rfl
@[simp] theorem setCbl_lp (w : CW) (r : Nat) (l : List (V × V)) : (w.setCbl r l).lp = w.lp := rfl
@[simp] theorem setCbl_cbl_same (w : CW) (r : Nat) (l : List (V × V)) : (w.setCbl r l).cbl r = l := by
  simp [CW.setCbl]
@[simp] theorem setAF_cbl (w : CW) (i : Nat) (x : AF) : (w.setAF i x).cbl = w.cbl := rfl
theorem setCbl_self (w : CW) (r : Nat) : w.setCbl r (w.cbl r) = w := by
  cases w; simp only [CW.setCbl, CW.mk.injEq, and_true, true_and]
  funext j; by_cases h : j = r <;> simp [upd, h]
theorem setCbl_eq_self (w : CW) (r : Nat) (l : List (V × V)) (h : w.cbl r = l) :
    w.setCbl r l = w := by
  subst h; exact setCbl_self w r

/-! ## `Future.cancelled`, `Future.done` -/

/-- **`Future.cancelled`** (`futures.py:185-187`, `return self._state == _CANCELLED`) and
**`Future.done`** (`:191-197`, `return self._state != _PENDING`). For every world and every
future: neither changes the world; `cancelled()` is `True` exactly in state `CANCELLED`, `done()`
exactly in `CANCELLED` and `FINISHED` (the docstring: "Done means either that a result /
exception are available, or that the future was cancelled"). Each state is spelled out, so
`done = (state == FINISHED)` or `cancelled = done` fail a clause. -/
def CancelledSpec : Prop :=
  ∀ (w : CW) (i : Nat),
    ((w.af i).st = .pending → afCancelled i w = (w, .ok (.bool false))) ∧
    ((w.af i).st = .cancelled → afCancelled i w = (w, .ok (.bool true))) ∧
    ((w.af i).st = .finished → afCancelled i w = (w, .ok (.bool false)))

def DoneSpec : Prop :=
  ∀ (w : CW) (i : Nat),
    ((w.af i).st = .pending → afDone i w = (w, .ok (.bool false))) ∧
    ((w.af i).st = .cancelled → afDone i w = (w, .ok (.bool true))) ∧
    ((w.af i).st = .finished → afDone i w = (w, .ok (.bool true)))

theorem cancelledSpec_proven : CancelledSpec := by
  intro w i
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [afCancelled, h, bind, pure]

theorem doneSpec_proven : DoneSpec := by
  intro w i
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [afDone, h, bind, pure]

/-! ## `Future.get_loop` -/

/-- **`Future.get_loop`** (`futures.py:132-137`). For every world and future: if `_loop` is
`None` (a future `__init__` never ran on) it raises a fresh
`RuntimeError("Future object is not initialized.")` and changes nothing else; otherwise it
returns `_loop` itself (any object) and changes nothing. -/
def GetLoopSpec : Prop :=
  ∀ (w : CW) (i : Nat),
    ((w.af i).loop = .none →
      afGetLoop i w = raisedNew w .runtime [.str "Future object is not initialized."]) ∧
    ((w.af i).loop ≠ .none → afGetLoop i w = (w, .ok (w.af i).loop))

theorem getLoopSpec_proven : GetLoopSpec := by
  intro w i
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [afGetLoop, h, bind, pure]

/-! ## `Future._make_cancelled_error` -/

/-- **`Future._make_cancelled_error`** (`futures.py:139-154`). For every world and future:
* a saved `_cancelled_exc` (any object that is not `None`) is returned as is (the same object)
  and the field is reset to `None` (the docstring: "it erases the saved context exception
  value"), nothing else changes;
* otherwise a fresh `asyncio.CancelledError` is created: with no arguments when
  `_cancel_message` is `None`, else with the message as its only argument; nothing else changes.
-/
def MakeCancelledErrorSpec : Prop :=
  ∀ (w : CW) (i : Nat),
    ((w.af i).cancelledExc ≠ .none →
      afMakeCancelledError i w =
        (w.setAF i { w.af i with cancelledExc := .none }, .ok (w.af i).cancelledExc)) ∧
    ((w.af i).cancelledExc = .none → (w.af i).cancelMsg = .none →
      afMakeCancelledError i w = (w.withExc { cls := .cancelled }, .ok (.exc w.nex))) ∧
    ((w.af i).cancelledExc = .none → (w.af i).cancelMsg ≠ .none →
      afMakeCancelledError i w =
        (w.withExc { cls := .cancelled, args := [(w.af i).cancelMsg] }, .ok (.exc w.nex)))

theorem makeCancelledErrorSpec_proven : MakeCancelledErrorSpec := by
  intro w i
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp [afMakeCancelledError, h, bind, pure]
  · simp [afMakeCancelledError, h1, h2, bind, pure]
  · simp [afMakeCancelledError, h1, h2, bind, pure]

/-! ## `Future._log_traceback` setter -/

/-- **`Future._log_traceback` setter** (`futures.py:120-124`). For every world, future, value
and every `bool()` (`P.truth`, which may run a raising or re-entrant `__bool__`): `bool(val)` is
computed first; if it raises, that exception propagates and the field is not written; if it is
true, a fresh `ValueError('_log_traceback can only be set to False')` is raised and the field is
not written; if false, `__log_traceback` becomes `False` (on the world `bool()` left) and the
setter returns `None`. For CPython's own `bool` (`ops0`): `None`, `False`, `0`, `''` and empty
sets are false; every other modelled object is true. -/
def SetLogTbSpec : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (val : V),
    afSetLogTb P i val w =
      match P.truth val w with
      | (w1, .error e) => (w1, .error e)
      | (w1, .ok true) => raisedNew w1 .valueE [.str "_log_traceback can only be set to False"]
      | (w1, .ok false) => (w1.setAF i { w1.af i with logTb := false }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (val : V),
    (ops0 n).truth val w =
      (w, .ok (match val with
        | .none => false
        | .bool b => b
        | .int k => decide (k ≠ 0)
        | .str s => decide (s ≠ "")
        | .set s | .fset s => !(w.sets s).isEmpty
        | _ => true)))

theorem setLogTbSpec_proven : SetLogTbSpec := by
  refine ⟨fun P w i val => ?_, fun n w i val => ?_⟩
  · simp only [afSetLogTb, M.bind_run]
    rcases P.truth val w with ⟨w1, e | b⟩
    · rfl
    · cases b <;> rfl
  · simp only [ops0_truth, truth0, M.bind_run, getW_run]
    cases val <;> rfl

end PyLean.AsyncioFut.H
