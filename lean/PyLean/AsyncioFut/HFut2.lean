import PyLean.AsyncioFut.HFut

/-!
# `Future.cancel`, `exception`, `__del__`, `_asyncio_awaited_by` (`Lib/asyncio/futures.py`)
-/

namespace PyLean.AsyncioFut.H

/-! ## `Future.cancel` -/

/-- The handle `call_soon(cb, fut, context=ctx)` appends. -/
def hdOf (i : Nat) (c : V × V) : Hd := { fn := c.1, args := [.afut i], ctx := c.2, ts := false }

/-- Loop `l` with handles `hs` appended to `_ready`. -/
def CW.addReady (w : CW) (l : Nat) (hs : List Hd) : CW :=
  { w with lp := upd w.lp l { w.lp l with ready := (w.lp l).ready ++ hs } }

theorem upd_upd {α : Type} (f : Nat → α) (i : Nat) (x y : α) : upd (upd f i x) i y = upd f i y := by
  funext j; by_cases h : j = i <;> simp [upd, h]

theorem upd_self {α : Type} (f : Nat → α) (i : Nat) : upd f i (f i) = f := by
  funext j; by_cases h : j = i <;> simp [upd, h]

theorem schedEach_open (n i l : Nat) :
    ∀ (cbs : List (V × V)) (w : CW), (w.af i).loop = .loop l → (w.lp l).closed = false →
      schedEach (ops0 (n + 1)) i cbs w = (w.addReady l (cbs.map (hdOf i)), .ok ()) := by
  intro cbs
  induction cbs with
  | nil =>
    intro w _ _
    simp only [schedEach, List.map_nil, List.append_nil, CW.addReady, upd_self]
    rfl
  | cons c rest ih =>
    intro w hl hc
    obtain ⟨cb, ctx⟩ := c
    simp only [schedEach, M.bind_run, getAF_run, hl, ops0_meth, meth0, loopCallSoon, getLp, hc,
      modLp, Bool.false_eq_true, ↓reduceIte, M.pure_run]
    rw [ih]
    · simp [CW.addReady, upd_upd, hdOf, hc]
    · simpa using hl
    · simp [upd, hc]

theorem schedEach_closed (n i l : Nat) (c : V × V) (rest : List (V × V)) (w : CW)
    (hl : (w.af i).loop = .loop l) (hc : (w.lp l).closed = true) :
    schedEach (ops0 (n + 1)) i (c :: rest) w =
      raisedNew w .runtime [.str "Event loop is closed"] := by
  obtain ⟨cb, ctx⟩ := c
  simp [schedEach, hl, meth0, loopCallSoon, getLp, hc, raisedNew, bind]

/-- **`Future.cancel`** (`futures.py:156-169`). For every `Ops` (so every `type(self)`, whose
`_Future__schedule_callbacks` is looked up on it), world, future and message:
* `__log_traceback` is set to `False` first, in every case;
* a future that is not `PENDING` is left otherwise unchanged and `False` is returned;
* a pending one gets `_state = CANCELLED` and `_cancel_message = msg`, then
  `self.__schedule_callbacks()` runs on that world; its exception propagates (the state stays
  cancelled), otherwise `True` is returned on the world it left.

For CPython's `Future` (`ops0`), a pending future bound to loop `l` whose `_callbacks` is list
object `r` holding `cbs`: `__schedule_callbacks` (`:171-183`) empties that list in place and, on an open loop, appends
`(cb, fut, ctx)` for each registered `(cb, ctx)`, in registration order, and `cancel()` returns
`True`; with no callbacks nothing is scheduled even on a closed loop; on a closed loop with
callbacks the first `call_soon` raises `RuntimeError('Event loop is closed')`, the future is
already `CANCELLED` and its callbacks are gone; a future `__init__` never ran on (no
`_callbacks`) is left `CANCELLED` and raises `AttributeError`. -/
def CancelSpec : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (msg : V),
    ((w.af i).st ≠ .pending →
      afCancel P i msg w = (w.setAF i { w.af i with logTb := false }, .ok (.bool false))) ∧
    ((w.af i).st = .pending →
      afCancel P i msg w =
        match P.meth (.afut i) .scheduleCallbacks []
            (w.setAF i { w.af i with logTb := false, st := .cancelled, cancelMsg := msg }) with
        | (w1, .ok _) => (w1, .ok (.bool true))
        | (w1, .error e) => (w1, .error e))) ∧
  (∀ (n : Nat) (w : CW) (i l r : Nat) (msg : V) (cbs : List (V × V)),
    (w.af i).st = .pending → (w.af i).loop = .loop l → (w.af i).cbs = some r → w.cbl r = cbs →
    (cbs = [] → afCancel (ops0 (n + 2)) i msg w =
      (w.setAF i { w.af i with logTb := false, st := .cancelled, cancelMsg := msg },
       .ok (.bool true))) ∧
    ((w.lp l).closed = false →
      afCancel (ops0 (n + 2)) i msg w =
        (((w.setAF i { w.af i with logTb := false, st := .cancelled, cancelMsg := msg }
          ).setCbl r []).addReady l (cbs.map (hdOf i)), .ok (.bool true))) ∧
    ((w.lp l).closed = true → cbs ≠ [] →
      afCancel (ops0 (n + 2)) i msg w =
        raisedNew ((w.setAF i { w.af i with logTb := false, st := .cancelled, cancelMsg := msg }
          ).setCbl r []) .runtime [.str "Event loop is closed"])) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (msg : V),
    (w.af i).st = .pending → (w.af i).cbs = none →
    afCancel (ops0 (n + 2)) i msg w =
      raisedNew (w.setAF i { w.af i with logTb := false, st := .cancelled, cancelMsg := msg })
        .attribute [.str (attrMsg (w.af i).name "_callbacks")])

theorem cancelSpec_proven : CancelSpec := by
  refine ⟨fun P w i msg => ⟨fun h => ?_, fun h => ?_⟩, fun n w i l r msg cbs hp hl hc hr => ?_,
    fun n w i msg hp hc => ?_⟩
  · simp [afCancel, h, bind, pure]
  · simp only [afCancel, M.bind_run, modAF_run, getAF_run, setAF_af_same, h, ne_eq,
      not_true_eq_false, ↓reduceIte, setAF_setAF]
    rcases P.meth (.afut i) .scheduleCallbacks [] _ with ⟨w1, e | v⟩ <;> rfl
  · refine ⟨fun he => ?_, fun ho => ?_, fun hcl hne => ?_⟩
    · subst he
      simp [afCancel, hp, bind, pure, meth0, afSchedule, hc, hr, setAF_setAF]
    · simp only [afCancel, M.bind_run, modAF_run, getAF_run, setAF_af_same, hp, ne_eq,
        not_true_eq_false, ↓reduceIte, setAF_setAF, ops0_meth, meth0, afSchedule, hc, getCbl_run,
        setAF_cbl, hr]
      cases cbs with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, M.pure_run, List.map_nil, CW.addReady,
          List.append_nil, upd_self]
        rw [setCbl_eq_self _ r [] (by simp [hr])]
        try rfl
      | cons c rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, M.bind_run, modCbl_run,
          setAF_cbl, hr]
        rw [schedEach_open n i l _ _ (by simp [hl]) (by simpa [CW.setAF, CW.setCbl] using ho)]
        rfl
    · simp only [afCancel, M.bind_run, modAF_run, getAF_run, setAF_af_same, hp, ne_eq,
        not_true_eq_false, ↓reduceIte, setAF_setAF, ops0_meth, meth0, afSchedule, hc, getCbl_run,
        setAF_cbl, hr]
      cases cbs with
      | nil => exact absurd rfl hne
      | cons c rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, M.bind_run, modCbl_run,
          setAF_cbl, hr]
        rw [schedEach_closed n i l c rest _ (by simp [hl]) (by simpa [CW.setAF, CW.setCbl] using hcl)]
        rfl
  · simp [afCancel, hp, bind, pure, meth0, afSchedule, hc, attrErr, typeName, raisedNew,
      setAF_setAF]

/-! ## `Future.exception` -/

/-- `raise o`. -/
theorem raiseObj_run {α} (o : V) (w : CW) :
    (raiseObj o : M α) w =
      match o with
      | .exc _ => (w, .error o)
      | _ => raisedNew w .typeE [.str "exceptions must derive from BaseException"] := by
  cases o <;> rfl

/-- **`Future.exception`** (`futures.py:215-228`). For every `Ops` (so every `type(self)`, whose
`_make_cancelled_error` is looked up on it), world and future:
* `CANCELLED`: `self._make_cancelled_error()` runs; its exception propagates; its result is
  raised (an object that is not an exception raises `TypeError`); `__log_traceback` is not
  touched;
* `PENDING`: a fresh `InvalidStateError('Exception is not set.')`, nothing else changes;
* `FINISHED`: `__log_traceback` becomes `False` and `_exception` (`None` or the exception) is
  returned.

For CPython's `Future` (`ops0`), on a cancelled future: a saved `_cancelled_exc` that is an
exception is raised itself (and the field cleared); a saved non-exception raises `TypeError`
(field cleared); otherwise a fresh `CancelledError(msg)` (no argument for a `None` message) is
raised. -/
def ExceptionSpec : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat),
    ((w.af i).st = .cancelled →
      afException P i w =
        match P.meth (.afut i) .makeCancelledError [] w with
        | (w1, .ok o) => (raiseObj o : M V) w1
        | (w1, .error e) => (w1, .error e)) ∧
    ((w.af i).st = .pending →
      afException P i w = raisedNew w .invalidState [.str "Exception is not set."]) ∧
    ((w.af i).st = .finished →
      afException P i w = (w.setAF i { w.af i with logTb := false }, .ok (w.af i).exc))) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), (w.af i).st = .cancelled →
    (∀ j, (w.af i).cancelledExc = .exc j → afException (ops0 (n + 1)) i w =
      (w.setAF i { w.af i with cancelledExc := .none }, .error (.exc j))) ∧
    ((w.af i).cancelledExc ≠ .none → (∀ j, (w.af i).cancelledExc ≠ .exc j) →
      afException (ops0 (n + 1)) i w =
        raisedNew (w.setAF i { w.af i with cancelledExc := .none }) .typeE
          [.str "exceptions must derive from BaseException"]) ∧
    ((w.af i).cancelledExc = .none →
      afException (ops0 (n + 1)) i w =
        (w.withExc
            { cls := .cancelled, args := if (w.af i).cancelMsg = .none then [] else [(w.af i).cancelMsg] },
         .error (.exc w.nex))))

theorem exceptionSpec_proven : ExceptionSpec := by
  refine ⟨fun P w i => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun n w i hc => ?_⟩
  · simp only [afException, M.bind_run, getAF_run, h, ↓reduceIte]
    rcases P.meth (.afut i) .makeCancelledError [] w with ⟨w1, e | v⟩ <;> rfl
  · simp [afException, h, bind]
  · simp [afException, h, bind, pure]
  · refine ⟨fun j hj => ?_, fun hn hj => ?_, fun hn => ?_⟩
    · simp [afException, hc, bind, meth0, afMakeCancelledError, hj, raiseObj, pure]
    · simp only [afException, M.bind_run, getAF_run, hc, ↓reduceIte, ops0_meth, meth0,
        afMakeCancelledError, ne_eq, hn, not_false_eq_true, modAF_run, M.pure_run]
      rw [raiseObj_run]
      cases h : (w.af i).cancelledExc <;> simp_all
    · by_cases hm : (w.af i).cancelMsg = .none <;>
        simp [afException, hc, bind, meth0, afMakeCancelledError, hn, hm, raiseObj, pure]

/-! ## `Future.__del__` -/

/-- **`Future.__del__`** (`futures.py:98-112`). For every `Ops` (the loop is any object), world
and future: with `__log_traceback` false it returns at once and changes nothing; otherwise it
calls `self._loop.call_exception_handler(context)` once with
`{'message': '<class name> exception was never retrieved', 'exception': self._exception,
'future': self}` plus `'source_traceback'` exactly when `_source_traceback` is non-empty; an
exception from that call propagates (Python reports it as unraisable), otherwise `None`. For a
loop of this world (`ops0`) the context is appended to the handler's record; with `_loop` `None`
the lookup raises `AttributeError`. -/
def DelSpec : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat),
    ((w.af i).logTb = false → afDel P i w = (w, .ok .none)) ∧
    ((w.af i).logTb = true →
      afDel P i w =
        match P.meth (w.af i).loop .callExceptionHandler
            [.ehctx s!"{(w.af i).name} exception was never retrieved" (w.af i).exc (.afut i)
              (if (w.af i).srcTb.isEmpty then none else some (w.af i).srcTb)] w with
        | (w1, .ok _) => (w1, .ok .none)
        | (w1, .error e) => (w1, .error e))) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat), (w.af i).logTb = true → (w.af i).loop = .loop l →
    afDel (ops0 (n + 1)) i w =
      ({ w with lp := upd w.lp l { w.lp l with handled := (w.lp l).handled ++
          [.ehctx s!"{(w.af i).name} exception was never retrieved" (w.af i).exc (.afut i)
            (if (w.af i).srcTb.isEmpty then none else some (w.af i).srcTb)] } }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), (w.af i).logTb = true → (w.af i).loop = .none →
    afDel (ops0 (n + 1)) i w =
      raisedNew w .attribute [.str (attrMsg "NoneType" "call_exception_handler")])

theorem delSpec_proven : DelSpec := by
  refine ⟨fun P w i => ⟨fun h => ?_, fun h => ?_⟩, fun n w i l h hl => ?_, fun n w i h hl => ?_⟩
  · simp [afDel, h, pure, bind]
  · simp only [afDel, M.bind_run, getAF_run, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases P.meth _ _ _ w with ⟨w1, e | v⟩ <;> rfl
  · simp [afDel, h, hl, bind, pure, meth0, modLp]
  · simp [afDel, h, hl, bind, meth0, attrErr, typeName, raisedNew, Meth.pyName]

/-! ## `Future._asyncio_awaited_by` -/

/-- **`Future._asyncio_awaited_by`** (`futures.py:126-130`). For every `Ops` (iteration of
whatever the attribute holds), world and future: `None` when the attribute is `None`, world
unchanged; otherwise the attribute is read again and iterated, an exception from the iteration
propagates, and the result is a new `frozenset` of exactly the items iterated. For a set of this
world (`ops0`) that is a fresh object holding the set's members: the snapshot is not the set
itself, so a later `add`/`discard` does not change it. -/
def AwaitedBySpec : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat),
    ((w.af i).awaitedBy = .none → afAwaitedBy P i w = (w, .ok .none)) ∧
    ((w.af i).awaitedBy ≠ .none →
      afAwaitedBy P i w =
        match P.iterL (w.af i).awaitedBy w with
        | (w1, .ok xs) => ({ w1 with sets := upd w1.sets w1.nset xs, nset := w1.nset + 1 },
            .ok (.fset w1.nset))
        | (w1, .error e) => (w1, .error e))) ∧
  (∀ (n : Nat) (w : CW) (i s : Nat), (w.af i).awaitedBy = .set s →
    afAwaitedBy (ops0 n) i w =
      ({ w with sets := upd w.sets w.nset (w.sets s), nset := w.nset + 1 }, .ok (.fset w.nset)))

theorem awaitedBySpec_proven : AwaitedBySpec := by
  refine ⟨fun P w i => ⟨fun h => ?_, fun h => ?_⟩, fun n w i s h => ?_⟩
  · simp [afAwaitedBy, h, pure, bind]
  · simp only [afAwaitedBy, M.bind_run, getAF_run, h, ↓reduceIte]
    rcases P.iterL _ w with ⟨w1, e | v⟩ <;> rfl
  · simp [afAwaitedBy, h, bind, pure, iterL0, newFset]

end PyLean.AsyncioFut.H
