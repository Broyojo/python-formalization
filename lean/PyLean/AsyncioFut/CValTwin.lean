import PyLean.AsyncioFut.CValRemove

/-!
Where `_asyncio.Future` and `asyncio.futures._PyFuture` do the same, and where they do not, on the two models (`CVal.lean`, `FutVal.lean`).
`call_soon` is here any function of its arguments and of the rest of the program that may raise, and does nothing to the future.
-/

namespace PyLean.AsyncioFut.CVal

open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

section
variable {L V Fn K R : Type}

/-- The calls out of the C future. Only `call_soon` matters here. -/
def cOut (l0 : L) (cs : Fn → Ctx → R → R × Except Nat Unit) : Out L V Fn K R where
  getEventLoop s := (s, .ok l0)
  getDebug _ s := (s, .ok false)
  extractStack s := (s, .ok none)
  callSoon _ fn ctx s := ({ s with rest := (cs fn ctx s.rest).1 }, (cs fn ctx s.rest).2)
  eq _ _ s := (s, .ok false)
  make _ s := (s, .ok .none)

/-- The calls out of the Python future. -/
def pOut (l0 : L) (cs : Fn → Ctx → R → R × Except Nat Unit) : Val.Out L V Fn K R where
  getEventLoop s := (s, .ok l0)
  getDebug _ s := (s, .ok false)
  callSoon fn ctx s := ({ s with rest := (cs fn ctx s.rest).1 }, (cs fn ctx s.rest).2)
  ne _ _ s := (s, .ok true)
  make _ s := (s, .ok .none)
  repr s := (s, .ok "")

/-- Two futures in the same state in the same world (the register of tasks apart): all attributes that both have are equal, `_callbacks` being the first callback and then the
list. -/
def Same (c : St L V Fn R) (p : Val.St L V Fn R) : Prop :=
  p = { fut := { state := c.fut.state, result := c.fut.result, exception := c.fut.exception.map .exn, excTb := c.fut.excTb, loop := c.fut.loop,
                 callbacks := some c.fut.all, srcTb := c.fut.srcTb.isSome, cancelMsg := c.fut.cancelMsg, cancelledExc := c.fut.cancelledExc,
                 blocking := c.fut.blocking, logTb := c.fut.logTb },
        exns := c.exns, cur := c.cur, rest := c.rest }

/-- The same outcome, a value or an exception object, and the same state and world after it, all calls made in between included. -/
def Agree {α : Type} (c : Res L V Fn R α) (p : Val.St L V Fn R × Except Nat α) : Prop := Same c.1 p.1 ∧ c.2 = p.2

/-- **The twins agree** from every same state, for `set_result(v)`, `set_exception(e)` of an exception object, `cancel(msg)` and
`add_done_callback(fn)` with a context or without of a pending future, `cancel(msg)` of one that is done, and `result()` of a cancelled one and of
one with a result.

**They differ**: `result()` with an exception raises the same object with the same traceback, but C forgets the traceback
then, so that the next call sets it to `None` where Python sets it again; `result()` of a pending future has another text;
`add_done_callback(fn)` of a future that is done calls `call_soon` with a copy of the context in C and with `None` in Python; and
`set_exception` of an object that is no exception is a `TypeError` in C with nothing stored, while Python stores it. -/
def TwinsAgree : Prop :=
  ∀ (l0 : L) (cs : Fn → Ctx → R → R × Except Nat Unit) (c : St L V Fn R) (p : Val.St L V Fn R), Same c p → c.fut.loop.isSome →
    let C : Out L V Fn K R := cOut l0 cs
    let P : Val.Out L V Fn K R := pOut l0 cs
    (c.fut.state = .pending →
      (∀ v, Agree (setResult C v c) (Val.setResult P v p)) ∧
      (∀ e, e < c.exns.length → Agree (setException C (.inst (.exn e)) c) (Val.setException P (.inst (.exn e)) p)) ∧
      (∀ msg, Agree (cancel C msg c) (Val.cancel P msg p)) ∧
      (∀ fn, Agree (addDone C fn none c) (Val.addDone P fn .none p)) ∧
      (∀ fn ctx, ctx ≠ .none → Agree (addDone C fn (some ctx) c) (Val.addDone P fn ctx p)) ∧
      result c = raised c "InvalidStateError" "Result is not set." ∧ Val.result p = Val.raised p "InvalidStateError" "Result is not ready." ∧
      setException C (.inst .none) c = raised c "TypeError" "invalid exception object" ∧
      Val.setException P (.inst .none) p =
        Val.raised { p with fut := { p.fut with exception := none } } "AttributeError" "'NoneType' object has no attribute '__traceback__'") ∧
    (c.fut.state ≠ .pending → (∀ msg, Agree (cancel C msg c) (Val.cancel P msg p)) ∧
      ∀ fn, addDone C fn none c = C.callSoon c.fut.loop fn (.copy c.cur) c ∧ Val.addDone P fn .none p = P.callSoon fn .none p) ∧
    (c.fut.state = .cancelled → Agree (result c) (Val.result p)) ∧
    (c.fut.state = .finished → c.fut.exception = none → Agree (result c) (Val.result p)) ∧
    ∀ e, c.fut.state = .finished → c.fut.exception = some e →
      (result c).2 = .error e ∧ (Val.result p).2 = .error e ∧ (result c).1.exns = (Val.result p).1.exns ∧
      (result (result c).1).1.exns = (result c).1.exns.modify e (fun x => { x with tb := none }) ∧
      (Val.result (Val.result p).1).1.exns = (Val.result p).1.exns

/-! ### Proofs -/

/-- The calls of `call_soon` for a list of callbacks. -/
def runAll (cs : Fn → Ctx → R → R × Except Nat Unit) : List (Fn × Ctx) → R → R × Except Nat Unit
  | [], r => (r, .ok ())
  | (fn, ctx) :: l, r => match cs fn ctx r with
    | (r', .ok _) => runAll cs l r'
    | (r', .error e) => (r', .error e)

theorem c_callAll (l0 : L) (cs) : ∀ (l : List (Fn × Ctx)) (s : St L V Fn R),
    callAll (cOut (K := K) l0 cs) l s = ({ s with rest := (runAll cs l s.rest).1 }, (runAll cs l s.rest).2)
  | [], _ => rfl
  | (fn, ctx) :: l, s => by
    simp only [callAll, bind_run, get_run, cOut, runAll]
    rcases h : cs fn ctx s.rest with ⟨r, _ | _⟩
    · rfl
    · have := c_callAll l0 cs l { s with rest := r }
      simp only [cOut] at this
      exact this

theorem p_callAll (l0 : L) (cs) : ∀ (l : List (Fn × Ctx)) (s : Val.St L V Fn R),
    Val.callAll (pOut (K := K) l0 cs) l s = ({ s with rest := (runAll cs l s.rest).1 }, (runAll cs l s.rest).2)
  | [], _ => rfl
  | (fn, ctx) :: l, s => by
    simp only [Val.callAll, bind_run, pOut, runAll]
    rcases h : cs fn ctx s.rest with ⟨r, _ | _⟩
    · rfl
    · have := p_callAll l0 cs l { s with rest := r }
      simp only [pOut] at this
      exact this

theorem c_schedule (l0 : L) (cs) (s : St L V Fn R) :
    schedule (cOut (K := K) l0 cs) s =
      ({ s with fut := { s.fut with cb0 := none, cbs := none }, tasks := (left s).tasks, rest := (runAll cs s.fut.all s.rest).1 },
        (runAll cs s.fut.all s.rest).2) := by
  rw [schedule_left]
  have e1 : (left s).fut = s.fut := by unfold left; split <;> rfl
  have e2 : (left s).rest = s.rest := by unfold left; split <;> rfl
  have e3 : (left s).exns = s.exns := by unfold left; split <;> rfl
  have e4 : (left s).cur = s.cur := by unfold left; split <;> rfl
  rw [← e1, ← e2, ← e3, ← e4]
  generalize left s = s
  have list : ∀ s : St L V Fn R, scheduleList (cOut (K := K) l0 cs) s =
      ({ s with fut := { s.fut with cbs := none }, rest := (runAll cs (s.fut.cbs.getD []) s.rest).1 }, (runAll cs (s.fut.cbs.getD []) s.rest).2) := by
    intro s
    cases h : s.fut.cbs with
    | none =>
      simp only [scheduleList, bind_run, get_run, h, pure_run, Option.getD_none, runAll]
      rw [← h]
    | some l =>
      simp only [scheduleList, bind_run, get_run, h, modFut_run, Option.getD_some]
      rw [c_callAll]
  cases h : s.fut.cb0 with
  | none =>
    have : scheduleBoth (cOut (K := K) l0 cs) s = scheduleList (cOut (K := K) l0 cs) s := by simp only [scheduleBoth, bind_run, get_run, h, pure_run]
    rw [this, list]
    simp only [Fut.all, h, Option.toList_none, List.nil_append]
  | some p =>
    obtain ⟨fn, ctx⟩ := p
    simp only [Fut.all, h, Option.toList_some, List.cons_append, List.nil_append, runAll]
    have step : scheduleBoth (cOut (K := K) l0 cs) s =
        match cs fn ctx s.rest with
        | (r, .ok _) => scheduleList (cOut (K := K) l0 cs) { s with fut := { s.fut with cb0 := none }, rest := r }
        | (r, .error e) => ({ s with fut := { s.fut with cb0 := none, cbs := none }, rest := r }, .error e) := by
      simp only [scheduleBoth, bind_run, get_run, h, modFut_run, callFirst, cOut]
      rcases cs fn ctx s.rest with ⟨r, _ | _⟩ <;> rfl
    rw [step]
    rcases cs fn ctx s.rest with ⟨r, _ | _⟩
    · rfl
    · dsimp only
      rw [list]

theorem p_schedule (l0 : L) (cs) (s : Val.St L V Fn R) (l : List (Fn × Ctx)) (h : s.fut.callbacks = some l) :
    Val.schedule (pOut (K := K) l0 cs) s =
      ({ s with fut := { s.fut with callbacks := some [] }, rest := (runAll cs l s.rest).1 }, (runAll cs l s.rest).2) := by
  rw [Val.schedule_run _ _ l h, p_callAll]

theorem twins : TwinsAgree (L := L) (V := V) (Fn := Fn) (K := K) (R := R) := by
  intro l0 cs c p hs hl
  obtain ⟨l, hl⟩ := some_of hl
  unfold Same at hs
  subst hs
  refine ⟨fun h => ⟨fun v => ?_, fun e he => ?_, fun msg => ?_, fun fn => ?_, fun fn ctx hc => ?_, ?_, ?_, ?_, ?_⟩,
    fun h => ⟨fun msg => ?_, fun fn => ⟨?_, ?_⟩⟩, fun h => ?_, fun h he => ?_, fun e h he => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have e1 : setResult (cOut (K := K) l0 cs) v c = schedule (cOut (K := K) l0 cs) (c.to { c.fut with result := v, state := .finished }) := by
      simp [setResult, bind_run, alive_ok hl, h, St.to]
    rw [e1, c_schedule]
    simp only [Val.setResult, bind_run, Val.get_run, h, ne_eq, not_true_eq_false, ite_false, pure_run, Val.modFut_run]
    rw [p_schedule _ _ _ _ rfl]
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, hx⟩ : ∃ x, c.exns[e]? = some x := ⟨_, List.getElem?_eq_getElem he⟩
    have e1 : setException (cOut (K := K) l0 cs) (.inst (.exn e)) c = finish (cOut (K := K) l0 cs) (.exn e) c := by
      simp only [setException, bind_run, alive_ok hl, get_run, h, ne_eq, not_true_eq_false, ite_false, pure_run]; rfl
    rw [e1, finish_exn, bind_run, c_schedule]
    have e2 : ∀ q : Val.St L V Fn R, q.fut.state = .pending →
        Val.setException (pOut (K := K) l0 cs) (.inst (.exn e)) q = Val.finish (pOut (K := K) l0 cs) (.exn e) q := by
      intro q hq
      simp only [Val.setException, bind_run, Val.get_run, hq, ne_eq, not_true_eq_false, ite_false, pure_run]; rfl
    rw [e2 _ h]
    by_cases hst : x.isStop = true
    · have hs' : isStop c e = true := by simp [isStop, hx, hst]
      simp only [Val.finish, bind_run]
      rw [Val.noStop_run _ e x hx]
      simp only [Val.stored, hst, ite_true, Val.modFut_run, Val.get_run, Obj.slot, Val.complete, bind_run]
      rw [p_schedule _ _ _ _ rfl]
      simp only [stored, hs', ite_true, St.to, Fut.all, tbOf]
      rcases runAll cs _ _ with ⟨r, _ | _⟩ <;> exact ⟨rfl, rfl⟩
    · have hs' : isStop c e = false := by simpa [isStop, hx] using hst
      simp only [Val.finish, bind_run]
      rw [Val.noStop_run _ e x hx]
      simp only [Val.stored, hst, ite_false, Bool.false_eq_true, Val.modFut_run, Val.get_run, Obj.slot, Val.complete, bind_run]
      rw [p_schedule _ _ _ _ rfl]
      simp only [stored, hs', ite_false, Bool.false_eq_true, St.to, Fut.all, tbOf]
      rcases runAll cs _ _ with ⟨r, _ | _⟩ <;> exact ⟨rfl, rfl⟩
  · have e1 : cancel (cOut (K := K) l0 cs) msg c = (schedule (cOut (K := K) l0 cs) >>= fun _ => pure true)
        (c.to { c.fut with logTb := false, state := .cancelled, cancelMsg := msg }) := by
      simp [cancel, bind_run, alive_ok hl, h, St.to]
    rw [e1, bind_run, c_schedule]
    simp only [Val.cancel, bind_run, Val.get_run, h, ne_eq, not_true_eq_false, ite_false, pure_run, Val.modFut_run]
    rw [p_schedule _ _ _ _ rfl]
    simp only [St.to, Fut.all]
    rcases runAll cs _ _ with ⟨r, _ | _⟩ <;> exact ⟨rfl, rfl⟩
  · obtain ⟨a, b, h1, h2, -⟩ := ((addDone_spec (cOut (K := K) l0 cs) c fn none).2 (by simp [hl])).2 h
    rw [h1]
    refine ⟨?_, ?_⟩
    · simp [Same, Val.addDone, bind_run, h, St.to, Fut.all] at h2 ⊢
      exact h2.symm
    · simp [Val.addDone, bind_run, h]
  · obtain ⟨a, b, h1, h2, -⟩ := ((addDone_spec (cOut (K := K) l0 cs) c fn (some ctx)).2 (by simp [hl])).2 h
    rw [h1]
    refine ⟨?_, ?_⟩
    · simp [Same, Val.addDone, bind_run, h, hc, St.to, Fut.all] at h2 ⊢
      exact h2.symm
    · simp [Val.addDone, bind_run, h, hc]
  · exact ((result_spec c).2 (by simp [hl])).2.1 h
  · exact (Val.result_spec _).2.1 h
  · simp [setException, bind_run, alive_ok hl, h, raised]
  · simp [Val.setException, Val.noStop, bind_run, h, Obj.slot, Val.raised]
  · simp [Agree, Same, cancel, Val.cancel, bind_run, alive_ok hl, h, Fut.all]
  · exact ((addDone_spec (cOut (K := K) l0 cs) c fn none).2 (by simp [hl])).1 h
  · simp [Val.addDone, bind_run, h, hl]
  · have h1 := ((result_spec c).2 (by simp [hl])).1 h
    unfold Cancelled at h1
    cases hc : c.fut.cancelledExc with
    | none =>
      simp only [hc] at h1; rw [h1]
      cases hm : c.fut.cancelMsg <;> simp [Agree, Same, Val.result, Val.makeCancelled, bind_run, h, hc, hm, Fut.all]
    | some e =>
      simp only [hc] at h1; rw [h1]
      simp [Agree, Same, Val.result, Val.makeCancelled, bind_run, h, hc, St.to, Fut.all]
  · have h1 := (((result_spec c).2 (by simp [hl])).2.2 h).1 he
    rw [h1]
    simp [Agree, Same, Val.result, bind_run, h, he, St.to, Fut.all]
  all_goals
    have h1 := (((result_spec c).2 (by simp [hl])).2.2 h).2 e he
    first
    | (rw [h1]; done)
    | (simp [result, getResult, Val.result, bind_run, h, he, hl, List.modify_modify_eq, Function.comp_def]; done)

end

def Twins : Prop := ∀ L V Fn K R : Type, TwinsAgree (L := L) (V := V) (Fn := Fn) (K := K) (R := R)
theorem twins_proven : Twins := fun _ _ _ _ _ => twins

end PyLean.AsyncioFut.CVal
