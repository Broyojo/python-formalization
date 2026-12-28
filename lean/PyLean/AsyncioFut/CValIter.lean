import PyLean.AsyncioFut.CValSpec

/-!
The iterator of the C `Future` (`Modules/_asynciomodule.c:1825-2059`), and its small methods and attributes.
-/

namespace PyLean.AsyncioFut.CVal

open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

section
variable {L V Fn K R : Type}

/-- **`iter(fut)`, `await fut`**: `newIter` makes the iterator, which holds the future (`true`); `send` is `PyIter_Send`, `next` is `next(it)` and
`it.send(x)`.

`close()` lets the future go and gives `None`; the future does not change.

One that holds a pending future: the first step sets `_asyncio_future_blocking` and gives the future itself; with the flag still set, that is
if nobody took the future up, `RuntimeError`, and nothing changes. A done future: `result()`, whose value ends the iteration (`StopIteration`
with that value from `next`) and whose exception goes on as it is. An iterator without a future (after `close()`): `StopIteration`
with nothing in it. -/
def IterSpec (newIter : St L V Fn R → Res L V Fn R Bool) (send : Bool → St L V Fn R → Res L V Fn R (Send V))
    (next : Bool → St L V Fn R → Res L V Fn R (Item V)) (close : Bool → St L V Fn R → Res L V Fn R Bool) : Prop :=
  ∀ s : St L V Fn R,
    (s.fut.loop = none → newIter s = raised s "RuntimeError" "Future object is not initialized.") ∧
    (s.fut.loop.isSome → newIter s = (s, .ok true)) ∧
    (∀ live, close live s = (s, .ok false)) ∧
    (let y : Exn := { cls := "StopIteration", isStop := true }
     let r {α : Type} : Res L V Fn R α := ({ s with exns := s.exns ++ [y] }, .error s.exns.length)
     send false s = r ∧ next false s = r) ∧
    (s.fut.state = .pending → s.fut.blocking = false →
      let s' := s.to { s.fut with blocking := true }
      send true s = (s', .ok .next) ∧ next true s = (s', .ok .item)) ∧
    (s.fut.state = .pending → s.fut.blocking = true →
      send true s = raised s "RuntimeError" "await wasn't used with future" ∧
      next true s = raised s "RuntimeError" "await wasn't used with future") ∧
    (s.fut.state ≠ .pending →
      (∀ s' v, result s = (s', .ok v) → send true s = (s', .ok (.ret v)) ∧ next true s = (s', .ok (.stop v))) ∧
      ∀ s' e, result s = (s', .error e) → send true s = (s', .error e) ∧ next true s = (s', .error e))

theorem iter_spec : IterSpec (L := L) (V := V) (Fn := Fn) (R := R) newIter amSend iternext iterClose := by
  intro s
  refine ⟨fun h => ?_, fun h => ?_, fun _ => rfl, ⟨?_, ?_⟩, fun h hb => ⟨?_, ?_⟩, fun h hb => ⟨?_, ?_⟩, fun h => ⟨fun s' v hr => ⟨?_, ?_⟩, fun s' e hr => ⟨?_, ?_⟩⟩⟩
  · simp only [newIter, bind_run, alive_no h, raised]
  · obtain ⟨l, h⟩ := some_of h
    simp only [newIter, bind_run, alive_ok h, pure_run]
  · simp [amSend, bind_run]
  · simp [iternext, amSend, bind_run]
  · simp [amSend, bind_run, h, hb, St.to]
  · simp [iternext, amSend, bind_run, h, hb, St.to]
  · simp [amSend, bind_run, h, hb, raised]
  · simp [iternext, amSend, bind_run, h, hb, raised]
  · simp [amSend, bind_run, h, hr]
  · simp [iternext, amSend, bind_run, h, hr]
  · simp [amSend, bind_run, h, hr]
  · simp [iternext, amSend, bind_run, h, hr]

/-- What a getter gives: `RuntimeError` for an object that `__init__` has not seen, else `v`; nothing changes. -/
def Gives {α : Type} (F : St L V Fn R → Res L V Fn R α) (v : Fut L V Fn → α) : Prop :=
  ∀ s, (s.fut.loop = none → F s = raised s "RuntimeError" "Future object is not initialized.") ∧ (s.fut.loop.isSome → F s = (s, .ok (v s.fut)))

/-- The same for one that answers `d` in place of the error. -/
def GivesOr {α : Type} (F : St L V Fn R → Res L V Fn R α) (d : α) (v : Fut L V Fn → α) : Prop :=
  ∀ s, (s.fut.loop = none → F s = (s, .ok d)) ∧ (s.fut.loop.isSome → F s = (s, .ok (v s.fut)))

theorem gives {α : Type} (v : Fut L V Fn → α) : Gives (do ensureAlive; return v (← get).fut : C L V Fn R α) v := fun s =>
  ⟨fun h => by simp only [bind_run, alive_no h, raised], fun h => by
    obtain ⟨l, h⟩ := some_of h
    simp only [bind_run, alive_ok h, get_run, pure_run]⟩

theorem gives_loop : Gives (L := L) (V := V) (Fn := Fn) (R := R) getLoop (·.loop) := gives _
theorem gives_result : Gives (L := L) (V := V) (Fn := Fn) (R := R) resultGet (·.result) := gives _
theorem gives_exception : Gives (L := L) (V := V) (Fn := Fn) (R := R) exceptionGet (·.exception) := gives _
theorem gives_logTb : Gives (L := L) (V := V) (Fn := Fn) (R := R) logTbGet (·.logTb) := gives _
theorem gives_state : Gives (L := L) (V := V) (Fn := Fn) (R := R) stateGet fun f =>
    match f.state with | .pending => "PENDING" | .cancelled => "CANCELLED" | .finished => "FINISHED" := fun s =>
  ⟨((gives fun f => f.state.text) s).1, fun h => by
    rw [show stateGet s = (s, .ok s.fut.state.text) from ((gives fun f => f.state.text) s).2 h]
    cases hs : s.fut.state <;> simp [hs, Status.text]⟩

/-- `_callbacks`: `None` if there is none, else the first and the list, in one new list. -/
theorem gives_callbacks : Gives (L := L) (V := V) (Fn := Fn) (R := R) callbacksGet fun f => if f.all = [] then none else some f.all := fun s =>
  ⟨fun h => by simp only [callbacksGet, bind_run, alive_no h, raised], fun h => by
    obtain ⟨l, h⟩ := some_of h
    simp only [callbacksGet, bind_run, alive_ok h, get_run]
    cases h0 : s.fut.cb0 <;> cases h1 : s.fut.cbs with
      | none => simp [Fut.all, h0, h1]
      | some x => cases x <;> simp [Fut.all, h0, h1]⟩

/-- **The attributes of an object that is not initialized have two ways**: `get_loop()`, `_state`, `_result`, `_exception`, `_callbacks` and
`_log_traceback` raise; `done()`, `cancelled()`, `_asyncio_future_blocking` and `_source_traceback` answer. -/
def GettersOf (cancelled done blocking : St L V Fn R → Res L V Fn R Bool) (srcTb : St L V Fn R → Res L V Fn R (Option V)) : Prop :=
  GivesOr cancelled false (fun f => decide (f.state = .cancelled)) ∧
  GivesOr done false (fun f => decide (f.state = .cancelled ∨ f.state = .finished)) ∧
  GivesOr blocking false (·.blocking) ∧ GivesOr srcTb none (·.srcTb.getD none)

theorem getters_spec : GettersOf (L := L) (V := V) (Fn := Fn) (R := R) cancelled done blockingGet srcTbGet := by
  refine ⟨fun s => ⟨fun h => ?_, fun h => ?_⟩, fun s => ⟨fun h => ?_, fun h => ?_⟩, fun s => ⟨fun h => ?_, fun h => ?_⟩, fun s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp [cancelled, bind_run, h]
  · cases hs : s.fut.state <;> simp [cancelled, bind_run, h, hs]
  · simp [done, bind_run, h]
  · have : s.fut.loop.isNone = false := by cases hl : s.fut.loop <;> simp_all
    cases hs : s.fut.state <;> simp [done, bind_run, h, this, hs]
  · simp [blockingGet, bind_run, h]
  · simp [blockingGet, bind_run, h]
  · simp [srcTbGet, bind_run, h]
  · obtain ⟨l, h⟩ := some_of h
    cases ht : s.fut.srcTb <;> simp [srcTbGet, bind_run, h, ht]

/-- **`fut._asyncio_future_blocking = v`** and **`fut._log_traceback = v`**, `truth` being `bool(v)`. The first refuses an object that is not
initialized before it asks for the truth; the second does not look, takes a false value only, and refuses a true one. -/
def SettersOf (blocking logTb : (St L V Fn R → Res L V Fn R Bool) → St L V Fn R → Res L V Fn R Unit) : Prop :=
  ∀ (truth : St L V Fn R → Res L V Fn R Bool),
    Uninit (blocking truth) ∧ ∀ s : St L V Fn R,
      (∀ s1 e, truth s = (s1, .error e) → (s.fut.loop.isSome → blocking truth s = (s1, .error e)) ∧ logTb truth s = (s1, .error e)) ∧
      ∀ s1 b, truth s = (s1, .ok b) →
        (s.fut.loop.isSome → blocking truth s = (s1.to { s1.fut with blocking := b }, .ok ())) ∧
        logTb truth s = if b then raised s1 "ValueError" "_log_traceback can only be set to False" else (s1.to { s1.fut with logTb := false }, .ok ())

theorem setters_spec : SettersOf (L := L) (V := V) (Fn := Fn) (R := R) blockingSet logTbSet := by
  intro truth
  refine ⟨fun s h => ?_, fun s => ⟨fun s1 e ht => ⟨fun h => ?_, ?_⟩, fun s1 b ht => ⟨fun h => ?_, ?_⟩⟩⟩
  · simp only [blockingSet, bind_run, alive_no h, raised]
  · obtain ⟨l, h⟩ := some_of h
    simp only [blockingSet, bind_run, alive_ok h, ht]
  · simp only [logTbSet, bind_run, ht]
  · obtain ⟨l, h⟩ := some_of h
    simp only [blockingSet, bind_run, alive_ok h, ht, modFut_run, St.to]
  · cases b <;> simp [logTbSet, bind_run, ht, raised, St.to]

end

/-- The iterator of every future. -/
def Iter : Prop := ∀ L V Fn R : Type, IterSpec (L := L) (V := V) (Fn := Fn) (R := R) newIter amSend iternext iterClose
theorem iter_proven : Iter := fun _ _ _ _ => iter_spec

/-- The small methods and the attributes. `_loop` is `None` for one that is not initialized; `_cancel_message` is what `cancel()` or an assignment
put there, whether it is initialized or not. -/
def Attrs : Prop := ∀ L V Fn R : Type,
  GettersOf (L := L) (V := V) (Fn := Fn) (R := R) cancelled done blockingGet srcTbGet ∧ SettersOf (L := L) (V := V) (Fn := Fn) (R := R) blockingSet logTbSet ∧
  Gives (L := L) (V := V) (Fn := Fn) (R := R) getLoop (·.loop) ∧ Gives (L := L) (V := V) (Fn := Fn) (R := R) resultGet (·.result) ∧
  Gives (L := L) (V := V) (Fn := Fn) (R := R) exceptionGet (·.exception) ∧ Gives (L := L) (V := V) (Fn := Fn) (R := R) logTbGet (·.logTb) ∧
  Gives (L := L) (V := V) (Fn := Fn) (R := R) stateGet (fun f =>
    match f.state with | .pending => "PENDING" | .cancelled => "CANCELLED" | .finished => "FINISHED") ∧
  Gives (L := L) (V := V) (Fn := Fn) (R := R) callbacksGet (fun f => if f.all = [] then none else some f.all) ∧
  (∀ s : St L V Fn R, loopAttr s = (s, .ok s.fut.loop) ∧ cancelMsgGet s = (s, .ok s.fut.cancelMsg) ∧
    ∀ v, cancelMsgSet v s = (s.to { s.fut with cancelMsg := v }, .ok ()))
theorem attrs_proven : Attrs := fun _ _ _ _ =>
  ⟨getters_spec, setters_spec, gives_loop, gives_result, gives_exception, gives_logTb, gives_state, gives_callbacks,
    fun s => ⟨by cases h : s.fut.loop <;> simp [loopAttr, bind_run, h], rfl, fun _ => rfl⟩⟩

end PyLean.AsyncioFut.CVal
