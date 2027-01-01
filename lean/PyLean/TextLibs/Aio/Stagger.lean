import PyLean.TextLibs.Aio.BeDial

/-! Lib/asyncio/staggered.py, CPython 3.15.2, with the laws. The variables that staggered_race() shares with its inner functions stand in the state under their names. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The shared variables -/
/-- What an inner function gets for a variable that `del` has taken away (Python/ceval.c, UNBOUNDFREE_ERROR_MSG) -/
def freeX (n : String) : X := builtinX "NameError" [] (cs ("cannot access free variable '" ++ n ++ "' where it is not associated with a value in enclosing scope"))
/-- The value of the variable n, read as f says; a value that f does not know is not one of this model. -/
def freeAs {α : Type} (f : V → Option α) (n : String) : M α := fun _ s => match s.attrs (cs n) with | none => (.error (freeX n), s) | some v => match f v with | some a => (.ok a, s) | none => (.error badShape, s)
def FreeAs {α β : Type} (f : V → Option α) (n : String) (_ : World) (s : S) (y : R β) (K : α → S → Prop) : Prop := (s.attrs (cs n) = none → y = (.error (freeX n), s)) ∧ ∀ v, s.attrs (cs n) = some v → (∀ a, f v = some a → K a s) ∧ (f v = none → y = (.error badShape, s))
theorem freeAs_iff {α β : Type} {f : V → Option α} {n w s} {y : R β} {K} {k : α → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FreeAs f n w s y K ↔ y = Then (freeAs f n w s) k := by
  unfold FreeAs freeAs; cases s.attrs (cs n) with
  | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩
  | some v => cases e : f v with
    | some a => simp only [e]; exact Iff.trans ⟨fun g => (g.2 v rfl).1 a e, fun g => ⟨fun c => (by cases c), fun _ c => (by cases c; exact ⟨fun _ c => (by rw [e] at c; cases c; exact g), fun c => by rw [e] at c; cases c⟩)⟩⟩ (h _ _)
    | none => simp only [e]; exact ⟨fun g => (g.2 v rfl).2 e, fun g => ⟨fun c => (by cases c), fun _ c => (by cases c; exact ⟨fun _ c => (by rw [e] at c; cases c), fun _ => g⟩)⟩⟩
def putVars (l : Names) : M Unit := fun _ s => (.ok (), s.put l)
def PutVars {β : Type} (l : Names) (_ : World) (s : S) (_ : R β) (K : Unit → S → Prop) : Prop := K () (s.put l)
theorem putVars_iff {β : Type} {l w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PutVars l w s y K ↔ y = Then (putVars l w s) k := h _ _
/-- `del` of variables -/
def S.without (s : S) (l : List String) : S := { s with attrs := fun n => if l.any (fun x => decide (cs x = n)) = true then none else s.attrs n }
def delVars (l : List String) : M Unit := fun _ s => (.ok (), S.without s l)
def DelVars {β : Type} (l : List String) (_ : World) (s : S) (_ : R β) (K : Unit → S → Prop) : Prop := K () (S.without s l)
theorem delVars_iff {β : Type} {l w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : DelVars l w s y K ↔ y = Then (delVars l w s) k := h _ _

/-! ### The set running_tasks: its members stand in the state in the order in which they came in, and its own order is asked of the outside. -/
/-- `running_tasks.add(t)` -/
def addTask (t : V) : L Unit := do let l ← lift (freeAs V.members "running_tasks"); if t ∈ l then return () else do let _ ← lift (putVars [(cs "running_tasks",V.list (l ++ [t]))]); return ()
def AddTask (t : V) (w : World) (s : S) (y : R Unit) : Prop := FreeAs V.members "running_tasks" w s y fun l s => (t ∈ l → y = (.ok (()), s)) ∧ (¬(t ∈ l) → PutVars [(cs "running_tasks",V.list (l ++ [t]))] w s y fun _ s => y = (.ok (()), s))
theorem addTask_iff {t w s y} : AddTask t w s y ↔ Gives (addTask t) w s y := by
  unfold AddTask addTask; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => putVars_iff h) fun _ _ => gives_pure)
/-- Before each turn of a loop over a set, and at its end, the set must have as many members as at the start (Objects/setobject.c, setiter_iternext). Other members of the same number are not of this model. -/
def setHere (n : String) (l : List V) : L Unit := do let m ← lift (freeAs V.members n); if m.length = l.length then do if m = l then return () else fail badShape else fail (builtinX "RuntimeError" [] (cs "Set changed size during iteration"))
def SetHere (n : String) (l : List V) (w : World) (s : S) (y : R Unit) : Prop := FreeAs V.members n w s y fun m s => (m.length = l.length → (m = l → y = (.ok (()), s)) ∧ (¬m = l → y = (.error badShape, s))) ∧ (¬m.length = l.length → y = (.error (builtinX "RuntimeError" [] (cs "Set changed size during iteration")), s))
theorem setHere_iff {n l w s y} : SetHere n l w s y ↔ Gives (setHere n l) w s y := by
  unfold SetHere setHere; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_if (gives_if (gives_pure) (gives_raise)) (gives_raise)
def setRun (n : String) (l : List V) (b : V → L Unit) : List V → L Unit
  | [] => setHere n l
  | x :: r => do let _ ← setHere n l; let _ ← b x; setRun n l b r
def SetRun (n : String) (l : List V) (B : V → S → R Unit → Prop) (w : World) : List V → S → R Unit → Prop
  | [], s, y => SetHere n l w s y
  | x :: r, s, y => Behind (SetHere n l w s) y fun _ s => Behind (B x s) y fun _ s => SetRun n l B w r s y
theorem setRun_iff {n l} {B : V → S → R Unit → Prop} {b : V → L Unit} {w} (h : ∀ x s y, B x s y ↔ Gives (b x) w s y) : ∀ {r s y}, SetRun n l B w r s y ↔ Gives (setRun n l b r) w s y
  | [], _, _ => setHere_iff
  | _ :: _, _, _ => behind_iff (fun _ => setHere_iff) fun _ _ => behind_iff (h _ _) fun _ _ => setRun_iff h
/-- v as an order of the members l -/
def orderOf (v : V) (l : List V) : Option (List V) := match v.members with | some m => if m.isPerm l = true then some m else none | none => none
def forSet (n : String) (b : V → L Unit) : L Unit := do let l ← lift (freeAs V.members n); let v ← fn "the order of a set" [V.list l] []; optL (orderOf v l) (fun m => setRun n l b m) (fail badShape)
def ForSet (n : String) (B : V → S → R Unit → Prop) (w : World) (s : S) (y : R Unit) : Prop := FreeAs V.members n w s y fun l s => On (w.ask "the order of a set" [V.list l] s []) y fun v s => (∀ m, orderOf v l = some m → SetRun n l B w m s y) ∧ (orderOf v l = none → y = (.error badShape, s))
theorem forSet_iff {n} {B : V → S → R Unit → Prop} {b : V → L Unit} {w s y} (h : ∀ x s y, B x s y ↔ Gives (b x) w s y) : ForSet n B w s y ↔ Gives (forSet n b) w s y := by
  unfold ForSet forSet; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => optL_iff (fun _ => setRun_iff h) gives_raise

/-! ### `enumerate(coro_fns)`: the next number, and what is left of the functions or the iterator of an object -/
def enumV (k : Int) : Src → V | .inl l => V.list [.int k, V.list l] | .inr i => V.list [.int k, i]
def enumOf : V → Option (Int × Src) | .cons (.int k) (.cons q .nil) => (match q.members with | some l => some (k, .inl l) | none => some (k, .inr q)) | _ => none
/-- `next(enum_coro_fns)`; none where it raises StopIteration -/
def enNext : L (Option (Int × V)) := do let p ← lift (freeAs enumOf "enum_coro_fns"); match ← lift (nextM p.2) with | none => return none | some (x, q) => do let p ← lift (freeAs enumOf "enum_coro_fns"); let _ ← lift (putVars [(cs "enum_coro_fns", enumV (p.1 + 1) q)]); return some (p.1, x)
def EnNext (w : World) (s : S) (y : R (Option (Int × V))) : Prop := FreeAs enumOf "enum_coro_fns" w s y fun p s => Member p.2 w s y (fun s => y = (.ok none, s)) fun x q s => FreeAs enumOf "enum_coro_fns" w s y fun p s => PutVars [(cs "enum_coro_fns", enumV (p.1 + 1) q)] w s y fun _ s => y = (.ok (some (p.1, x)), s)
theorem enNext_iff {w s y} : EnNext w s y ↔ Gives enNext w s y := by
  unfold EnNext enNext; refine step_iff (fun _ h => freeAs_iff h) fun p s => ?_
  exact step_iff (K := fun o s => match o with | none => y = (.ok none, s) | some (x, q) => FreeAs enumOf "enum_coro_fns" w s y fun p s => PutVars [(cs "enum_coro_fns", enumV (p.1 + 1) q)] w s y fun _ s => y = (.ok (some (p.1, x)), s)) (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun o s => by
    rcases o with _ | ⟨x, q⟩
    · exact gives_pure
    · exact step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => putVars_iff h) fun _ _ => gives_pure

/-! ### task_done() (:75-91) -/
/-- The future that staggered_race() waits for gets its result when no task is left (:78-83). -/
def srWake : L V := do let f ← lift (freeAs some "on_completed_fut"); if f = .none then return .none else do let d ← askB f "done" [] []; if d = true then return .none else do let l ← lift (freeAs V.members "running_tasks"); if l = [] then do let f ← lift (freeAs some "on_completed_fut"); let _ ← me f "set_result" [.none] []; return .none else return .none
def SrWake (w : World) (s : S) (y : R V) : Prop := FreeAs some "on_completed_fut" w s y fun f s => (f = .none → y = (.ok (.none), s)) ∧ (¬f = .none → Behind (AskB f "done" [] [] w s) y fun d s => (d = true → y = (.ok (.none), s)) ∧ (¬d = true → FreeAs V.members "running_tasks" w s y fun l s => (l = [] → FreeAs some "on_completed_fut" w s y fun f s => MethK f "set_result" [.none] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬(l = []) → y = (.ok (.none), s))))
theorem srWake_iff {w s y} : SrWake w s y ↔ Gives (srWake) w s y := by
  unfold SrWake srWake; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_if (step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)))
/-- task_done(task) -/
def srDone (t : V) : L V := do let l ← lift (freeAs V.members "running_tasks"); let _ ← lift (putVars [(cs "running_tasks",V.list (l.filter fun x => decide (x ≠ t)))]); let p ← lift (freeAs some "parent_task"); let _ ← fn "futures.future_discard_from_awaited_by" [t,p] []; let _ ← srWake ; let c ← askB t "cancelled" [] []; if c = true then return .none else do let e ← me t "exception" [] []; if e = .none then return .none else do let l ← lift (freeAs lstIn "unhandled_exceptions"); let _ ← lift (putCell "unhandled_exceptions" (l ++ [e])); return .none
def SrDone (t : V) (w : World) (s : S) (y : R V) : Prop := FreeAs V.members "running_tasks" w s y fun l s => PutVars [(cs "running_tasks",V.list (l.filter fun x => decide (x ≠ t)))] w s y fun _ s => FreeAs some "parent_task" w s y fun p s => On (w.ask "futures.future_discard_from_awaited_by" [t,p] s []) y fun _ s => Behind (SrWake  w s) y fun _ s => Behind (AskB t "cancelled" [] [] w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → MethK t "exception" [] [] w s y fun e s => (e = .none → y = (.ok (.none), s)) ∧ (¬e = .none → FreeAs lstIn "unhandled_exceptions" w s y fun l s => PutCell "unhandled_exceptions" (l ++ [e]) w s y fun _ s => y = (.ok (.none), s)))
theorem srDone_iff {t w s y} : SrDone t w s y ↔ Gives (srDone t) w s y := by
  unfold SrDone srDone; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => putVars_iff h) fun _ _ => step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => srWake_iff) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => putCell_iff h) fun _ _ => gives_pure))

/-! ### run_one_coro() (:93-148) -/
/-- The coroutine of run_one_coro(ok_to_start, previous_failed), not yet begun -/
def oneCoro (k p : V) : V := V.list [cls "run_one_coro", k, p]
/-- The wait for the event of the coroutine before, for delay seconds at most (:99-105) -/
def srDelay (p : V) : L V := do if p = .none then return .none else do match ← tryL (α := V) (do let c ← me p "wait" [] []; let d ← lift (freeAs some "delay"); let f ← fn "tasks.wait_for" [c,d] []; let _ ← awaitL f; return .none) ["TimeoutError"] with | .inl _e => (return .none) | .inr _v => (return .none)
def SrDelay (p : V) (w : World) (s : S) (y : R V) : Prop := (p = .none → y = (.ok (.none), s)) ∧ (¬p = .none → Caught (fun z' : R V => MethK p "wait" [] [] w s z' fun c s => FreeAs some "delay" w s z' fun d s => On (w.ask "tasks.wait_for" [c,d] s []) z' fun f s => Awaited f w s z' fun _ s => z' = (.ok (.none), s)) ["TimeoutError"] y (fun _e s => y = (.ok (.none), s)) (fun _v s => y = (.ok (.none), s)))
theorem srDelay_iff {p w s y} : SrDelay p w s y ↔ Gives (srDelay p) w s y := by
  unfold SrDelay srDelay; exact gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure))
/-- A task for run_one_coro(k, p), with its place in running_tasks; then the event k is set (:114-120, 153-158). -/
def srTask (k p : V) : L V := do let o ← lift (freeAs some "loop"); let f ← rd o "create_task"; let t ← app f [oneCoro k p] []; let q ← lift (freeAs some "parent_task"); let _ ← fn "futures.future_add_to_awaited_by" [t,q] []; let _ ← addTask t; let _ ← me t "add_done_callback" [cls "task_done"] []; let _ ← me k "set" [] []; return .none
def SrTask (k p : V) (w : World) (s : S) (y : R V) : Prop := FreeAs some "loop" w s y fun o s => ReadP o "create_task" w s y fun f s => Called f [oneCoro k p] [] w s y fun t s => FreeAs some "parent_task" w s y fun q s => On (w.ask "futures.future_add_to_awaited_by" [t,q] s []) y fun _ s => Behind (AddTask t w s) y fun _ s => MethK t "add_done_callback" [cls "task_done"] [] w s y fun _ s => MethK k "set" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem srTask_iff {k p w s y} : SrTask k p w s y ↔ Gives (srTask k p) w s y := by
  unfold SrTask srTask; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => addTask_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The coroutine with the number i has raised e; u is its event this_failed (:127-131). -/
def srLost (i : Int) (u : V) (e : X) : L V := do if (e.is "SystemExit" || e.is "KeyboardInterrupt") = true then fail e else do let l ← lift (freeAs lstIn "exceptions"); if i.toNat < l.length then do let _ ← lift (putCell "exceptions" (l.set i.toNat (excObj e))); let _ ← me u "set" [] (handling e); return .none else fail (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range"))
def SrLost (i : Int) (u : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ((e.is "SystemExit" || e.is "KeyboardInterrupt") = true → y = (.error e, s)) ∧ (¬((e.is "SystemExit" || e.is "KeyboardInterrupt") = true) → FreeAs lstIn "exceptions" w s y fun l s => (i.toNat < l.length → PutCell "exceptions" (l.set i.toNat (excObj e)) w s y fun _ s => MethK u "set" [] (handling e) w s y fun _ s => y = (.ok (.none), s)) ∧ (¬(i.toNat < l.length) → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")), s)))
theorem srLost_iff {i u e w s y} : SrLost i u e w s y ↔ Gives (srLost i u e) w s y := by
  unfold SrLost srLost; exact gives_if (gives_raise) (step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_if (step_iff (fun _ h => putCell_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise))
/-- The coroutine with the number i has given r (:132-148). -/
def srWon (i : Int) (r : V) : L V := do let n ← lift (freeAs some "winner_index"); if n = .none then do let _ ← lift (putVars [(cs "winner_index",.int i),(cs "winner_result",r)]); let o ← lift (freeAs some "loop"); let c ← fn "tasks.current_task" [o] []; let _ ← forSet "running_tasks" (fun t => (whenL (decide (t ≠ c)) (do let _ ← me t "cancel" [] []; return ()) : L Unit)); return .none else fail (assertX "")
def SrWon (i : Int) (r : V) (w : World) (s : S) (y : R V) : Prop := FreeAs some "winner_index" w s y fun n s => (n = .none → PutVars [(cs "winner_index",.int i),(cs "winner_result",r)] w s y fun _ s => FreeAs some "loop" w s y fun o s => On (w.ask "tasks.current_task" [o] s []) y fun c s => Behind (ForSet "running_tasks" (fun t s z' => WhenL (decide (t ≠ c)) (fun s z' => MethK t "cancel" [] [] w s z' fun _ s => z' = (.ok (()), s)) s z') w s) y fun _ s => y = (.ok (.none), s)) ∧ (¬n = .none → y = (.error (assertX ""), s))
theorem srWon_iff {i r w s y} : SrWon i r w s y ↔ Gives (srWon i r) w s y := by
  unfold SrWon srWon; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_if (step_iff (fun _ h => putVars_iff h) fun _ _ => step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => forSet_iff fun _ _ _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_raise)
/-- The turn of the function f with the number i (:111-148) -/
def srRun (i : Int) (f : V) : L V := do let u ← fn "locks.Event" [] []; let k ← fn "locks.Event" [] []; let _ ← srTask k u; let l ← lift (freeAs lstIn "exceptions"); let _ ← lift (putCell "exceptions" (l ++ [.none])); if (l.length : Int) + 1 = i + 1 then do match ← tryL (α := V) (do let g ← app f [] []; awaitL g >>= fun r => return r) ["BaseException"] with | .inl e => (srLost i u e) | .inr r => (srWon i r) else fail (assertX "")
def SrRun (i : Int) (f : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "locks.Event" [] s []) y fun u s => On (w.ask "locks.Event" [] s []) y fun k s => Behind (SrTask k u w s) y fun _ s => FreeAs lstIn "exceptions" w s y fun l s => PutCell "exceptions" (l ++ [.none]) w s y fun _ s => ((l.length : Int) + 1 = i + 1 → Caught (fun z' : R V => Called f [] [] w s z' fun g s => Awaited g w s z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => SrLost i u e w s y) (fun r s => SrWon i r w s y)) ∧ (¬((l.length : Int) + 1 = i + 1) → y = (.error (assertX ""), s))
theorem srRun_iff {i f w s y} : SrRun i f w s y ↔ Gives (srRun i f) w s y := by
  unfold SrRun srRun; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => srTask_iff) fun _ _ => step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => putCell_iff h) fun _ _ => gives_if (caught_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => srLost_iff) (fun _ _ => srWon_iff)) (gives_raise)
/-- run_one_coro(ok_to_start, previous_failed) -/
def srOne (a : V × V) : L V := do let w' ← me a.1 "wait" [] []; let _ ← awaitL w'; let _ ← srDelay a.2; let n ← enNext ; optL n (fun x => (srRun x.1 x.2)) (return .none)
def SrOne (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "wait" [] [] w s y fun w' s => Awaited w' w s y fun _ s => Behind (SrDelay a.2 w s) y fun _ s => Behind (EnNext  w s) y fun n s => (∀ x, n = some x → SrRun x.1 x.2 w s y) ∧ (n = none → y = (.ok (.none), s))
theorem srOne_iff {a w s y} : SrOne a w s y ↔ Gives (srOne a) w s y := by
  unfold SrOne srOne; exact step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => behind_iff (fun _ => srDelay_iff) fun _ _ => behind_iff (fun _ => enNext_iff) fun _ _ => optL_iff (fun _ => srRun_iff) (gives_pure)

/-! ### staggered_race() (:14-178) -/
structure RaceBy where
  fns : V
  delay : V
  loop : Option V
/-- One turn of `while running_tasks` (:161-169); p is propagate_cancellation_error. -/
def srTurn (o : V) (p : Option X) : L (Option X ⊕ Option X) := do let l ← lift (freeAs V.members "running_tasks"); if l = [] then return .inr p else do let f ← me o "create_future" [] []; let _ ← lift (putVars [(cs "on_completed_fut",f)]); match ← tryL (α := V) (awaitL f >>= fun v => return v) ["CancelledError"] with | .inl e => (do let _ ← forSet "running_tasks" (fun t => (do let c ← rd t "cancel"; let a ← fn "exc.args" [excObj e] []; optL a.members (fun l => (do let _ ← app c l (handling e); return ())) (fail badShape) : L Unit)); let _ ← lift (putVars [(cs "on_completed_fut",.none)]); return .inl (some e)) | .inr _v => (do let _ ← lift (putVars [(cs "on_completed_fut",.none)]); return .inl p)
def SrTurn (o : V) (w : World) (p : Option X) (s : S) (y : R (Option X ⊕ Option X)) : Prop := FreeAs V.members "running_tasks" w s y fun l s => (l = [] → y = (.ok (.inr p), s)) ∧ (¬(l = []) → MethK o "create_future" [] [] w s y fun f s => PutVars [(cs "on_completed_fut",f)] w s y fun _ s => Caught (fun z' : R V => Awaited f w s z' fun v s => z' = (.ok (v), s)) ["CancelledError"] y (fun e s => Behind (ForSet "running_tasks" (fun t s z' => ReadP t "cancel" w s z' fun c s => On (w.ask "exc.args" [excObj e] s []) z' fun a s => (∀ l, a.members = some l → Called c l (handling e) w s z' fun _ s => z' = (.ok (()), s)) ∧ (a.members = none → z' = (.error badShape, s))) w s) y fun _ s => PutVars [(cs "on_completed_fut",.none)] w s y fun _ s => y = (.ok (.inl (some e)), s)) (fun _v s => PutVars [(cs "on_completed_fut",.none)] w s y fun _ s => y = (.ok (.inl p), s)))
theorem srTurn_iff {o w p s y} : SrTurn o w p s y ↔ Gives (srTurn o p) w s y := by
  unfold SrTurn srTurn; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => putVars_iff h) fun _ _ => caught_iff (fun _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => forSet_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_raise)) fun _ _ => step_iff (fun _ h => putVars_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => putVars_iff h) fun _ _ => gives_pure))
/-- Behind the loop (:170-176) -/
def srEnd (q : Option X) : L V := do let u ← lift (freeAs lstIn "unhandled_exceptions"); if u = [] then optL q (fun e => (fail e)) (do let r ← lift (freeAs some "winner_result"); let i ← lift (freeAs some "winner_index"); let x ← lift (freeAs some "exceptions"); return V.list [r, i, x]) else do let v ← lift (freeAs some "unhandled_exceptions"); let x ← fn "ExceptionGroup" [st "staggered race failed",v] []; raiseE x
def SrEnd (q : Option X) (w : World) (s : S) (y : R V) : Prop := FreeAs lstIn "unhandled_exceptions" w s y fun u s => (u = [] → (∀ e, q = some e → y = (.error e, s)) ∧ (q = none → FreeAs some "winner_result" w s y fun r s => FreeAs some "winner_index" w s y fun i s => FreeAs some "exceptions" w s y fun x s => y = (.ok (V.list [r, i, x]), s))) ∧ (¬(u = []) → FreeAs some "unhandled_exceptions" w s y fun v s => On (w.ask "ExceptionGroup" [st "staggered race failed",v] s []) y fun x s => RaiseE x s y)
theorem srEnd_iff {q w s y} : SrEnd q w s y ↔ Gives (srEnd q) w s y := by
  unfold SrEnd srEnd; exact step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_if (optL_iff (fun _ => gives_raise) (step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => freeAs_iff h) fun _ _ => gives_pure)) (step_iff (fun _ h => freeAs_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => raiseE_iff)
/-- The try clause (:151-176) -/
def srBody (o : V) : L V := do let k ← fn "locks.Event" [] []; let _ ← srTask k .none; let q ← loop (srTurn o) none; srEnd q
def SrBody (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "locks.Event" [] s []) y fun k s => Behind (SrTask k .none w s) y fun _ s => Behind (Runs (SrTurn o w) none s) y fun q s => SrEnd q w s y
theorem srBody_iff {o w s y} : SrBody o w s y ↔ Gives (srBody o) w s y := by
  unfold SrBody srBody; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => srTask_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := SrTurn _ w) (step := srTurn _) fun _ _ _ => srTurn_iff) fun _ _ => srEnd_iff
/-- A list that the body makes, known in the state by the numbers 0 and k -/
def ownList (k : Int) : V := .dict (V.list [.int 0, .int k, .nil])
/-- The shared variables at the start (:68-73) -/
def srVars (o d p : V) (q : Src) : Names := [(cs "loop", o), (cs "delay", d), (cs "parent_task", p), (cs "enum_coro_fns", enumV 0 q), (cs "winner_result", .none), (cs "winner_index", .none), (cs "unhandled_exceptions", ownList 2), (cs "exceptions", ownList 1), (cs "running_tasks", .nil), (cs "on_completed_fut", .none)]
/-- `loop or events.get_running_loop()` -/
def srLoop (o : V) : L V := do let b ← lift (truthM o); if b = true then return o else fn "events.get_running_loop" [] [] >>= fun o => return o
def SrLoop (o : V) (w : World) (s : S) (y : R V) : Prop := Truth o w s y fun b s => (b = true → y = (.ok (o), s)) ∧ (¬b = true → On (w.ask "events.get_running_loop" [] s []) y fun o s => y = (.ok (o), s))
theorem srLoop_iff {o w s y} : SrLoop o w s y ↔ Gives (srLoop o) w s y := by
  unfold SrLoop srLoop; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- staggered_race(coro_fns, delay, *, loop=None) -/
def srRace (a : RaceBy) : L V := do let o := dflt a.loop .none; let o ← srLoop o; let p ← fn "tasks.current_task" [o] []; let q ← lift (srcM a.fns); let _ ← lift (putVars (srVars o a.delay p q)); match ← tryL (α := V) (srBody o >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← lift (delVars ["exceptions", "unhandled_exceptions", "parent_task"]); fail e) | .inr r => (do let _ ← lift (delVars ["exceptions", "unhandled_exceptions", "parent_task"]); return r)
def SrRace (a : RaceBy) (w : World) (s : S) (y : R V) : Prop := ∀ o, Arg a.loop .none o → Behind (SrLoop o w s) y fun o s => On (w.ask "tasks.current_task" [o] s []) y fun p s => Source a.fns w s y fun q s => PutVars (srVars o a.delay p q) w s y fun _ s => Caught (fun z' : R V => Behind (SrBody o w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => DelVars ["exceptions", "unhandled_exceptions", "parent_task"] w s y fun _ s => y = (.error e, s)) (fun r s => DelVars ["exceptions", "unhandled_exceptions", "parent_task"] w s y fun _ s => y = (.ok (r), s))
theorem srRace_iff {a w s y} : SrRace a w s y ↔ Gives (srRace a) w s y := by
  unfold SrRace srRace; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => srLoop_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => source_iff h) fun _ _ => step_iff (fun _ h => putVars_iff h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => srBody_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => delVars_iff h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => delVars_iff h) fun _ _ => gives_pure))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

