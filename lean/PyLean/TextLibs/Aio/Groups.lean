import PyLean.TextLibs.Aio.Timeouts

/-! Lib/asyncio/taskgroups.py, CPython 3.15.2: TaskGroup, with its laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `if c: p`, for a c that is known -/
def whenL (c : Bool) (p : L Unit) : L Unit := if c = true then p else return ()
def WhenL (c : Bool) (P : S → R Unit → Prop) (s : S) (y : R Unit) : Prop := (c = true → P s y) ∧ (¬c = true → y = (.ok (), s))
theorem whenL_iff {c P p w s y} (h : ∀ s y, P s y ↔ Gives p w s y) : WhenL c P s y ↔ Gives (whenL c p) w s y := gives_if (h _ _) gives_pure
/-- `bool(o.n)` -/
def flagL (o : V) (n : String) : L Bool := do let v ← rd o n; let b ← is v; return b
def FlagL (o : V) (n : String) (w : World) (s : S) (y : R Bool) : Prop := ReadP o n w s y fun v s => Truth v w s y fun b s => y = (.ok b, s)
theorem flagL_iff {o n w s y} : FlagL o n w s y ↔ Gives (flagL o n) w s y := by unfold FlagL flagL; tk
macro "gk" : tactic => `(tactic| repeat' first
  | with_reducible exact flagL_iff
  | with_reducible refine behind_iff (fun _ => flagL_iff) fun _ _ => ?_
  | with_reducible refine behind_iff (fun _ => whenL_iff fun _ _ => ?_) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => loM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => plusAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lenZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fmtA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gtZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => eqZ_iff h) fun _ _ => ?_
  | with_reducible exact raiseE_iff
  | cp1)

/-! ### TaskGroup (:29-84) -/
def tgInit (o : V) : L V := do
  let _ ← sets o "_entered" (.bool false); let _ ← sets o "_exiting" (.bool false); let _ ← sets o "_aborting" (.bool false); let _ ← sets o "_loop" .none; let _ ← sets o "_parent_task" .none; let _ ← sets o "_parent_cancel_requested" (.bool false)
  let t ← fn "set"; let _ ← sets o "_tasks" t; let e ← lift (newOf []); let _ ← sets o "_errors" e; let _ ← sets o "_base_error" .none; let _ ← sets o "_on_completed_fut" .none; let _ ← sets o "_cancel_on_enter" (.bool false); return .none
def TgInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_entered" (.bool false) w s y fun s => Put o "_exiting" (.bool false) w s y fun s => Put o "_aborting" (.bool false) w s y fun s => Put o "_loop" .none w s y fun s => Put o "_parent_task" .none w s y fun s => Put o "_parent_cancel_requested" (.bool false) w s y fun s =>
  On (w.ask "set" [] s) y fun t s => Put o "_tasks" t w s y fun s => NewOf [] s y fun e s => Put o "_errors" e w s y fun s => Put o "_base_error" .none w s y fun s => Put o "_on_completed_fut" .none w s y fun s => Put o "_cancel_on_enter" (.bool false) w s y fun s => y = (.ok .none, s)
theorem tgInit_iff {o w s y} : TgInitAt o w s y ↔ Gives (tgInit o) w s y := by unfold TgInitAt tgInit; gk; refine step_iff (fun _ h => newOf_iff h) fun _ _ => ?_; gk
/-- ` n=len(o.n')` when that is true, else nothing -/
def countL (o : V) (n shown : String) : L T := do
  if (← flagL o n) = true then do let q ← rd o n; let k ← lift (lenZ q); let t ← lift (fmtA (.int k)); return cs (" " ++ shown ++ "=") ++ t else return []
def CountL (o : V) (n shown : String) (w : World) (s : S) (y : R T) : Prop := Behind (FlagL o n w s) y fun b s => (b = true → ReadP o n w s y fun q s => LenZ q w s y fun k s => FmtA (.int k) w s y fun t s => y = (.ok (cs (" " ++ shown ++ "=") ++ t), s)) ∧ (¬b = true → y = (.ok [], s))
theorem countL_iff {o n shown w s y} : CountL o n shown w s y ↔ Gives (countL o n shown) w s y := by unfold CountL countL; gk
def tgRepr (o : V) : L V := do
  let a ← countL o "_tasks" "tasks"; let b ← countL o "_errors" "errors"
  if (← flagL o "_aborting") = true then return .str (cs "<TaskGroup" ++ (a ++ (b ++ cs " cancelling>")))
  else if (← flagL o "_entered") = true then return .str (cs "<TaskGroup" ++ (a ++ (b ++ cs " entered>"))) else return .str (cs "<TaskGroup" ++ (a ++ (b ++ cs ">")))
def TgReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (CountL o "_tasks" "tasks" w s) y fun a s => Behind (CountL o "_errors" "errors" w s) y fun b s => Behind (FlagL o "_aborting" w s) y fun c s =>
  (c = true → y = (.ok (.str (cs "<TaskGroup" ++ (a ++ (b ++ cs " cancelling>")))), s)) ∧ (¬c = true → Behind (FlagL o "_entered" w s) y fun e s =>
    (e = true → y = (.ok (.str (cs "<TaskGroup" ++ (a ++ (b ++ cs " entered>")))), s)) ∧ (¬e = true → y = (.ok (.str (cs "<TaskGroup" ++ (a ++ (b ++ cs ">")))), s)))
theorem tgRepr_iff {o w s y} : TgReprAt o w s y ↔ Gives (tgRepr o) w s y := by unfold TgReprAt tgRepr; refine behind_iff (fun _ => countL_iff) fun _ _ => behind_iff (fun _ => countL_iff) fun _ _ => ?_; gk
/-- `raise RuntimeError(f"TaskGroup {self!r}...")` -/
def tgFail {α : Type} (o : V) (t : String) : L α := do let r ← lift (repA o); fail (rtX (cs "TaskGroup " ++ (r ++ cs t)))
def TgFail {α : Type} (o : V) (t : String) (w : World) (s : S) (y : R α) : Prop := RepW w y .whole o s fun r s => y = (.error (builtinX "RuntimeError" [] (cs "TaskGroup " ++ (r ++ cs t))), s)
theorem tgFail_iff {α : Type} {o t w s} {y : R α} : TgFail o t w s y ↔ Gives (tgFail o t) w s y := by unfold TgFail tgFail; gk
/-- The body of __aenter__() behind the loop -/
def tgEnterIn (o : V) : L V := do
  let l ← rd o "_loop"; let t ← fn "tasks.current_task" [l]; let _ ← sets o "_parent_task" t
  if (← rd o "_parent_task") = .none then tgFail o " cannot determine the parent task" else do
    let _ ← sets o "_entered" (.bool true); let c ← flagL o "_cancel_on_enter"; let _ ← whenL c (do let _ ← me o "cancel"; return ()); return o
def TgEnterIn (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => On (w.ask "tasks.current_task" [l] s) y fun t s => Put o "_parent_task" t w s y fun s => ReadP o "_parent_task" w s y fun p s =>
  (p = .none → TgFail o " cannot determine the parent task" w s y) ∧ (¬p = .none → Put o "_entered" (.bool true) w s y fun s => Behind (FlagL o "_cancel_on_enter" w s) y fun c s =>
    Behind (WhenL c (fun s r => MethK o "cancel" [] [] w s r fun _ s => r = (.ok (), s)) s) y fun _ s => y = (.ok o, s))
theorem tgEnterIn_iff {o w s y} : TgEnterIn o w s y ↔ Gives (tgEnterIn o) w s y := by unfold TgEnterIn tgEnterIn; gk; exact tgFail_iff
def tgEnter (o : V) : L V := do
  if (← flagL o "_entered") = true then tgFail o " has already been entered" else do
    if (← rd o "_loop") = .none then do let l ← fn "events.get_running_loop"; let _ ← sets o "_loop" l; tgEnterIn o else tgEnterIn o
def TgEnterAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_entered" w s) y fun e s => (e = true → TgFail o " has already been entered" w s y) ∧
  (¬e = true → ReadP o "_loop" w s y fun l s => (l = .none → On (w.ask "events.get_running_loop" [] s) y fun l s => Put o "_loop" l w s y fun s => TgEnterIn o w s y) ∧ (¬l = .none → TgEnterIn o w s y))
theorem tgEnter_iff {o w s y} : TgEnterAt o w s y ↔ Gives (tgEnter o) w s y := by unfold TgEnterAt tgEnter; gk <;> first | exact tgFail_iff | exact tgEnterIn_iff
/-- The finally of __aexit__() -/
def tgClear (o : V) : L Unit := do let _ ← sets o "_parent_task" .none; let _ ← sets o "_errors" .none; let _ ← sets o "_base_error" .none; return ()
def TgClear (o : V) (w : World) (s : S) (y : R Unit) : Prop := Put o "_parent_task" .none w s y fun s => Put o "_errors" .none w s y fun s => Put o "_base_error" .none w s y fun s => y = (.ok (), s)
theorem tgClear_iff {o w s y} : TgClear o w s y ↔ Gives (tgClear o) w s y := by unfold TgClear tgClear; gk
/-- The body of __aexit__(); tb is not looked at. -/
def tgLeave (a : ExitArgs) : L V := do
  match ← tryL (do let c ← me a.self "_aexit" [a.et, a.ev]; awaitL c) ["BaseException"] with
  | .inl e => do let _ ← tgClear a.self; fail e
  | .inr v => do let _ ← tgClear a.self; return v
def TgLeaveAt (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => MethK a.self "_aexit" [a.et, a.ev] [] w s r fun c s => Awaited c w s r fun v s => r = (.ok v, s)) ["BaseException"] y
  (fun e s => Behind (TgClear a.self w s) y fun _ s => y = (.error e, s)) fun v s => Behind (TgClear a.self w s) y fun _ s => y = (.ok v, s)
theorem tgLeave_iff {a w s y} : TgLeaveAt a w s y ↔ Gives (tgLeave a) w s y := by
  unfold TgLeaveAt tgLeave; refine caught_iff (fun _ => ?_) (fun _ _ => behind_iff (fun _ => tgClear_iff) fun _ _ => gives_raise) fun _ _ => behind_iff (fun _ => tgClear_iff) fun _ _ => gives_pure
  gk; rw [← gives_ret]; exact awaited_iff fun _ _ => gives_pure

/-! ### _aexit() (:86-204), from its end to its beginning -/
def tgMany (o : V) : L V := do let e ← rd o "_errors"; let g ← fn "BaseExceptionGroup" [.str (cs "unhandled errors in a TaskGroup"), e]; raiseE g
def TgMany (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_errors" w s y fun e s => On (w.ask "BaseExceptionGroup" [.str (cs "unhandled errors in a TaskGroup"), e] s) y fun g s => RaiseE g s y
theorem tgMany_iff {o w s y} : TgMany o w s y ↔ Gives (tgMany o) w s y := by unfold TgMany tgMany; gk
/-- What is raised when there are errors -/
def tgErrs (a : ExitArgs) : L V := do
  if a.et = .none then tgMany a.self else do
    if (← is (← fn "issubclass" [a.et, cls "GeneratorExit"])) = true then do let e ← rd a.self "_errors"; let n ← lift (lenZ e); if n = 1 then raiseE a.ev else tgMany a.self
    else tgMany a.self
def TgErrs (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := (a.et = .none → TgMany a.self w s y) ∧ (¬a.et = .none → On (w.ask "issubclass" [a.et, .meth (cs "GeneratorExit")] s) y fun g s => Truth g w s y fun b s =>
  (b = true → ReadP a.self "_errors" w s y fun e s => LenZ e w s y fun n s => (n = 1 → RaiseE a.ev s y) ∧ (¬n = 1 → TgMany a.self w s y)) ∧ (¬b = true → TgMany a.self w s y))
theorem tgErrs_iff {a w s y} : TgErrs a w s y ↔ Gives (tgErrs a) w s y := by unfold TgErrs tgErrs; gk <;> exact tgMany_iff
def tgLast (a : ExitArgs) : L V := do
  if (← flagL a.self "_errors") = true then do
    let p ← rd a.self "_parent_task"; let c ← me p "cancelling"; let b ← is c
    let _ ← whenL b (do let p ← rd a.self "_parent_task"; let _ ← me p "uncancel"; let p ← rd a.self "_parent_task"; let _ ← me p "cancel"; return ()); tgErrs a
  else return .bool true
def TgLast (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "_errors" w s) y fun e s => (e = true → ReadP a.self "_parent_task" w s y fun p s => MethK p "cancelling" [] [] w s y fun c s => Truth c w s y fun b s =>
    Behind (WhenL b (fun s r => ReadP a.self "_parent_task" w s r fun p s => MethK p "uncancel" [] [] w s r fun _ s => ReadP a.self "_parent_task" w s r fun p s => MethK p "cancel" [] [] w s r fun _ s => r = (.ok (), s)) s) y fun _ s => TgErrs a w s y) ∧
  (¬e = true → y = (.ok (.bool true), s))
theorem tgLast_iff {a w s y} : TgLast a w s y ↔ Gives (tgLast a) w s y := by unfold TgLast tgLast; gk; exact tgErrs_iff
/-- `if et is not None and not issubclass(et, CancelledError): self._errors.append(exc)`, and what is behind it -/
def tgOwn (a : ExitArgs) : L V := do
  if a.et = .none then tgLast a else do
    let c ← is (← fn "issubclass" [a.et, cls "CancelledError"]); let _ ← whenL (!c) (do let e ← rd a.self "_errors"; let _ ← me e "append" [a.ev]; return ()); tgLast a
def TgOwn (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := (a.et = .none → TgLast a w s y) ∧ (¬a.et = .none → On (w.ask "issubclass" [a.et, .meth (cs "CancelledError")] s) y fun c s => Truth c w s y fun c s =>
  Behind (WhenL (!c) (fun s r => ReadP a.self "_errors" w s r fun e s => MethK e "append" [a.ev] [] w s r fun _ s => r = (.ok (), s)) s) y fun _ s => TgLast a w s y)
theorem tgOwn_iff {a w s y} : TgOwn a w s y ↔ Gives (tgOwn a) w s y := by unfold TgOwn tgOwn; gk <;> exact tgLast_iff
/-- p is propagate_cancellation_error, as it is at the end. -/
def tgPass (a : ExitArgs) (p : V) : L V := do if p = .none then tgOwn a else do if (← flagL a.self "_errors") = true then tgOwn a else raiseE p
def TgPass (a : ExitArgs) (p : V) (w : World) (s : S) (y : R V) : Prop := (p = .none → TgOwn a w s y) ∧ (¬p = .none → Behind (FlagL a.self "_errors" w s) y fun e s => (e = true → TgOwn a w s y) ∧ (¬e = true → RaiseE p s y))
theorem tgPass_iff {a p w s y} : TgPass a p w s y ↔ Gives (tgPass a p) w s y := by unfold TgPass tgPass; gk <;> exact tgOwn_iff
/-- Behind the loop: q is propagate_cancellation_error and pending_cancellation_error. -/
def tgEnd (a : ExitArgs) (q : V × V) : L V := do
  if (← flagL a.self "_tasks") = true then fail assertN else do
    if (← rd a.self "_base_error") = .none then do
      if (← flagL a.self "_parent_cancel_requested") = true then do
        let p ← rd a.self "_parent_task"; let n ← me p "uncancel"; let z ← lift (eqZ n (.int 0))
        if (← is z) = true then tgPass a .none else if q.1 = .none then tgPass a q.2 else tgPass a q.1
      else tgPass a q.1
    else do let e ← rd a.self "_base_error"; raiseE e
def TgEnd (a : ExitArgs) (q : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "_tasks" w s) y fun t s => (t = true → y = (.error (builtinX "AssertionError" [] []), s)) ∧ (¬t = true → ReadP a.self "_base_error" w s y fun b s =>
  (b = .none → Behind (FlagL a.self "_parent_cancel_requested" w s) y fun r s => (r = true → ReadP a.self "_parent_task" w s y fun p s => MethK p "uncancel" [] [] w s y fun n s => EqZ w y n (.int 0) s fun z s => Truth z w s y fun z s =>
      (z = true → TgPass a .none w s y) ∧ (¬z = true → (q.1 = .none → TgPass a q.2 w s y) ∧ (¬q.1 = .none → TgPass a q.1 w s y))) ∧ (¬r = true → TgPass a q.1 w s y)) ∧
  (¬b = .none → ReadP a.self "_base_error" w s y fun e s => RaiseE e s y))
theorem tgEnd_iff {a q w s y} : TgEnd a q w s y ↔ Gives (tgEnd a q) w s y := by unfold TgEnd tgEnd; gk <;> exact tgPass_iff
/-- One turn of the while: q is propagate_cancellation_error and pending_cancellation_error. -/
def tgTurn (a : ExitArgs) (q : V × V) : L ((V × V) ⊕ (V × V)) := do
  if (← flagL a.self "_tasks") = true then do
    let f ← rd a.self "_on_completed_fut"
    let _ ← whenL (decide (f = .none)) (do let l ← rd a.self "_loop"; let f ← me l "create_future"; let _ ← sets a.self "_on_completed_fut" f; return ())
    match ← tryL (do let f ← rd a.self "_on_completed_fut"; awaitL f) ["CancelledError"] with
    | .inl e => do
      if (← flagL a.self "_aborting") = true then do let _ ← sets a.self "_on_completed_fut" .none; return .inl (q.1, excObj e)
      else do let _ ← me a.self "_abort" [] (handling e); let _ ← sets a.self "_on_completed_fut" .none; return .inl (excObj e, excObj e)
    | .inr _ => do let _ ← sets a.self "_on_completed_fut" .none; return .inl q
  else return .inr q
def TgTurn (a : ExitArgs) (w : World) (q : V × V) (s : S) (y : R ((V × V) ⊕ (V × V))) : Prop := Behind (FlagL a.self "_tasks" w s) y fun t s => (t = true → ReadP a.self "_on_completed_fut" w s y fun f s =>
    Behind (WhenL (decide (f = .none)) (fun s r => ReadP a.self "_loop" w s r fun l s => MethK l "create_future" [] [] w s r fun f s => Put a.self "_on_completed_fut" f w s r fun s => r = (.ok (), s)) s) y fun _ s =>
    Caught (fun r : R V => ReadP a.self "_on_completed_fut" w s r fun f s => Awaited f w s r fun v s => r = (.ok v, s)) ["CancelledError"] y
      (fun e s => Behind (FlagL a.self "_aborting" w s) y fun b s => (b = true → Put a.self "_on_completed_fut" .none w s y fun s => y = (.ok (.inl (q.1, excObj e)), s)) ∧
        (¬b = true → MethK a.self "_abort" [] (handling e) w s y fun _ s => Put a.self "_on_completed_fut" .none w s y fun s => y = (.ok (.inl (excObj e, excObj e)), s)))
      fun _ s => Put a.self "_on_completed_fut" .none w s y fun s => y = (.ok (.inl q), s)) ∧
  (¬t = true → y = (.ok (.inr q), s))
theorem tgTurn_iff {a w q s y} : TgTurn a w q s y ↔ Gives (tgTurn a q) w s y := by
  unfold TgTurn tgTurn; gk; rw [← gives_ret]; exact awaited_iff fun _ _ => gives_pure
/-- What is behind `self._exiting = True` and before the loop: the first propagate_cancellation_error -/
def tgStart (a : ExitArgs) : L V := do
  let _ ← whenL (decide (a.ev ≠ .none)) (do
    let b ← is (← me a.self "_is_base_error" [a.ev]); whenL b (do let e ← rd a.self "_base_error"; whenL (decide (e = .none)) (do let _ ← sets a.self "_base_error" a.ev; return ())))
  if a.et = .none then return .none else do
    let c ← is (← fn "issubclass" [a.et, cls "CancelledError"]); let b ← flagL a.self "_aborting"; let _ ← whenL (!b) (do let _ ← me a.self "_abort"; return ())
    if c = true then return a.ev else return .none
def TgStart (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := Behind (WhenL (decide (a.ev ≠ .none)) (fun s r => MethK a.self "_is_base_error" [a.ev] [] w s r fun b s => Truth b w s r fun b s =>
    WhenL b (fun s r => ReadP a.self "_base_error" w s r fun e s => WhenL (decide (e = .none)) (fun s r => Put a.self "_base_error" a.ev w s r fun s => r = (.ok (), s)) s r) s r) s) y fun _ s =>
  (a.et = .none → y = (.ok .none, s)) ∧ (¬a.et = .none → On (w.ask "issubclass" [a.et, .meth (cs "CancelledError")] s) y fun c s => Truth c w s y fun c s => Behind (FlagL a.self "_aborting" w s) y fun b s =>
    Behind (WhenL (!b) (fun s r => MethK a.self "_abort" [] [] w s r fun _ s => r = (.ok (), s)) s) y fun _ s => (c = true → y = (.ok a.ev, s)) ∧ (¬c = true → y = (.ok .none, s)))
theorem tgStart_iff {a w s y} : TgStart a w s y ↔ Gives (tgStart a) w s y := by
  unfold TgStart tgStart; gk; exact whenL_iff fun _ _ => by gk; exact whenL_iff fun _ _ => by gk
/-- The body of _aexit(et, exc); a.tb is no parameter of it. -/
def tgExit (a : ExitArgs) : L V := do let _ ← sets a.self "_exiting" (.bool true); let p ← tgStart a; let q ← loop (tgTurn a) (p, .none); tgEnd a q
def TgExitAt (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := Put a.self "_exiting" (.bool true) w s y fun s => Behind (TgStart a w s) y fun p s => Behind (Runs (TgTurn a w) (p, .none) s) y fun q s => TgEnd a q w s y
theorem tgExit_iff {a w s y} : TgExitAt a w s y ↔ Gives (tgExit a) w s y := by
  unfold TgExitAt tgExit; gk; exact behind_iff (fun _ => tgStart_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := TgTurn a w) (step := tgTurn a) fun _ _ _ => tgTurn_iff) fun _ _ => tgEnd_iff

/-! ### Tasks (:206-334) -/
structure AddArgs where
  self : V
  coro : V
  kwds : Names
def tgRefuse (a : AddArgs) (t : String) : L V := do let _ ← me a.coro "close"; tgFail a.self t
def TgRefuse (a : AddArgs) (t : String) (w : World) (s : S) (y : R V) : Prop := MethK a.coro "close" [] [] w s y fun _ s => TgFail a.self t w s y
theorem tgRefuse_iff {a t w s y} : TgRefuse a t w s y ↔ Gives (tgRefuse a t) w s y := by unfold TgRefuse tgRefuse; gk; exact tgFail_iff
def tgAdd (a : AddArgs) : L V := do
  let l ← rd a.self "_loop"; let t ← me l "create_task" [a.coro] a.kwds; let p ← rd a.self "_parent_task"; let _ ← fn "futures.future_add_to_awaited_by" [t, p]
  let q ← rd a.self "_tasks"; let _ ← me q "add" [t]; let f ← rd t "add_done_callback"; let g ← rd a.self "_on_task_done"; let _ ← app f [g]
  if (← flagL a.self "_aborting") = true then do let d ← is (← me t "done"); let _ ← whenL (!d) (do let _ ← me t "cancel"; return ()); return t else return t
def TgAdd (a : AddArgs) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_loop" w s y fun l s => MethK l "create_task" [a.coro] a.kwds w s y fun t s => ReadP a.self "_parent_task" w s y fun p s => On (w.ask "futures.future_add_to_awaited_by" [t, p] s) y fun _ s =>
  ReadP a.self "_tasks" w s y fun q s => MethK q "add" [t] [] w s y fun _ s => ReadP t "add_done_callback" w s y fun f s => ReadP a.self "_on_task_done" w s y fun g s => Called f [g] [] w s y fun _ s => Behind (FlagL a.self "_aborting" w s) y fun b s =>
  (b = true → MethK t "done" [] [] w s y fun d s => Truth d w s y fun d s => Behind (WhenL (!d) (fun s r => MethK t "cancel" [] [] w s r fun _ s => r = (.ok (), s)) s) y fun _ s => y = (.ok t, s)) ∧ (¬b = true → y = (.ok t, s))
theorem tgAdd_iff {a w s y} : TgAdd a w s y ↔ Gives (tgAdd a) w s y := by unfold TgAdd tgAdd; gk
def tgOpen (a : AddArgs) : L V := do if (← flagL a.self "_aborting") = true then tgRefuse a " is shutting down" else tgAdd a
def TgOpen (a : AddArgs) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "_aborting" w s) y fun b s => (b = true → TgRefuse a " is shutting down" w s y) ∧ (¬b = true → TgAdd a w s y)
theorem tgOpen_iff {a w s y} : TgOpen a w s y ↔ Gives (tgOpen a) w s y := by unfold TgOpen tgOpen; gk <;> first | exact tgRefuse_iff | exact tgAdd_iff
def tgCreate (a : AddArgs) : L V := do
  if (← flagL a.self "_entered") = true then do
    if (← flagL a.self "_exiting") = true then do if (← flagL a.self "_tasks") = true then tgOpen a else tgRefuse a " is finished" else tgOpen a
  else tgRefuse a " has not been entered"
def TgCreateAt (a : AddArgs) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "_entered" w s) y fun e s => (e = true → Behind (FlagL a.self "_exiting" w s) y fun x s =>
    (x = true → Behind (FlagL a.self "_tasks" w s) y fun t s => (t = true → TgOpen a w s y) ∧ (¬t = true → TgRefuse a " is finished" w s y)) ∧ (¬x = true → TgOpen a w s y)) ∧ (¬e = true → TgRefuse a " has not been entered" w s y)
theorem tgCreate_iff {a w s y} : TgCreateAt a w s y ↔ Gives (tgCreate a) w s y := by unfold TgCreateAt tgCreate; gk <;> first | exact tgRefuse_iff | exact tgOpen_iff
/-- a is self and exc. -/
def tgIsBase (a : V × V) : L V := do
  if (← is (← fn "isinstance" [a.2, cls "BaseException"])) = true then do let b ← fn "isinstance" [a.2, V.list [cls "SystemExit", cls "KeyboardInterrupt"]]; return b else fail assertN
def TgIsBaseAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [a.2, .meth (cs "BaseException")] s) y fun b s => Truth b w s y fun b s =>
  (b = true → On (w.ask "isinstance" [a.2, V.list [.meth (cs "SystemExit"), .meth (cs "KeyboardInterrupt")]] s) y fun b s => y = (.ok b, s)) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem tgIsBase_iff {a w s y} : TgIsBaseAt a w s y ↔ Gives (tgIsBase a) w s y := by unfold TgIsBaseAt tgIsBase; gk
def tgStop (o : V) : L V := do
  let _ ← sets o "_aborting" (.bool true); let q ← rd o "_tasks"; let _ ← forL q () fun _ t => (do let d ← is (← me t "done"); whenL (!d) (do let _ ← me t "cancel"; return ()) : L Unit); return .none
def TgStopAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_aborting" (.bool true) w s y fun s => ReadP o "_tasks" w s y fun q s =>
  For q () (fun _ t s r => MethK t "done" [] [] w s r fun d s => Truth d w s r fun d s => WhenL (!d) (fun s r => MethK t "cancel" [] [] w s r fun _ s => r = (.ok (), s)) s r) w s y fun _ s => y = (.ok .none, s)
theorem tgStop_iff {o w s y} : TgStopAt o w s y ↔ Gives (tgStop o) w s y := by unfold TgStopAt tgStop; gk; exact whenL_iff fun _ _ => by gk
/-- The future of _aexit() is told when the last task is done. -/
def tgTell (o : V) : L Unit := do
  if (← rd o "_on_completed_fut") = .none then return () else do
    let t ← flagL o "_tasks"; whenL (!t) (do let f ← rd o "_on_completed_fut"; let d ← is (← me f "done"); whenL (!d) (do let f ← rd o "_on_completed_fut"; let _ ← me f "set_result" [.bool true]; return ()))
def TgTell (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_on_completed_fut" w s y fun f s => (f = .none → y = (.ok (), s)) ∧ (¬f = .none → Behind (FlagL o "_tasks" w s) y fun t s => WhenL (!t) (fun s r => ReadP o "_on_completed_fut" w s r fun f s =>
  MethK f "done" [] [] w s r fun d s => Truth d w s r fun d s => WhenL (!d) (fun s r => ReadP o "_on_completed_fut" w s r fun f s => MethK f "set_result" [.bool true] [] w s r fun _ s => r = (.ok (), s)) s r) s y)
theorem tgTell_iff {o w s y} : TgTell o w s y ↔ Gives (tgTell o) w s y := by unfold TgTell tgTell; gk; exact whenL_iff fun _ _ => by gk; exact whenL_iff fun _ _ => by gk
/-- The parent is done: a is self and the task, e the exception of the task. -/
def tgLate (a : V × V) (e : V) : L V := do
  let l ← rd a.1 "_loop"; let f ← rd l "call_exception_handler"; let r ← lift (repA a.2); let p ← rd a.1 "_parent_task"; let u ← lift (fmtA p)
  let d ← lift (newM 0 (.dict (V.list [pairV "message" (.str (cs "Task " ++ (r ++ (cs " has errored out but its parent task " ++ (u ++ cs " is already completed"))))), pairV "exception" e, pairV "task" a.2]))); let _ ← app f [d]; return .none
def TgLate (a : V × V) (e : V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_loop" w s y fun l s => ReadP l "call_exception_handler" w s y fun f s => RepW w y .whole a.2 s fun r s => ReadP a.1 "_parent_task" w s y fun p s => FmtA p w s y fun u s =>
  Called f [newV s 0 (.dict (V.list [V.list [.str (cs "message"), .str (cs "Task " ++ (r ++ (cs " has errored out but its parent task " ++ (u ++ cs " is already completed"))))], V.list [.str (cs "exception"), e], V.list [.str (cs "task"), a.2]]))] [] w s y fun _ s => y = (.ok .none, s)
theorem tgLate_iff {a e w s y} : TgLate a e w s y ↔ Gives (tgLate a e) w s y := by unfold TgLate tgLate; gk; refine newM_step ?_; gk
/-- The error e of a task: it is kept, and the group is stopped. -/
def tgError (a : V × V) (e : V) : L V := do
  let q ← rd a.1 "_errors"; let _ ← me q "append" [e]; let b ← is (← me a.1 "_is_base_error" [e])
  let _ ← whenL b (do let c ← rd a.1 "_base_error"; whenL (decide (c = .none)) (do let _ ← sets a.1 "_base_error" e; return ()))
  let p ← rd a.1 "_parent_task"
  if (← is (← me p "done")) = true then tgLate a e else do
    if (← flagL a.1 "_aborting") = true then return .none else do
      if (← flagL a.1 "_parent_cancel_requested") = true then return .none else do
        let _ ← me a.1 "_abort"; let _ ← sets a.1 "_parent_cancel_requested" (.bool true); let p ← rd a.1 "_parent_task"; let _ ← me p "cancel"; return .none
def TgError (a : V × V) (e : V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_errors" w s y fun q s => MethK q "append" [e] [] w s y fun _ s => MethK a.1 "_is_base_error" [e] [] w s y fun b s => Truth b w s y fun b s =>
  Behind (WhenL b (fun s r => ReadP a.1 "_base_error" w s r fun c s => WhenL (decide (c = .none)) (fun s r => Put a.1 "_base_error" e w s r fun s => r = (.ok (), s)) s r) s) y fun _ s =>
  ReadP a.1 "_parent_task" w s y fun p s => MethK p "done" [] [] w s y fun d s => Truth d w s y fun d s => (d = true → TgLate a e w s y) ∧ (¬d = true → Behind (FlagL a.1 "_aborting" w s) y fun g s => (g = true → y = (.ok .none, s)) ∧
    (¬g = true → Behind (FlagL a.1 "_parent_cancel_requested" w s) y fun c s => (c = true → y = (.ok .none, s)) ∧ (¬c = true → MethK a.1 "_abort" [] [] w s y fun _ s => Put a.1 "_parent_cancel_requested" (.bool true) w s y fun s =>
      ReadP a.1 "_parent_task" w s y fun p s => MethK p "cancel" [] [] w s y fun _ s => y = (.ok .none, s))))
theorem tgError_iff {a e w s y} : TgError a e w s y ↔ Gives (tgError a e) w s y := by unfold TgError tgError; gk <;> first | exact tgLate_iff | exact whenL_iff fun _ _ => by gk
/-- a is self and the task. -/
def tgDone (a : V × V) : L V := do
  let q ← rd a.1 "_tasks"; let _ ← me q "discard" [a.2]; let p ← rd a.1 "_parent_task"; let _ ← fn "futures.future_discard_from_awaited_by" [a.2, p]; let _ ← tgTell a.1
  if (← is (← me a.2 "cancelled")) = true then return .none else do let e ← me a.2 "exception"; if e = .none then return .none else tgError a e
def TgDoneAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_tasks" w s y fun q s => MethK q "discard" [a.2] [] w s y fun _ s => ReadP a.1 "_parent_task" w s y fun p s => On (w.ask "futures.future_discard_from_awaited_by" [a.2, p] s) y fun _ s =>
  Behind (TgTell a.1 w s) y fun _ s => MethK a.2 "cancelled" [] [] w s y fun c s => Truth c w s y fun c s => (c = true → y = (.ok .none, s)) ∧ (¬c = true → MethK a.2 "exception" [] [] w s y fun e s => (e = .none → y = (.ok .none, s)) ∧ (¬e = .none → TgError a e w s y))
theorem tgDone_iff {a w s y} : TgDoneAt a w s y ↔ Gives (tgDone a) w s y := by unfold TgDoneAt tgDone; gk; refine behind_iff (fun _ => tgTell_iff) fun _ _ => ?_; gk; exact tgError_iff
/-- cancel() when the group is entered and has not ended -/
def tgCancelIn (o : V) : L V := do
  if (← flagL o "_aborting") = true then return .none else do
    let _ ← me o "_abort"
    if (← flagL o "_parent_task") = true then do
      if (← flagL o "_parent_cancel_requested") = true then return .none else do let _ ← sets o "_parent_cancel_requested" (.bool true); let p ← rd o "_parent_task"; let _ ← me p "cancel"; return .none
    else return .none
def TgCancelIn (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_aborting" w s) y fun g s => (g = true → y = (.ok .none, s)) ∧ (¬g = true → MethK o "_abort" [] [] w s y fun _ s => Behind (FlagL o "_parent_task" w s) y fun p s =>
  (p = true → Behind (FlagL o "_parent_cancel_requested" w s) y fun c s => (c = true → y = (.ok .none, s)) ∧ (¬c = true → Put o "_parent_cancel_requested" (.bool true) w s y fun s => ReadP o "_parent_task" w s y fun p s => MethK p "cancel" [] [] w s y fun _ s => y = (.ok .none, s))) ∧
  (¬p = true → y = (.ok .none, s)))
theorem tgCancelIn_iff {o w s y} : TgCancelIn o w s y ↔ Gives (tgCancelIn o) w s y := by unfold TgCancelIn tgCancelIn; gk
def tgCancel (o : V) : L V := do
  if (← flagL o "_entered") = true then do
    if (← flagL o "_exiting") = true then do if (← flagL o "_tasks") = true then tgCancelIn o else return .none else tgCancelIn o
  else do let _ ← sets o "_cancel_on_enter" (.bool true); return .none
def TgCancelAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_entered" w s) y fun e s => (e = true → Behind (FlagL o "_exiting" w s) y fun x s => (x = true → Behind (FlagL o "_tasks" w s) y fun t s => (t = true → TgCancelIn o w s y) ∧ (¬t = true → y = (.ok .none, s))) ∧
  (¬x = true → TgCancelIn o w s y)) ∧ (¬e = true → Put o "_cancel_on_enter" (.bool true) w s y fun s => y = (.ok .none, s))
theorem tgCancel_iff {o w s y} : TgCancelAt o w s y ↔ Gives (tgCancel o) w s y := by unfold TgCancelAt tgCancel; gk <;> exact tgCancelIn_iff

/-- _aexit() ends with True or with an exception, and nothing else. -/
def GroupTrue : Prop := ∀ a w s v s', TgExitAt a w s (.ok v, s') → v = .bool true
theorem only_raiseE {P : V → Prop} {v} : Only P (raiseE v) := by unfold raiseE; split <;> exact only_fail
theorem groupTrue : GroupTrue := fun a w s v s' g => by
  have m : Only (· = .bool true) (tgMany a.self) := by unfold tgMany; exact only_bind fun _ => only_bind fun _ => only_raiseE
  have e : Only (· = .bool true) (tgErrs a) := by unfold tgErrs; ok <;> first | exact m | exact only_raiseE
  have l : Only (· = .bool true) (tgLast a) := by unfold tgLast; ok; exact e
  have o : Only (· = .bool true) (tgOwn a) := by unfold tgOwn; ok <;> exact l
  have p : ∀ q, Only (· = .bool true) (tgPass a q) := fun q => by unfold tgPass; ok <;> first | exact o | exact only_raiseE
  have h : Only (· = .bool true) (tgExit a) := by unfold tgExit tgEnd; ok <;> first | exact p _ | exact only_raiseE
  exact h _ _ _ _ (tgExit_iff.1 g)

/-! ### The coroutines -/
/-- The call of TaskGroup.__aenter__(), whose coroutine is awaited when the second part of a is true -/
def tgEnterC (a : V × Bool) : L V := coF "TaskGroup.__aenter__" id tgEnter a
abbrev TgEnterC : V × Bool → World → S → R V → Prop := CoAt "TaskGroup.__aenter__" id TgEnterAt
theorem tgEnterC_iff {a w s y} : TgEnterC a w s y ↔ Gives (tgEnterC a) w s y := coF_iff tgEnter_iff
/-- The call of TaskGroup.__aexit__(), whose coroutine is awaited when the second part of a is true -/
def tgLeaveC (a : ExitArgs × Bool) : L V := coF "TaskGroup.__aexit__" id tgLeave a
abbrev TgLeaveC : ExitArgs × Bool → World → S → R V → Prop := CoAt "TaskGroup.__aexit__" id TgLeaveAt
theorem tgLeaveC_iff {a w s y} : TgLeaveC a w s y ↔ Gives (tgLeaveC a) w s y := coF_iff tgLeave_iff
/-- The call of TaskGroup._aexit(), whose coroutine is awaited when the second part of a is true -/
def tgExitC (a : ExitArgs × Bool) : L V := coF "TaskGroup._aexit" id tgExit a
abbrev TgExitC : ExitArgs × Bool → World → S → R V → Prop := CoAt "TaskGroup._aexit" id TgExitAt
theorem tgExitC_iff {a w s y} : TgExitC a w s y ↔ Gives (tgExitC a) w s y := coF_iff tgExit_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
