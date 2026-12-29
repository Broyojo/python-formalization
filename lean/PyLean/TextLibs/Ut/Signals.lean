import PyLean.TextLibs.Ut.Result

/-! Lib/unittest/signals.py, CPython 3.15.2, with its laws. `_interrupt_handler` is an attribute of the state under the name signals._interrupt_handler; SIGINT is 2, SIG_DFL 0 and SIG_IGN 1. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def sigint : V := .int 2
def handlerX : X := typeX (cs "expected SIGINT signal handler to be signal.SIG_IGN, signal.SIG_DFL, or a callable object")
/-- The function that is put in the place of SIG_IGN: it does nothing. -/
def ignoring : V := cls "_InterruptHandler.__init__.<locals>.default_handler"
/-- What a call of it with two arguments does: `pass` -/
def ignoringRun (_signum _frame : V) : M V := return .none
def interruptInit (d : V) : M V := do
  puts [(cs "self.called", .bool false), (cs "self.original_handler", d)]
  if (← truthM (← call "isinstance" [d, cls "int"])) = true then do
    if (← truthM (← eqM d (.int 0))) = true then do set "self.default_handler" (cls "signal.default_int_handler"); return .none
    else if (← truthM (← eqM d (.int 1))) = true then do set "self.default_handler" ignoring; return .none
    else raise handlerX
  else do set "self.default_handler" d; return .none
def InterruptInitAt (d : V) (w : World) (s : S) (y : R V) : Prop :=
  let Keep (h : V) (s : S) : Prop := y = (.ok .none, s.put [(cs "self.default_handler", h)])
  On (w.ask "isinstance" [d, cls "int"] (s.put [(cs "self.called", .bool false), (cs "self.original_handler", d)])) y fun r s => Truth r w s y fun b s =>
    (b = true → Compared d (.int 0) w s y fun r s => Truth r w s y fun b s => (b = true → Keep (cls "signal.default_int_handler") s) ∧
      (¬b = true → Compared d (.int 1) w s y fun r s => Truth r w s y fun b s => (b = true → Keep ignoring s) ∧ (¬b = true → y = (.error handlerX, s)))) ∧ (¬b = true → Keep d s)
theorem interruptInit_iff {d w s y} : InterruptInitAt d w s y ↔ y = interruptInit d w s := by unfold InterruptInitAt interruptInit; utr
/-- `for r in l: r.stop()` -/
def stopAll : List V → M V | [] => return .none | r :: l => do let _ ← meth r "stop"; stopAll l
def StopAll (w : World) (y : R V) : List V → S → Prop | [], s => y = (.ok .none, s) | r :: l, s => Meth r "stop" [] w s y fun _ s => StopAll w y l s
theorem stopAll_iff {w y} : ∀ {l s}, StopAll w y l s ↔ y = stopAll l w s
  | [], _ => Iff.rfl
  | r :: l, _ => by unfold StopAll stopAll; rw [bind_run]; exact meth_iff fun _ _ => stopAll_iff
def interruptThird : M V := do
  set "self.called" (.bool true)
  stopAll (← iterM (← call "_results.keys"))
def interruptSecond (c : T) (signum frame : V) : M V := do
  if (← truthM (← sf c "called")) = true then do let _ ← callV (← sf c "default_handler") [signum, frame]; interruptThird else interruptThird
def interruptCall (c : T) (signum frame : V) : M V := do
  let i ← call "signal.getsignal" [sigint]
  if i ≠ me then do let _ ← callV (← sf c "default_handler") [signum, frame]; interruptSecond c signum frame else interruptSecond c signum frame
/-- The default handler is called when another handler is installed, and again when this one was called before: twice when both hold. -/
def InterruptCallAt (c : T) (signum frame : V) (w : World) (s : S) (y : R V) : Prop :=
  let Third (s : S) : Prop := On (w.ask "_results.keys" [] (s.put [(cs "self.called", .bool true)])) y fun k s => Iter k w s y fun l s => StopAll w y l s
  let Default (K : S → Prop) (s : S) : Prop := Self s c "default_handler" y fun h => Called h [signum, frame] [] w s y fun _ s => K s
  let Second (s : S) : Prop := Self s c "called" y fun b => Truth b w s y fun b s => (b = true → Default Third s) ∧ (¬b = true → Third s)
  On (w.ask "signal.getsignal" [sigint] s) y fun i s => (i ≠ me → Default Second s) ∧ (¬i ≠ me → Second s)
theorem interruptCall_iff {c a b w s y} : InterruptCallAt c a b w s y ↔ y = interruptCall c a b w s := by
  have h3 : ∀ s, (On (w.ask "_results.keys" [] (s.put [(cs "self.called", .bool true)])) y fun k s => Iter k w s y fun l s => StopAll w y l s) ↔ y = interruptThird w s := fun s => by
    unfold interruptThird; simp only [bind_run, then_set]; exact on_iff fun _ _ => iter_iff fun _ _ => stopAll_iff
  unfold InterruptCallAt interruptCall interruptSecond; simp only [bind_run, ite_run]
  refine on_iff fun _ _ => if_iff ?_ ?_
  · exact self_iff fun _ => called_iff fun _ _ => self_iff fun _ => truth_iff fun _ _ => if_iff (self_iff fun _ => called_iff fun _ _ => h3 _) (h3 _)
  · exact self_iff fun _ => truth_iff fun _ _ => if_iff (self_iff fun _ => called_iff fun _ _ => h3 _) (h3 _)
/-- `_results[result] = 1` -/
def registerResult (r : V) : M V := do let _ ← call "_results.__setitem__" [r, .int 1]; return .none
def RegisterAt (r : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_results.__setitem__" [r, .int 1] s) y fun _ s => y = (.ok .none, s)
theorem registerResult_iff {r w s y} : RegisterAt r w s y ↔ y = registerResult r w s := by unfold RegisterAt registerResult; utr
def removeResult (r : V) : M V := do return .bool (← truthM (← call "_results.pop" [r, .none]))
def RemoveAt (r : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_results.pop" [r, .none] s) y fun v s => Truth v w s y fun b s => y = (.ok (.bool b), s)
theorem removeResult_iff {r w s y} : RemoveAt r w s y ↔ y = removeResult r w s := by unfold RemoveAt removeResult; utr
def globalM : M V := heldM "signals._interrupt_handler" (noName "_interrupt_handler")
def installHandler : M V := do
  if (← globalM) = .none then do
    let d ← call "signal.getsignal" [sigint]
    set "signals._interrupt_handler" (← call "_InterruptHandler" [d])
    let _ ← call "signal.signal" [sigint, ← globalM]
    return .none
  else return .none
def Global (s : S) (y : R V) (K : V → Prop) : Prop := Held s "signals._interrupt_handler" (noName "_interrupt_handler") y K
theorem global_iff {s : S} {y : R V} {K} {k : V → S → R V} {w} (h : ∀ v, K v ↔ y = k v s) : Global s y K ↔ y = Then (globalM w s) k := held_iff h
def InstallAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := Global s y fun g =>
  (g = .none → On (w.ask "signal.getsignal" [sigint] s) y fun d s => On (w.ask "_InterruptHandler" [d] s) y fun h s => Global (s.put [(cs "signals._interrupt_handler", h)]) y fun h' => On (w.ask "signal.signal" [sigint, h'] (s.put [(cs "signals._interrupt_handler", h)])) y fun _ s => y = (.ok .none, s)) ∧ (¬g = .none → y = (.ok .none, s))
theorem installHandler_iff {u w s y} : InstallAt u w s y ↔ y = installHandler w s := by
  unfold InstallAt installHandler; simp only [bind_run, ite_run, then_set, pure_run]
  exact global_iff fun _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => global_iff fun _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- The function inner of `removeHandler(method)`, as it is given to functools.wraps -/
def withoutHandler (method : V) : V := V.list [cls "removeHandler.<locals>.inner", method]
def removeHandler (method : V) : M V := do
  if method ≠ .none then do let d ← call "functools.wraps" [method]; callV d [withoutHandler method]
  else do
    if (← globalM) ≠ .none then do
      let o ← readP (← globalM) "original_handler"
      let _ ← call "signal.signal" [sigint, o]
      return .none
    else return .none
def removeHandlerA (method : Option V) : M V := removeHandler (dflt method .none)
def RemoveHandlerAt (method : V) (w : World) (s : S) (y : R V) : Prop :=
  (method ≠ .none → On (w.ask "functools.wraps" [method] s) y fun d s => Called d [withoutHandler method] [] w s y fun f s => y = (.ok f, s)) ∧
  (¬method ≠ .none → Global s y fun g => (g ≠ .none → ReadP g "original_handler" w s y fun o s => On (w.ask "signal.signal" [sigint, o] s) y fun _ s => y = (.ok .none, s)) ∧ (¬g ≠ .none → y = (.ok .none, s)))
theorem removeHandler_iff {m w s y} : RemoveHandlerAt m w s y ↔ y = removeHandler m w s := by
  unfold RemoveHandlerAt removeHandler; simp only [bind_run, ite_run, pure_run]
  refine if_iff (on_iff fun _ _ => called_end) ?_
  unfold Global globalM Held heldM
  cases hs : s.attrs (cs "signals._interrupt_handler") with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some g =>
    simp only [then_ok, reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', hs]
    exact if_iff (readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- `inner(*args, **kwargs)`: the method runs without the handler of unittest; at the end, also behind an exception, the handler from before is installed again. -/
def withoutRun (method : V) (args : List V) (kw : Names) : M V := do
  let i ← call "signal.getsignal" [sigint]
  let _ ← call "removeHandler"
  finally_ (callV method args kw) (do let _ ← call "signal.signal" [sigint, i]; return ())
def WithoutRunAt (method : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "signal.getsignal" [sigint] s) y fun i s => On (w.ask "removeHandler" [] s) y fun _ s =>
  ∀ x, (Called method args kw w s x fun v s => x = (.ok v, s)) → On (w.ask "signal.signal" [sigint, i] x.2) y fun _ s => y = (x.1, s)
theorem withoutRun_iff {m a k w s y} : WithoutRunAt m a k w s y ↔ y = withoutRun m a k w s := by
  unfold WithoutRunAt withoutRun; simp only [bind_run]
  refine on_iff fun i _ => on_iff fun _ s => (one_iff fun _ => called_end).trans ?_
  unfold finally_; rcases callV m a k w s with ⟨r, s'⟩
  dsimp only; rw [bind_run, then_then]; exact on_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut
