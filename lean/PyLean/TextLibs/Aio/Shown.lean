import PyLean.TextLibs.Aio.Groups
import PyLean.TextLibs.Aio.Reader

/-! Lib/asyncio/format_helpers.py, coroutines.py, base_futures.py, base_tasks.py, exceptions.py, mixins.py, threads.py, CPython 3.15.2, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `getattr(o, n, None)`, and whether there was one: only an AttributeError is taken. -/
def tryA (o : V) (n : String) : L (Option V) := do match ← tryL (rd o n >>= fun v => return v) ["AttributeError"] with | .inl _ => return none | .inr v => return some v
def TryA (o : V) (n : String) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun r : R V => ReadP o n w s r fun v s => r = (.ok v, s)) ["AttributeError"] y (fun _ s => y = (.ok none, s)) fun v s => y = (.ok (some v), s)
theorem tryA_iff {o n w s y} : TryA o n w s y ↔ Gives (tryA o n) w s y := by unfold TryA tryA; gk
/-- `hasattr(o, n) and o.n`, as a condition: the attribute is read a second time. -/
def hasTrue (o : V) (n : String) : L Bool := do if (← tryA o n) = none then return false else flagL o n
def HasTrue (o : V) (n : String) (w : World) (s : S) (y : R Bool) : Prop := Behind (TryA o n w s) y fun v s => (v = none → y = (.ok false, s)) ∧ (¬v = none → FlagL o n w s y)
theorem hasTrue_iff {o n w s y} : HasTrue o n w s y ↔ Gives (hasTrue o n) w s y := behind_iff (fun _ => tryA_iff) fun _ _ => gives_if gives_pure flagL_iff
macro "sk1" : tactic => `(tactic| repeat' first
  | with_reducible exact flagL_iff
  | with_reducible refine behind_iff (fun _ => tryA_iff) fun _ _ => ?_
  | with_reducible refine behind_iff (fun _ => hasTrue_iff) fun _ _ => ?_
  | with_reducible refine behind_iff (fun _ => flagL_iff) fun _ _ => ?_
  | with_reducible refine behind_iff (fun _ => joinL_iff) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => loM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lessOne_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => plusAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lenZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fmtA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => repE_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => pctRep_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => itemAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lastAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => eqZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => newOf_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (newOf_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (repW_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (repE_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (fmtA_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (plusAt_iff fun _ _ => Iff.rfl)
  | cp1)

/-! ### format_helpers.py -/
/-- One turn of _get_function_source(): a function that is not wrapped, or on to the .func of a partial or partialmethod -/
def srcTurn (f : V) : L (V ⊕ V) := do
  let f ← fn "inspect.unwrap" [f]
  if (← is (← fn "inspect.isfunction" [f])) = true then do let c ← rd f "__code__"; let a ← rd c "co_filename"; let b ← rd c "co_firstlineno"; return .inr (V.list [a, b])
  else if (← is (← fn "isinstance" [f, cls "functools.partial"])) = true then do let g ← rd f "func"; return .inl g
  else if (← is (← fn "isinstance" [f, cls "functools.partialmethod"])) = true then do let g ← rd f "func"; return .inl g else return .inr .none
def SrcTurn (w : World) (f : V) (s : S) (y : R (V ⊕ V)) : Prop := On (w.ask "inspect.unwrap" [f] s) y fun f s => On (w.ask "inspect.isfunction" [f] s) y fun b s => Truth b w s y fun b s =>
  (b = true → ReadP f "__code__" w s y fun c s => ReadP c "co_filename" w s y fun a s => ReadP c "co_firstlineno" w s y fun b s => y = (.ok (.inr (V.list [a, b])), s)) ∧
  (¬b = true → On (w.ask "isinstance" [f, .meth (cs "functools.partial")] s) y fun p s => Truth p w s y fun p s => (p = true → ReadP f "func" w s y fun g s => y = (.ok (.inl g), s)) ∧
    (¬p = true → On (w.ask "isinstance" [f, .meth (cs "functools.partialmethod")] s) y fun p s => Truth p w s y fun p s => (p = true → ReadP f "func" w s y fun g s => y = (.ok (.inl g), s)) ∧ (¬p = true → y = (.ok (.inr .none), s))))
theorem srcTurn_iff {f w s y} : SrcTurn w f s y ↔ Gives (srcTurn f) w s y := by unfold SrcTurn srcTurn; sk1
def fnSource (f : V) : L V := loop srcTurn f
def FnSourceAt (f : V) (w : World) (s : S) (y : R V) : Prop := Runs (SrcTurn w) f s y
theorem fnSource_iff {f w s y} : FnSourceAt f w s y ↔ Gives (fnSource f) w s y := gives_loop (At := SrcTurn w) (step := srcTurn) fun _ _ _ => srcTurn_iff
/-- a is func, args and debug. -/
def cbSource (a : V × V × Option V) : L V := do
  let r ← fn "_format_callback" [a.1, a.2.1, .none] [(cs "debug", dflt a.2.2 (.bool false))]; let p ← fn "_get_function_source" [a.1]
  if (← is p) = true then do let f ← lift (itemAt p 0); let f ← lift (fmtA f); let l ← lift (itemAt p 1); let l ← lift (fmtA l); let v ← lift (plusM "+=" r (.str (cs " at " ++ (f ++ (cs ":" ++ l))))); return v else return r
def CbSourceAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.2 (.bool false) d → On (w.ask "_format_callback" [a.1, a.2.1, .none] s [(cs "debug", d)]) y fun r s => On (w.ask "_get_function_source" [a.1] s) y fun p s => Truth p w s y fun b s =>
  (b = true → ItemAt p 0 w s y fun f s => FmtA f w s y fun f s => ItemAt p 1 w s y fun l s => FmtA l w s y fun l s => PlusAt "+=" r (.str (cs " at " ++ (f ++ (cs ":" ++ l)))) w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → y = (.ok r, s))
theorem cbSource_iff {a w s y} : CbSourceAt a w s y ↔ Gives (cbSource a) w s y := by unfold CbSourceAt cbSource; rw [one_iff fun _ => arg_iff]; sk1
/-- A generator expression gives a member: a StopIteration of p becomes a RuntimeError. -/
def inGen {α : Type} (p : L α) : L α := do match ← tryL p ["StopIteration"] with | .inl _ => fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration")) | .inr v => return v
def InGen {α : Type} (A : R α → Prop) (y : R α) : Prop := Caught A ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun v s => y = (.ok v, s)
theorem inGen_iff {α : Type} {A : R α → Prop} {p : L α} {w s y} (h : ∀ r, A r ↔ Gives p w s r) : InGen A y ↔ Gives (inGen p) w s y := caught_iff h (fun _ _ => gives_raise) fun _ _ => gives_pure
/-- `k.items()`: the pairs of a dict -/
def pairsOf (k : V) : L V := match pairsIn k with | some l => return V.list (l.map fun p => V.list [p.1, p.2]) | none => me k "items"
def PairsOf (k : V) (w : World) (s : S) (y : R V) : Prop := (∀ l, pairsIn k = some l → y = (.ok (V.list (l.map fun p => V.list [p.1, p.2])), s)) ∧ (pairsIn k = none → MethK k "items" [] [] w s y fun v s => y = (.ok v, s))
theorem pairsOf_iff {k w s y} : PairsOf k w s y ↔ Gives (pairsOf k) w s y := by
  unfold PairsOf pairsOf; cases pairsIn k with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (last_iff (methK_iff' fun _ _ => Iff.rfl))
  | some l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ gives_pure
def argOne (l : List V) (x : V) : L (List V) := inGen (do let r ← fn "reprlib.repr" [x]; return l ++ [r])
def ArgOne (w : World) (l : List V) (x : V) (s : S) (y : R (List V)) : Prop := InGen (fun q : R (List V) => On (w.ask "reprlib.repr" [x] s) q fun r s => q = (.ok (l ++ [r]), s)) y
theorem argOne_iff {l x w s y} : ArgOne w l x s y ↔ Gives (argOne l x) w s y := inGen_iff fun _ => by sk1
def kwOne (l : List V) (x : V) : L (List V) := inGen (do let p ← lift (unpackS 2 x); let k ← lift (fmtA (nthV p 0)); let r ← fn "reprlib.repr" [nthV p 1]; let r ← lift (fmtA r); return l ++ [.str (k ++ (cs "=" ++ r))])
def KwOne (w : World) (l : List V) (x : V) (s : S) (y : R (List V)) : Prop := InGen (fun q : R (List V) => UnpackS 2 x w s q fun p s => FmtA (nthV p 0) w s q fun k s => On (w.ask "reprlib.repr" [nthV p 1] s) q fun r s => FmtA r w s q fun r s => q = (.ok (l ++ [.str (k ++ (cs "=" ++ r))]), s)) y
theorem kwOne_iff {l x w s y} : KwOne w l x s y ↔ Gives (kwOne l x) w s y := inGen_iff fun _ => by refine step_iff (fun _ h => unpackS_iff h) fun _ _ => ?_; sk1
/-- The members of the text, joined with a comma -/
def shownAll (l : List V) : L V := do let t ← lift (textsM 0 l); return .str (cs "(" ++ ((t.intersperse (cs ", ")).flatten ++ cs ")"))
def ShownAll (l : List V) (s : S) (y : R V) : Prop := Texts s y 0 l fun t => y = (.ok (.str (cs "(" ++ ((t.intersperse (cs ", ")).flatten ++ cs ")"))), s)
theorem shownAll_iff {l w s y} : ShownAll l s y ↔ Gives (shownAll l) w s y := step_iff (K := fun t s => y = (.ok (.str (cs "(" ++ ((t.intersperse (cs ", ")).flatten ++ cs ")"))), s)) (fun _ h => texts_iff fun _ => h _ _) fun _ _ => gives_pure
def argsShown (args kw : V) : L V := do
  let l ← (do if (← is args) = true then forL args [] argOne else return [])
  if (← is kw) = true then do let q ← pairsOf kw; let l ← forL q l kwOne; shownAll l else shownAll l
def ArgsShown (args kw : V) (w : World) (s : S) (y : R V) : Prop := Behind (fun r : R (List V) => Truth args w s r fun b s => (b = true → For args [] (ArgOne w) w s r fun l s => r = (.ok l, s)) ∧ (¬b = true → r = (.ok [], s))) y fun l s => Truth kw w s y fun b s =>
  (b = true → Behind (PairsOf kw w s) y fun q s => For q l (KwOne w) w s y fun l s => ShownAll l s y) ∧ (¬b = true → ShownAll l s y)
theorem argsShown_iff {args kw w s y} : ArgsShown args kw w s y ↔ Gives (argsShown args kw) w s y := by
  unfold ArgsShown argsShown
  refine behind_iff (fun _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (by rw [← gives_ret (m := forL args [] argOne)]; exact for_iff (fun _ _ _ _ => argOne_iff) fun _ _ => gives_pure) gives_pure) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ?_ shownAll_iff
  exact behind_iff (fun _ => pairsOf_iff) fun _ _ => for_iff (fun _ _ _ _ => kwOne_iff) fun _ _ => shownAll_iff
/-- a is args, kwargs and debug. -/
def fmtArgs (a : V × V × Option V) : L V := do if (← is (dflt a.2.2 (.bool false))) = true then argsShown a.1 a.2.1 else return .str (cs "()")
def FmtArgsAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.2 (.bool false) d → Truth d w s y fun b s => (b = true → ArgsShown a.1 a.2.1 w s y) ∧ (¬b = true → y = (.ok (.str (cs "()")), s))
theorem fmtArgs_iff {a w s y} : FmtArgsAt a w s y ↔ Gives (fmtArgs a) w s y := by unfold FmtArgsAt fmtArgs; rw [one_iff fun _ => arg_iff]; sk1; exact argsShown_iff
structure CbArgs where
  func : V
  args : V
  kwargs : V
  debug : Option V
  suffix : Option V
/-- The name of a function, or its repr() -/
def cbName (f : V) : L V := do
  if (← hasTrue f "__qualname__") = true then do let v ← rd f "__qualname__"; return v else if (← hasTrue f "__name__") = true then do let v ← rd f "__name__"; return v else do let t ← lift (repE f); return .str t
def CbName (f : V) (w : World) (s : S) (y : R V) : Prop := Behind (HasTrue f "__qualname__" w s) y fun b s => (b = true → ReadP f "__qualname__" w s y fun v s => y = (.ok v, s)) ∧
  (¬b = true → Behind (HasTrue f "__name__" w s) y fun b s => (b = true → ReadP f "__name__" w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → RepE f w s y fun t s => y = (.ok (.str t), s)))
theorem cbName_iff {f w s y} : CbName f w s y ↔ Gives (cbName f) w s y := by unfold CbName cbName; sk1
/-- One turn of _format_callback(); q is func, args, kwargs and suffix. -/
def cbTurn (d : V) (q : V × V × V × V) : L ((V × V × V × V) ⊕ V) := do
  if (← is (← fn "isinstance" [q.1, cls "functools.partial"])) = true then do
    let r ← fn "_format_args_and_kwargs" [q.2.1, q.2.2.1] [(cs "debug", d)]; let u ← lift (plusM "+" r q.2.2.2); let f ← rd q.1 "func"; let a ← rd q.1 "args"; let k ← rd q.1 "keywords"; return .inl (f, a, k, u)
  else do
    let n ← cbName q.1; let r ← fn "_format_args_and_kwargs" [q.2.1, q.2.2.1] [(cs "debug", d)]; let n ← lift (plusM "+=" n r)
    if (← is q.2.2.2) = true then do let n ← lift (plusM "+=" n q.2.2.2); return .inr n else return .inr n
def CbTurn (d : V) (w : World) (q : V × V × V × V) (s : S) (y : R ((V × V × V × V) ⊕ V)) : Prop := On (w.ask "isinstance" [q.1, .meth (cs "functools.partial")] s) y fun p s => Truth p w s y fun p s =>
  (p = true → On (w.ask "_format_args_and_kwargs" [q.2.1, q.2.2.1] s [(cs "debug", d)]) y fun r s => PlusAt "+" r q.2.2.2 w s y fun u s => ReadP q.1 "func" w s y fun f s => ReadP q.1 "args" w s y fun a s => ReadP q.1 "keywords" w s y fun k s => y = (.ok (.inl (f, a, k, u)), s)) ∧
  (¬p = true → Behind (CbName q.1 w s) y fun n s => On (w.ask "_format_args_and_kwargs" [q.2.1, q.2.2.1] s [(cs "debug", d)]) y fun r s => PlusAt "+=" n r w s y fun n s => Truth q.2.2.2 w s y fun b s =>
    (b = true → PlusAt "+=" n q.2.2.2 w s y fun n s => y = (.ok (.inr n), s)) ∧ (¬b = true → y = (.ok (.inr n), s)))
theorem cbTurn_iff {d q w s y} : CbTurn d w q s y ↔ Gives (cbTurn d q) w s y := by unfold CbTurn cbTurn; sk1; refine behind_iff (fun _ => cbName_iff) fun _ _ => ?_; sk1
def cbShown (a : CbArgs) : L V := loop (cbTurn (dflt a.debug (.bool false))) (a.func, a.args, a.kwargs, dflt a.suffix (.str []))
def CbShownAt (a : CbArgs) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.debug (.bool false) d → ∀ u, Arg a.suffix (.str []) u → Runs (CbTurn d w) (a.func, a.args, a.kwargs, u) s y
theorem cbShown_iff {a w s y} : CbShownAt a w s y ↔ Gives (cbShown a) w s y := by unfold CbShownAt; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; exact gives_loop (At := CbTurn _ w) (step := cbTurn _) fun _ _ _ => cbTurn_iff
/-- a is f and limit. -/
def stackOf (f l : V) : L V := do
  let g ← fn "traceback.walk_stack" [f]; let v ← fn "traceback.StackSummary.extract" [g] [(cs "limit", if l = .none then .int 10 else l), (cs "lookup_lines", .bool false)]; let _ ← me v "reverse"; return v
def StackOf (f l : V) (w : World) (s : S) (y : R V) : Prop := ∀ n, (l = .none → n = .int 10) → (¬l = .none → n = l) → On (w.ask "traceback.walk_stack" [f] s) y fun g s => On (w.ask "traceback.StackSummary.extract" [g] s [(cs "limit", n), (cs "lookup_lines", .bool false)]) y fun v s => MethK v "reverse" [] [] w s y fun _ s => y = (.ok v, s)
theorem stackOf_iff {f l w s y} : StackOf f l w s y ↔ Gives (stackOf f l) w s y := by
  unfold StackOf stackOf
  refine Iff.trans ⟨fun g => g (if l = .none then .int 10 else l) (fun h => if_pos h) (fun h => if_neg h), fun g n h1 h2 => ?_⟩ (by sk1)
  have e : n = if l = .none then .int 10 else l := by split; exact h1 ‹_›; exact h2 ‹_›
  subst e; exact g
def extractStack (a : Option V × Option V) : L V := do if dflt a.1 .none = .none then do let g ← fn "sys._getframe"; let f ← rd g "f_back"; stackOf f (dflt a.2 .none) else stackOf (dflt a.1 .none) (dflt a.2 .none)
def ExtractStackAt (a : Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.1 .none f → ∀ l, Arg a.2 .none l → (f = .none → On (w.ask "sys._getframe" [] s) y fun g s => ReadP g "f_back" w s y fun f s => StackOf f l w s y) ∧ (¬f = .none → StackOf f l w s y)
theorem extractStack_iff {a w s y} : ExtractStackAt a w s y ↔ Gives (extractStack a) w s y := by unfold ExtractStackAt extractStack; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; sk1 <;> exact stackOf_iff

/-! ### mixins.py, threads.py -/
def boundTo (o l : V) : L V := do let x ← rd o "_loop"; if l = x then return l else do let r ← lift (repA o); fail (rtX (r ++ cs " is bound to a different event loop"))
def BoundTo (o l : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun x s => (l = x → y = (.ok l, s)) ∧ (¬l = x → RepW w y .whole o s fun r s => y = (.error (builtinX "RuntimeError" [] (r ++ cs " is bound to a different event loop")), s))
theorem boundTo_iff {o l w s y} : BoundTo o l w s y ↔ Gives (boundTo o l) w s y := by unfold BoundTo boundTo; sk1
def loopLock : V := .meth (cs "_global_lock")
def mixLoop (o : V) : L V := do
  let l ← fn "events._get_running_loop"
  if (← rd o "_loop") = .none then do let _ ← withL loopLock (do let x ← rd o "_loop"; if x = .none then do let _ ← sets o "_loop" l; return () else return () : L Unit); boundTo o l else boundTo o l
def MixLoopAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "events._get_running_loop" [] s) y fun l s => ReadP o "_loop" w s y fun x s =>
  (x = .none → WithL loopLock (fun s (r : R Unit) => ReadP o "_loop" w s r fun x s => (x = .none → Put o "_loop" l w s r fun s => r = (.ok (), s)) ∧ (¬x = .none → r = (.ok (), s))) w s y fun _ s => BoundTo o l w s y) ∧ (¬x = .none → BoundTo o l w s y)
theorem mixLoop_iff {o w s y} : MixLoopAt o w s y ↔ Gives (mixLoop o) w s y := by
  unfold MixLoopAt mixLoop; sk1
  all_goals first | exact boundTo_iff | exact withL_iff (fun _ _ => by sk1) fun _ _ => boundTo_iff
structure Threaded where
  func : V
  args : List V
  kwds : Names
def toThread (a : Threaded) : L V := do
  let l ← fn "events.get_running_loop"; let c ← fn "contextvars.copy_context"; let r ← rd c "run"; let p ← fn "functools.partial" (r :: a.func :: a.args) a.kwds; let f ← me l "run_in_executor" [.none, p]; let v ← awaitL f; return v
def ToThread (a : Threaded) (w : World) (s : S) (y : R V) : Prop := On (w.ask "events.get_running_loop" [] s) y fun l s => On (w.ask "contextvars.copy_context" [] s) y fun c s => ReadP c "run" w s y fun r s => On (w.ask "functools.partial" (r :: a.func :: a.args) s a.kwds) y fun p s =>
  MethK l "run_in_executor" [.none, p] [] w s y fun f s => Awaited f w s y fun v s => y = (.ok v, s)
theorem toThread_iff {a w s y} : ToThread a w s y ↔ Gives (toThread a) w s y := by unfold ToThread toThread; sk1; rw [← gives_ret (m := awaitL _)]; exact awaited_iff fun _ _ => gives_pure
def toThreadC (a : Threaded × Bool) : L V := coF "to_thread" id toThread a
abbrev ToThreadC : Threaded × Bool → World → S → R V → Prop := CoAt "to_thread" id ToThread
theorem toThreadC_iff {a w s y} : ToThreadC a w s y ↔ Gives (toThreadC a) w s y := coF_iff toThread_iff

/-! ### coroutines.py -/
def debugMode (_ : Unit) : L V := do
  let f ← rd sysV "flags"; let d ← rd f "dev_mode"
  if (← is d) = true then return d else do
    let f ← rd sysV "flags"
    if (← is (← rd f "ignore_environment")) = true then return .bool false else do let e ← rd osV "environ"; let g ← me e "get" [.str (cs "PYTHONASYNCIODEBUG")]; let b ← is g; return .bool b
def DebugModeAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP sysV "flags" w s y fun f s => ReadP f "dev_mode" w s y fun d s => Truth d w s y fun b s => (b = true → y = (.ok d, s)) ∧
  (¬b = true → ReadP sysV "flags" w s y fun f s => ReadP f "ignore_environment" w s y fun i s => Truth i w s y fun i s => (i = true → y = (.ok (.bool false), s)) ∧
    (¬i = true → ReadP osV "environ" w s y fun e s => MethK e "get" [.str (cs "PYTHONASYNCIODEBUG")] [] w s y fun g s => Truth g w s y fun b s => y = (.ok (.bool b), s)))
theorem debugMode_iff {a w s y} : DebugModeAt a w s y ↔ Gives (debugMode a) w s y := by unfold DebugModeAt debugMode; sk1
def oldIsCoro (f : V) : L V := do
  let _ ← fn "warnings._deprecated" [.str (cs "asyncio.iscoroutinefunction"), .str (cs "{name!r} is deprecated and slated for removal in Python {remove}; use inspect.iscoroutinefunction() instead")] [(cs "remove", V.list [.int 3, .int 16])]
  let v ← fn "_iscoroutinefunction" [f]; return v
def OldIsCoroAt (f : V) (w : World) (s : S) (y : R V) : Prop :=
  On (w.ask "warnings._deprecated" [.str (cs "asyncio.iscoroutinefunction"), .str (cs "{name!r} is deprecated and slated for removal in Python {remove}; use inspect.iscoroutinefunction() instead")] s [(cs "remove", V.list [.int 3, .int 16])]) y fun _ s =>
  On (w.ask "_iscoroutinefunction" [f] s) y fun v s => y = (.ok v, s)
theorem oldIsCoro_iff {f w s y} : OldIsCoroAt f w s y ↔ Gives (oldIsCoro f) w s y := by unfold OldIsCoroAt oldIsCoro; sk1
def isCoroFn (f : V) : L V := do
  let r ← fn "inspect.iscoroutinefunction" [f]; if (← is r) = true then return r else do let m ← tryA f "_is_coroutine"; return .bool (decide (m = some (.meth (cs "_is_coroutine"))))
def IsCoroFnAt (f : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "inspect.iscoroutinefunction" [f] s) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok r, s)) ∧
  (¬b = true → Behind (TryA f "_is_coroutine" w s) y fun m s => y = (.ok (.bool (decide (m = some (.meth (cs "_is_coroutine"))))), s))
theorem isCoroFn_iff {f w s y} : IsCoroFnAt f w s y ↔ Gives (isCoroFn f) w s y := by unfold IsCoroFnAt isCoroFn; sk1
def coroCache : V := .meth (cs "_iscoroutine_typecache")
def isCoro (o : V) : L V := do
  let t ← fn "type" [o]
  if (← is (← fn "in" [t, coroCache])) = true then return .bool true else do
    if (← is (← fn "isinstance" [o, V.list [cls "types.CoroutineType", cls "collections.abc.Coroutine"]])) = true then do
      let n ← lift (lenZ coroCache); if n < 100 then do let f ← rd coroCache "add"; let t ← fn "type" [o]; let _ ← app f [t]; return .bool true else return .bool true
    else return .bool false
def IsCoroAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun t s => On (w.ask "in" [t, coroCache] s) y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧
  (¬b = true → On (w.ask "isinstance" [o, V.list [.meth (cs "types.CoroutineType"), .meth (cs "collections.abc.Coroutine")]] s) y fun b s => Truth b w s y fun b s =>
    (b = true → LenZ coroCache w s y fun n s => (n < 100 → ReadP coroCache "add" w s y fun f s => On (w.ask "type" [o] s) y fun t s => Called f [t] [] w s y fun _ s => y = (.ok (.bool true), s)) ∧ (¬n < 100 → y = (.ok (.bool true), s))) ∧
    (¬b = true → y = (.ok (.bool false), s)))
theorem isCoro_iff {o w s y} : IsCoroAt o w s y ↔ Gives (isCoro o) w s y := by unfold IsCoroAt isCoro; sk1
/-- get_name(coro), without the `()` at the end -/
def coName (c : V) : L V := do
  if (← hasTrue c "__qualname__") = true then do let v ← rd c "__qualname__"; let t ← lift (fmtA v); return .str (t ++ cs "()")
  else if (← hasTrue c "__name__") = true then do let v ← rd c "__name__"; let t ← lift (fmtA v); return .str (t ++ cs "()")
  else do let k ← fn "type" [c]; let v ← rd k "__name__"; let t ← lift (fmtA v); return .str (cs "<" ++ (t ++ cs " without __name__>()"))
def CoNameAt (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (HasTrue c "__qualname__" w s) y fun b s => (b = true → ReadP c "__qualname__" w s y fun v s => FmtA v w s y fun t s => y = (.ok (.str (t ++ cs "()")), s)) ∧
  (¬b = true → Behind (HasTrue c "__name__" w s) y fun b s => (b = true → ReadP c "__name__" w s y fun v s => FmtA v w s y fun t s => y = (.ok (.str (t ++ cs "()")), s)) ∧
    (¬b = true → On (w.ask "type" [c] s) y fun k s => ReadP k "__name__" w s y fun v s => FmtA v w s y fun t s => y = (.ok (.str (cs "<" ++ (t ++ cs " without __name__>()"))), s)))
theorem coName_iff {c w s y} : CoNameAt c w s y ↔ Gives (coName c) w s y := by unfold CoNameAt coName; sk1
/-- f of what is in o, or g -/
def optL {α β : Type} (o : Option α) (f : α → L β) (g : L β) : L β := match o with | some v => f v | none => g
theorem optL_iff {α β : Type} {o : Option α} {P : α → Prop} {Q : Prop} {f : α → L β} {g : L β} {w s y} (h : ∀ v, P v ↔ Gives (f v) w s y) (k : Q ↔ Gives g w s y) : ((∀ v, o = some v → P v) ∧ (o = none → Q)) ↔ Gives (optL o f g) w s y := by
  cases o with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ k
  | some v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ (h v)
/-- is_running(coro) -/
def coRuns (c : V) : L V := do let v ← tryA c "cr_running"; optL v (fun v => return v) do let v ← tryA c "gi_running"; optL v (fun v => return v) (return .bool false)
def CoRunsAt (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (TryA c "cr_running" w s) y fun v s => (∀ v', v = some v' → y = (.ok v', s)) ∧ (v = none → Behind (TryA c "gi_running" w s) y fun v s => (∀ v', v = some v' → y = (.ok v', s)) ∧ (v = none → y = (.ok (.bool false), s)))
theorem coRuns_iff {c w s y} : CoRunsAt c w s y ↔ Gives (coRuns c) w s y := behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => gives_pure) (behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => gives_pure) gives_pure)
/-- The attribute m or n of c, the first that is there and is true, or None -/
def firstOf (c : V) (m n : String) : L V := do if (← hasTrue c m) = true then do let v ← rd c m; return v else if (← hasTrue c n) = true then do let v ← rd c n; return v else return .none
def FirstOf (c : V) (m n : String) (w : World) (s : S) (y : R V) : Prop := Behind (HasTrue c m w s) y fun b s => (b = true → ReadP c m w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → Behind (HasTrue c n w s) y fun b s => (b = true → ReadP c n w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → y = (.ok .none, s)))
theorem firstOf_iff {c m n w s y} : FirstOf c m n w s y ↔ Gives (firstOf c m n) w s y := by unfold FirstOf firstOf; sk1
/-- `NAME WORDS FILE:LINE`; o has the line as n. -/
def coPlace (t : V) (k : String) (f o : V) (n : String) : L V := do let l ← rd o n; let t ← lift (fmtA t); let f ← lift (fmtA f); let l ← lift (fmtA l); return .str (t ++ (cs k ++ (f ++ (cs ":" ++ l))))
def CoPlace (t : V) (k : String) (f o : V) (n : String) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun l s => FmtA t w s y fun t s => FmtA f w s y fun f s => FmtA l w s y fun l s => y = (.ok (.str (t ++ (cs k ++ (f ++ (cs ":" ++ l))))), s)
theorem coPlace_iff {t k f o n w s y} : CoPlace t k f o n w s y ↔ Gives (coPlace t k f o n) w s y := by unfold CoPlace coPlace; sk1
def coFile (c : V) : L V := do let f ← rd c "co_filename"; if (← is f) = true then return f else return .str (cs "<empty co_filename>")
def CoFile (c : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "co_filename" w s y fun f s => Truth f w s y fun b s => (b = true → y = (.ok f, s)) ∧ (¬b = true → y = (.ok (.str (cs "<empty co_filename>")), s))
theorem coFile_iff {c w s y} : CoFile c w s y ↔ Gives (coFile c) w s y := by unfold CoFile coFile; sk1
def coShown (c : V) : L V := do
  if (← is (← fn "iscoroutine" [c])) = true then do
    let k ← firstOf c "cr_code" "gi_code"; let n ← coName c
    if (← is k) = true then do
      let f ← firstOf c "gi_frame" "cr_frame"; let p ← coFile k
      if f = .none then coPlace n " done, defined at " p k "co_firstlineno" else coPlace n " running at " p f "f_lineno"
    else do let r ← coRuns c; if (← is r) = true then do let t ← lift (fmtA n); return .str (t ++ cs " running") else return n
  else fail assertN
def CoShownAt (c : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "iscoroutine" [c] s) y fun b s => Truth b w s y fun b s => (b = true → Behind (FirstOf c "cr_code" "gi_code" w s) y fun k s => Behind (CoNameAt c w s) y fun n s => Truth k w s y fun b s =>
    (b = true → Behind (FirstOf c "gi_frame" "cr_frame" w s) y fun f s => Behind (CoFile k w s) y fun p s => (f = .none → CoPlace n " done, defined at " p k "co_firstlineno" w s y) ∧ (¬f = .none → CoPlace n " running at " p f "f_lineno" w s y)) ∧
    (¬b = true → Behind (CoRunsAt c w s) y fun r s => Truth r w s y fun b s => (b = true → FmtA n w s y fun t s => y = (.ok (.str (t ++ cs " running")), s)) ∧ (¬b = true → y = (.ok n, s)))) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem coShown_iff {c w s y} : CoShownAt c w s y ↔ Gives (coShown c) w s y := by
  unfold CoShownAt coShown; sk1
  refine behind_iff (fun _ => firstOf_iff) fun _ _ => behind_iff (fun _ => coName_iff) fun _ _ => ?_; sk1
  · refine behind_iff (fun _ => firstOf_iff) fun _ _ => behind_iff (fun _ => coFile_iff) fun _ _ => gives_if coPlace_iff coPlace_iff
  · refine behind_iff (fun _ => coRuns_iff) fun _ _ => ?_; sk1

/-! ### exceptions.py; super().__init__() is the C method of the base. -/
/-- The text of what was expected -/
def wanted (e : V) : L T := if e = .none then return cs "undefined" else do let t ← lift (repA e); return t
def Wanted (e : V) (w : World) (s : S) (y : R T) : Prop := (e = .none → y = (.ok (cs "undefined"), s)) ∧ (¬e = .none → RepW w y .whole e s fun t s => y = (.ok t, s))
theorem wanted_iff {e w s y} : Wanted e w s y ↔ Gives (wanted e) w s y := by unfold Wanted wanted; sk1
/-- a is self, partial and expected. -/
def incInit (a : V × V × V) : L V := do
  let r ← wanted a.2.2; let n ← lift (lenZ a.2.1); let _ ← fn "EOFError.__init__" [a.1, .str (Bd.num n ++ (cs " bytes read on a total of " ++ (r ++ cs " expected bytes")))]
  let _ ← sets a.1 "partial" a.2.1; let _ ← sets a.1 "expected" a.2.2; return .none
def IncInitAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (Wanted a.2.2 w s) y fun r s => LenZ a.2.1 w s y fun n s => On (w.ask "EOFError.__init__" [a.1, .str (Bd.num n ++ (cs " bytes read on a total of " ++ (r ++ cs " expected bytes")))] s) y fun _ s =>
  Put a.1 "partial" a.2.1 w s y fun s => Put a.1 "expected" a.2.2 w s y fun s => y = (.ok .none, s)
theorem incInit_iff {a w s y} : IncInitAt a w s y ↔ Gives (incInit a) w s y := by unfold IncInitAt incInit; refine behind_iff (fun _ => wanted_iff) fun _ _ => ?_; sk1
def incReduce (o : V) : L V := do let t ← fn "type" [o]; let p ← rd o "partial"; let e ← rd o "expected"; return V.list [t, V.list [p, e]]
def IncReduceAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun t s => ReadP o "partial" w s y fun p s => ReadP o "expected" w s y fun e s => y = (.ok (V.list [t, V.list [p, e]]), s)
theorem incReduce_iff {o w s y} : IncReduceAt o w s y ↔ Gives (incReduce o) w s y := by unfold IncReduceAt incReduce; sk1
/-- a is self, message and consumed. -/
def limInit (a : V × V × V) : L V := do let _ ← fn "Exception.__init__" [a.1, a.2.1]; let _ ← sets a.1 "consumed" a.2.2; return .none
def LimInitAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Exception.__init__" [a.1, a.2.1] s) y fun _ s => Put a.1 "consumed" a.2.2 w s y fun s => y = (.ok .none, s)
theorem limInit_iff {a w s y} : LimInitAt a w s y ↔ Gives (limInit a) w s y := by unfold LimInitAt limInit; sk1
def limReduce (o : V) : L V := do let t ← fn "type" [o]; let a ← rd o "args"; let m ← lift (itemAt a 0); let c ← rd o "consumed"; return V.list [t, V.list [m, c]]
def LimReduceAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun t s => ReadP o "args" w s y fun a s => ItemAt a 0 w s y fun m s => ReadP o "consumed" w s y fun c s => y = (.ok (V.list [t, V.list [m, c]]), s)
theorem limReduce_iff {o w s y} : LimReduceAt o w s y ↔ Gives (limReduce o) w s y := by unfold LimReduceAt limReduce; sk1

/-! ### base_futures.py -/
/-- The class of a value that is no object has no such attribute. -/
def isFuture (o : V) : L V := do
  if isObj o = true then do let c ← rd o "__class__"; if (← tryA c "_asyncio_future_blocking") = none then return .bool false else do let v ← rd o "_asyncio_future_blocking"; return .bool (decide (v ≠ .none))
  else return .bool false
def IsFutureAt (o : V) (w : World) (s : S) (y : R V) : Prop := (isObj o = true → ReadP o "__class__" w s y fun c s => Behind (TryA c "_asyncio_future_blocking" w s) y fun a s => (a = none → y = (.ok (.bool false), s)) ∧
  (¬a = none → ReadP o "_asyncio_future_blocking" w s y fun v s => y = (.ok (.bool (decide (v ≠ .none))), s))) ∧ (¬isObj o = true → y = (.ok (.bool false), s))
theorem isFuture_iff {o w s y} : IsFutureAt o w s y ↔ Gives (isFuture o) w s y := by unfold IsFutureAt isFuture; sk1
/-- format_cb(e[0]) for the member e of the list of the callbacks -/
def cbOf (e : V) : L V := do let c ← lift (itemAt e 0); let v ← fn "format_helpers._format_callback_source" [c, V.list []]; return v
def CbOf (e : V) (w : World) (s : S) (y : R V) : Prop := ItemAt e 0 w s y fun c s => On (w.ask "format_helpers._format_callback_source" [c, V.list []] s) y fun v s => y = (.ok v, s)
theorem cbOf_iff {e w s y} : CbOf e w s y ↔ Gives (cbOf e) w s y := by unfold CbOf cbOf; sk1
def cbsShown (c : V) : L V := do
  let n ← lift (lenZ c)
  if n = 0 then return .str (cs "cb=[]") else if n = 1 then do let e ← lift (itemAt c 0); let v ← cbOf e; let t ← lift (fmtA v); return .str (cs "cb=[" ++ (t ++ cs "]"))
  else if n = 2 then do let e ← lift (itemAt c 0); let v ← cbOf e; let e ← lift (itemAt c 1); let u ← cbOf e; let t ← lift (fmtA v); let u ← lift (fmtA u); return .str (cs "cb=[" ++ (t ++ (cs ", " ++ (u ++ cs "]"))))
  else do let e ← lift (itemAt c 0); let v ← cbOf e; let e ← lift (lastAt c); let u ← cbOf e; let t ← lift (fmtA v); let u ← lift (fmtA u); return .str (cs "cb=[" ++ (t ++ (cs ", <" ++ (Bd.num (n - 2) ++ (cs " more>, " ++ (u ++ cs "]"))))))
def CbsShownAt (c : V) (w : World) (s : S) (y : R V) : Prop := LenZ c w s y fun n s => (n = 0 → y = (.ok (.str (cs "cb=[]")), s)) ∧ (¬n = 0 →
  (n = 1 → ItemAt c 0 w s y fun e s => Behind (CbOf e w s) y fun v s => FmtA v w s y fun t s => y = (.ok (.str (cs "cb=[" ++ (t ++ cs "]"))), s)) ∧ (¬n = 1 →
  (n = 2 → ItemAt c 0 w s y fun e s => Behind (CbOf e w s) y fun v s => ItemAt c 1 w s y fun e s => Behind (CbOf e w s) y fun u s => FmtA v w s y fun t s => FmtA u w s y fun u s => y = (.ok (.str (cs "cb=[" ++ (t ++ (cs ", " ++ (u ++ cs "]"))))), s)) ∧ (¬n = 2 →
    ItemAt c 0 w s y fun e s => Behind (CbOf e w s) y fun v s => LastAt c w s y fun e s => Behind (CbOf e w s) y fun u s => FmtA v w s y fun t s => FmtA u w s y fun u s => y = (.ok (.str (cs "cb=[" ++ (t ++ (cs ", <" ++ (Bd.num (n - 2) ++ (cs " more>, " ++ (u ++ cs "]"))))))), s))))
theorem cbsShown_iff {c w s y} : CbsShownAt c w s y ↔ Gives (cbsShown c) w s y := by
  unfold CbsShownAt cbsShown; repeat' first | with_reducible refine behind_iff (fun _ => cbOf_iff) fun _ _ => ?_ | with_reducible refine step_iff (fun _ h => lenZ_iff h) fun _ _ => ?_ | with_reducible refine step_iff (fun _ h => itemAt_iff h) fun _ _ => ?_ | with_reducible refine step_iff (fun _ h => lastAt_iff h) fun _ _ => ?_ | with_reducible refine step_iff (fun _ h => fmtA_iff h) fun _ _ => ?_ | with_reducible exact gives_pure | with_reducible refine gives_if ?_ ?_
/-- `v.lower()` for one of the three states, and for an object -/
def lowT (t : T) : Option T := if t = cs "PENDING" then some (cs "pending") else if t = cs "CANCELLED" then some (cs "cancelled") else if t = cs "FINISHED" then some (cs "finished") else none
def lowS : V → L V | .str t => optL (lowT t) (fun u => return V.str u) (fail badShape) | v => do let r ← me v "lower"; return r
def LowS (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, v = .str t → (∀ u, lowT t = some u → y = (.ok (.str u), s)) ∧ (lowT t = none → y = (.error badShape, s))) ∧ ((∀ t, v ≠ .str t) → MethK v "lower" [] [] w s y fun r s => y = (.ok r, s))
theorem lowS_iff {v w s y} : LowS v w s y ↔ Gives (lowS v) w s y := by
  unfold LowS; cases v
  case str t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => absurd rfl (e t)⟩⟩ (optL_iff (fun _ => gives_pure) gives_raise)
  all_goals exact Iff.trans ⟨fun g => g.2 (fun _ e => by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (by unfold lowS; exact last_iff (methK_iff' fun _ _ => Iff.rfl))
/-- The last parts of _future_repr_info(): the callbacks and the place -/
def futEnd (o : V) (l : List V) : L V := do
  if (← flagL o "_callbacks") = true then do let c ← rd o "_callbacks"; let v ← fn "_format_callbacks" [c]; futMade o (l ++ [v]) else futMade o l
where futMade (o : V) (l : List V) : L V := do let l ← madeAt o l; let v ← lift (newOf l); return v
def FutMade (o : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := Behind (MadeAt o l w s) y fun l s => NewOf l s y fun v s => y = (.ok v, s)
theorem futMade_iff {o l w s y} : FutMade o l w s y ↔ Gives (futEnd.futMade o l) w s y := by unfold FutMade futEnd.futMade; refine behind_iff (fun _ => madeAt_iff) fun _ _ => ?_; sk1
def FutEnd (o : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_callbacks" w s) y fun b s => (b = true → ReadP o "_callbacks" w s y fun c s => On (w.ask "_format_callbacks" [c] s) y fun v s => FutMade o (l ++ [v]) w s y) ∧ (¬b = true → FutMade o l w s y)
theorem futEnd_iff {o l w s y} : FutEnd o l w s y ↔ Gives (futEnd o l) w s y := by unfold FutEnd futEnd; sk1 <;> exact futMade_iff
def futInfo (o : V) : L V := do
  let v ← rd o "_state"; let a ← lowS v; let v ← rd o "_state"
  if (← is (← lift (eqZ v (.str (cs "FINISHED"))))) = true then do
    if (← rd o "_exception") = .none then do let r ← rd o "_result"; let r ← fn "reprlib.repr" [r]; let t ← lift (fmtA r); futEnd o [a, .str (cs "result=" ++ t)]
    else do let e ← rd o "_exception"; let t ← lift (repE e); futEnd o [a, .str (cs "exception=" ++ t)]
  else futEnd o [a]
def FutInfoAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => Behind (LowS v w s) y fun a s => ReadP o "_state" w s y fun v s => EqZ w y v (.str (cs "FINISHED")) s fun b s => Truth b w s y fun b s =>
  (b = true → ReadP o "_exception" w s y fun e s => (e = .none → ReadP o "_result" w s y fun r s => On (w.ask "reprlib.repr" [r] s) y fun r s => FmtA r w s y fun t s => FutEnd o [a, .str (cs "result=" ++ t)] w s y) ∧
    (¬e = .none → ReadP o "_exception" w s y fun e s => RepE e w s y fun t s => FutEnd o [a, .str (cs "exception=" ++ t)] w s y)) ∧ (¬b = true → FutEnd o [a] w s y)
theorem futInfo_iff {o w s y} : FutInfoAt o w s y ↔ Gives (futInfo o) w s y := by
  unfold FutInfoAt futInfo; refine step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => lowS_iff) fun _ _ => ?_; sk1 <;> exact futEnd_iff
/-- _future_repr() and _task_repr(), which ask f for the parts. b: is a call for this object still running in this thread? Then reprlib.recursive_repr() gives '...'. -/
def shownObj (f : String) (a : V × Bool) : L V := do
  if a.2 = true then return .str (cs "...") else do
    let i ← fn f [a.1]; let l ← joinL i; let t ← lift (textsM 0 l); let c ← rd a.1 "__class__"; let n ← rd c "__name__"; let n ← lift (fmtA n); return .str (cs "<" ++ (n ++ (cs " " ++ ((t.intersperse (cs " ")).flatten ++ cs ">"))))
def ShownObjAt (f : String) (a : V × Bool) (w : World) (s : S) (y : R V) : Prop := (a.2 = true → y = (.ok (.str (cs "...")), s)) ∧ (¬a.2 = true → On (w.ask f [a.1] s) y fun i s => Behind (JoinL i w s) y fun l s => Texts s y 0 l fun t =>
  ReadP a.1 "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => FmtA n w s y fun n s => y = (.ok (.str (cs "<" ++ (n ++ (cs " " ++ ((t.intersperse (cs " ")).flatten ++ cs ">"))))), s))
theorem shownObj_iff {f a w s y} : ShownObjAt f a w s y ↔ Gives (shownObj f a) w s y := by
  unfold ShownObjAt shownObj; refine gives_if gives_pure (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => joinL_iff) fun _ s => ?_)
  refine step_iff (K := fun t s => ReadP a.1 "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => FmtA n w s y fun n s => y = (.ok (.str (cs "<" ++ (n ++ (cs " " ++ ((t.intersperse (cs " ")).flatten ++ cs ">"))))), s)) (fun _ h => texts_iff fun _ => h _ _) fun _ _ => ?_
  sk1
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
