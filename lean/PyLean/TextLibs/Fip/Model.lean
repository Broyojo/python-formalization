import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Lcl.Model
import PyLean.TextLibs.Ptm.Model

/-! Lib/concurrent/futures/interpreter.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

structure FipJob where
  results : V
  func : V
  args : V
  kw : Names
/-- :15-21, where e is the exception of func() -/
def fipSend (q : V) (e : X) : L V := do match ← tryL (α := V) (do let _ ← me q "put" [excObj e] (handling e); return V.none) ["NotShareableError"] with | .inl n => (do let r ← rd (cls "sys") "stderr"; let _ ← fn "print" [st "exception is not shareable:"] ((cs "file", r) :: handling n); let _ ← fn "traceback.print_exception" [excObj e] (handling n); let _ ← me q "put" [.none] (handling n); return V.none) | .inr u => (return u)
def FipSend (q : V) (e : X) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK q "put" [excObj e] (handling e) w s z' fun _ s => z' = (.ok (V.none), s)) ["NotShareableError"] y (fun n s => ReadP (cls "sys") "stderr" w s y fun r s => On (w.ask "print" [st "exception is not shareable:"] s ((cs "file", r) :: handling n)) y fun _ s => On (w.ask "traceback.print_exception" [excObj e] s (handling n)) y fun _ s => MethK q "put" [.none] (handling n) w s y fun _ s => y = (.ok (V.none), s)) (fun u s => y = (.ok (u), s))
theorem fipSend_iff {q e w s y} : FipSend q e w s y ↔ Gives (fipSend q e) w s y := by
  unfold FipSend fipSend; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- do_call(results, func, args, kwargs) (:9-22) -/
def fipCall (a : FipJob) : L V := do match ← tryL (α := V) (do let l ← ptmArgs a.args; app a.func l a.kw >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← fipSend a.results e; fail e) | .inr r => (return r)
def FipCall (a : FipJob) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (PtmArgs a.args w s) z' fun l s => Called a.func l a.kw w s z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => Behind (FipSend a.results e w s) y fun _ s => y = (.error e, s)) (fun r s => y = (.ok (r), s))
theorem fipCall_iff {a w s y} : FipCall a w s y ↔ Gives (fipCall a) w s y := by
  unfold FipCall fipCall; exact caught_iff (fun _ => behind_iff (fun _ => ptmArgs_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => fipSend_iff) fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- resolve_task(fn, args, kwargs) (:29-35) -/
def fipTask (f a k : V) : L V := do if (hmaText f).isSome = true then fail (typeX (cs "scripts not supported")) else return V.list [f, a, k]
def FipTask (f a k : V) (_ : World) (s : S) (y : R V) : Prop := ((hmaText f).isSome = true → y = (.error (typeX (cs "scripts not supported")), s)) ∧ (¬((hmaText f).isSome = true) → y = (.ok (V.list [f, a, k]), s))
theorem fipTask_iff {f a k w s y} : FipTask f a k w s y ↔ Gives (fipTask f a k) w s y := by
  unfold FipTask fipTask; exact gives_if (gives_raise) (gives_pure)
structure FipPrep where
  cls_ : V
  init : V
  args : V
/-- The two functions of prepare() as values: create_context with the class and the initdata that it holds, and resolve_task, which holds nothing -/
def fipMade (c d : V) : V := V.list [V.list [.meth (cs "create_context"), c, d], .meth (cs "resolve_task")]
/-- What prepare() does before it makes its functions: initdata (:37-45) -/
def fipInit (i a : V) : L V := do if i = .none then return V.none else fipTask i a (dictOf [])
def FipInit (i a : V) (w : World) (s : S) (y : R V) : Prop := (i = .none → y = (.ok (V.none), s)) ∧ (¬i = .none → FipTask i a (dictOf []) w s y)
theorem fipInit_iff {i a w s y} : FipInit i a w s y ↔ Gives (fipInit i a) w s y := by
  unfold FipInit fipInit; exact gives_if (gives_pure) (fipTask_iff)
/-- WorkerContext.prepare(cls, initializer, initargs) (:28-48), which calls neither of its functions for its answer -/
def fipPrepare (a : FipPrep) : L V := do let d ← fipInit a.init a.args; return fipMade a.cls_ d
def FipPrepare (a : FipPrep) (w : World) (s : S) (y : R V) : Prop := Behind (FipInit a.init a.args w s) y fun d s => y = (.ok (fipMade a.cls_ d), s)
theorem fipPrepare_iff {a w s y} : FipPrepare a w s y ↔ Gives (fipPrepare a) w s y := by
  unfold FipPrepare fipPrepare; exact behind_iff (fun _ => fipInit_iff) fun _ _ => gives_pure
/-- create_context() (:46-47), where a is the cls and the initdata that it holds -/
def fipCreate (a : V × V) : L V := app a.1 [a.2] [] >>= fun c => return c
def FipCreate (a : V × V) (w : World) (s : S) (y : R V) : Prop := Called a.1 [a.2] [] w s y fun c s => y = (.ok (c), s)
theorem fipCreate_iff {a w s y} : FipCreate a w s y ↔ Gives (fipCreate a) w s y := by
  unfold FipCreate fipCreate; exact step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- WorkerContext.__init__(self, initdata) (:50-53) -/
def fipMake (o d : V) : L V := do let _ ← sets o "initdata" d; let _ ← sets o "interp" .none; let _ ← sets o "results" .none; return V.none
def FipMake (o d : V) (w : World) (s : S) (y : R V) : Prop := Put o "initdata" d w s y fun s => Put o "interp" .none w s y fun s => Put o "results" .none w s y fun s => y = (.ok (V.none), s)
theorem fipMake_iff {o d w s y} : FipMake o d w s y ↔ Gives (fipMake o d) w s y := by
  unfold FipMake fipMake; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- WorkerContext.__del__(self) (:55-57) -/
def fipDel (o : V) : L V := do let i ← rd o "interp"; if i = .none then return V.none else do let _ ← me o "finalize" [] []; return V.none
def FipDel (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "interp" w s y fun i s => (i = .none → y = (.ok (V.none), s)) ∧ (¬i = .none → MethK o "finalize" [] [] w s y fun _ s => y = (.ok (V.none), s))
theorem fipDel_iff {o w s y} : FipDel o w s y ↔ Gives (fipDel o) w s y := by
  unfold FipDel fipDel; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- :62-70 -/
def fipBegin (o : V) : L V := do match ← tryL (α := V) (do let q ← fn "interpreters.create_queue" [.int 0] []; let _ ← sets o "results" q; let b ← flagL o "initdata"; let _ ← whenL b (do let f ← rd o "run"; let d ← rd o "initdata"; let _ ← app f [d] []; return ()); return V.none) ["BaseException"] with | .inl e => (do let _ ← me o "finalize" [] (handling e); fail e) | .inr v => (return v)
def FipBegin (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "interpreters.create_queue" [.int 0] s []) z' fun q s => Put o "results" q w s z' fun s => Behind (FlagL o "initdata" w s) z' fun b s => Behind (WhenL b (fun s z' => ReadP o "run" w s z' fun f s => ReadP o "initdata" w s z' fun d s => Called f [d] [] w s z' fun _ s => z' = (.ok (()), s)) s) z' fun _ s => z' = (.ok (V.none), s)) ["BaseException"] y (fun e s => MethK o "finalize" [] (handling e) w s y fun _ s => y = (.error e, s)) (fun v s => y = (.ok (v), s))
theorem fipBegin_iff {o w s y} : FipBegin o w s y ↔ Gives (fipBegin o) w s y := by
  unfold FipBegin fipBegin; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- WorkerContext.initialize(self) (:59-70) -/
def fipStart (o : V) : L V := do let i ← rd o "interp"; if i = .none then do let i ← fn "interpreters.create" [] []; let _ ← sets o "interp" i; fipBegin o else do let i ← rd o "interp"; let t ← lift (strA i); fail (builtinX "AssertionError" [] t)
def FipStart (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "interp" w s y fun i s => (i = .none → On (w.ask "interpreters.create" [] s []) y fun i s => Put o "interp" i w s y fun s => FipBegin o w s y) ∧ (¬i = .none → ReadP o "interp" w s y fun i s => StrA i w s y fun t s => y = (.error (builtinX "AssertionError" [] t), s))
theorem fipStart_iff {o w s y} : FipStart o w s y ↔ Gives (fipStart o) w s y := by
  unfold FipStart fipStart; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => fipBegin_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise)
/-- WorkerContext.finalize(self) (:72-80) -/
def fipEnd (o : V) : L V := do let i ← rd o "interp"; let _ ← rd o "results"; let _ ← sets o "results" .none; let _ ← sets o "interp" .none; if i = .none then return V.none else do let _ ← me i "close" [] []; return V.none
def FipEnd (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "interp" w s y fun i s => ReadP o "results" w s y fun _ s => Put o "results" .none w s y fun s => Put o "interp" .none w s y fun s => (i = .none → y = (.ok (V.none), s)) ∧ (¬i = .none → MethK i "close" [] [] w s y fun _ s => y = (.ok (V.none), s))
theorem fipEnd_iff {o w s y} : FipEnd o w s y ↔ Gives (fipEnd o) w s y := by
  unfold FipEnd fipEnd; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- `raise x from e`: the exception and its cause stand in the log -/
def fipFrom (x : V) (e : X) : L V := optL (asX x) (fun n => (do let _ ← fn "raise from" [excObj n, excObj e] []; fail n)) (fail (typeX (cs "exceptions must derive from BaseException")))
def FipFrom (x : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (∀ n, (asX x) = some n → On (w.ask "raise from" [excObj n, excObj e] s []) y fun _ s => y = (.error n, s)) ∧ ((asX x) = none → y = (.error (typeX (cs "exceptions must derive from BaseException")), s))
theorem fipFrom_iff {x e w s y} : FipFrom x e w s y ↔ Gives (fipFrom x e) w s y := by
  unfold FipFrom fipFrom; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_raise) (gives_raise)
/-- WorkerContext.run(self, task) (:82-91) -/
def fipRun (a : V × V) : L V := do match ← tryL (α := V) (do let i ← rd a.1 "interp"; let f ← rd i "call"; let q ← rd a.1 "results"; let l ← ptmArgs a.2; app f (cls "do_call" :: q :: l) [] >>= fun r => return r) ["ExecutionFailed"] with | .inl e => (do let q ← rd a.1 "results"; let x ← me q "get" [] (handling e); if x = .none then fail e else fipFrom x e) | .inr r => (return r)
def FipRun (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.1 "interp" w s z' fun i s => ReadP i "call" w s z' fun f s => ReadP a.1 "results" w s z' fun q s => Behind (PtmArgs a.2 w s) z' fun l s => Called f (cls "do_call" :: q :: l) [] w s z' fun r s => z' = (.ok (r), s)) ["ExecutionFailed"] y (fun e s => ReadP a.1 "results" w s y fun q s => MethK q "get" [] (handling e) w s y fun x s => (x = .none → y = (.error e, s)) ∧ (¬x = .none → FipFrom x e w s y)) (fun r s => y = (.ok (r), s))
theorem fipRun_iff {a w s y} : FipRun a w s y ↔ Gives (fipRun a) w s y := by
  unfold FipRun fipRun; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ptmArgs_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_raise) (fipFrom_iff)) (fun _ _ => gives_pure)
/-- InterpreterPoolExecutor.prepare_context(cls, initializer, initargs) (:104-106), which does not look at cls -/
def fipContext (i a : V) : L V := fn "WorkerContext.prepare" [i, a] [] >>= fun r => return r
def FipContext (i a : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "WorkerContext.prepare" [i, a] s []) y fun r s => y = (.ok (r), s)
theorem fipContext_iff {i a w s y} : FipContext i a w s y ↔ Gives (fipContext i a) w s y := by
  unfold FipContext fipContext; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
structure FipArgs where
  workers : Option V := none
  prefix_ : Option V := none
  init : Option V := none
  args : Option V := none
/-- `thread_name_prefix or f"InterpreterPoolExecutor-{self._counter()}"` -/
def fipName (o p : V) : L V := do let b ← lift (truthM p); if b = true then return p else do let n ← me o "_counter" [] []; let n ← lift (fmtA n); return .str (cs "InterpreterPoolExecutor-" ++ n)
def FipName (o p : V) (w : World) (s : S) (y : R V) : Prop := Truth p w s y fun b s => (b = true → y = (.ok (p), s)) ∧ (¬b = true → MethK o "_counter" [] [] w s y fun n s => FmtA n w s y fun n s => y = (.ok (.str (cs "InterpreterPoolExecutor-" ++ n)), s))
theorem fipName_iff {o p w s y} : FipName o p w s y ↔ Gives (fipName o p) w s y := by
  unfold FipName fipName; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure)
/-- InterpreterPoolExecutor.__init__(self, max_workers=None, thread_name_prefix='', initializer=None, initargs=()) (:108-123) -/
def fipPool (o : V) (a : FipArgs) : L V := do let m := dflt a.workers .none; let p := dflt a.prefix_ (st ""); let i := dflt a.init .none; let l := dflt a.args (V.list []); let p ← fipName o p; let _ ← fn "super().__init__" [m, p, i, l] []; return V.none
def FipPool (o : V) (a : FipArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.workers .none m → ∀ p, Arg a.prefix_ (st "") p → ∀ i, Arg a.init .none i → ∀ l, Arg a.args (V.list []) l → Behind (FipName o p w s) y fun p s => On (w.ask "super().__init__" [m, p, i, l] s []) y fun _ s => y = (.ok (V.none), s)
theorem fipPool_iff {o a w s y} : FipPool o a w s y ↔ Gives (fipPool o a) w s y := by
  unfold FipPool fipPool; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => fipName_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

