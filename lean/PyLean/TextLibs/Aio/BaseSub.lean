import PyLean.TextLibs.Aio.Subproc
import PyLean.TextLibs.Aio.BeState

/-! Lib/asyncio/base_subprocess.py, CPython 3.15.2, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### BaseSubprocessTransport (:13-294) -/
structure SubBy where
  self : V
  loop : V
  protocol : V
  args : V
  shell : V
  stdin : V
  stdout : V
  stderr : V
  bufsize : V
  waiter : Option V
  extra : Option V
  kw : Names
/-- `if v == subprocess.PIPE: self._pipes[k] = None`; PIPE is -1. -/
def bsPipe (k : Int) (o v : V) : L Unit := do let e ← lift (eqNum v (-1)); let b ← lift (truthM e); whenL b (do let d ← rd o "_pipes"; let _ ← lift (itemSet d (.int k) .none); return ())
def BsPipe (k : Int) (o v : V) (w : World) (s : S) (y : R Unit) : Prop := EqNum v (-1) w s y fun e s => Truth e w s y fun b s => WhenL b (fun s z' => ReadP o "_pipes" w s z' fun d s => ItemSet d (.int k) .none w s z' fun s => z' = (.ok (()), s)) s y
theorem bsPipe_iff {k o v w s y} : BsPipe k o v w s y ↔ Gives (bsPipe k o v) w s y := by
  unfold BsPipe bsPipe; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure
/-- The line of the log for a new process (:48-54); a is args. -/
def bsSay (o a : V) : L Unit := do let l ← rd o "_loop"; let d ← askB l "get_debug" [] []; whenL d (do let c ← askF "isinstance" [a,V.list [cls "bytes", cls "str"]] []; if c = true then do let i ← rd o "_pid"; let _ ← fn "logger.debug" [st "process %r created: pid %s",a,i] []; return () else do let p ← lift (itemAt a 0); let i ← rd o "_pid"; let _ ← fn "logger.debug" [st "process %r created: pid %s",p,i] []; return ())
def BsSay (o a : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => Behind (AskB l "get_debug" [] [] w s) y fun d s => WhenL d (fun s z' => Behind (AskF "isinstance" [a,V.list [cls "bytes", cls "str"]] [] w s) z' fun c s => (c = true → ReadP o "_pid" w s z' fun i s => On (w.ask "logger.debug" [st "process %r created: pid %s",a,i] s []) z' fun _ s => z' = (.ok (()), s)) ∧ (¬c = true → ItemAt a 0 w s z' fun p s => ReadP o "_pid" w s z' fun i s => On (w.ask "logger.debug" [st "process %r created: pid %s",p,i] s []) z' fun _ s => z' = (.ok (()), s))) s y
theorem bsSay_iff {o a w s y} : BsSay o a w s y ↔ Gives (bsSay o a) w s y := by
  unfold BsSay bsSay; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => whenL_iff fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- What __init__() does when the process has started (:45-56) -/
def bsBegun (a : SubBy) (wt : V) : L V := do let p ← rd a.self "_proc"; let i ← rd p "pid"; let _ ← sets a.self "_pid" i; let p ← rd a.self "_proc"; let x ← rd a.self "_extra"; let _ ← lift (itemSet x (st "subprocess") p); let _ ← bsSay a.self a.args; let l ← rd a.self "_loop"; let f ← rd l "create_task"; let c ← me a.self "_connect_pipes" [wt] []; let _ ← app f [c] []; return .none
def BsBegun (a : SubBy) (wt : V) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_proc" w s y fun p s => ReadP p "pid" w s y fun i s => Put a.self "_pid" i w s y fun s => ReadP a.self "_proc" w s y fun p s => ReadP a.self "_extra" w s y fun x s => ItemSet x (st "subprocess") p w s y fun s => Behind (BsSay a.self a.args w s) y fun _ s => ReadP a.self "_loop" w s y fun l s => ReadP l "create_task" w s y fun f s => MethK a.self "_connect_pipes" [wt] [] w s y fun c s => Called f [c] [] w s y fun _ s => y = (.ok (.none), s)
theorem bsBegun_iff {a wt w s y} : BsBegun a wt w s y ↔ Gives (bsBegun a wt) w s y := by
  unfold BsBegun bsBegun; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => behind_iff (fun _ => bsSay_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- __init__(loop, protocol, args, shell, stdin, stdout, stderr, bufsize, waiter=None, extra=None, **kwargs) (:15-56); super().__init__(extra) is that of BaseTransport. -/
def bsInit (a : SubBy) : L V := do let wt := dflt a.waiter .none; let x := dflt a.extra .none; let _ ← transInit (a.self, some x); let _ ← sets a.self "_closed" (.bool false); let _ ← sets a.self "_protocol" a.protocol; let _ ← sets a.self "_loop" a.loop; let _ ← sets a.self "_proc" .none; let _ ← sets a.self "_pid" .none; let _ ← sets a.self "_returncode" .none; let q ← fn "set" [] []; let _ ← sets a.self "_exit_waiters" q; let q ← fn "collections.deque" [] []; let _ ← sets a.self "_pending_calls" q; let d ← lift (newM 0 (.dict .nil)); let _ ← sets a.self "_pipes" d; let _ ← sets a.self "_finished" (.bool false); let _ ← bsPipe 0 a.self a.stdin; let _ ← bsPipe 1 a.self a.stdout; let _ ← bsPipe 2 a.self a.stderr; match ← tryL (α := V) (me a.self "_start" [] ((cs "args",a.args)::(cs "shell",a.shell)::(cs "stdin",a.stdin)::(cs "stdout",a.stdout)::(cs "stderr",a.stderr)::(cs "bufsize",a.bufsize)::a.kw) >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← me a.self "close" [] (handling e); fail e) | .inr _v => (bsBegun a wt)
def BsInit (a : SubBy) (w : World) (s : S) (y : R V) : Prop := ∀ wt, Arg a.waiter .none wt → ∀ x, Arg a.extra .none x → Behind (TransInitAt (a.self, some x) w s) y fun _ s => Put a.self "_closed" (.bool false) w s y fun s => Put a.self "_protocol" a.protocol w s y fun s => Put a.self "_loop" a.loop w s y fun s => Put a.self "_proc" .none w s y fun s => Put a.self "_pid" .none w s y fun s => Put a.self "_returncode" .none w s y fun s => On (w.ask "set" [] s []) y fun q s => Put a.self "_exit_waiters" q w s y fun s => On (w.ask "collections.deque" [] s []) y fun q s => Put a.self "_pending_calls" q w s y fun s => NewD (.dict .nil) s y fun d s => Put a.self "_pipes" d w s y fun s => Put a.self "_finished" (.bool false) w s y fun s => Behind (BsPipe 0 a.self a.stdin w s) y fun _ s => Behind (BsPipe 1 a.self a.stdout w s) y fun _ s => Behind (BsPipe 2 a.self a.stderr w s) y fun _ s => Caught (fun z' : R V => MethK a.self "_start" [] ((cs "args",a.args)::(cs "shell",a.shell)::(cs "stdin",a.stdin)::(cs "stdout",a.stdout)::(cs "stderr",a.stderr)::(cs "bufsize",a.bufsize)::a.kw) w s z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => MethK a.self "close" [] (handling e) w s y fun _ s => y = (.error e, s)) (fun _v s => BsBegun a wt w s y)
theorem bsInit_iff {a w s y} : BsInit a w s y ↔ Gives (bsInit a) w s y := by
  unfold BsInit bsInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => transInit_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => bsPipe_iff) fun _ _ => behind_iff (fun _ => bsPipe_iff) fun _ _ => behind_iff (fun _ => bsPipe_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => bsBegun_iff)))
/-- `pid=...` in the repr (:62-63) -/
def bsPid (o : V) : L (List V) := do let p ← rd o "_pid"; if p = .none then return [] else do let p ← rd o "_pid"; let r ← lift (fmtA p); return [.str (cs "pid=" ++ r)]
def BsPid (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_pid" w s y fun p s => (p = .none → y = (.ok ([]), s)) ∧ (¬p = .none → ReadP o "_pid" w s y fun p s => FmtA p w s y fun r s => y = (.ok ([.str (cs "pid=" ++ r)]), s))
theorem bsPid_iff {o w s y} : BsPid o w s y ↔ Gives (bsPid o) w s y := by
  unfold BsPid bsPid; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure)
/-- The state of the process in the repr (:64-69) -/
def bsCode (o : V) : L V := do let r ← rd o "_returncode"; if r = .none then do let p ← rd o "_pid"; if p = .none then return st "not started" else return st "running" else do let r ← rd o "_returncode"; let r ← lift (fmtA r); return .str (cs "returncode=" ++ r)
def BsCode (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_returncode" w s y fun r s => (r = .none → ReadP o "_pid" w s y fun p s => (p = .none → y = (.ok (st "not started"), s)) ∧ (¬p = .none → y = (.ok (st "running"), s))) ∧ (¬r = .none → ReadP o "_returncode" w s y fun r s => FmtA r w s y fun r s => y = (.ok (.str (cs "returncode=" ++ r)), s))
theorem bsCode_iff {o w s y} : BsCode o w s y ↔ Gives (bsCode o) w s y := by
  unfold BsCode bsCode; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure)
/-- A pipe in the repr; v is its protocol or None. -/
def bsShow (t : String) (v : V) : L (List V) := do if v = .none then return [] else do let p ← rd v "pipe"; let r ← lift (fmtA p); return [.str (cs t ++ r)]
def BsShow (t : String) (v : V) (w : World) (s : S) (y : R (List V)) : Prop := (v = .none → y = (.ok ([]), s)) ∧ (¬v = .none → ReadP v "pipe" w s y fun p s => FmtA p w s y fun r s => y = (.ok ([.str (cs t ++ r)]), s))
theorem bsShow_iff {t v w s y} : BsShow t v w s y ↔ Gives (bsShow t v) w s y := by
  unfold BsShow bsShow; exact gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure)
/-- `self._pipes.get(k)` -/
def bsGet (o : V) (k : Int) : L V := do let d ← rd o "_pipes"; me d "get" [.int k] [] >>= fun v => return v
def BsGet (o : V) (k : Int) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pipes" w s y fun d s => MethK d "get" [.int k] [] w s y fun v s => y = (.ok (v), s)
theorem bsGet_iff {o k w s y} : BsGet o k w s y ↔ Gives (bsGet o k) w s y := by
  unfold BsGet bsGet; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- __repr__() (:58-85) -/
def bsRepr (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let b ← flagL o "_closed"; let p ← bsPid o; let r ← bsCode o; let i ← bsGet o 0; let i ← bsShow "stdin=" i; let u ← bsGet o 1; let e ← bsGet o 2; if u ≠ .none ∧ e = u then do let u ← bsShow "stdout=stderr=" u; let t ← joinedL (n :: ((if b = true then [st "closed"] else []) ++ (p ++ (r :: (i ++ u))))); return .str (cs "<" ++ (t ++ cs ">")) else do let u ← bsShow "stdout=" u; let e ← bsShow "stderr=" e; let t ← joinedL (n :: ((if b = true then [st "closed"] else []) ++ (p ++ (r :: (i ++ (u ++ e)))))); return .str (cs "<" ++ (t ++ cs ">"))
def BsRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => Behind (FlagL o "_closed" w s) y fun b s => Behind (BsPid o w s) y fun p s => Behind (BsCode o w s) y fun r s => Behind (BsGet o 0 w s) y fun i s => Behind (BsShow "stdin=" i w s) y fun i s => Behind (BsGet o 1 w s) y fun u s => Behind (BsGet o 2 w s) y fun e s => (u ≠ .none ∧ e = u → Behind (BsShow "stdout=stderr=" u w s) y fun u s => Behind (JoinedL (n :: ((if b = true then [st "closed"] else []) ++ (p ++ (r :: (i ++ u))))) w s) y fun t s => y = (.ok (.str (cs "<" ++ (t ++ cs ">"))), s)) ∧ (¬(u ≠ .none ∧ e = u) → Behind (BsShow "stdout=" u w s) y fun u s => Behind (BsShow "stderr=" e w s) y fun e s => Behind (JoinedL (n :: ((if b = true then [st "closed"] else []) ++ (p ++ (r :: (i ++ (u ++ e)))))) w s) y fun t s => y = (.ok (.str (cs "<" ++ (t ++ cs ">"))), s))
theorem bsRepr_iff {o w s y} : BsRepr o w s y ↔ Gives (bsRepr o) w s y := by
  unfold BsRepr bsRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => bsPid_iff) fun _ _ => behind_iff (fun _ => bsCode_iff) fun _ _ => behind_iff (fun _ => bsGet_iff) fun _ _ => behind_iff (fun _ => bsShow_iff) fun _ _ => behind_iff (fun _ => bsGet_iff) fun _ _ => behind_iff (fun _ => bsGet_iff) fun _ _ => gives_if (behind_iff (fun _ => bsShow_iff) fun _ _ => behind_iff (fun _ => joinedL_iff) fun _ _ => gives_pure) (behind_iff (fun _ => bsShow_iff) fun _ _ => behind_iff (fun _ => bsShow_iff) fun _ _ => behind_iff (fun _ => joinedL_iff) fun _ _ => gives_pure)
/-- _start() (:87-88), whose arguments are those of __init__() by name -/
def bsStart (_a : SubBy) : L V := fail notImplX
def BsStart (_a : SubBy) (_ : World) (s : S) (y : R V) : Prop := y = (.error notImplX, s)
theorem bsStart_iff {_a w s y} : BsStart _a w s y ↔ Gives (bsStart _a) w s y := by
  unfold BsStart bsStart; exact gives_raise
/-- set_protocol(protocol) (:90-91) -/
def bsSetProto (a : V × V) : L V := do let _ ← sets a.1 "_protocol" a.2; return .none
def BsSetProto (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_protocol" a.2 w s y fun s => y = (.ok (.none), s)
theorem bsSetProto_iff {a w s y} : BsSetProto a w s y ↔ Gives (bsSetProto a) w s y := by
  unfold BsSetProto bsSetProto; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- get_protocol(), is_closing(), get_pid() and get_returncode() (:93-97, 137-141): `return self.n` -/
def bsField (n : String) (o : V) : L V := rd o n >>= fun v => return v
def BsField (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = (.ok (v), s)
theorem bsField_iff {n o w s y} : BsField n o w s y ↔ Gives (bsField n o) w s y := by
  unfold BsField bsField; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- A pipe is closed, unless there is no loop or it is closed (:111-112). -/
def bsShutPipe (o p : V) : L Unit := do let b ← flagL o "_loop"; whenL b (do let l ← rd o "_loop"; let c ← askB l "is_closed" [] []; whenL (!c) (do let q ← rd p "pipe"; let _ ← me q "close" [] []; return ()))
def BsShutPipe (o p : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (FlagL o "_loop" w s) y fun b s => WhenL b (fun s z' => ReadP o "_loop" w s z' fun l s => Behind (AskB l "is_closed" [] [] w s) z' fun c s => WhenL (!c) (fun s z' => ReadP p "pipe" w s z' fun q s => MethK q "close" [] [] w s z' fun _ s => z' = (.ok (()), s)) s z') s y
theorem bsShutPipe_iff {o p w s y} : BsShutPipe o p w s y ↔ Gives (bsShutPipe o p) w s y := by
  unfold BsShutPipe bsShutPipe; exact behind_iff (fun _ => flagL_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- Does the process run, as far as one can know? (:114-119) -/
def bsAlive (o : V) : L Bool := do let p ← rd o "_proc"; if p = .none then return false else do let r ← rd o "_returncode"; if r = .none then do let p ← rd o "_proc"; let q ← me p "poll" [] []; return decide (q = .none) else return false
def BsAlive (o : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_proc" w s y fun p s => (p = .none → y = (.ok (false), s)) ∧ (¬p = .none → ReadP o "_returncode" w s y fun r s => (r = .none → ReadP o "_proc" w s y fun p s => MethK p "poll" [] [] w s y fun q s => y = (.ok (decide (q = .none)), s)) ∧ (¬r = .none → y = (.ok (false), s)))
theorem bsAlive_iff {o w s y} : BsAlive o w s y ↔ Gives (bsAlive o) w s y := by
  unfold BsAlive bsAlive; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure))
/-- close() (:99-128) -/
def bsClose (o : V) : L V := do let b ← flagL o "_closed"; if b = true then return .none else do let _ ← sets o "_closed" (.bool true); let d ← rd o "_pipes"; let v ← me d "values" [] []; let _ ← forL v () fun _ p => (whenL (decide (p ≠ .none)) (do let _ ← bsShutPipe o p; return ()) : L Unit); let a ← bsAlive o; if a = true then do let l ← rd o "_loop"; let d ← askB l "get_debug" [] []; let _ ← whenL d (do let _ ← fn "logger.warning" [st "Close running child process: kill %r",o] []; return ()); match ← tryL (α := V) (do let p ← rd o "_proc"; let _ ← me p "kill" [] []; return .none) ["ProcessLookupError", "PermissionError"] with | .inl _e => (return .none) | .inr _v => (return .none) else return .none
def BsClose (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_closed" w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Put o "_closed" (.bool true) w s y fun s => ReadP o "_pipes" w s y fun d s => MethK d "values" [] [] w s y fun v s => For v () (fun _ p s z' => WhenL (decide (p ≠ .none)) (fun s z' => Behind (BsShutPipe o p w s) z' fun _ s => z' = (.ok (()), s)) s z') w s y fun _ s => Behind (BsAlive o w s) y fun a s => (a = true → ReadP o "_loop" w s y fun l s => Behind (AskB l "get_debug" [] [] w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.warning" [st "Close running child process: kill %r",o] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Caught (fun z' : R V => ReadP o "_proc" w s z' fun p s => MethK p "kill" [] [] w s z' fun _ s => z' = (.ok (.none), s)) ["ProcessLookupError", "PermissionError"] y (fun _e s => y = (.ok (.none), s)) (fun _v s => y = (.ok (.none), s))) ∧ (¬a = true → y = (.ok (.none), s)))
theorem bsClose_iff {o w s y} : BsClose o w s y ↔ Gives (bsClose o) w s y := by
  unfold BsClose bsClose; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => whenL_iff fun _ _ => behind_iff (fun _ => bsShutPipe_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => bsAlive_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure))
/-- __del__(_warn=warnings.warn) (:132-135) -/
def bsDel (a : V × Option V) : L V := do let b ← flagL a.1 "_closed"; if b = true then return .none else do let r ← lift (repA a.1); let _ ← warnBy a.2 [.str (cs "unclosed transport " ++ r),cls "ResourceWarning"] [(cs "source",a.1)]; let _ ← me a.1 "close" [] []; return .none
def BsDel (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.1 "_closed" w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → RepW w y .whole a.1 s fun r s => Behind (WarnBy a.2 [.str (cs "unclosed transport " ++ r),cls "ResourceWarning"] [(cs "source",a.1)] w s) y fun _ s => MethK a.1 "close" [] [] w s y fun _ s => y = (.ok (.none), s))
theorem bsDel_iff {a w s y} : BsDel a w s y ↔ Gives (bsDel a) w s y := by
  unfold BsDel bsDel; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => behind_iff (fun _ => warnBy_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- get_pipe_transport(fd) (:143-147) -/
def bsPipeT (a : V × V) : L V := do let d ← rd a.1 "_pipes"; let b ← lift (inM a.2 d); if b = true then do let d ← rd a.1 "_pipes"; let p ← lift (itemGet d a.2); rd p "pipe" >>= fun q => return q else return .none
def BsPipeT (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_pipes" w s y fun d s => InAt a.2 d w s y fun b s => (b = true → ReadP a.1 "_pipes" w s y fun d s => ItemGet d a.2 w s y fun p s => ReadP p "pipe" w s y fun q s => y = (.ok (q), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem bsPipeT_iff {a w s y} : BsPipeT a w s y ↔ Gives (bsPipeT a) w s y := by
  unfold BsPipeT bsPipeT; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure)
def noProcX : X := builtinX "ProcessLookupError" ["OSError"] []
/-- _check_proc() (:149-151) -/
def bsCheck (o : V) : L V := do let p ← rd o "_proc"; if p = .none then fail noProcX else return .none
def BsCheck (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_proc" w s y fun p s => (p = .none → y = (.error noProcX, s)) ∧ (¬p = .none → y = (.ok (.none), s))
theorem bsCheck_iff {o w s y} : BsCheck o w s y ↔ Gives (bsCheck o) w s y := by
  unfold BsCheck bsCheck; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_raise) (gives_pure)
/-- send_signal(signal) (:166-174) -/
def bsSignal (a : V × V) : L V := do let _ ← me a.1 "_check_proc" [] []; let r ← rd a.1 "_returncode"; if r = .none then do match ← tryL (α := V) (do let p ← rd a.1 "_proc"; let i ← rd p "pid"; let _ ← fn "os.kill" [i,a.2] []; return .none) ["ProcessLookupError"] with | .inl _e => (return .none) | .inr _v => (return .none) else return .none
def BsSignal (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_check_proc" [] [] w s y fun _ s => ReadP a.1 "_returncode" w s y fun r s => (r = .none → Caught (fun z' : R V => ReadP a.1 "_proc" w s z' fun p s => ReadP p "pid" w s z' fun i s => On (w.ask "os.kill" [i,a.2] s []) z' fun _ s => z' = (.ok (.none), s)) ["ProcessLookupError"] y (fun _e s => y = (.ok (.none), s)) (fun _v s => y = (.ok (.none), s))) ∧ (¬r = .none → y = (.ok (.none), s))
theorem bsSignal_iff {a w s y} : BsSignal a w s y ↔ Gives (bsSignal a) w s y := by
  unfold BsSignal bsSignal; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)
/-- terminate() and kill() (:176-180); SIGTERM is 15 and SIGKILL 9. -/
def bsSend (k : Int) (o : V) : L V := do let _ ← me o "send_signal" [.int k] []; return .none
def BsSend (k : Int) (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "send_signal" [.int k] [] w s y fun _ s => y = (.ok (.none), s)
theorem bsSend_iff {k o w s y} : BsSend k o w s y ↔ Gives (bsSend k o) w s y := by
  unfold BsSend bsSend; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure

/-! ### _connect_pipes() (:182-226) -/
/-- `lambda: c(self, k)` -/
def protoOf (c : String) (o : V) (k : Int) : V := V.list [cls "<lambda>", cls c, o, .int k]
/-- What a call of this function does -/
def bsProto (a : String × V × Int) : L V := fn a.1 [a.2.1,.int a.2.2] [] >>= fun p => return p
def BsProto (a : String × V × Int) (w : World) (s : S) (y : R V) : Prop := On (w.ask a.1 [a.2.1,.int a.2.2] s []) y fun p s => y = (.ok (p), s)
theorem bsProto_iff {a w s y} : BsProto a w s y ↔ Gives (bsProto a) w s y := by
  unfold BsProto bsProto; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- One pipe is connected (:187-203): n is its name in Popen, m the method of the loop and c the class of the protocol. -/
def bsJoin (n m c : String) (k : Int) (o p l : V) : L Unit := do let v ← rd p n; whenL (decide (v ≠ .none)) (do let f ← rd l m; let v ← rd p n; let r ← app f [protoOf c o k,v] []; let r ← awaitL r; let u ← lift (unpackS 2 r); let d ← rd o "_pipes"; let _ ← lift (itemSet d (.int k) (nthV u 1)); return ())
def BsJoin (n m c : String) (k : Int) (o p l : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP p n w s y fun v s => WhenL (decide (v ≠ .none)) (fun s z' => ReadP l m w s z' fun f s => ReadP p n w s z' fun v s => Called f [protoOf c o k,v] [] w s z' fun r s => Awaited r w s z' fun r s => UnpackS 2 r w s z' fun u s => ReadP o "_pipes" w s z' fun d s => ItemSet d (.int k) (nthV u 1) w s z' fun s => z' = (.ok (()), s)) s y
theorem bsJoin_iff {n m c k o p l w s y} : BsJoin n m c k o p l w s y ↔ Gives (bsJoin n m c k o p l) w s y := by
  unfold BsJoin bsJoin; exact step_iff (fun _ h => readP_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure
/-- connection_made() and the calls that were put off are given to the loop (:205-210). -/
def bsTell (o l : V) : L V := do let q ← rd o "_pending_calls"; if q = .none then fail (assertX "") else do let f ← rd l "call_soon"; let p ← rd o "_protocol"; let g ← rd p "connection_made"; let _ ← app f [g,o] []; let q ← rd o "_pending_calls"; let _ ← forL q () fun _ x => (do let u ← lift (unpackS 2 x); let f ← rd l "call_soon"; let m ← starL (nthV u 1); let _ ← app f (nthV u 0::m) []; return () : L Unit); let _ ← sets o "_pending_calls" .none; return .none
def BsTell (o l : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pending_calls" w s y fun q s => (q = .none → y = (.error (assertX ""), s)) ∧ (¬q = .none → ReadP l "call_soon" w s y fun f s => ReadP o "_protocol" w s y fun p s => ReadP p "connection_made" w s y fun g s => Called f [g,o] [] w s y fun _ s => ReadP o "_pending_calls" w s y fun q s => For q () (fun _ x s z' => UnpackS 2 x w s z' fun u s => ReadP l "call_soon" w s z' fun f s => Behind (StarL (nthV u 1) w s) z' fun m s => Called f (nthV u 0::m) [] w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => Put o "_pending_calls" .none w s y fun s => y = (.ok (.none), s))
theorem bsTell_iff {o l w s y} : BsTell o l w s y ↔ Gives (bsTell o l) w s y := by
  unfold BsTell bsTell; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => starL_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- The try clause behind its first line; p is proc. -/
def bsConnect (o p : V) : L V := do let l ← rd o "_loop"; let _ ← bsJoin "stdin" "connect_write_pipe" "WriteSubprocessPipeProto" 0 o p l; let _ ← bsJoin "stdout" "connect_read_pipe" "ReadSubprocessPipeProto" 1 o p l; let _ ← bsJoin "stderr" "connect_read_pipe" "ReadSubprocessPipeProto" 2 o p l; bsTell o l
def BsConnect (o p : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => Behind (BsJoin "stdin" "connect_write_pipe" "WriteSubprocessPipeProto" 0 o p l w s) y fun _ s => Behind (BsJoin "stdout" "connect_read_pipe" "ReadSubprocessPipeProto" 1 o p l w s) y fun _ s => Behind (BsJoin "stderr" "connect_read_pipe" "ReadSubprocessPipeProto" 2 o p l w s) y fun _ s => BsTell o l w s y
theorem bsConnect_iff {o p w s y} : BsConnect o p w s y ↔ Gives (bsConnect o p) w s y := by
  unfold BsConnect bsConnect; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => bsJoin_iff) fun _ _ => behind_iff (fun _ => bsJoin_iff) fun _ _ => behind_iff (fun _ => bsJoin_iff) fun _ _ => bsTell_iff
def noProcVarX : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'proc' where it is not associated with a value")
/-- After the exception e (:211-223); pr is proc, when it has a value. -/
def bsFailed (o wt : V) (pr : Option V) (e : X) : L V := do if (e.is "SystemExit" || e.is "KeyboardInterrupt") = true then fail e else do let d ← rd o "_pipes"; let v ← me d "values" [] (handling e); let _ ← forL v () fun _ x => (whenL (decide (x ≠ .none)) (do let t ← rd x "pipe"; let _ ← me t "close" [] (handling e); return ()) : L Unit); optL pr (fun p => (do let a ← rd p "stdin"; let b ← rd p "stdout"; let c ← rd p "stderr"; let _ ← forL (V.list [a, b, c]) () fun _ x => (whenL (decide (x ≠ .none)) (do let _ ← me x "close" [] (handling e); return ()) : L Unit); if wt = .none then return .none else do let c ← askB wt "cancelled" [] (handling e); if c = true then return .none else do let _ ← me wt "set_exception" [excObj e] (handling e); return .none)) (fail noProcVarX)
def BsFailed (o wt : V) (pr : Option V) (e : X) (w : World) (s : S) (y : R V) : Prop := ((e.is "SystemExit" || e.is "KeyboardInterrupt") = true → y = (.error e, s)) ∧ (¬((e.is "SystemExit" || e.is "KeyboardInterrupt") = true) → ReadP o "_pipes" w s y fun d s => MethK d "values" [] (handling e) w s y fun v s => For v () (fun _ x s z' => WhenL (decide (x ≠ .none)) (fun s z' => ReadP x "pipe" w s z' fun t s => MethK t "close" [] (handling e) w s z' fun _ s => z' = (.ok (()), s)) s z') w s y fun _ s => (∀ p, pr = some p → ReadP p "stdin" w s y fun a s => ReadP p "stdout" w s y fun b s => ReadP p "stderr" w s y fun c s => For (V.list [a, b, c]) () (fun _ x s z' => WhenL (decide (x ≠ .none)) (fun s z' => MethK x "close" [] (handling e) w s z' fun _ s => z' = (.ok (()), s)) s z') w s y fun _ s => (wt = .none → y = (.ok (.none), s)) ∧ (¬wt = .none → Behind (AskB wt "cancelled" [] (handling e) w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → MethK wt "set_exception" [excObj e] (handling e) w s y fun _ s => y = (.ok (.none), s)))) ∧ (pr = none → y = (.error noProcVarX, s)))
theorem bsFailed_iff {o wt pr e w s y} : BsFailed o wt pr e w s y ↔ Gives (bsFailed o wt pr e) w s y := by
  unfold BsFailed bsFailed; exact gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))) (gives_raise))
/-- _connect_pipes(waiter) -/
def bsPipes (a : V × V) : L V := do match ← tryL (α := V) (rd a.1 "_proc" >>= fun p => return p) ["BaseException"] with | .inl e => (bsFailed a.1 a.2 none e) | .inr p => (do match ← tryL (α := V) (bsConnect a.1 p >>= fun r => return r) ["BaseException"] with | .inl e => (bsFailed a.1 a.2 (some p) e) | .inr _v => (do if a.2 = .none then return .none else do let c ← askB a.2 "cancelled" [] []; if c = true then return .none else do let _ ← me a.2 "set_result" [.none] []; return .none))
def BsPipes (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.1 "_proc" w s z' fun p s => z' = (.ok (p), s)) ["BaseException"] y (fun e s => BsFailed a.1 a.2 none e w s y) (fun p s => Caught (fun z' : R V => Behind (BsConnect a.1 p w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => BsFailed a.1 a.2 (some p) e w s y) (fun _v s => (a.2 = .none → y = (.ok (.none), s)) ∧ (¬a.2 = .none → Behind (AskB a.2 "cancelled" [] [] w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → MethK a.2 "set_result" [.none] [] w s y fun _ s => y = (.ok (.none), s)))))
theorem bsPipes_iff {a w s y} : BsPipes a w s y ↔ Gives (bsPipes a) w s y := by
  unfold BsPipes bsPipes; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => bsFailed_iff) (fun _ _ => caught_iff (fun _ => behind_iff (fun _ => bsConnect_iff) fun _ _ => gives_pure) (fun _ _ => bsFailed_iff) (fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))))

/-! ### What the pipes and the watcher of the process tell (:228-294) -/
/-- _call(cb, *data) (:228-232) -/
def bsCall (a : V × V × List V) : L V := do let q ← rd a.1 "_pending_calls"; if q = .none then do let l ← rd a.1 "_loop"; let _ ← me l "call_soon" (a.2.1::a.2.2) []; return .none else do let q ← rd a.1 "_pending_calls"; let _ ← me q "append" [V.list [a.2.1, V.list a.2.2]] []; return .none
def BsCall (a : V × V × List V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_pending_calls" w s y fun q s => (q = .none → ReadP a.1 "_loop" w s y fun l s => MethK l "call_soon" (a.2.1::a.2.2) [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬q = .none → ReadP a.1 "_pending_calls" w s y fun q s => MethK q "append" [V.list [a.2.1, V.list a.2.2]] [] w s y fun _ s => y = (.ok (.none), s))
theorem bsCall_iff {a w s y} : BsCall a w s y ↔ Gives (bsCall a) w s y := by
  unfold BsCall bsCall; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- `self._call(self._protocol.n, *l)` -/
def bsTellP (n : String) (o : V) (l : List V) : L Unit := do let f ← rd o "_call"; let p ← rd o "_protocol"; let g ← rd p n; let _ ← app f (g::l) []; return ()
def BsTellP (n : String) (o : V) (l : List V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_call" w s y fun f s => ReadP o "_protocol" w s y fun p s => ReadP p n w s y fun g s => Called f (g::l) [] w s y fun _ s => y = (.ok (()), s)
theorem bsTellP_iff {n o l w s y} : BsTellP n o l w s y ↔ Gives (bsTellP n o l) w s y := by
  unfold BsTellP bsTellP; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- _pipe_connection_lost(fd, exc) (:234-236) -/
def bsLost (a : V × V × V) : L V := do let _ ← bsTellP "pipe_connection_lost" a.1 [a.2.1, a.2.2]; let _ ← me a.1 "_try_finish" [] []; return .none
def BsLost (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (BsTellP "pipe_connection_lost" a.1 [a.2.1, a.2.2] w s) y fun _ s => MethK a.1 "_try_finish" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem bsLost_iff {a w s y} : BsLost a w s y ↔ Gives (bsLost a) w s y := by
  unfold BsLost bsLost; exact behind_iff (fun _ => bsTellP_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _pipe_data_received(fd, data) (:238-239) -/
def bsData (a : V × V × V) : L V := do let _ ← bsTellP "pipe_data_received" a.1 [a.2.1, a.2.2]; return .none
def BsData (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (BsTellP "pipe_data_received" a.1 [a.2.1, a.2.2] w s) y fun _ s => y = (.ok (.none), s)
theorem bsData_iff {a w s y} : BsData a w s y ↔ Gives (bsData a) w s y := by
  unfold BsData bsData; exact behind_iff (fun _ => bsTellP_iff) fun _ _ => gives_pure
/-- _process_exited(returncode) (:241-261) -/
def bsExited (a : V × V) : L V := do if a.2 = .none then fail (assertX "None") else do let r ← rd a.1 "_returncode"; if r = .none then do let l ← rd a.1 "_loop"; let d ← askB l "get_debug" [] []; let _ ← whenL d (do let _ ← fn "logger.info" [st "%r exited with return code %r",a.1,a.2] []; return ()); let _ ← sets a.1 "_returncode" a.2; let p ← rd a.1 "_proc"; let r ← rd p "returncode"; let _ ← whenL (decide (r = .none)) (do let p ← rd a.1 "_proc"; let _ ← sets p "returncode" a.2; return ()); let _ ← bsTellP "process_exited" a.1 []; let _ ← me a.1 "_try_finish" [] []; let q ← rd a.1 "_exit_waiters"; let _ ← forL q () fun _ x => (do let b ← askB x "done" [] []; whenL (!b) (do let _ ← me x "set_result" [a.2] []; return ()) : L Unit); let _ ← sets a.1 "_exit_waiters" .none; return .none else do let r ← rd a.1 "_returncode"; let t ← lift (strA r); fail (builtinX "AssertionError" [] t)
def BsExited (a : V × V) (w : World) (s : S) (y : R V) : Prop := (a.2 = .none → y = (.error (assertX "None"), s)) ∧ (¬a.2 = .none → ReadP a.1 "_returncode" w s y fun r s => (r = .none → ReadP a.1 "_loop" w s y fun l s => Behind (AskB l "get_debug" [] [] w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.info" [st "%r exited with return code %r",a.1,a.2] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Put a.1 "_returncode" a.2 w s y fun s => ReadP a.1 "_proc" w s y fun p s => ReadP p "returncode" w s y fun r s => Behind (WhenL (decide (r = .none)) (fun s z' => ReadP a.1 "_proc" w s z' fun p s => Put p "returncode" a.2 w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => Behind (BsTellP "process_exited" a.1 [] w s) y fun _ s => MethK a.1 "_try_finish" [] [] w s y fun _ s => ReadP a.1 "_exit_waiters" w s y fun q s => For q () (fun _ x s z' => Behind (AskB x "done" [] [] w s) z' fun b s => WhenL (!b) (fun s z' => MethK x "set_result" [a.2] [] w s z' fun _ s => z' = (.ok (()), s)) s z') w s y fun _ s => Put a.1 "_exit_waiters" .none w s y fun s => y = (.ok (.none), s)) ∧ (¬r = .none → ReadP a.1 "_returncode" w s y fun r s => StrA r w s y fun t s => y = (.error (builtinX "AssertionError" [] t), s)))
theorem bsExited_iff {a w s y} : BsExited a w s y ↔ Gives (bsExited a) w s y := by
  unfold BsExited bsExited; exact gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => bsTellP_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => askB_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise))
/-- The finally of _wait() (:275-276) -/
def bsLeave (o f : V) (k : Names) : L Unit := do let q ← rd o "_exit_waiters"; whenL (decide (q ≠ .none)) (do let q ← rd o "_exit_waiters"; let _ ← me q "discard" [f] k; return ())
def BsLeave (o f : V) (k : Names) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_exit_waiters" w s y fun q s => WhenL (decide (q ≠ .none)) (fun s z' => ReadP o "_exit_waiters" w s z' fun q s => MethK q "discard" [f] k w s z' fun _ s => z' = (.ok (()), s)) s y
theorem bsLeave_iff {o f k w s y} : BsLeave o f k w s y ↔ Gives (bsLeave o f k) w s y := by
  unfold BsLeave bsLeave; exact step_iff (fun _ h => readP_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _wait() (:263-276) -/
def bsWait (o : V) : L V := do let r ← rd o "_returncode"; if r = .none then do let l ← rd o "_loop"; let f ← me l "create_future" [] []; let q ← rd o "_exit_waiters"; let _ ← me q "add" [f] []; match ← tryL (α := V) (awaitL f >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← bsLeave o f (handling e); fail e) | .inr v => (do let _ ← bsLeave o f []; return v) else rd o "_returncode" >>= fun r => return r
def BsWait (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_returncode" w s y fun r s => (r = .none → ReadP o "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => ReadP o "_exit_waiters" w s y fun q s => MethK q "add" [f] [] w s y fun _ s => Caught (fun z' : R V => Awaited f w s z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Behind (BsLeave o f (handling e) w s) y fun _ s => y = (.error e, s)) (fun v s => Behind (BsLeave o f [] w s) y fun _ s => y = (.ok (v), s))) ∧ (¬r = .none → ReadP o "_returncode" w s y fun r s => y = (.ok (r), s))
theorem bsWait_iff {o w s y} : BsWait o w s y ↔ Gives (bsWait o) w s y := by
  unfold BsWait bsWait; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => caught_iff (fun _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => bsLeave_iff) fun _ _ => gives_raise) (fun _ _ => behind_iff (fun _ => bsLeave_iff) fun _ _ => gives_pure)) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- One value of the generator `p is not None and p.disconnected for p in ...` (:283-284), and where it stands then; none at the end. Its truth is not asked here. -/
def bsPart (q : Src) : L (Option (V × Src)) := do match ← lift (nextM q) with | none => return none | some (p, q) => if p = .none then return some (.bool false, q) else do let d ← rd p "disconnected"; return some (d, q)
def BsPart (q : Src) (w : World) (s : S) (y : R (Option (V × Src))) : Prop := Member q w s y (fun s => y = (.ok none, s)) fun p q s => (p = .none → y = (.ok (some (.bool false, q)), s)) ∧ (¬p = .none → ReadP p "disconnected" w s y fun d s => y = (.ok (some (d, q)), s))
theorem bsPart_iff {q w s y} : BsPart q w s y ↔ Gives (bsPart q) w s y :=
  step_iff (K := fun o s => match o with | none => y = (.ok none, s) | some (p, q) => (p = .none → y = (.ok (some (.bool false, q)), s)) ∧ (¬p = .none → ReadP p "disconnected" w s y fun d s => y = (.ok (some (d, q)), s))) (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun o s => by
    rcases o with _ | ⟨x, q⟩
    · exact gives_pure
    · exact gives_if gives_pure (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- One turn of all(): the next value of the generator, where a StopIteration becomes a RuntimeError, and then its truth, which all() asks for outside of the generator, where a StopIteration stays what it is. -/
def bsAllTurn (q : Src) : L (Src ⊕ Bool) := do match ← inGen (bsPart q) with | none => return .inr true | some (d, q) => do let t ← lift (truthM d); if t = true then return .inl q else return .inr false
def BsAllTurn (w : World) (q : Src) (s : S) (y : R (Src ⊕ Bool)) : Prop := Behind (fun z => InGen (fun z => BsPart q w s z) z) y fun r s => match r with
  | none => y = (.ok (.inr true), s)
  | some (d, q) => Truth d w s y fun t s => (t = true → y = (.ok (.inl q), s)) ∧ (¬t = true → y = (.ok (.inr false), s))
theorem bsAllTurn_iff {w} (q s y) : BsAllTurn w q s y ↔ Gives (bsAllTurn q) w s y :=
  behind_iff (fun _ => inGen_iff fun _ => bsPart_iff) fun r s => by
    rcases r with _ | ⟨d, q⟩
    · exact gives_pure
    · exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_pure gives_pure
/-- all() over what iter() gave for self._pipes.values(), which is called before the generator begins: is every pipe lost? -/
def bsEvery (q : Src) : L Bool := loop bsAllTurn q
def BsEvery (q : Src) (w : World) (s : S) (y : R Bool) : Prop := Runs (BsAllTurn w) q s y
theorem bsEvery_iff {q w s y} : BsEvery q w s y ↔ Gives (bsEvery q) w s y := gives_loop bsAllTurn_iff
/-- _try_finish() (:278-286) -/
def bsFinish (o : V) : L V := do let b ← flagL o "_finished"; if b = true then fail (assertX "") else do let r ← rd o "_returncode"; if r = .none then return .none else do let d ← rd o "_pipes"; let v ← me d "values" [] []; let v ← lift (srcM v); let u ← bsEvery v; if u = true then do let _ ← sets o "_finished" (.bool true); let f ← rd o "_call"; let g ← rd o "_call_connection_lost"; let _ ← app f [g,.none] []; return .none else return .none
def BsFinish (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_finished" w s) y fun b s => (b = true → y = (.error (assertX ""), s)) ∧ (¬b = true → ReadP o "_returncode" w s y fun r s => (r = .none → y = (.ok (.none), s)) ∧ (¬r = .none → ReadP o "_pipes" w s y fun d s => MethK d "values" [] [] w s y fun v s => Source v w s y fun v s => Behind (BsEvery v w s) y fun u s => (u = true → Put o "_finished" (.bool true) w s y fun s => ReadP o "_call" w s y fun f s => ReadP o "_call_connection_lost" w s y fun g s => Called f [g,.none] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬u = true → y = (.ok (.none), s))))
theorem bsFinish_iff {o w s y} : BsFinish o w s y ↔ Gives (bsFinish o) w s y := by
  unfold BsFinish bsFinish; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => source_iff h) fun _ _ => behind_iff (fun _ => bsEvery_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure)))
/-- The finally of _call_connection_lost() (:292-294) -/
def bsForget (o : V) : L Unit := do let _ ← sets o "_loop" .none; let _ ← sets o "_proc" .none; let _ ← sets o "_protocol" .none; return ()
def BsForget (o : V) (w : World) (s : S) (y : R Unit) : Prop := Put o "_loop" .none w s y fun s => Put o "_proc" .none w s y fun s => Put o "_protocol" .none w s y fun s => y = (.ok (()), s)
theorem bsForget_iff {o w s y} : BsForget o w s y ↔ Gives (bsForget o) w s y := by
  unfold BsForget bsForget; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _call_connection_lost(exc) (:288-294) -/
def bsGone (a : V × V) : L V := do match ← tryL (α := V) (do let p ← rd a.1 "_protocol"; let _ ← me p "connection_lost" [a.2] []; return .none) ["BaseException"] with | .inl e => (do let _ ← bsForget a.1; fail e) | .inr _v => (do let _ ← bsForget a.1; return .none)
def BsGone (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.1 "_protocol" w s z' fun p s => MethK p "connection_lost" [a.2] [] w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => Behind (BsForget a.1 w s) y fun _ s => y = (.error e, s)) (fun _v s => Behind (BsForget a.1 w s) y fun _ s => y = (.ok (.none), s))
theorem bsGone_iff {a w s y} : BsGone a w s y ↔ Gives (bsGone a) w s y := by
  unfold BsGone bsGone; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => bsForget_iff) fun _ _ => gives_raise) (fun _ _ => behind_iff (fun _ => bsForget_iff) fun _ _ => gives_pure)

/-! ### The protocols of the pipes (:297-327) -/
/-- WriteSubprocessPipeProto.__init__(proc, fd) (:299-303) -/
def wpInit (a : V × V × V) : L V := do let _ ← sets a.1 "proc" a.2.1; let _ ← sets a.1 "fd" a.2.2; let _ ← sets a.1 "pipe" .none; let _ ← sets a.1 "disconnected" (.bool false); return .none
def WpInit (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "proc" a.2.1 w s y fun s => Put a.1 "fd" a.2.2 w s y fun s => Put a.1 "pipe" .none w s y fun s => Put a.1 "disconnected" (.bool false) w s y fun s => y = (.ok (.none), s)
theorem wpInit_iff {a w s y} : WpInit a w s y ↔ Gives (wpInit a) w s y := by
  unfold WpInit wpInit; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- connection_made(transport) (:305-306) -/
def wpMade (a : V × V) : L V := do let _ ← sets a.1 "pipe" a.2; return .none
def WpMade (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "pipe" a.2 w s y fun s => y = (.ok (.none), s)
theorem wpMade_iff {a w s y} : WpMade a w s y ↔ Gives (wpMade a) w s y := by
  unfold WpMade wpMade; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- __repr__() (:308-309) -/
def wpRepr (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let n ← lift (fmtA n); let k ← rd o "fd"; let k ← lift (fmtA k); let p ← rd o "pipe"; let p ← lift (repA p); return .str (cs "<" ++ (n ++ (cs " fd=" ++ (k ++ (cs " pipe=" ++ (p ++ cs ">"))))))
def WpRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => FmtA n w s y fun n s => ReadP o "fd" w s y fun k s => FmtA k w s y fun k s => ReadP o "pipe" w s y fun p s => RepW w y .whole p s fun p s => y = (.ok (.str (cs "<" ++ (n ++ (cs " fd=" ++ (k ++ (cs " pipe=" ++ (p ++ cs ">"))))))), s)
theorem wpRepr_iff {o w s y} : WpRepr o w s y ↔ Gives (wpRepr o) w s y := by
  unfold WpRepr wpRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure
/-- connection_lost(exc) (:311-314) -/
def wpLost (a : V × V) : L V := do let _ ← sets a.1 "disconnected" (.bool true); let p ← rd a.1 "proc"; let f ← rd p "_pipe_connection_lost"; let k ← rd a.1 "fd"; let _ ← app f [k,a.2] []; let _ ← sets a.1 "proc" .none; return .none
def WpLost (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "disconnected" (.bool true) w s y fun s => ReadP a.1 "proc" w s y fun p s => ReadP p "_pipe_connection_lost" w s y fun f s => ReadP a.1 "fd" w s y fun k s => Called f [k,a.2] [] w s y fun _ s => Put a.1 "proc" .none w s y fun s => y = (.ok (.none), s)
theorem wpLost_iff {a w s y} : WpLost a w s y ↔ Gives (wpLost a) w s y := by
  unfold WpLost wpLost; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- pause_writing() and resume_writing() (:316-320) -/
def wpFlow (n : String) (o : V) : L V := do let p ← rd o "proc"; let q ← rd p "_protocol"; let _ ← me q n [] []; return .none
def WpFlow (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "proc" w s y fun p s => ReadP p "_protocol" w s y fun q s => MethK q n [] [] w s y fun _ s => y = (.ok (.none), s)
theorem wpFlow_iff {n o w s y} : WpFlow n o w s y ↔ Gives (wpFlow n o) w s y := by
  unfold WpFlow wpFlow; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- ReadSubprocessPipeProto.data_received(data) (:326-327) -/
def rpData (a : V × V) : L V := do let p ← rd a.1 "proc"; let f ← rd p "_pipe_data_received"; let k ← rd a.1 "fd"; let _ ← app f [k,a.2] []; return .none
def RpData (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "proc" w s y fun p s => ReadP p "_pipe_data_received" w s y fun f s => ReadP a.1 "fd" w s y fun k s => Called f [k,a.2] [] w s y fun _ s => y = (.ok (.none), s)
theorem rpData_iff {a w s y} : RpData a w s y ↔ Gives (rpData a) w s y := by
  unfold RpData rpData; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

