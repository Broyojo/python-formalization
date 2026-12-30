import PyLean.TextLibs.Cp.Base

/-! Lib/concurrent/futures/process.py, CPython 3.15.2, up to _spawn_worker (:66-284): the wake-up pipe, the end of the interpreter, the exceptions with a text for a traceback, the items, _SafeQueue and the worker process, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _ThreadWakeup (:68-95) -/
def wakeInit (o : V) : L V := do
  let _ ← sets o "_closed" (.bool false); let l ← fn "threading.Lock"; let _ ← sets o "_lock" l
  let p ← fn "mp.Pipe" [] [(cs "duplex", .bool false)]
  match ← lift (unpackZ 2 p) with | [r, x] => do let _ ← sets o "_reader" r; let _ ← sets o "_writer" x; return .none | _ => fail badShape
def WakeInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_closed" (.bool false) w s y fun s => On (w.ask "threading.Lock" [] s) y fun l s => Put o "_lock" l w s y fun s =>
  On (w.ask "mp.Pipe" [] s [(cs "duplex", .bool false)]) y fun p s => UnpackZ 2 p w s y fun l s => (∀ r x, l = [r, x] → Put o "_reader" r w s y fun s => Put o "_writer" x w s y fun s => y = (.ok .none, s)) ∧ ((¬∃ r x, l = [r, x]) → y = (.error badShape, s))
theorem wakeInit_iff {o w s y} : WakeInitAt o w s y ↔ Gives (wakeInit o) w s y := by
  unfold WakeInitAt wakeInit; cp; rename_i l _
  match l with
  | [r, x] => refine Iff.trans ⟨fun g => g.1 r x rfl, fun g => ⟨fun _ _ e => (by cases e; exact g), fun n => absurd ⟨r, x, rfl⟩ n⟩⟩ ?_; cp
  | [] | [_] | _ :: _ :: _ :: _ => refine Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun _ _ e => (by cases e), fun _ => g⟩⟩ ?_; cp
def wakeClose (o : V) : L V := do
  let l ← rd o "_lock"
  let _ ← withL l (do
    if (← is (← rd o "_closed")) = true then return V.none else do
      let _ ← sets o "_closed" (.bool true); let _ ← me (← rd o "_writer") "close"; let _ ← me (← rd o "_reader") "close"; return .none)
  return .none
def WakeCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => WithL l (fun s (r : R V) => ReadP o "_closed" w s r fun c s => Truth c w s r fun b s => (b = true → r = (.ok .none, s)) ∧
  (¬b = true → Put o "_closed" (.bool true) w s r fun s => ReadP o "_writer" w s r fun x s => MethK x "close" [] [] w s r fun _ s => ReadP o "_reader" w s r fun x s => MethK x "close" [] [] w s r fun _ s => r = (.ok .none, s))) w s y fun _ s => y = (.ok .none, s)
theorem wakeClose_iff {o w s y} : WakeCloseAt o w s y ↔ Gives (wakeClose o) w s y := by unfold WakeCloseAt wakeClose; cp
def wakeUp (o : V) : L V := do
  let l ← rd o "_lock"
  let _ ← withL l (do if (← is (← rd o "_closed")) = true then return V.none else do let _ ← me (← rd o "_writer") "send_bytes" [bytesV []]; return .none)
  return .none
def WakeUpAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => WithL l (fun s (r : R V) => ReadP o "_closed" w s r fun c s => Truth c w s r fun b s => (b = true → r = (.ok .none, s)) ∧
  (¬b = true → ReadP o "_writer" w s r fun x s => MethK x "send_bytes" [bytesV []] [] w s r fun _ s => r = (.ok .none, s))) w s y fun _ s => y = (.ok .none, s)
theorem wakeUp_iff {o w s y} : WakeUpAt o w s y ↔ Gives (wakeUp o) w s y := by unfold WakeUpAt wakeUp; cp
/-- One turn of `while self._reader.poll(): self._reader.recv_bytes()` -/
def clearTurn (o : V) (_ : Unit) : L (Unit ⊕ V) := do
  if (← is (← me (← rd o "_reader") "poll")) = true then do let _ ← me (← rd o "_reader") "recv_bytes"; return .inl () else return .inr .none
def ClearTurn (o : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := ReadP o "_reader" w s y fun r s => MethK r "poll" [] [] w s y fun b s => Truth b w s y fun b s =>
  (b = true → ReadP o "_reader" w s y fun r s => MethK r "recv_bytes" [] [] w s y fun _ s => y = (.ok (.inl ()), s)) ∧ (¬b = true → y = (.ok (.inr .none), s))
theorem clearTurn_iff {o w} (a s y) : ClearTurn o w a s y ↔ Gives (clearTurn o a) w s y := by unfold ClearTurn clearTurn; cp
def wakeClear (o : V) : L V := do if (← is (← rd o "_closed")) = true then fail (builtinX "RuntimeError" [] (cs "operation on closed _ThreadWakeup")) else loop (clearTurn o) ()
def WakeClearAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.error (builtinX "RuntimeError" [] (cs "operation on closed _ThreadWakeup")), s)) ∧
  (¬b = true → Runs (ClearTurn o w) () s y)
theorem wakeClear_iff {o w s y} : WakeClearAt o w s y ↔ Gives (wakeClear o) w s y := by unfold WakeClearAt wakeClear; cp; exact gives_loop clearTurn_iff

/-! ### _python_exit (:98-106) -/
/-- `for a, b in l:` over a list of the function's own; f is the body. -/
def pairsL (f : V → V → L V) : List V → L V | [] => return .none | x :: l => do let (a, b) ← lift (unpackTwo x); let _ ← f a b; pairsL f l
def PairsL (F : V → V → S → R V → Prop) (w : World) (y : R V) (K : S → Prop) : List V → S → Prop | [], s => K s | x :: l, s => UnpackTwo x w s y fun a b s => Behind (F a b s) y fun _ s => PairsL F w y K l s
theorem pairsL_iff {F f w} {y : R V} {k : V → L V} {K : S → Prop} (hF : ∀ a b s r, F a b s r ↔ Gives (f a b) w s r) (h : ∀ s, K s ↔ Gives (k .none) w s y) : ∀ {l s}, PairsL F w y K l s ↔ Gives (pairsL f l >>= k) w s y
  | [], s => (h s).trans pure_bind'
  | x :: l, s => by
    unfold PairsL pairsL; rw [bind_bind]
    exact step_iff (K := fun p s => Behind (F p.1 p.2 s) y fun _ s => PairsL F w y K l s) (fun _ h => unpackTwo_iff fun a b s => h (a, b) s) fun p s => by
      dsimp only; rw [bind_bind]; exact behind_iff (hF _ _ _) fun _ _ => pairsL_iff hF h
def pythonExit (_ : Unit) : L V := do
  let _ ← lift (setP "_global_shutdown" (.bool true))
  let i ← me (cls "_threads_wakeups") "items"; let l ← listL i
  let _ ← pairsL (fun _ x => do let v ← me x "wakeup"; return v) l
  let _ ← pairsL (fun t _ => do let v ← me t "join"; return v) l
  return .none
def PythonExitAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := PutP "_global_shutdown" (.bool true) s fun s => MethK (.meth (cs "_threads_wakeups")) "items" [] [] w s y fun i s => ListOf i w s y fun l s =>
  PairsL (fun _ x s r => MethK x "wakeup" [] [] w s r fun v s => r = (.ok v, s)) w y (PairsL (fun t _ s r => MethK t "join" [] [] w s r fun v s => r = (.ok v, s)) w y (fun s => y = (.ok .none, s)) l) l s
theorem pythonExit_iff {a w s y} : PythonExitAt a w s y ↔ Gives (pythonExit a) w s y := by
  unfold PythonExitAt pythonExit; cp; exact pairsL_iff (fun _ _ _ _ => by cp) fun _ => pairsL_iff (k := fun _ => pure V.none) (fun _ _ _ _ => by cp) fun _ => gives_pure

/-! ### The text of a traceback (:130-149) -/
/-- `_RemoteTraceback.__init__(self, tb)`; a is self and tb. -/
def remoteInit (a : V × V) : L V := do let _ ← sets a.1 "tb" a.2; return .none
def RemoteInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "tb" a.2 w s y fun s => y = (.ok .none, s)
theorem remoteInit_iff {a w s y} : RemoteInitAt a w s y ↔ Gives (remoteInit a) w s y := by unfold RemoteInitAt remoteInit; cp
def remoteStr (o : V) : L V := do let v ← rd o "tb"; return v
def RemoteStrAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "tb" w s y fun v s => y = (.ok v, s)
theorem remoteStr_iff {o w s y} : RemoteStrAt o w s y ↔ Gives (remoteStr o) w s y := by unfold RemoteStrAt remoteStr; cp
/-- a is self, exc and tb. -/
def withTbInit (a : V × V × V) : L V := do
  let t ← fn "type" [a.2.1]; let l ← fn "format_exception" [t, a.2.1, a.2.2]; let x ← lift (joinV l)
  let _ ← sets a.1 "exc" a.2.1; let e ← rd a.1 "exc"; let _ ← sets e "__traceback__" .none
  let _ ← sets a.1 "tb" (.str (cs "\n\"\"\"\n" ++ (x ++ cs "\"\"\""))); return .none
def WithTbInitAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [a.2.1] s) y fun t s => On (w.ask "format_exception" [t, a.2.1, a.2.2] s) y fun l s => JoinAt l w s y fun x s =>
  Put a.1 "exc" a.2.1 w s y fun s => ReadP a.1 "exc" w s y fun e s => Put e "__traceback__" .none w s y fun s => Put a.1 "tb" (.str (cs "\n\"\"\"\n" ++ (x ++ cs "\"\"\""))) w s y fun s => y = (.ok .none, s)
theorem withTbInit_iff {a w s y} : WithTbInitAt a w s y ↔ Gives (withTbInit a) w s y := by unfold WithTbInitAt withTbInit; cp
def withTbReduce (o : V) : L V := do let e ← rd o "exc"; let t ← rd o "tb"; return V.list [cls "_rebuild_exc", V.list [e, t]]
def WithTbReduceAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "exc" w s y fun e s => ReadP o "tb" w s y fun t s => y = (.ok (V.list [.meth (cs "_rebuild_exc"), V.list [e, t]]), s)
theorem withTbReduce_iff {o w s y} : WithTbReduceAt o w s y ↔ Gives (withTbReduce o) w s y := by unfold WithTbReduceAt withTbReduce; cp
/-- a is exc and tb. -/
def rebuildExc (a : V × V) : L V := do let r ← fn "_RemoteTraceback" [a.2]; let _ ← sets a.1 "__cause__" r; return a.1
def RebuildExcAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_RemoteTraceback" [a.2] s) y fun r s => Put a.1 "__cause__" r w s y fun s => y = (.ok a.1, s)
theorem rebuildExc_iff {a w s y} : RebuildExcAt a w s y ↔ Gives (rebuildExc a) w s y := by unfold RebuildExcAt rebuildExc; cp

/-! ### The items (:151-170) and _SafeQueue (:173-192) -/
/-- a is self, future, fn, args and kwargs. -/
def workInit (a : V × V × V × V × V) : L V := do let _ ← sets a.1 "future" a.2.1; let _ ← sets a.1 "fn" a.2.2.1; let _ ← sets a.1 "args" a.2.2.2.1; let _ ← sets a.1 "kwargs" a.2.2.2.2; return .none
def WorkInitAt (a : V × V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "future" a.2.1 w s y fun s => Put a.1 "fn" a.2.2.1 w s y fun s => Put a.1 "args" a.2.2.2.1 w s y fun s => Put a.1 "kwargs" a.2.2.2.2 w s y fun s => y = (.ok .none, s)
theorem workInit_iff {a w s y} : WorkInitAt a w s y ↔ Gives (workInit a) w s y := by unfold WorkInitAt workInit; cp
structure ResultArgs where
  self : V
  workId : V
  exception : Option V := none
  result : Option V := none
  exitPid : Option V := none
def resultInit (a : ResultArgs) : L V := do let _ ← sets a.self "work_id" a.workId; let _ ← sets a.self "exception" (dflt a.exception .none); let _ ← sets a.self "result" (dflt a.result .none); let _ ← sets a.self "exit_pid" (dflt a.exitPid .none); return .none
def ResultInitAt (a : ResultArgs) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.exception .none e → ∀ r, Arg a.result .none r → ∀ p, Arg a.exitPid .none p →
  Put a.self "work_id" a.workId w s y fun s => Put a.self "exception" e w s y fun s => Put a.self "result" r w s y fun s => Put a.self "exit_pid" p w s y fun s => y = (.ok .none, s)
theorem resultInit_iff {a w s y} : ResultInitAt a w s y ↔ Gives (resultInit a) w s y := by unfold ResultInitAt resultInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cp
/-- a is self, work_id, fn, args and kwargs. -/
def callInit (a : V × V × V × V × V) : L V := do let _ ← sets a.1 "work_id" a.2.1; let _ ← sets a.1 "fn" a.2.2.1; let _ ← sets a.1 "args" a.2.2.2.1; let _ ← sets a.1 "kwargs" a.2.2.2.2; return .none
def CallInitAt (a : V × V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "work_id" a.2.1 w s y fun s => Put a.1 "fn" a.2.2.1 w s y fun s => Put a.1 "args" a.2.2.2.1 w s y fun s => Put a.1 "kwargs" a.2.2.2.2 w s y fun s => y = (.ok .none, s)
theorem callInit_iff {a w s y} : CallInitAt a w s y ↔ Gives (callInit a) w s y := by unfold CallInitAt callInit; cp
structure SafeArgs where
  self : V
  maxSize : Option V := none
  ctx : V
  pending : V
  wakeup : V
def safeInit (a : SafeArgs) : L V := do
  let _ ← sets a.self "pending_work_items" a.pending; let _ ← sets a.self "thread_wakeup" a.wakeup
  let _ ← fn "super().__init__" [dflt a.maxSize (.int 0)] [(cs "ctx", a.ctx)]; return .none
def SafeInitAt (a : SafeArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.maxSize (.int 0) m → Put a.self "pending_work_items" a.pending w s y fun s => Put a.self "thread_wakeup" a.wakeup w s y fun s =>
  On (w.ask "super().__init__" [m] s [(cs "ctx", a.ctx)]) y fun _ s => y = (.ok .none, s)
theorem safeInit_iff {a w s y} : SafeInitAt a w s y ↔ Gives (safeInit a) w s y := by unfold SafeInitAt safeInit; rw [one_iff fun _ => arg_iff]; cp
/-- a is self, e and obj. -/
def safeError (a : V × V × V) : L V := do
  if (← is (← fn "isinstance" [a.2.2, cls "_CallItem"])) = true then do
    let t ← fn "type" [a.2.1]; let b ← rd a.2.1 "__traceback__"; let l ← fn "format_exception" [t, a.2.1, b]; let x ← lift (joinV l)
    let r ← fn "_RemoteTraceback" [.str (cs "\n\"\"\"\n" ++ (x ++ cs "\"\"\""))]; let _ ← sets a.2.1 "__cause__" r
    let p ← rd (← rd a.1 "pending_work_items") "pop"; let i ← rd a.2.2 "work_id"; let k ← app p [i, .none]
    let _ ← me (← rd a.1 "thread_wakeup") "wakeup"
    if k = .none then return .none else do let _ ← me (← rd k "future") "set_exception" [a.2.1]; return .none
  else do let _ ← fn "super()._on_queue_feeder_error" [a.2.1, a.2.2]; return .none
def SafeErrorAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [a.2.2, .meth (cs "_CallItem")] s) y fun c s => Truth c w s y fun c s =>
  (c = true → On (w.ask "type" [a.2.1] s) y fun t s => ReadP a.2.1 "__traceback__" w s y fun b s => On (w.ask "format_exception" [t, a.2.1, b] s) y fun l s => JoinAt l w s y fun x s =>
    On (w.ask "_RemoteTraceback" [.str (cs "\n\"\"\"\n" ++ (x ++ cs "\"\"\""))] s) y fun r s => Put a.2.1 "__cause__" r w s y fun s => ReadP a.1 "pending_work_items" w s y fun d s => ReadP d "pop" w s y fun p s => ReadP a.2.2 "work_id" w s y fun i s =>
    Called p [i, .none] [] w s y fun k s => ReadP a.1 "thread_wakeup" w s y fun u s => MethK u "wakeup" [] [] w s y fun _ s =>
      (k = .none → y = (.ok .none, s)) ∧ (¬k = .none → ReadP k "future" w s y fun f s => MethK f "set_exception" [a.2.1] [] w s y fun _ s => y = (.ok .none, s))) ∧
  (¬c = true → On (w.ask "super()._on_queue_feeder_error" [a.2.1, a.2.2] s) y fun _ s => y = (.ok .none, s))
theorem safeError_iff {a w s y} : SafeErrorAt a w s y ↔ Gives (safeError a) w s y := by unfold SafeErrorAt safeError; cp

/-! ### The worker process (:195-270) and its start (:273-284) -/
/-- `[fn(*args) for args in chunk]`; a is fn and chunk. -/
def processChunk (a : V × V) : L V := do
  let l ← forL a.2 [] fun l x => do let x ← lift (argsM x); let v ← app a.1 x; return l ++ [v]
  let v ← lift (newM 0 (V.list l)); return v
def ProcessChunkAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := For a.2 [] (fun l x s r => ArgsAt x w s r fun x s => Called a.1 x [] w s r fun v s => r = (.ok (l ++ [v]), s)) w s y fun l s => y = (.ok (newV s 0 (V.list l)), s)
theorem newL_iff {k v w s} {y : R V} : y = (.ok (newV s k v), s) ↔ Gives (lift (newM k v) >>= fun v => (pure v : L V)) w s y := by
  rw [gives_bind]; exact ⟨fun h => ⟨_, gives_lift.1 rfl, gives_pure.1 h⟩, fun ⟨r, g, h⟩ => by rw [← gives_lift] at g; subst g; exact gives_pure.2 h⟩
theorem processChunk_iff {a w s y} : ProcessChunkAt a w s y ↔ Gives (processChunk a) w s y := by unfold ProcessChunkAt processChunk; cp; exact newL_iff
/-- `e.__traceback__` of an exception that has just been caught -/
def tbOf (e : X) : V := V.list [cls "exc.__traceback__", excObj e]
structure SendArgs where
  queue : V
  workId : V
  result : Option V := none
  exception : Option V := none
  exitPid : Option V := none
def sendBack (a : SendArgs) : L V := do
  match ← tryL (do
      let p ← rd a.queue "put"; let i ← fn "_ResultItem" [a.workId] [(cs "result", dflt a.result .none), (cs "exception", dflt a.exception .none), (cs "exit_pid", dflt a.exitPid .none)]
      let v ← app p [i]; return v) ["BaseException"] with
  | .inr _ => return .none
  | .inl e => do
    let x ← fn "_ExceptionWithTraceback" [excObj e, tbOf e] (handling e)
    let p ← rd a.queue "put"; let i ← fn "_ResultItem" [a.workId] ([(cs "exception", x), (cs "exit_pid", dflt a.exitPid .none)] ++ handling e)
    let _ ← app p [i] (handling e); return .none
def SendBackAt (a : SendArgs) (w : World) (s : S) (y : R V) : Prop := ∀ r, Arg a.result .none r → ∀ x, Arg a.exception .none x → ∀ p, Arg a.exitPid .none p →
  Caught (fun z : R V => ReadP a.queue "put" w s z fun q s => On (w.ask "_ResultItem" [a.workId] s [(cs "result", r), (cs "exception", x), (cs "exit_pid", p)]) z fun i s => Called q [i] [] w s z fun v s => z = (.ok v, s)) ["BaseException"] y
    (fun e s => On (w.ask "_ExceptionWithTraceback" [excObj e, V.list [.meth (cs "exc.__traceback__"), excObj e]] s [(cs "sys.exception()", excObj e)]) y fun x s => ReadP a.queue "put" w s y fun q s =>
      On (w.ask "_ResultItem" [a.workId] s [(cs "exception", x), (cs "exit_pid", p), (cs "sys.exception()", excObj e)]) y fun i s => Called q [i] [(cs "sys.exception()", excObj e)] w s y fun _ s => y = (.ok .none, s)) fun _ s => y = (.ok .none, s)
theorem sendBack_iff {a w s y} : SendBackAt a w s y ↔ Gives (sendBack a) w s y := by unfold SendBackAt sendBack; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cp
structure WorkerArgs where
  calls : V
  results : V
  initializer : V
  initargs : V
  maxTasks : Option V := none
/-- One turn of `while True:`; p is num_tasks and exit_pid. -/
def workerTurn (a : WorkerArgs) (p : Int × V) : L ((Int × V) ⊕ V) := do
  let c ← me a.calls "get" [] [(cs "block", .bool true)]
  if c = .none then do let q ← rd a.results "put"; let i ← fn "os.getpid"; let _ ← app q [i]; return .inr .none else do
    let p ← (do if dflt a.maxTasks .none = .none then return p else do if (← lift (reached (p.1 + 1) (dflt a.maxTasks .none))) = true then do let i ← fn "os.getpid"; return (p.1 + 1, i) else return (p.1 + 1, p.2) : L (Int × V))
    let done : L ((Int × V) ⊕ V) := if p.2 = .none then return .inl p else return .inr .none
    match ← tryL (do let f ← rd c "fn"; let x ← rd c "args"; let k ← rd c "kwargs"; let v ← lift (starCall f x k); return v) ["BaseException"] with
    | .inl e => do
      let x ← fn "_ExceptionWithTraceback" [excObj e, tbOf e] (handling e); let i ← rd c "work_id"
      let _ ← fn "_sendback_result" [a.results, i] ([(cs "exception", x), (cs "exit_pid", p.2)] ++ handling e); done
    | .inr r => do let i ← rd c "work_id"; let _ ← fn "_sendback_result" [a.results, i] [(cs "result", r), (cs "exit_pid", p.2)]; done
def WorkerTurn (a : WorkerArgs) (m : V) (w : World) (p : Int × V) (s : S) (y : R ((Int × V) ⊕ V)) : Prop := MethK a.calls "get" [] [(cs "block", .bool true)] w s y fun c s =>
  (c = .none → ReadP a.results "put" w s y fun q s => On (w.ask "os.getpid" [] s) y fun i s => Called q [i] [] w s y fun _ s => y = (.ok (.inr .none), s)) ∧
  (¬c = .none →
    let Run : Int × V → S → Prop := fun p s => Caught (fun r : R V => ReadP c "fn" w s r fun f s => ReadP c "args" w s r fun x s => ReadP c "kwargs" w s r fun k s => StarCall f x k w s r fun v s => r = (.ok v, s)) ["BaseException"] y
      (fun e s => On (w.ask "_ExceptionWithTraceback" [excObj e, V.list [.meth (cs "exc.__traceback__"), excObj e]] s [(cs "sys.exception()", excObj e)]) y fun x s => ReadP c "work_id" w s y fun i s =>
        On (w.ask "_sendback_result" [a.results, i] s [(cs "exception", x), (cs "exit_pid", p.2), (cs "sys.exception()", excObj e)]) y fun _ s => (p.2 = .none → y = (.ok (.inl p), s)) ∧ (¬p.2 = .none → y = (.ok (.inr .none), s)))
      fun r s => ReadP c "work_id" w s y fun i s => On (w.ask "_sendback_result" [a.results, i] s [(cs "result", r), (cs "exit_pid", p.2)]) y fun _ s => (p.2 = .none → y = (.ok (.inl p), s)) ∧ (¬p.2 = .none → y = (.ok (.inr .none), s))
    (m = .none → Run p s) ∧ (¬m = .none → Reached (p.1 + 1) m w s y fun b s => (b = true → On (w.ask "os.getpid" [] s) y fun i s => Run (p.1 + 1, i) s) ∧ (¬b = true → Run (p.1 + 1, p.2) s)))
theorem workerTurn_iff {a w} (p s y) : WorkerTurn a (dflt a.maxTasks .none) w p s y ↔ Gives (workerTurn a p) w s y := by
  unfold WorkerTurn workerTurn; refine step_iff (fun _ h => methK_iff' h) fun c s => gives_if (by cp) ?_
  dsimp only; rw [gives_ite]; refine gives_if ?_ ?_
  · refine Iff.trans ?_ pure_bind'; cp
  · rw [bind_bind]; simp only [reached, Reached]; refine step_iff (fun _ h => right_iff h) fun b s => ?_
    rw [gives_ite]; refine gives_if ?_ ?_
    · rw [bind_bind]; refine step_iff (fun _ h => on_iff h) fun i s => Iff.trans ?_ pure_bind'; cp
    · refine Iff.trans ?_ pure_bind'; cp
def processWorker (a : WorkerArgs) : L V := do
  if a.initializer = .none then loop (workerTurn a) (0, .none) else do
    match ← tryL (do let x ← lift (argsM a.initargs); let v ← app a.initializer x; return v) ["BaseException"] with
    | .inl e => do let _ ← fn "_base.LOGGER.critical" [.str (cs "Exception in initializer:")] ((cs "exc_info", .bool true) :: handling e); return .none
    | .inr _ => loop (workerTurn a) (0, .none)
def ProcessWorkerAt (a : WorkerArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.maxTasks .none m → (a.initializer = .none → Runs (WorkerTurn a m w) (0, .none) s y) ∧
  (¬a.initializer = .none → Caught (fun r : R V => ArgsAt a.initargs w s r fun x s => Called a.initializer x [] w s r fun v s => r = (.ok v, s)) ["BaseException"] y
    (fun e s => On (w.ask "_base.LOGGER.critical" [.str (cs "Exception in initializer:")] s [(cs "exc_info", .bool true), (cs "sys.exception()", excObj e)]) y fun _ s => y = (.ok .none, s)) fun _ s => Runs (WorkerTurn a m w) (0, .none) s y)
theorem processWorker_iff {a w s y} : ProcessWorkerAt a w s y ↔ Gives (processWorker a) w s y := by
  unfold ProcessWorkerAt processWorker; rw [one_iff fun _ => arg_iff]; cp <;> exact gives_loop workerTurn_iff
structure SpawnArgs where
  context : V
  calls : V
  results : V
  initializer : V
  initargs : V
  maxTasks : V
  processes : V
def spawnWorker (a : SpawnArgs) : L V := do
  let p ← me a.context "Process" [] [(cs "target", cls "_process_worker"), (cs "args", V.list [a.calls, a.results, a.initializer, a.initargs, a.maxTasks])]
  let _ ← me p "start"; let i ← rd p "pid"; let _ ← lift (itemSet a.processes i p); return .none
def SpawnWorkerAt (a : SpawnArgs) (w : World) (s : S) (y : R V) : Prop := MethK a.context "Process" [] [(cs "target", .meth (cs "_process_worker")), (cs "args", V.list [a.calls, a.results, a.initializer, a.initargs, a.maxTasks])] w s y fun p s =>
  MethK p "start" [] [] w s y fun _ s => ReadP p "pid" w s y fun i s => ItemSet a.processes i p w s y fun s => y = (.ok .none, s)
theorem spawnWorker_iff {a w s y} : SpawnWorkerAt a w s y ↔ Gives (spawnWorker a) w s y := by unfold SpawnWorkerAt spawnWorker; cp
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp
