import PyLean.TextLibs.Cp.Worker

/-! Lib/concurrent/futures/process.py, CPython 3.15.2: _ExecutorManagerThread (:287-681), with its laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### Parts -/
/-- `x in v`: in a list or tuple the members are gone through; one that is x itself is found, another is compared, the member on the left. Another container is asked. -/
def amongM (x : V) : List V → M Bool | [] => return false | m :: l => if m = x then return true else do if (← truthM (← eqM m x)) = true then return true else amongM x l
def AmongL {β : Type} (x : V) (w : World) (y : R β) (K : Bool → S → Prop) : List V → S → Prop
  | [], s => K false s
  | m :: l, s => (m = x → K true s) ∧ (¬m = x → Compared m x w s y fun e s => Truth e w s y fun e s => (e = true → K true s) ∧ (¬e = true → AmongL x w y K l s))
theorem amongL_iff {β : Type} {x w} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : ∀ {l s}, AmongL x w y K l s ↔ y = Then (amongM x l w s) k
  | [], _ => h _ _
  | m :: l, s => by
    unfold AmongL amongM; simp only [ite_run, bind_run, then_ite, then_then, pure_run, then_ok]
    exact if_iff (h _ _) (compared_iff' fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (amongL_iff h))
def isIn (x v : V) : M Bool := match kdOf v with | .tup l | .lst l => amongM x l | _ => inM x v
def IsIn {β : Type} (x v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ l, kdOf v = .tup l ∨ kdOf v = .lst l → AmongL x w y K l s) ∧ ((¬∃ l, kdOf v = .tup l ∨ kdOf v = .lst l) → InAt x v w s y K)
theorem isIn_iff {β : Type} {x v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsIn x v w s y K ↔ y = Then (isIn x v w s) k := by
  unfold IsIn isIn; cases kdOf v
  case tup l => exact Iff.trans ⟨fun g => g.1 l (.inl rfl), fun g => ⟨fun _ e => (by rcases e with e | e <;> cases e; exact g), fun n => absurd ⟨l, .inl rfl⟩ n⟩⟩ (amongL_iff h)
  case lst l => exact Iff.trans ⟨fun g => g.1 l (.inr rfl), fun g => ⟨fun _ e => (by rcases e with e | e <;> cases e; exact g), fun n => absurd ⟨l, .inr rfl⟩ n⟩⟩ (amongL_iff h)
  all_goals exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun _ e => (by rcases e with e | e <;> cases e), fun _ => g⟩⟩ (in_iff h)
/-- `[p.n for p in l]` over a list of the function's own -/
def eachRd (n : String) : List V → M (List V) | [] => return [] | p :: l => do let v ← readP p n; let r ← eachRd n l; return v :: r
def EachRd {β : Type} (n : String) (w : World) (y : R β) : List V → S → (List V → S → Prop) → Prop | [], s, K => K [] s | p :: l, s, K => ReadP p n w s y fun v s => EachRd n w y l s fun r s => K (v :: r) s
theorem eachRd_iff {β : Type} {n w} {y : R β} : ∀ {l s K} {k : List V → S → R β}, (∀ v s, K v s ↔ y = k v s) → (EachRd n w y l s K ↔ y = Then (eachRd n l w s) k)
  | [], _, _, _, h => h _ _
  | p :: l, _, _, _, h => by unfold EachRd eachRd; simp only [bind_run, then_then, pure_run, then_ok]; exact readP_iff fun _ _ => eachRd_iff fun _ _ => h _ _

/-! ### __init__ (:299-352) -/
/-- The function weakref_cb with its two default values -/
def callbackV (wake debug : V) : V := V.list [.meth (cs "weakref_cb"), wake, debug]
def managerInit (a : V × V) : L V := do
  let v ← rd a.2 "_executor_manager_thread_wakeup"; let _ ← sets a.1 "thread_wakeup" v
  let v ← rd a.2 "_shutdown_lock"; let _ ← sets a.1 "shutdown_lock" v
  let u ← rd a.1 "thread_wakeup"
  let v ← fn "weakref.ref" [a.2, callbackV u (cls "mp.util.debug")]; let _ ← sets a.1 "executor_reference" v
  let v ← rd a.2 "_processes"; let _ ← sets a.1 "processes" v
  let v ← rd a.2 "_call_queue"; let _ ← sets a.1 "call_queue" v
  let v ← rd a.2 "_result_queue"; let _ ← sets a.1 "result_queue" v
  let v ← rd a.2 "_work_ids"; let _ ← sets a.1 "work_ids_queue" v
  let v ← rd a.2 "_max_tasks_per_child"; let _ ← sets a.1 "max_tasks_per_child" v
  let v ← rd a.2 "_max_workers"; let _ ← sets a.1 "max_workers" v
  let v ← rd a.2 "_pending_work_items"; let _ ← sets a.1 "pending_work_items" v
  let _ ← fn "super().__init__"; return .none
/-- a is self and executor. -/
def ManagerInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop :=
  ReadP a.2 "_executor_manager_thread_wakeup" w s y fun v s => Put a.1 "thread_wakeup" v w s y fun s =>
  ReadP a.2 "_shutdown_lock" w s y fun v s => Put a.1 "shutdown_lock" v w s y fun s =>
  ReadP a.1 "thread_wakeup" w s y fun u s =>
  On (w.ask "weakref.ref" [a.2, V.list [.meth (cs "weakref_cb"), u, .meth (cs "mp.util.debug")]] s) y fun v s => Put a.1 "executor_reference" v w s y fun s =>
  ReadP a.2 "_processes" w s y fun v s => Put a.1 "processes" v w s y fun s =>
  ReadP a.2 "_call_queue" w s y fun v s => Put a.1 "call_queue" v w s y fun s =>
  ReadP a.2 "_result_queue" w s y fun v s => Put a.1 "result_queue" v w s y fun s =>
  ReadP a.2 "_work_ids" w s y fun v s => Put a.1 "work_ids_queue" v w s y fun s =>
  ReadP a.2 "_max_tasks_per_child" w s y fun v s => Put a.1 "max_tasks_per_child" v w s y fun s =>
  ReadP a.2 "_max_workers" w s y fun v s => Put a.1 "max_workers" v w s y fun s =>
  ReadP a.2 "_pending_work_items" w s y fun v s => Put a.1 "pending_work_items" v w s y fun s =>
  On (w.ask "super().__init__" [] s) y fun _ s => y = (.ok .none, s)
theorem managerInit_iff {a w s y} : ManagerInitAt a w s y ↔ Gives (managerInit a) w s y := by unfold ManagerInitAt managerInit callbackV; cp
/-- A call of the function that __init__ makes: its two default values, and which of them the caller gives -/
structure CbArgs where
  wake : V
  debug : V
  ref : V
  threadWakeup : Option V := none
  mpUtilDebug : Option V := none
def weakrefCb (a : CbArgs) : L V := do
  let _ ← app (dflt a.mpUtilDebug a.debug) [.str (cs "Executor collected: triggering callback for QueueManager wakeup")]
  let _ ← me (dflt a.threadWakeup a.wake) "wakeup"; return .none
def WeakrefCbAt (a : CbArgs) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.threadWakeup a.wake t → ∀ d, Arg a.mpUtilDebug a.debug d →
  Called d [.str (cs "Executor collected: triggering callback for QueueManager wakeup")] [] w s y fun _ s => MethK t "wakeup" [] [] w s y fun _ s => y = (.ok .none, s)
theorem weakrefCb_iff {a w s y} : WeakrefCbAt a w s y ↔ Gives (weakrefCb a) w s y := by unfold WeakrefCbAt weakrefCb; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cp

/-! ### run (:354-406) -/
/-- What a turn does when the executor may be shutting down; `.inr` is the end of the thread. -/
def runTail (o : V) : L (Unit ⊕ V) := do
  if (← is (← me o "is_shutting_down")) = true then do
    let _ ← me o "flag_executor_shutting_down"; let _ ← me o "add_call_item_to_queue"
    if (← is (← rd o "pending_work_items")) = true then return .inl () else do let _ ← me o "join_executor_internals"; return .inr .none
  else return .inl ()
def RunTail (o : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := MethK o "is_shutting_down" [] [] w s y fun b s => Truth b w s y fun b s =>
  (b = true → MethK o "flag_executor_shutting_down" [] [] w s y fun _ s => MethK o "add_call_item_to_queue" [] [] w s y fun _ s => ReadP o "pending_work_items" w s y fun p s => Truth p w s y fun p s =>
    (p = true → y = (.ok (.inl ()), s)) ∧ (¬p = true → MethK o "join_executor_internals" [] [] w s y fun _ s => y = (.ok (.inr .none), s))) ∧ (¬b = true → y = (.ok (.inl ()), s))
theorem runTail_iff {o w s y} : RunTail o w s y ↔ Gives (runTail o) w s y := by unfold RunTail runTail; cp
/-- What a turn does with an item r that is not None -/
def runItem (o r : V) : L (Unit ⊕ V) := do
  let _ ← me o "process_result_item" [r]
  if (← rd r "exit_pid") = .none then do
    let e ← me o "executor_reference"
    if (← is e) = true then do let _ ← me (← rd e "_idle_worker_semaphore") "release"; runTail o else runTail o
  else do
    let q ← rd (← rd o "processes") "pop"; let i ← rd r "exit_pid"; let p ← app q [i]; let _ ← me p "join"
    let b ← withL (← rd o "shutdown_lock") (do let v ← me o "_replace_dead_worker"; return v)
    if b = .none then runTail o else do let f ← rd o "terminate_broken"; let a ← lift (argsM b); let _ ← app f a; return .inr .none
def RunItem (o r : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := MethK o "process_result_item" [r] [] w s y fun _ s => ReadP r "exit_pid" w s y fun i s =>
  (i = .none → MethK o "executor_reference" [] [] w s y fun e s => Truth e w s y fun b s => (b = true → ReadP e "_idle_worker_semaphore" w s y fun m s => MethK m "release" [] [] w s y fun _ s => RunTail o w s y) ∧ (¬b = true → RunTail o w s y)) ∧
  (¬i = .none → ReadP o "processes" w s y fun d s => ReadP d "pop" w s y fun q s => ReadP r "exit_pid" w s y fun i s => Called q [i] [] w s y fun p s => MethK p "join" [] [] w s y fun _ s => ReadP o "shutdown_lock" w s y fun l s =>
    WithL l (fun s (z : R V) => MethK o "_replace_dead_worker" [] [] w s z fun v s => z = (.ok v, s)) w s y fun b s => (b = .none → RunTail o w s y) ∧
      (¬b = .none → ReadP o "terminate_broken" w s y fun f s => ArgsAt b w s y fun a s => Called f a [] w s y fun _ s => y = (.ok (.inr .none), s)))
theorem runItem_iff {o r w s y} : RunItem o r w s y ↔ Gives (runItem o r) w s y := by unfold RunItem runItem; cp <;> exact runTail_iff
/-- One turn of `while True:` -/
def runTurn (o : V) (_ : Unit) : L (Unit ⊕ V) := do
  match ← tryL (do let v ← me o "add_call_item_to_queue"; return v) ["BaseException"] with
  | .inl e => do let c ← fn "format_exception" [excObj e] (handling e); let _ ← me o "terminate_broken" [c] (handling e); return .inr .none
  | .inr _ => do
    match ← lift (unpackZ 3 (← me o "wait_result_broken_or_wakeup")) with
    | [r, b, c] => do
      if (← is b) = true then do let _ ← me o "terminate_broken" [c]; return .inr .none else do if r = .none then runTail o else runItem o r
    | _ => fail badShape
def RunTurn (o : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := Caught (fun r : R V => MethK o "add_call_item_to_queue" [] [] w s r fun v s => r = (.ok v, s)) ["BaseException"] y
  (fun e s => On (w.ask "format_exception" [excObj e] s [(cs "sys.exception()", excObj e)]) y fun c s => MethK o "terminate_broken" [c] [(cs "sys.exception()", excObj e)] w s y fun _ s => y = (.ok (.inr .none), s))
  fun _ s => MethK o "wait_result_broken_or_wakeup" [] [] w s y fun v s => UnpackZ 3 v w s y fun l s =>
    (∀ r b c, l = [r, b, c] → Truth b w s y fun b s => (b = true → MethK o "terminate_broken" [c] [] w s y fun _ s => y = (.ok (.inr .none), s)) ∧ (¬b = true → (r = .none → RunTail o w s y) ∧ (¬r = .none → RunItem o r w s y))) ∧
    ((¬∃ r b c, l = [r, b, c]) → y = (.error badShape, s))
theorem runTurn_iff {o w} (a s y) : RunTurn o w a s y ↔ Gives (runTurn o a) w s y := by
  unfold RunTurn runTurn; cp; rename_i l _
  match l with
  | [r, b, c] => refine Iff.trans ⟨fun g => g.1 r b c rfl, fun g => ⟨fun _ _ _ e => (by cases e; exact g), fun n => absurd ⟨r, b, c, rfl⟩ n⟩⟩ ?_; cp <;> first | exact runTail_iff | exact runItem_iff
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => refine Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun _ _ _ e => (by cases e), fun _ => g⟩⟩ ?_; cp
def managerRun (o : V) : L V := loop (runTurn o) ()
def ManagerRunAt (o : V) (w : World) (s : S) (y : R V) : Prop := Runs (RunTurn o w) () s y
theorem managerRun_iff {o w s y} : ManagerRunAt o w s y ↔ Gives (managerRun o) w s y := gives_loop runTurn_iff

/-! ### _replace_dead_worker (:408-471) -/
def collectedT : String := "The ProcessPoolExecutor was garbage collected with work pending after its last worker process exited upon reaching max_tasks_per_child; the pending work can never be run."
def forcedT : String := "A worker process exited while the pool was being forcefully shut down; work that was still enqueued will not be run."
def notStartedT : String := "A replacement worker process could not be started, leaving the pool without workers to run the remaining work."
/-- The end, with cause c and message m -/
def replaceEnd (o c m : V) : L V := do
  if (← is (← rd o "processes")) = true then return .none else do
    if (← is (← rd o "pending_work_items")) = true then return V.list [c, m] else if c = .none then return .none else return V.list [c, m]
def ReplaceEnd (o c m : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "processes" w s y fun p s => Truth p w s y fun p s => (p = true → y = (.ok .none, s)) ∧
  (¬p = true → ReadP o "pending_work_items" w s y fun q s => Truth q w s y fun q s => (q = true → y = (.ok (V.list [c, m]), s)) ∧ (¬q = true → (c = .none → y = (.ok .none, s)) ∧ (¬c = .none → y = (.ok (V.list [c, m]), s))))
theorem replaceEnd_iff {o c m w s y} : ReplaceEnd o c m w s y ↔ Gives (replaceEnd o c m) w s y := by unfold ReplaceEnd replaceEnd; cp
/-- A worker is started when there is room; e is the executor. -/
def replaceStart (o e : V) : L V := do
  let n ← lift (lenZ (← rd o "processes")); let m ← rd o "max_workers"
  if (← lift (below n m)) = true then do
    match ← tryL (do
        let a ← rd e "_mp_context"; let b ← rd o "call_queue"; let c ← rd o "result_queue"; let d ← rd e "_initializer"; let f ← rd e "_initargs"; let g ← rd o "max_tasks_per_child"; let h ← rd o "processes"
        let v ← fn "_spawn_worker" [a, b, c, d, f, g, h]; return v) ["Exception"] with
    | .inl x => do let c ← fn "format_exception" [excObj x] (handling x); replaceEnd o c (st notStartedT)
    | .inr _ => replaceEnd o .none .none
  else replaceEnd o .none .none
def ReplaceStart (o e : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "processes" w s y fun p s => LenZ p w s y fun n s => ReadP o "max_workers" w s y fun m s => Below n m w s y fun b s =>
  (b = true → Caught (fun r : R V => ReadP e "_mp_context" w s r fun a s => ReadP o "call_queue" w s r fun b s => ReadP o "result_queue" w s r fun c s => ReadP e "_initializer" w s r fun d s => ReadP e "_initargs" w s r fun f s =>
      ReadP o "max_tasks_per_child" w s r fun g s => ReadP o "processes" w s r fun h s => On (w.ask "_spawn_worker" [a, b, c, d, f, g, h] s) r fun v s => r = (.ok v, s)) ["Exception"] y
    (fun x s => On (w.ask "format_exception" [excObj x] s [(cs "sys.exception()", excObj x)]) y fun c s => ReplaceEnd o c (.str (cs notStartedT)) w s y) fun _ s => ReplaceEnd o .none .none w s y) ∧
  (¬b = true → ReplaceEnd o .none .none w s y)
theorem replaceStart_iff {o e w s y} : ReplaceStart o e w s y ↔ Gives (replaceStart o e) w s y := by unfold ReplaceStart replaceStart; cp <;> exact replaceEnd_iff
def replaceDead (o : V) : L V := do
  if (← is (← me (← rd o "shutdown_lock") "locked")) = true then do
    let e ← me o "executor_reference"
    if e = .none then replaceEnd o .none (st collectedT) else do
      if (← is (← rd e "_force_shutting_down")) = true then replaceEnd o .none (st forcedT) else do
        if (← is (← rd o "pending_work_items")) = true then replaceStart o e else do
          if (← is (← me o "is_shutting_down")) = true then replaceEnd o .none .none else replaceStart o e
  else fail (builtinX "AssertionError" [] [])
def ReplaceDeadAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "shutdown_lock" w s y fun l s => MethK l "locked" [] [] w s y fun b s => Truth b w s y fun b s =>
  (b = true → MethK o "executor_reference" [] [] w s y fun e s => (e = .none → ReplaceEnd o .none (.str (cs collectedT)) w s y) ∧
    (¬e = .none → ReadP e "_force_shutting_down" w s y fun f s => Truth f w s y fun f s => (f = true → ReplaceEnd o .none (.str (cs forcedT)) w s y) ∧
      (¬f = true → ReadP o "pending_work_items" w s y fun p s => Truth p w s y fun p s => (p = true → ReplaceStart o e w s y) ∧
        (¬p = true → MethK o "is_shutting_down" [] [] w s y fun d s => Truth d w s y fun d s => (d = true → ReplaceEnd o .none .none w s y) ∧ (¬d = true → ReplaceStart o e w s y))))) ∧
  (¬b = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem replaceDead_iff {o w s y} : ReplaceDeadAt o w s y ↔ Gives (replaceDead o) w s y := by unfold ReplaceDeadAt replaceDead; cp <;> first | exact replaceEnd_iff | exact replaceStart_iff

/-! ### The queues (:473-547) -/
/-- One turn of `while True:` -/
def addTurn (o : V) (_ : Unit) : L (Unit ⊕ V) := do
  if (← is (← me (← rd o "call_queue") "full")) = true then return .inr .none else do
    match ← tryL (do let v ← me (← rd o "work_ids_queue") "get" [] [(cs "block", .bool false)]; return v) ["Empty"] with
    | .inl _ => return .inr .none
    | .inr i => do
      let x ← lift (itemGet (← rd o "pending_work_items") i)
      if (← is (← me (← rd x "future") "set_running_or_notify_cancel")) = true then do
        let p ← rd (← rd o "call_queue") "put"; let f ← rd x "fn"; let a ← rd x "args"; let k ← rd x "kwargs"; let c ← fn "_CallItem" [i, f, a, k]
        let _ ← app p [c] [(cs "block", .bool true)]; return .inl ()
      else do let _ ← lift (itemDel (← rd o "pending_work_items") i); return .inl ()
def AddTurn (o : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := ReadP o "call_queue" w s y fun q s => MethK q "full" [] [] w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.inr .none), s)) ∧
  (¬b = true → Caught (fun r : R V => ReadP o "work_ids_queue" w s r fun q s => MethK q "get" [] [(cs "block", .bool false)] w s r fun v s => r = (.ok v, s)) ["Empty"] y (fun _ s => y = (.ok (.inr .none), s)) fun i s =>
    ReadP o "pending_work_items" w s y fun d s => ItemGet d i w s y fun x s => ReadP x "future" w s y fun f s => MethK f "set_running_or_notify_cancel" [] [] w s y fun b s => Truth b w s y fun b s =>
      (b = true → ReadP o "call_queue" w s y fun q s => ReadP q "put" w s y fun p s => ReadP x "fn" w s y fun f s => ReadP x "args" w s y fun a s => ReadP x "kwargs" w s y fun k s => On (w.ask "_CallItem" [i, f, a, k] s) y fun c s =>
        Called p [c] [(cs "block", .bool true)] w s y fun _ s => y = (.ok (.inl ()), s)) ∧
      (¬b = true → ReadP o "pending_work_items" w s y fun d s => ItemDel d i w s y fun _ s => y = (.ok (.inl ()), s)))
theorem addTurn_iff {o w} (a s y) : AddTurn o w a s y ↔ Gives (addTurn o a) w s y := by unfold AddTurn addTurn; cp
def addCallItem (o : V) : L V := loop (addTurn o) ()
def AddCallItemAt (o : V) (w : World) (s : S) (y : R V) : Prop := Runs (AddTurn o w) () s y
theorem addCallItem_iff {o w s y} : AddCallItemAt o w s y ↔ Gives (addCallItem o) w s y := gives_loop addTurn_iff
/-- A new list as an argument -/
def newOf (l : List V) : M V := newM 0 (V.list l)
def NewOf {β : Type} (l : List V) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s 0 (V.list l)) s
theorem newOf_iff {β : Type} {l} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewOf l s y K ↔ y = Then (newOf l w s) k := h _ _
/-- `self.thread_wakeup.clear()` and the answer -/
def waitEnd (o r b c : V) : L V := do let _ ← me (← rd o "thread_wakeup") "clear"; return V.list [r, b, c]
def WaitEnd (o r b c : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "thread_wakeup" w s y fun t s => MethK t "clear" [] [] w s y fun _ s => y = (.ok (V.list [r, b, c]), s)
theorem waitEnd_iff {o r b c w s y} : WaitEnd o r b c w s y ↔ Gives (waitEnd o r b c) w s y := by unfold WaitEnd waitEnd; cp
def waitResult (o : V) : L V := do
  let r ← rd (← rd o "result_queue") "_reader"
  if (← is (← rd (← rd o "thread_wakeup") "_closed")) = true then fail (builtinX "AssertionError" [] []) else do
    let u ← rd (← rd o "thread_wakeup") "_reader"
    let l ← listL (← me (← rd o "processes") "values"); let l ← lift (eachRd "sentinel" l)
    let ready ← fn "mp.connection.wait" [← lift (newOf (r :: u :: l))]
    if (← lift (isIn r ready)) = true then do
      match ← tryL (do let v ← me r "recv"; return v) ["BaseException"] with
      | .inl e => do let c ← fn "format_exception" [excObj e] (handling e); waitEnd o .none (.bool true) c
      | .inr v => waitEnd o v (.bool false) .none
    else do if (← lift (isIn u ready)) = true then waitEnd o .none (.bool false) .none else waitEnd o .none (.bool true) .none
def WaitResultAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "result_queue" w s y fun q s => ReadP q "_reader" w s y fun r s => ReadP o "thread_wakeup" w s y fun t s => ReadP t "_closed" w s y fun c s => Truth c w s y fun c s =>
  (c = true → y = (.error (builtinX "AssertionError" [] []), s)) ∧
  (¬c = true → ReadP o "thread_wakeup" w s y fun t s => ReadP t "_reader" w s y fun u s => ReadP o "processes" w s y fun d s => MethK d "values" [] [] w s y fun v s => ListOf v w s y fun l s => EachRd "sentinel" w y l s fun l s =>
    NewOf (r :: u :: l) s y fun l s => On (w.ask "mp.connection.wait" [l] s) y fun ready s => IsIn r ready w s y fun b s =>
      (b = true → Caught (fun z : R V => MethK r "recv" [] [] w s z fun v s => z = (.ok v, s)) ["BaseException"] y (fun e s => On (w.ask "format_exception" [excObj e] s [(cs "sys.exception()", excObj e)]) y fun c s => WaitEnd o .none (.bool true) c w s y)
        fun v s => WaitEnd o v (.bool false) .none w s y) ∧
      (¬b = true → IsIn u ready w s y fun b s => (b = true → WaitEnd o .none (.bool false) .none w s y) ∧ (¬b = true → WaitEnd o .none (.bool true) .none w s y)))
theorem waitResult_iff {o w s y} : WaitResultAt o w s y ↔ Gives (waitResult o) w s y := by
  unfold WaitResultAt waitResult
  repeat' first
    | cp1
    | with_reducible exact waitEnd_iff
    | with_reducible refine step_iff (fun _ h => isIn_iff h) fun _ _ => ?_
    | with_reducible refine step_iff (fun _ h => eachRd_iff h) fun _ _ => ?_
    | with_reducible refine step_iff (fun _ h => newOf_iff h) fun _ _ => ?_
/-- a is self and result_item. -/
def processItem (a : V × V) : L V := do
  let p ← rd (← rd a.1 "pending_work_items") "pop"; let i ← rd a.2 "work_id"; let x ← app p [i, .none]
  if x = .none then return .none else do
    if (← rd a.2 "exception") = .none then do let f ← rd (← rd x "future") "set_result"; let v ← rd a.2 "result"; let _ ← app f [v]; return .none
    else do let f ← rd (← rd x "future") "set_exception"; let v ← rd a.2 "exception"; let _ ← app f [v]; return .none
def ProcessItemAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "pending_work_items" w s y fun d s => ReadP d "pop" w s y fun p s => ReadP a.2 "work_id" w s y fun i s => Called p [i, .none] [] w s y fun x s =>
  (x = .none → y = (.ok .none, s)) ∧ (¬x = .none → ReadP a.2 "exception" w s y fun e s =>
    (e = .none → ReadP x "future" w s y fun f s => ReadP f "set_result" w s y fun f s => ReadP a.2 "result" w s y fun v s => Called f [v] [] w s y fun _ s => y = (.ok .none, s)) ∧
    (¬e = .none → ReadP x "future" w s y fun f s => ReadP f "set_exception" w s y fun f s => ReadP a.2 "exception" w s y fun v s => Called f [v] [] w s y fun _ s => y = (.ok .none, s)))
theorem processItem_iff {a w s y} : ProcessItemAt a w s y ↔ Gives (processItem a) w s y := by unfold ProcessItemAt processItem; cp
def shuttingDown (o : V) : L V := do
  let e ← me o "executor_reference"; let g ← lift (gP "_global_shutdown")
  if (← is g) = true then return g else if e = .none then return .bool true else do let v ← rd e "_shutdown_thread"; return v
def ShuttingDownAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "executor_reference" [] [] w s y fun e s => GPAt "_global_shutdown" s y fun g s => Truth g w s y fun b s => (b = true → y = (.ok g, s)) ∧
  (¬b = true → (e = .none → y = (.ok (.bool true), s)) ∧ (¬e = .none → ReadP e "_shutdown_thread" w s y fun v s => y = (.ok v, s)))
theorem shuttingDown_iff {o w s y} : ShuttingDownAt o w s y ↔ Gives (shuttingDown o) w s y := by unfold ShuttingDownAt shuttingDown; cp

/-! ### _terminate_broken and terminate_broken (:549-616) -/
def brokenT : String := "A child process terminated abruptly, the process pool is not usable anymore"
def defaultT : String := "A process in the process pool was terminated abruptly while the future was running or pending."
/-- `v != 0`, a float too -/
def notZero (v : V) : M Bool := if (fltOf v).isSome = true then return v.truth else do truthM (← Ut.neM v (.int 0))
def NotZero {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ((fltOf v).isSome = true → K v.truth s) ∧ (¬(fltOf v).isSome = true → NotSame v (.int 0) w s y fun b s => Truth b w s y K)
theorem notZero_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : NotZero v w s y K ↔ y = Then (notZero v w s) k := by
  unfold NotZero notZero; simp only [ite_run, bind_run, then_ite, then_then, pure_run, then_ok]; exact if_iff (h _ _) (notSame_iff fun _ _ => truth_iff h)
/-- The lines for the processes that have ended with another code than 0 -/
def exitLines (o : V) : L (List T) := do
  let v ← me (← rd o "processes") "values"
  let l ← forL v [] fun (l : List T) p => do
    if (← rd p "exitcode") = .none then return l else do
      if (← lift (notZero (← rd p "exitcode"))) = true then do
        let i ← lift (fmtA (← rd p "pid")); let c ← lift (fmtA (← rd p "exitcode"))
        return l ++ [cs "Process " ++ (i ++ (cs " terminated abruptly with exit code " ++ c))]
      else return l
  return l
def ExitLines (o : V) (w : World) (s : S) (y : R (List T)) : Prop := ReadP o "processes" w s y fun d s => MethK d "values" [] [] w s y fun v s => For v [] (fun (l : List T) p s r => ReadP p "exitcode" w s r fun c s => (c = .none → r = (.ok l, s)) ∧
  (¬c = .none → ReadP p "exitcode" w s r fun c s => NotZero c w s r fun b s =>
    (b = true → ReadP p "pid" w s r fun i s => FmtA i w s r fun i s => ReadP p "exitcode" w s r fun c s => FmtA c w s r fun c s => r = (.ok (l ++ [cs "Process " ++ (i ++ (cs " terminated abruptly with exit code " ++ c))]), s)) ∧ (¬b = true → r = (.ok l, s)))) w s y fun l s => y = (.ok l, s)
theorem gives_ret {α : Type} {m : L α} {w s y} {P : Prop} (h : P ↔ Gives (m >>= pure) w s y) : P ↔ Gives m w s y := by
  rw [h, gives_bind]; constructor
  · rintro ⟨⟨e | a, t⟩, g, n⟩
    · cases n; exact g
    · rw [show y = (.ok a, t) from gives_pure.2 n]; exact g
  · intro g; rcases y with ⟨e | a, t⟩
    · exact ⟨_, g, rfl⟩
    · exact ⟨_, g, gives_pure.1 rfl⟩
theorem exitLines_iff {o w s y} : ExitLines o w s y ↔ Gives (exitLines o) w s y := by
  unfold ExitLines exitLines; refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_ret (for_iff (fun _ _ _ _ => ?_) fun _ _ => gives_pure)
  repeat' first | cp1 | with_reducible refine step_iff (fun _ h => notZero_iff h) fun _ _ => ?_
/-- `for work_id, work_item in ...items():` with the message m and the text t of the cause, if there is one -/
def failAll (o m : V) (t : Option T) : L V := do
  let v ← me (← rd o "pending_work_items") "items"
  let _ ← forL v () fun _ x => do
    let (_, x) ← lift (unpackTwo x); let b ← fn "BrokenProcessPool" [m]
    let _ ← (match t with | some t => do let c ← fn "_RemoteTraceback" [.str t]; let v ← sets b "__cause__" c; return v | none => return .none : L V)
    match ← tryL (do let v ← me (← rd x "future") "set_exception" [b]; return v) ["InvalidStateError"] with | .inl _ => return () | .inr _ => return ()
  let _ ← me (← rd o "pending_work_items") "clear"; return .none
def FailAll (o m : V) (t : Option T) (w : World) (s : S) (y : R V) : Prop := ReadP o "pending_work_items" w s y fun d s => MethK d "items" [] [] w s y fun v s => For v () (fun _ x s (r : R Unit) => UnpackTwo x w s r fun _ x s => On (w.ask "BrokenProcessPool" [m] s) r fun b s =>
    let Set : S → Prop := fun s => Caught (fun z : R V => ReadP x "future" w s z fun f s => MethK f "set_exception" [b] [] w s z fun v s => z = (.ok v, s)) ["InvalidStateError"] r (fun _ s => r = (.ok (), s)) fun _ s => r = (.ok (), s)
    (∀ t', t = some t' → On (w.ask "_RemoteTraceback" [.str t'] s) r fun c s => Put b "__cause__" c w s r Set) ∧ (t = none → Set s)) w s y fun _ s =>
  ReadP o "pending_work_items" w s y fun d s => MethK d "clear" [] [] w s y fun _ s => y = (.ok .none, s)
theorem failAll_iff {o m t w s y} : FailAll o m t w s y ↔ Gives (failAll o m t) w s y := by
  unfold FailAll failAll; refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => ?_) fun _ _ => by cp
  refine unpack2_iff fun i x s => ?_
  refine step_iff (fun _ h => on_iff h) fun b s => ?_
  dsimp only
  have set : ∀ s r, Caught (fun z : R V => ReadP x "future" w s z fun f s => MethK f "set_exception" [b] [] w s z fun v s => z = (.ok v, s)) ["InvalidStateError"] r (fun _ s => r = (.ok (), s)) (fun _ s => r = (.ok (), s)) ↔
      Gives (do match ← tryL (do let v ← me (← rd x "future") "set_exception" [b]; return v) ["InvalidStateError"] with | .inl _ => return () | .inr _ => return () : L Unit) w s r := fun _ _ => by cp
  cases t with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ ((set _ _).trans pure_bind')
  | some t => refine Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ ?_; dsimp only; rw [bind_bind]; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => set _ _
/-- `for p in self.processes.values(): p.terminate()`, the call queue and the joins -/
def killAll (o : V) : L V := do
  let v ← me (← rd o "processes") "values"
  let _ ← forL v () fun _ p => do let _ ← me p "terminate"; return ()
  let _ ← me (← rd o "call_queue") "_terminate_broken"; let _ ← me o "_join_executor_internals" [] [(cs "broken", .bool true)]; return .none
def KillAll (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "processes" w s y fun d s => MethK d "values" [] [] w s y fun v s => For v () (fun _ p s (r : R Unit) => MethK p "terminate" [] [] w s r fun _ s => r = (.ok (), s)) w s y fun _ s =>
  ReadP o "call_queue" w s y fun q s => MethK q "_terminate_broken" [] [] w s y fun _ s => MethK o "_join_executor_internals" [] [(cs "broken", .bool true)] w s y fun _ s => y = (.ok .none, s)
theorem killAll_iff {o w s y} : KillAll o w s y ↔ Gives (killAll o) w s y := by unfold KillAll killAll; cp
/-- `f"\n'''\n{cause_str}'''" if cause_str else None` -/
def causeText (t : Option T) : Option T := t.bind fun t => if t = [] then none else some (cs "\n'''\n" ++ (t ++ cs "'''"))
def breakRest (o c : V) (m : Option V) : L V := do
  let t ← (if c = .none then do let l ← exitLines o; return if l = [] then none else some (joinT (cs "\n") l) else do let t ← lift (joinV c); return some t : L (Option T))
  let _ ← failAll o (if dflt m .none = .none then st defaultT else dflt m .none) (causeText t); let v ← killAll o; return v
structure BreakArgs where
  self : V
  cause : V
  message : Option V := none
def breakPool (a : BreakArgs) : L V := do
  let e ← me a.self "executor_reference"
  if e = .none then breakRest a.self a.cause a.message else do let _ ← sets e "_broken" (.str (cs brokenT)); let _ ← sets e "_shutdown_thread" (.bool true); breakRest a.self a.cause a.message
/-- r is the text behind the exceptions for the text t of the cause: none without a text and for the empty one. -/
def CauseText (t r : Option T) : Prop := (∀ x, t = some x → (x = [] → r = none) ∧ (¬x = [] → r = some (cs "\n'''\n" ++ (x ++ cs "'''")))) ∧ (t = none → r = none)
theorem causeText_iff {t r} : CauseText t r ↔ r = causeText t := by unfold CauseText causeText; cases t <;> simp; split <;> simp_all
def BreakRest (o c m : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest : Option T → S → Prop := fun t s => ∀ x, CauseText t x → ∀ m', (m = .none → m' = .str (cs defaultT)) → (¬m = .none → m' = m) → Behind (FailAll o m' x w s) y fun _ s => KillAll o w s y
  (c = .none → Behind (ExitLines o w s) y fun l s => (l = [] → Rest none s) ∧ (¬l = [] → Rest (some (joinT (cs "\n") l)) s)) ∧ (¬c = .none → JoinAt c w s y fun t s => Rest (some t) s)
theorem breakRest_iff {o c m w s y} : BreakRest o c (dflt m .none) w s y ↔ Gives (breakRest o c m) w s y := by
  unfold BreakRest breakRest
  have rest : ∀ (t : Option T) s, (∀ x, CauseText t x → ∀ m', (dflt m .none = .none → m' = .str (cs defaultT)) → (¬dflt m .none = .none → m' = dflt m .none) → Behind (FailAll o m' x w s) y fun _ s => KillAll o w s y) ↔
      Gives (do let _ ← failAll o (if dflt m .none = .none then st defaultT else dflt m .none) (causeText t); let v ← killAll o; return v : L V) w s y := fun t s => by
    rw [one_iff fun _ => causeText_iff]
    refine Iff.trans ⟨fun g => g (if dflt m .none = .none then st defaultT else dflt m .none) (fun e => by rw [if_pos e]; rfl) fun e => by rw [if_neg e], fun g m' a b => ?_⟩ (behind_iff (fun _ => failAll_iff) fun _ _ => killAll_iff)
    by_cases e : dflt m .none = .none
    · rw [a e]; rw [if_pos e] at g; exact g
    · rw [b e]; rw [if_neg e] at g; exact g
  dsimp only; rw [gives_ite]; refine gives_if ?_ ?_
  · rw [bind_bind]; refine behind_iff (fun _ => exitLines_iff) fun l s => ?_
    by_cases e : l = []
    · subst e; exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ ((rest _ _).trans pure_bind')
    · refine Iff.trans ⟨fun g => g.2 e, fun g => ⟨fun n => absurd n e, fun _ => g⟩⟩ ((rest _ _).trans ?_); rw [if_neg e]; exact pure_bind'
  · rw [bind_bind]; exact step_iff (fun _ h => joinV_iff h) fun _ _ => (rest _ _).trans pure_bind'
def BreakPoolAt (a : BreakArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.message .none m → MethK a.self "executor_reference" [] [] w s y fun e s => (e = .none → BreakRest a.self a.cause m w s y) ∧
  (¬e = .none → Put e "_broken" (.str (cs brokenT)) w s y fun s => Put e "_shutdown_thread" (.bool true) w s y fun s => BreakRest a.self a.cause m w s y)
theorem breakPool_iff {a w s y} : BreakPoolAt a w s y ↔ Gives (breakPool a) w s y := by unfold BreakPoolAt breakPool; rw [one_iff fun _ => arg_iff]; cp <;> exact breakRest_iff
def breakLocked (a : BreakArgs) : L V := do
  let l ← rd a.self "shutdown_lock"; let _ ← withL l (do let v ← me a.self "_terminate_broken" [a.cause, dflt a.message .none]; return v); return .none
def BreakLockedAt (a : BreakArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.message .none m → ReadP a.self "shutdown_lock" w s y fun l s =>
  WithL l (fun s (r : R V) => MethK a.self "_terminate_broken" [a.cause, m] [] w s r fun v s => r = (.ok v, s)) w s y fun _ s => y = (.ok .none, s)
theorem breakLocked_iff {a w s y} : BreakLockedAt a w s y ↔ Gives (breakLocked a) w s y := by unfold BreakLockedAt breakLocked; rw [one_iff fun _ => arg_iff]; cp

/-! ### The end of the pool (:618-681) -/
/-- `d[k] = v` in a dict of the function's own: a key that is there keeps its place. -/
def putPair (k v : V) : List (V × V) → List (V × V) | [] => [(k, v)] | (a, b) :: l => if sameV a k = true then (a, v) :: l else (a, b) :: putPair k v l
def dictOf (l : List (V × V)) : V := .dict (V.list (l.map fun p => V.list [p.1, p.2]))
/-- One turn of `while True: try: self.work_ids_queue.get_nowait()` -/
def drainTurn (o : V) (_ : Unit) : L (Unit ⊕ V) := do
  match ← tryL (do let v ← me (← rd o "work_ids_queue") "get_nowait"; return v) ["Empty"] with | .inl _ => return .inr .none | .inr _ => return .inl ()
def DrainTurn (o : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := Caught (fun r : R V => ReadP o "work_ids_queue" w s r fun q s => MethK q "get_nowait" [] [] w s r fun v s => r = (.ok v, s)) ["Empty"] y (fun _ s => y = (.ok (.inr .none), s)) fun _ s => y = (.ok (.inl ()), s)
theorem drainTurn_iff {o w} (a s y) : DrainTurn o w a s y ↔ Gives (drainTurn o a) w s y := by unfold DrainTurn drainTurn; cp
def flagDown (o : V) : L V := do
  let e ← me o "executor_reference"
  if e = .none then return .none else do
    let _ ← sets e "_shutdown_thread" (.bool true)
    if (← is (← rd e "_cancel_pending_futures")) = true then do
      let v ← me (← rd o "pending_work_items") "items"
      let d ← forL v [] fun (d : List (V × V)) x => do
        let (i, x) ← lift (unpackTwo x)
        if (← is (← me (← rd x "future") "cancel")) = true then return d else return putPair i x d
      let n ← lift (newM 0 (dictOf d)); let _ ← sets o "pending_work_items" n
      let _ ← loop (drainTurn o) (); let _ ← sets e "_cancel_pending_futures" (.bool false); return .none
    else return .none
/-- d' is d after `d[k] = v`: the value of the pair whose key equals k is v, and without such a pair (k, v) is behind the others. -/
def PutPair (k v : V) (d d' : List (V × V)) : Prop := (∀ p a b q, d = p ++ (a, b) :: q → Same a k → (∀ x ∈ p, ¬Same x.1 k) → d' = p ++ (a, v) :: q) ∧ ((∀ x ∈ d, ¬Same x.1 k) → d' = d ++ [(k, v)])
theorem putPair_iff {k v : V} : ∀ {d d' : List (V × V)}, PutPair k v d d' ↔ d' = putPair k v d
  | [], d' => by simp [PutPair, putPair]
  | (a, b) :: l, d' => by
    unfold putPair; by_cases e : sameV a k = true
    · rw [if_pos e]; constructor
      · intro h; exact h.1 [] a b l rfl (same_v.2 e) (by simp)
      · rintro rfl; refine ⟨fun p a' b' q h g n => ?_, fun n => absurd (same_v.2 e) (n (a, b) (List.mem_cons_self ..))⟩
        cases p with
        | nil => cases h; rfl
        | cons x p => cases h; exact absurd (same_v.2 e) (n _ (List.mem_cons_self ..))
    · rw [if_neg e]; constructor
      · intro h
        by_cases g : ∃ x ∈ l, Same x.1 k
        · have ih : ∀ l : List (V × V), (∃ x ∈ l, Same x.1 k) → ∃ p a b q, l = p ++ (a, b) :: q ∧ Same a k ∧ ∀ x ∈ p, ¬Same x.1 k := by
            intro l; induction l with
            | nil => rintro ⟨x, m, _⟩; cases m
            | cons x l ih =>
              intro h; by_cases c : Same x.1 k
              · exact ⟨[], x.1, x.2, l, rfl, c, by simp⟩
              · obtain ⟨z, m, i⟩ := h
                rcases List.mem_cons.1 m with rfl | m
                · exact absurd i c
                · obtain ⟨p, a, b, q, h1, h2, h3⟩ := ih ⟨z, m, i⟩
                  exact ⟨x :: p, a, b, q, by rw [h1]; rfl, h2, fun y m => (List.mem_cons.1 m).elim (fun e => e ▸ c) (h3 y)⟩
          obtain ⟨p, a', b', q, h1, h2, h3⟩ := ih l g
          have n1 : ∀ p : List (V × V), (∀ x ∈ p, ¬Same x.1 k) → ∀ x ∈ (a, b) :: p, ¬Same x.1 k := fun p h y m => (List.mem_cons.1 m).elim (fun e' => by rw [e']; exact fun c => e (same_v.1 c)) (h y)
          have e1 := h.1 ((a, b) :: p) a' b' q (by rw [h1]; rfl) h2 (n1 _ h3)
          have ih2 : p ++ (a', v) :: q = putPair k v l := putPair_iff.1 ⟨fun p2 a2 b2 q2 h4 h5 h6 => (List.cons.inj (e1.symm.trans (h.1 ((a, b) :: p2) a2 b2 q2 (by rw [h4]; rfl) h5 (n1 _ h6)))).2, fun n => absurd h2 (n (a', b') (by rw [h1]; simp))⟩
          rw [e1, ← ih2]; rfl
        · rw [h.2 fun y m => (List.mem_cons.1 m).elim (fun e' => by rw [e']; exact fun c => e (same_v.1 c)) fun m c => g ⟨y, m, c⟩]
          rw [← (putPair_iff (d := l) (d' := l ++ [(k, v)])).1 ⟨fun p a2 b2 q h4 h5 _ => absurd ⟨(a2, b2), by rw [h4]; simp, h5⟩ g, fun _ => rfl⟩]; rfl
      · rintro rfl; have ih := (putPair_iff (k := k) (v := v) (d := l)).2 rfl
        refine ⟨fun p a' b' q h g n => ?_, fun n => by rw [ih.2 fun x m => n x (List.mem_cons_of_mem _ m)]; rfl⟩
        cases p with
        | nil => cases h; exact absurd (same_v.1 g) e
        | cons x p => cases h; rw [ih.1 p a' b' q rfl g fun x m => n x (List.mem_cons_of_mem _ m)]; rfl
def FlagDownAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "executor_reference" [] [] w s y fun e s => (e = .none → y = (.ok .none, s)) ∧ (¬e = .none → Put e "_shutdown_thread" (.bool true) w s y fun s =>
  ReadP e "_cancel_pending_futures" w s y fun c s => Truth c w s y fun c s =>
    (c = true → ReadP o "pending_work_items" w s y fun d s => MethK d "items" [] [] w s y fun v s =>
      For v [] (fun (d : List (V × V)) x s r => UnpackTwo x w s r fun i x s => ReadP x "future" w s r fun f s => MethK f "cancel" [] [] w s r fun b s => Truth b w s r fun b s => (b = true → r = (.ok d, s)) ∧ (¬b = true → ∀ d', PutPair i x d d' → r = (.ok d', s))) w s y fun d s =>
      Put o "pending_work_items" (newV s 0 (.dict (V.list (d.map fun p => V.list [p.1, p.2])))) w s y fun s => Behind (Runs (DrainTurn o w) () s) y fun _ s => Put e "_cancel_pending_futures" (.bool false) w s y fun s => y = (.ok .none, s)) ∧
    (¬c = true → y = (.ok .none, s)))
theorem newD_iff {β : Type} {v} {w : World} {s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : K (newV s 0 v) s ↔ y = Then (newM 0 v w s) k := h _ _
theorem flagDown_iff {o w s y} : FlagDownAt o w s y ↔ Gives (flagDown o) w s y := by
  unfold FlagDownAt flagDown; refine step_iff (fun _ h => methK_iff' h) fun e s => gives_if gives_pure (step_iff (fun _ h => put_iff h) fun _ s => step_iff (fun _ h => readP_iff h) fun _ s => step_iff (fun _ h => truth_iff h) fun _ s => gives_if ?_ gives_pure)
  refine step_iff (fun _ h => readP_iff h) fun _ s => step_iff (fun _ h => methK_iff' h) fun _ s => for_iff (fun d x s r => ?_) fun d s => ?_
  · refine unpack2_iff fun i x s => ?_
    simp only [one_iff fun _ => putPair_iff]; cp
  · refine step_iff (K := fun v s => Put o "pending_work_items" v w s y fun s => Behind (Runs (DrainTurn o w) () s) y fun _ s => Put e "_cancel_pending_futures" (.bool false) w s y fun s => y = (.ok .none, s)) (fun _ h => newD_iff h) fun _ s => ?_
    exact step_iff (fun _ h => put_iff h) fun _ s => behind_iff (fun _ => gives_loop drainTurn_iff) fun _ _ => by cp
/-- `for i in range(k):` with n sentinels put before; the end of the loop, or the break at a full queue, gives their number. -/
def putNones (o : V) : Nat → Int → L Int | 0, n => return n | k + 1, n => do
  match ← tryL (do let v ← me (← rd o "call_queue") "put_nowait" [.none]; return v) ["Full"] with | .inl _ => return n | .inr _ => putNones o k (n + 1)
def PutNones (o : V) (w : World) (y : R Int) : Nat → Int → S → Prop
  | 0, n, s => y = (.ok n, s)
  | k + 1, n, s => Caught (fun r : R V => ReadP o "call_queue" w s r fun q s => MethK q "put_nowait" [.none] [] w s r fun v s => r = (.ok v, s)) ["Full"] y (fun _ s => y = (.ok n, s)) fun _ s => PutNones o w y k (n + 1) s
theorem putNones_iff {o w y} : ∀ {k n s}, PutNones o w y k n s ↔ Gives (putNones o k n) w s y
  | 0, _, _ => gives_pure
  | k + 1, _, _ => by
    unfold PutNones putNones; exact caught_iff (fun _ => by cp) (fun _ _ => gives_pure) fun _ _ => putNones_iff
/-- One turn of the while statement; m is what get_n_children_alive() gave first, n how many sentinels there are. -/
def stopTurn (o m : V) (n : Int) : L (Int ⊕ V) := do
  if (← lift (below n m)) = true then do
    if (← lift (moreI (← me o "get_n_children_alive") 0)) = true then do let k ← lift (turnsM 0 (← lift (subM m (.int n)))); let n ← putNones o k n; return .inl n else return .inr .none
  else return .inr .none
def StopTurn (o m : V) (w : World) (n : Int) (s : S) (y : R (Int ⊕ V)) : Prop := Below n m w s y fun b s => (b = true → MethK o "get_n_children_alive" [] [] w s y fun c s => MoreI c 0 w s y fun b s =>
  (b = true → SubAt m (.int n) w s y fun d s => Turns 0 d w s y fun k s => Behind (fun r => PutNones o w r k n s) y fun n s => y = (.ok (.inl n), s)) ∧ (¬b = true → y = (.ok (.inr .none), s))) ∧ (¬b = true → y = (.ok (.inr .none), s))
theorem stopTurn_iff {o m w} (n s y) : StopTurn o m w n s y ↔ Gives (stopTurn o m n) w s y := by
  unfold StopTurn stopTurn; cp
  exact step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => turns_iff h) fun _ _ => behind_iff (fun _ => putNones_iff) fun _ _ => gives_pure
def stopWorkers (o : V) : L V := do let m ← me o "get_n_children_alive"; loop (stopTurn o m) 0
def StopWorkersAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "get_n_children_alive" [] [] w s y fun m s => Runs (StopTurn o m w) 0 s y
theorem stopWorkers_iff {o w s y} : StopWorkersAt o w s y ↔ Gives (stopWorkers o) w s y := by unfold StopWorkersAt stopWorkers; cp; exact gives_loop stopTurn_iff
def joinLocked (o : V) : L V := do let l ← rd o "shutdown_lock"; let _ ← withL l (do let v ← me o "_join_executor_internals"; return v); return .none
def JoinLockedAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "shutdown_lock" w s y fun l s => WithL l (fun s (r : R V) => MethK o "_join_executor_internals" [] [] w s r fun v s => r = (.ok v, s)) w s y fun _ s => y = (.ok .none, s)
theorem joinLocked_iff {o w s y} : JoinLockedAt o w s y ↔ Gives (joinLocked o) w s y := by unfold JoinLockedAt joinLocked; cp
def joinRest (o b : V) : L V := do
  let _ ← me (← rd o "call_queue") "close"; let _ ← me (← rd o "call_queue") "join_thread"; let _ ← me (← rd o "thread_wakeup") "close"
  let v ← me (← rd o "processes") "values"
  let _ ← forL v () fun _ p => do if (← is b) = true then do let _ ← me p "terminate"; let _ ← me p "join"; return () else do let _ ← me p "join"; return ()
  return .none
def JoinRest (o b : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "call_queue" w s y fun q s => MethK q "close" [] [] w s y fun _ s => ReadP o "call_queue" w s y fun q s => MethK q "join_thread" [] [] w s y fun _ s =>
  ReadP o "thread_wakeup" w s y fun t s => MethK t "close" [] [] w s y fun _ s => ReadP o "processes" w s y fun d s => MethK d "values" [] [] w s y fun v s =>
  For v () (fun _ p s (r : R Unit) => Truth b w s r fun b s => (b = true → MethK p "terminate" [] [] w s r fun _ s => MethK p "join" [] [] w s r fun _ s => r = (.ok (), s)) ∧ (¬b = true → MethK p "join" [] [] w s r fun _ s => r = (.ok (), s))) w s y fun _ s => y = (.ok .none, s)
theorem joinRest_iff {o b w s y} : JoinRest o b w s y ↔ Gives (joinRest o b) w s y := by unfold JoinRest joinRest; cp
/-- a is self and broken. -/
def joinInternals (a : V × Option V) : L V := do if (← is (dflt a.2 (.bool false))) = true then joinRest a.1 (dflt a.2 (.bool false)) else do let _ ← me a.1 "shutdown_workers"; joinRest a.1 (dflt a.2 (.bool false))
def JoinInternalsAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.2 (.bool false) b → Truth b w s y fun c s => (c = true → JoinRest a.1 b w s y) ∧ (¬c = true → MethK a.1 "shutdown_workers" [] [] w s y fun _ s => JoinRest a.1 b w s y)
theorem joinInternals_iff {a w s y} : JoinInternalsAt a w s y ↔ Gives (joinInternals a) w s y := by unfold JoinInternalsAt joinInternals; rw [one_iff fun _ => arg_iff]; cp <;> exact joinRest_iff
def stoppedX : X := builtinX "RuntimeError" [] (cs "generator raised StopIteration")
/-- What sum() has so far (Python/bltinmodule.c:2878-3111): an int in a C integer, a float with what rounding has lost, or an object that is added to by `+` -/
inductive Tot | int (i : Int) | flt (hi lo : F64) | gen (v : V)
/-- What is lost when x is added to h (:2838-2848) -/
def lostBy (h l x : F64) : F64 := if F64.le (F64.abs x) (F64.abs h) = true then F64.add l (F64.add (F64.sub h (F64.add h x)) x) else F64.add l (F64.add (F64.sub x (F64.add h x)) h)
/-- The sum as an object: what is lost is given back when it is finite and not zero (:2851-2860). -/
def Tot.val : Tot → V | .int i => .int i | .flt h l => fltV (if !l.isZero && l.isFinite then F64.add h l else h) | .gen v => v
def fits (i j : Int) : Prop := (-2 ^ 63 ≤ j ∧ j < 2 ^ 63) ∧ -2 ^ 63 ≤ i + j ∧ i + j < 2 ^ 63
instance {i j : Int} : Decidable (fits i j) := inferInstanceAs (Decidable (_ ∧ _))
/-- One more member b: floats are added with what is lost kept, and `+` is asked for what is no number. -/
def addTo (t : Tot) (b : V) : M Tot := match t with
  | .int i => match (numOf b).filter fun j => decide (fits i j) with
    | some j => return .int (i + j)
    | none => do let v ← plusM "+" (.int i) b; match fltOf v with | some x => return .flt x (F64.zero false) | none => return .gen v
  | .flt h l => match numOf b with
    | some j => if (F64.ofInt j).isInf = true then raise (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")) else return .flt (F64.add h (F64.ofInt j)) (lostBy h l (F64.ofInt j))
    | none => match fltOf b with | some x => return .flt (F64.add h x) (lostBy h l x) | none => do let v ← plusM "+" (Tot.flt h l).val b; return .gen v
  | .gen v => do let v ← plusM "+" v b; return .gen v
def AddTo {β : Type} (t : Tot) (b : V) (w : World) (s : S) (y : R β) (K : Tot → S → Prop) : Prop :=
  (∀ i, t = .int i → (∀ j, numOf b = some j → fits i j → K (.int (i + j)) s) ∧ ((∀ j, numOf b = some j → ¬fits i j) → PlusAt "+" (.int i) b w s y fun v s => (∀ x, fltOf v = some x → K (.flt x (F64.zero false)) s) ∧ (fltOf v = none → K (.gen v) s))) ∧
  (∀ h l, t = .flt h l → (∀ j, numOf b = some j → ((F64.ofInt j).isInf = true → y = (.error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")), s)) ∧ (¬(F64.ofInt j).isInf = true → K (.flt (F64.add h (F64.ofInt j)) (lostBy h l (F64.ofInt j))) s)) ∧
    (numOf b = none → (∀ x, fltOf b = some x → K (.flt (F64.add h x) (lostBy h l x)) s) ∧ (fltOf b = none → PlusAt "+" (fltV (if !l.isZero && l.isFinite then F64.add h l else h)) b w s y fun v s => K (.gen v) s))) ∧
  ∀ v, t = .gen v → PlusAt "+" v b w s y fun v s => K (.gen v) s
theorem addTo_iff {β : Type} {t b w s} {y : R β} {K} {k : Tot → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AddTo t b w s y K ↔ y = Then (addTo t b w s) k := by
  unfold AddTo addTo
  cases t with
  | int i =>
    refine Iff.trans ⟨fun g => g.1 i rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩ ?_
    dsimp only
    have key : (PlusAt "+" (.int i) b w s y fun v s => (∀ x, fltOf v = some x → K (.flt x (F64.zero false)) s) ∧ (fltOf v = none → K (.gen v) s)) ↔ y = Then ((do let v ← plusM "+" (.int i) b; match fltOf v with | some x => return .flt x (F64.zero false) | none => return .gen v : M Tot) w s) k := by
      rw [bind_run, then_then]; refine plusAt_iff fun v s => ?_
      cases fltOf v with
      | some x => exact ⟨fun g => (h _ _).1 (g.1 x rfl), fun g => ⟨fun _ e => (by cases e; exact (h _ _).2 g), fun e => by cases e⟩⟩
      | none => exact ⟨fun g => (h _ _).1 (g.2 rfl), fun g => ⟨fun _ e => (by cases e), fun _ => (h _ _).2 g⟩⟩
    cases numOf b with
    | none => exact Iff.trans ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ key
    | some j =>
      by_cases q : fits i j
      · rw [show (some j).filter (fun j => decide (fits i j)) = some j by simp [Option.filter, q]]
        exact ⟨fun g => (h _ _).1 (g.1 j rfl q), fun g => ⟨fun _ e _ => (by cases e; exact (h _ _).2 g), fun n => absurd q (n j rfl)⟩⟩
      · rw [show (some j).filter (fun j => decide (fits i j)) = none by simp [Option.filter, q]]
        exact Iff.trans ⟨fun g => g.2 fun _ e => (by cases e; exact q), fun g => ⟨fun _ e p => (by cases e; exact absurd p q), fun _ => g⟩⟩ key
  | flt a l =>
    refine Iff.trans ⟨fun g => g.2.1 a l rfl, fun g => ⟨fun _ e => (by cases e), fun _ _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ ?_
    dsimp only
    cases numOf b with
    | some j => refine Iff.trans ⟨fun g => g.1 j rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ ?_
                dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (h _ _)
    | none =>
      refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ ?_
      cases fltOf b with
      | some x => exact ⟨fun g => (h _ _).1 (g.1 x rfl), fun g => ⟨fun _ e => (by cases e; exact (h _ _).2 g), fun e => by cases e⟩⟩
      | none => refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ ?_
                dsimp only; rw [bind_run, then_then]; exact plusAt_iff fun _ _ => h _ _
  | gen v =>
    refine Iff.trans ⟨fun g => g.2.2 v rfl, fun g => ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_
    dsimp only; rw [bind_run, then_then]; exact plusAt_iff fun _ _ => h _ _
/-- `sum(p.is_alive() for p in self.processes.values())`: a StopIteration of is_alive() comes out of the generator as a RuntimeError. -/
def childrenAlive (o : V) : L V := do
  let v ← me (← rd o "processes") "values"
  let n ← forL v (Tot.int 0) fun n p => do
    match ← tryL (do let b ← me p "is_alive"; return b) ["StopIteration"] with | .inl _ => fail stoppedX | .inr b => do let n ← lift (addTo n b); return n
  return n.val
def ChildrenAliveAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "processes" w s y fun d s => MethK d "values" [] [] w s y fun v s => For v (Tot.int 0) (fun n p s r => Caught (fun z : R V => MethK p "is_alive" [] [] w s z fun b s => z = (.ok b, s)) ["StopIteration"] r
  (fun _ s => r = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun b s => AddTo n b w s r fun n s => r = (.ok n, s)) w s y fun n s =>
    (∀ i, n = .int i → y = (.ok (.int i), s)) ∧ (∀ h l, n = .flt h l → y = (.ok (fltV (if !l.isZero && l.isFinite then F64.add h l else h)), s)) ∧ ∀ v, n = .gen v → y = (.ok v, s)
theorem childrenAlive_iff {o w s y} : ChildrenAliveAt o w s y ↔ Gives (childrenAlive o) w s y := by
  unfold ChildrenAliveAt childrenAlive; refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => ?_) fun n s => ?_
  · exact caught_iff (fun _ => by cp) (fun _ _ => gives_raise) fun _ _ => last_iff (addTo_iff fun _ _ => Iff.rfl)
  · refine Iff.trans ?_ gives_pure
    cases n with
    | int i => exact ⟨fun g => g.1 i rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩
    | flt h l => exact ⟨fun g => g.2.1 h l rfl, fun g => ⟨fun _ e => (by cases e), fun _ _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩
    | gen v => exact ⟨fun g => g.2.2 v rfl, fun g => ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e; exact g⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp
