import PyLean.TextLibs.Mq.Base

/-! Lib/multiprocessing/queues.py: the start of the thread and its finalizers, JoinableQueue and SimpleQueue, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _start_thread, _finalize_join, _finalize_close, _on_queue_feeder_error (:173-227, 293-299) -/
/-- `self._close = Finalize(self, Queue._finalize_close, [self._buffer, self._notempty], exitpriority=10)` -/
def closeLast (o : V) : M V := do
  let b ← readP o "_buffer"; let n ← readP o "_notempty"; let l ← newM 0 (V.list [b, n])
  let f ← call "Finalize" [o, cls "_finalize_close", l] [(cs "exitpriority", .int 10)]; let _ ← setV o "_close" f; return .none
def CloseLast (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buffer" w s y fun b s => ReadP o "_notempty" w s y fun n s =>
  On (w.ask "Finalize" [o, .meth (cs "_finalize_close"), newV s 0 (V.list [b, n])] s [(cs "exitpriority", .int 10)]) y fun f s => Put o "_close" f w s y fun s => y = (.ok .none, s)
theorem closeLast_iff {o w s y} : CloseLast o w s y ↔ y = closeLast o w s := by unfold CloseLast closeLast; mq
def runThread (o : V) : M V := do let _ ← call "debug" [st "doing self._thread.start()"]; let _ ← meth (← readP o "_thread") "start"; call "debug" [st "... done self._thread.start()"]
def RunThread (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "debug" [.str (cs "doing self._thread.start()")] s) y fun _ s => ReadP o "_thread" w s y fun t s => Meth t "start" [] w s y fun _ s => y = w.ask "debug" [.str (cs "... done self._thread.start()")] s
theorem runThread_iff {o w s y} : RunThread o w s y ↔ y = runThread o w s := by unfold RunThread runThread; mq; exact Iff.rfl
/-- What follows a thread that has started -/
def started (o : V) : M V := do
  if (← truthM (← readP o "_joincancelled")) = true then closeLast o else do
    let t ← readP o "_thread"; let u ← readP o "_thread"; let r ← call "weakref.ref" [u]; let l ← newM 0 (V.list [r])
    let f ← call "Finalize" [t, cls "_finalize_join", l] [(cs "exitpriority", .int (-5))]; let _ ← setV o "_jointhread" f; closeLast o
def Started (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_joincancelled" w s y fun c s => Truth c w s y fun c s => (c = true → CloseLast o w s y) ∧ (¬c = true →
  ReadP o "_thread" w s y fun t s => ReadP o "_thread" w s y fun u s => On (w.ask "weakref.ref" [u] s) y fun r s =>
  On (w.ask "Finalize" [t, .meth (cs "_finalize_join"), newV s 0 (V.list [r])] s [(cs "exitpriority", .int (-5))]) y fun f s => Put o "_jointhread" f w s y fun s => CloseLast o w s y)
theorem started_iff {o w s y} : Started o w s y ↔ y = started o w s := by
  unfold Started started; simp only [bind_run, ite_run, newM_run, then_ok]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff closeLast_iff (readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => closeLast_iff)
def startThread (o : V) : M V := do
  let _ ← call "debug" [st "Queue._start_thread()"]; let _ ← meth (← readP o "_buffer") "clear"
  let l ← readAll o ["_buffer", "_notempty", "_send_bytes", "_wlock"]; let rc ← readP (← readP o "_reader") "close"; let wc ← readP (← readP o "_writer") "close"; let m ← readAll o ["_ignore_epipe", "_on_queue_feeder_error", "_sem"]
  let t ← call "threading.Thread" [] [(cs "target", cls "_feed"), (cs "args", V.list (l ++ ([rc, wc] ++ m))), (cs "name", st "QueueFeederThread"), (cs "daemon", .bool true)]; let _ ← setV o "_thread" t
  match ← tryE (runThread o) ["BaseException"] with
  | .inl e => do let _ ← setV o "_thread" .none; raise e
  | .inr _ => started o
def StartThreadAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "debug" [.str (cs "Queue._start_thread()")] s) y fun _ s => ReadP o "_buffer" w s y fun b s => Meth b "clear" [] w s y fun _ s =>
  ReadAll o w y ["_buffer", "_notempty", "_send_bytes", "_wlock"] s fun l s => ReadP o "_reader" w s y fun r s => ReadP r "close" w s y fun rc s => ReadP o "_writer" w s y fun x s => ReadP x "close" w s y fun wc s =>
  ReadAll o w y ["_ignore_epipe", "_on_queue_feeder_error", "_sem"] s fun m s =>
  On (w.ask "threading.Thread" [] s [(cs "target", .meth (cs "_feed")), (cs "args", V.list (l ++ ([rc, wc] ++ m))), (cs "name", .str (cs "QueueFeederThread")), (cs "daemon", .bool true)]) y fun t s => Put o "_thread" t w s y fun s =>
  Attempt (RunThread o w s) ["BaseException"] y (fun e s => Put o "_thread" .none w s y fun s => y = (.error e, s)) fun _ s => Started o w s y
theorem startThread_iff {o w s y} : StartThreadAt o w s y ↔ y = startThread o w s := by
  unfold StartThreadAt startThread; simp only [bind_run, tryE_run]
  exact on_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => readAll_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readAll_iff fun _ _ =>
    on_iff fun _ _ => put_iff fun _ _ => attempt_iff (fun _ => runThread_iff) (fun _ _ => put_iff fun _ _ => Iff.rfl) fun _ _ => started_iff
def finalizeJoin (t : V) : M V := do
  let _ ← call "debug" [st "joining queue thread"]; let t ← callV t
  if t = .none then do let _ ← call "debug" [st "... queue thread already dead"]; return .none else do let _ ← meth t "join"; let _ ← call "debug" [st "... queue thread joined"]; return .none
def FinalizeJoinAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "debug" [.str (cs "joining queue thread")] s) y fun _ s => Called t [] [] w s y fun t s =>
  (t = .none → On (w.ask "debug" [.str (cs "... queue thread already dead")] s) y fun _ s => y = (.ok .none, s)) ∧ (¬t = .none → Meth t "join" [] w s y fun _ s => On (w.ask "debug" [.str (cs "... queue thread joined")] s) y fun _ s => y = (.ok .none, s))
theorem finalizeJoin_iff {a w s y} : FinalizeJoinAt a w s y ↔ y = finalizeJoin a w s := by unfold FinalizeJoinAt finalizeJoin; mq
/-- a is buffer and notempty. -/
def finalizeClose (a : V × V) : M V := do let _ ← call "debug" [st "telling queue thread to quit"]; let _ ← withW a.2 (do let _ ← meth a.1 "append" [cls "_sentinel"]; meth a.2 "notify"); return .none
def FinalizeCloseAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "debug" [.str (cs "telling queue thread to quit")] s) y fun _ s =>
  WithW a.2 (fun s r => Meth a.1 "append" [.meth (cs "_sentinel")] w s r fun _ s => Meth a.2 "notify" [] w s r fun v s => r = (.ok v, s)) w s y fun _ s => y = (.ok .none, s)
theorem finalizeClose_iff {a w s y} : FinalizeCloseAt a w s y ↔ y = finalizeClose a w s := by
  unfold FinalizeCloseAt finalizeClose; simp only [bind_run]; exact on_iff fun _ _ => withW_iff (fun _ _ => by rw [bind_run]; exact meth_iff fun _ _ => meth_end) fun _ _ => Iff.rfl
/-- What sys.exception() is while a function runs that is called with h being handled, or with none -/
def handledNow (h : Option X) : Names := [(cs "sys.exception()", match h with | some e => excObj e | none => .none)]
/-- a is the exception that the caller handles, if it handles one, and the arguments e and obj, which are not looked at. -/
def feederError (a : Option X × V × V) : M V := do let _ ← call "import" [st "traceback"] (handledNow a.1); let _ ← call "traceback.print_exc" [] (handledNow a.1); return .none
def FeederErrorAt (a : Option X × V × V) (w : World) (s : S) (y : R V) : Prop := ∀ h, (∀ e, a.1 = some e → h = excObj e) → (a.1 = none → h = .none) →
  On (w.ask "import" [.str (cs "traceback")] s [(cs "sys.exception()", h)]) y fun _ s => On (w.ask "traceback.print_exc" [] s [(cs "sys.exception()", h)]) y fun _ s => y = (.ok .none, s)
theorem feederError_iff {a w s y} : FeederErrorAt a w s y ↔ y = feederError a w s := by
  obtain ⟨h, a⟩ := a; unfold FeederErrorAt feederError handledNow; cases h with
  | none => exact Iff.trans ⟨fun g => g .none (fun _ q => by cases q) fun _ => rfl, fun g h _ q => by rw [q rfl]; exact g⟩ (by mq)
  | some e => exact Iff.trans ⟨fun g => g (excObj e) (fun _ q => by cases q; rfl) (fun q => by cases q), fun g h q _ => by rw [q e rfl]; exact g⟩ (by mq)

/-! ### JoinableQueue (:316-351) -/
def joinInit (a : QArgs) : M V := do
  let _ ← queueInit a; let s ← meth a.ctx "Semaphore" [.int 0]; let _ ← setV a.self "_unfinished_tasks" s; let c ← meth a.ctx "Condition"; let _ ← setV a.self "_cond" c; return .none
def JoinInitAt (a : QArgs) (w : World) (s : S) (y : R V) : Prop := After (QueueInitAt a w s) y fun _ s => Meth a.ctx "Semaphore" [.int 0] w s y fun m s => Put a.self "_unfinished_tasks" m w s y fun s =>
  Meth a.ctx "Condition" [] w s y fun c s => Put a.self "_cond" c w s y fun s => y = (.ok .none, s)
theorem joinInit_iff {a w s y} : JoinInitAt a w s y ↔ y = joinInit a w s := by
  unfold JoinInitAt joinInit; simp only [bind_run]; exact after_iff (fun _ => queueInit_iff) fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def joinGetstate (o : V) : M V := do let _ ← call "context.assert_spawning" [o]; let l ← readAll o stateNames; let m ← readAll o ["_cond", "_unfinished_tasks"]; return V.list (l ++ m)
def JoinGetstateAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "context.assert_spawning" [o] s) y fun _ s => ReadAll o w y ["_ignore_epipe", "_maxsize", "_reader", "_writer", "_rlock", "_wlock", "_sem", "_opid"] s fun l s =>
  ReadAll o w y ["_cond", "_unfinished_tasks"] s fun m s => y = (.ok (V.list (l ++ m)), s)
theorem joinGetstate_iff {o w s y} : JoinGetstateAt o w s y ↔ y = joinGetstate o w s := by unfold JoinGetstateAt joinGetstate; mq
/-- The two parts `state[:-2]` and `state[-2:]` of a tuple or a list; other values that are no objects and no texts, bytes or dicts refuse it. -/
def joinSetstate (a : V × V) : M V := match kdOf a.2 with
  | .tup l => do let _ ← queueSetstate (a.1, V.list (l.take (l.length - 2))); let (c, u) ← unpackTwo (V.list (l.drop (l.length - 2))); let _ ← setV a.1 "_cond" c; let _ ← setV a.1 "_unfinished_tasks" u; return .none
  | .lst l => do let _ ← queueSetstate (a.1, V.list (l.take (l.length - 2))); let (c, u) ← unpackTwo (V.list (l.drop (l.length - 2))); let _ ← setV a.1 "_cond" c; let _ ← setV a.1 "_unfinished_tasks" u; return .none
  | .num _ | .flt _ => raise (typeX (cs "'" ++ (kindName a.2 ++ cs "' object is not subscriptable")))
  | _ => if a.2 = .none then raise (typeX (cs "'NoneType' object is not subscriptable")) else raise badShape
def JoinSetstateAt (a : V × V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ l, kdOf a.2 = .tup l ∨ kdOf a.2 = .lst l → After (QueueSetstateAt (a.1, V.list (l.take (l.length - 2))) w s) y fun _ s => UnpackTwo (V.list (l.drop (l.length - 2))) w s y fun c u s =>
    Put a.1 "_cond" c w s y fun s => Put a.1 "_unfinished_tasks" u w s y fun s => y = (.ok .none, s)) ∧
  ((∃ i, kdOf a.2 = .num i) ∨ (∃ x, kdOf a.2 = .flt x) → y = (.error (typeX (cs "'" ++ (kindName a.2 ++ cs "' object is not subscriptable"))), s)) ∧
  ((∀ l, kdOf a.2 ≠ .tup l) → (∀ l, kdOf a.2 ≠ .lst l) → (∀ i, kdOf a.2 ≠ .num i) → (∀ x, kdOf a.2 ≠ .flt x) →
    (a.2 = .none → y = (.error (typeX (cs "'NoneType' object is not subscriptable")), s)) ∧ (¬a.2 = .none → y = (.error badShape, s)))
theorem joinSetstate_iff {a w s y} : JoinSetstateAt a w s y ↔ y = joinSetstate a w s := by
  unfold JoinSetstateAt joinSetstate
  have e : ∀ l : List V, (After (QueueSetstateAt (a.1, V.list (l.take (l.length - 2))) w s) y fun _ s => UnpackTwo (V.list (l.drop (l.length - 2))) w s y fun c u s =>
      Put a.1 "_cond" c w s y fun s => Put a.1 "_unfinished_tasks" u w s y fun s => y = (.ok .none, s)) ↔ y = (do let _ ← queueSetstate (a.1, V.list (l.take (l.length - 2))); let (c, u) ← unpackTwo (V.list (l.drop (l.length - 2))); let _ ← setV a.1 "_cond" c; let _ ← setV a.1 "_unfinished_tasks" u; return .none : M V) w s := fun l => by
    simp only [bind_run]; exact after_iff (fun _ => queueSetstate_iff) fun _ _ => unpackTwo_iff fun _ _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
  cases q : kdOf a.2 with
  | tup l => dsimp only; rw [← e]; exact ⟨fun g => g.1 l (.inl rfl), fun g => ⟨fun m h => (by rcases h with h | h <;> cases h; exact g), fun h => (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h), fun h => absurd rfl (h l)⟩⟩
  | lst l => dsimp only; rw [← e]; exact ⟨fun g => g.1 l (.inr rfl), fun g => ⟨fun m h => (by rcases h with h | h <;> cases h; exact g), fun h => (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h), fun _ h => absurd rfl (h l)⟩⟩
  | num i => exact ⟨fun g => g.2.1 (.inl ⟨i, rfl⟩), fun g => ⟨fun m h => (by rcases h with h | h <;> cases h), fun _ => g, fun _ _ h => absurd rfl (h i)⟩⟩
  | flt i => exact ⟨fun g => g.2.1 (.inr ⟨i, rfl⟩), fun g => ⟨fun m h => (by rcases h with h | h <;> cases h), fun _ => g, fun _ _ _ h => absurd rfl (h i)⟩⟩
  | _ =>
    dsimp only; rw [ite_run]
    exact Iff.trans ⟨fun g => g.2.2 (by simp) (by simp) (by simp) (by simp), fun g => ⟨fun m h => (by rcases h with h | h <;> cases h), fun h => (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h), fun _ _ _ _ => g⟩⟩ (if_iff Iff.rfl Iff.rfl)
def joinPutIn (o x : V) : M V := do let _ ← feedBuffer o x; let _ ← meth (← readP o "_unfinished_tasks") "release"; let _ ← meth (← readP o "_notempty") "notify"; return .none
def joinPut (a : PutArgs) : M V := withRoom a do let _ ← withW (← readP a.self "_notempty") (do withW (← readP a.self "_cond") <| joinPutIn a.self a.obj); return .none
def JoinPutIn (o x : V) (w : World) (s : S) (y : R V) : Prop := FeedBuffer o x w s y fun s => ReadP o "_unfinished_tasks" w s y fun u s => Meth u "release" [] w s y fun _ s => ReadP o "_notempty" w s y fun n s => Meth n "notify" [] w s y fun _ s => y = (.ok V.none, s)
theorem joinPutIn_iff {o x w s y} : JoinPutIn o x w s y ↔ y = joinPutIn o x w s := by
  unfold JoinPutIn joinPutIn; simp only [bind_run]; exact feedBuffer_iff fun _ => readP_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def JoinPutAt (a : PutArgs) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.block (.bool true) b → ∀ t, Arg a.timeout .none t → WithRoom a.self b t w s y fun s => ReadP a.self "_notempty" w s y fun n s =>
  WithW n (fun s r => ReadP a.self "_cond" w s r fun c s => WithW c (fun s r => JoinPutIn a.self a.obj w s r) w s r fun v s => r = (.ok v, s)) w s y fun _ s => y = (.ok .none, s)
theorem joinPut_iff {a w s y} : JoinPutAt a w s y ↔ y = joinPut a w s := by
  unfold JoinPutAt joinPut; rw [arg_all, arg_all]
  exact withRoom_iff fun _ => by
    simp only [bind_run]
    exact readP_iff fun _ _ => withW_iff (fun _ _ => by rw [bind_run]; exact readP_iff fun _ _ => (withW_iff (k := fun v s => (.ok v, s)) (fun _ _ => joinPutIn_iff) fun _ _ => Iff.rfl).trans (by rw [then_pure])) fun _ _ => Iff.rfl
def taskIn (o : V) : M V := do
  if (← truthM (← meth (← readP o "_unfinished_tasks") "acquire" [.bool false])) = true then do
    if (← truthM (← meth (← readP (← readP o "_unfinished_tasks") "_semlock") "_is_zero")) = true then do let _ ← meth (← readP o "_cond") "notify_all"; return .none else return .none
  else raise (valueX (cs "task_done() called too many times"))
def TaskIn (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_unfinished_tasks" w s y fun u s => Meth u "acquire" [.bool false] w s y fun g s => Truth g w s y fun g s =>
  (g = true → ReadP o "_unfinished_tasks" w s y fun u s => ReadP u "_semlock" w s y fun l s => Meth l "_is_zero" [] w s y fun z s => Truth z w s y fun z s => (z = true → ReadP o "_cond" w s y fun c s => Meth c "notify_all" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬z = true → y = (.ok .none, s))) ∧
  (¬g = true → y = (.error (builtinX "ValueError" [] (cs "task_done() called too many times")), s))
theorem taskIn_iff {o w s y} : TaskIn o w s y ↔ y = taskIn o w s := by unfold TaskIn taskIn; mq; exact Iff.rfl
def taskDone (o : V) : M V := do withW (← readP o "_cond") <| taskIn o
def TaskDoneAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cond" w s y fun c s => WithW c (fun s r => TaskIn o w s r) w s y fun v s => y = (.ok v, s)
theorem taskDone_iff {o w s y} : TaskDoneAt o w s y ↔ y = taskDone o w s := by
  unfold TaskDoneAt taskDone; rw [bind_run]; exact readP_iff fun _ _ => (withW_iff (k := fun v s => (.ok v, s)) (fun _ _ => taskIn_iff) fun _ _ => Iff.rfl).trans (by rw [then_pure])
def waitIn (o : V) : M V := do if (← truthM (← meth (← readP (← readP o "_unfinished_tasks") "_semlock") "_is_zero")) = true then return .none else do let _ ← meth (← readP o "_cond") "wait"; return .none
def WaitIn (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_unfinished_tasks" w s y fun u s => ReadP u "_semlock" w s y fun l s => Meth l "_is_zero" [] w s y fun z s => Truth z w s y fun z s =>
  (z = true → y = (.ok .none, s)) ∧ (¬z = true → ReadP o "_cond" w s y fun c s => Meth c "wait" [] w s y fun _ s => y = (.ok .none, s))
theorem waitIn_iff {o w s y} : WaitIn o w s y ↔ y = waitIn o w s := by unfold WaitIn waitIn; mq
def joinQ (o : V) : M V := do withW (← readP o "_cond") <| waitIn o
def JoinQAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cond" w s y fun c s => WithW c (fun s r => WaitIn o w s r) w s y fun v s => y = (.ok v, s)
theorem joinQ_iff {o w s y} : JoinQAt o w s y ↔ y = joinQ o w s := by
  unfold JoinQAt joinQ; rw [bind_run]; exact readP_iff fun _ _ => (withW_iff (k := fun v s => (.ok v, s)) (fun _ _ => waitIn_iff) fun _ _ => Iff.rfl).trans (by rw [then_pure])

/-! ### SimpleQueue (:359-397) -/
/-- a is self and ctx. -/
def simpleInit (a : V × V) : M V := do
  let o := a.1; let (r, x) ← unpackTwo (← call "connection.Pipe" [] [(cs "duplex", .bool false)]); let _ ← setV o "_reader" r; let _ ← setV o "_writer" x
  let l ← meth a.2 "Lock"; let _ ← setV o "_rlock" l; let p ← readP (← readP o "_reader") "poll"; let _ ← setV o "_poll" p
  if (← isWin) = true then do let _ ← setV o "_wlock" .none; return .none else do let l ← meth a.2 "Lock"; let _ ← setV o "_wlock" l; return .none
def SimpleInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "connection.Pipe" [] s [(cs "duplex", .bool false)]) y fun p s => UnpackTwo p w s y fun r x s => Put a.1 "_reader" r w s y fun s => Put a.1 "_writer" x w s y fun s =>
  Meth a.2 "Lock" [] w s y fun l s => Put a.1 "_rlock" l w s y fun s => ReadP a.1 "_reader" w s y fun r s => ReadP r "poll" w s y fun p s => Put a.1 "_poll" p w s y fun s => IsWin w s y fun b s =>
  (b = true → Put a.1 "_wlock" .none w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → Meth a.2 "Lock" [] w s y fun l s => Put a.1 "_wlock" l w s y fun s => y = (.ok .none, s))
theorem simpleInit_iff {a w s y} : SimpleInitAt a w s y ↔ y = simpleInit a w s := by unfold SimpleInitAt simpleInit; mq
def simpleClose (o : V) : M V := do let _ ← meth (← readP o "_reader") "close"; let _ ← meth (← readP o "_writer") "close"; return .none
def SimpleCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_reader" w s y fun r s => Meth r "close" [] w s y fun _ s => ReadP o "_writer" w s y fun x s => Meth x "close" [] w s y fun _ s => y = (.ok .none, s)
theorem simpleClose_iff {o w s y} : SimpleCloseAt o w s y ↔ y = simpleClose o w s := by unfold SimpleCloseAt simpleClose; mq
def simpleGetstate (o : V) : M V := do let _ ← call "context.assert_spawning" [o]; let l ← readAll o ["_reader", "_writer", "_rlock", "_wlock"]; return V.list l
def SimpleGetstateAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "context.assert_spawning" [o] s) y fun _ s => ReadAll o w y ["_reader", "_writer", "_rlock", "_wlock"] s fun l s => y = (.ok (V.list l), s)
theorem simpleGetstate_iff {o w s y} : SimpleGetstateAt o w s y ↔ y = simpleGetstate o w s := by unfold SimpleGetstateAt simpleGetstate; mq
def simpleSetstate (a : V × V) : M V := do let l ← unpackZ 4 a.2; let _ ← setAll a.1 (["_reader", "_writer", "_rlock", "_wlock"].zip l); let p ← readP (← readP a.1 "_reader") "poll"; let _ ← setV a.1 "_poll" p; return .none
def SimpleSetstateAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := UnpackZ 4 a.2 w s y fun l s => SetAll a.1 w y (["_reader", "_writer", "_rlock", "_wlock"].zip l) s fun s => ReadP a.1 "_reader" w s y fun r s => ReadP r "poll" w s y fun p s => Put a.1 "_poll" p w s y fun s => y = (.ok .none, s)
theorem simpleSetstate_iff {a w s y} : SimpleSetstateAt a w s y ↔ y = simpleSetstate a w s := by
  unfold SimpleSetstateAt simpleSetstate; simp only [bind_run]
  exact unpackZ_iff fun _ _ => setAll_iff (k := fun _ s => Then (readP a.1 "_reader" w s) fun r s => Then (readP r "poll" w s) fun p s => Then (setV a.1 "_poll" p w s) fun _ s => (.ok V.none, s)) fun _ => readP_iff fun _ _ => readP_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def recvIn (o : V) : M V := do meth (← readP o "_reader") "recv_bytes"
def simpleGet (o : V) : M V := do let r ← withW (← readP o "_rlock") <| recvIn o; call "_ForkingPickler.loads" [r]
def SimpleGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_rlock" w s y fun l s => WithW l (fun s r => ReadP o "_reader" w s r fun x s => Meth x "recv_bytes" [] w s r fun v s => r = (.ok v, s)) w s y fun r s => y = w.ask "_ForkingPickler.loads" [r] s
theorem simpleGet_iff {o w s y} : SimpleGetAt o w s y ↔ y = simpleGet o w s := by
  unfold SimpleGetAt simpleGet; simp only [bind_run]; exact readP_iff fun _ _ => withW_iff (fun _ _ => by unfold recvIn; rw [bind_run]; exact readP_iff fun _ _ => meth_end) fun _ _ => Iff.rfl
def sendIn (o x : V) : M V := do let _ ← meth (← readP o "_writer") "send_bytes" [x]; return .none
def SendIn (o x : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_writer" w s y fun t s => Meth t "send_bytes" [x] w s y fun _ s => y = (.ok .none, s)
theorem sendIn_iff {o x w s y} : SendIn o x w s y ↔ y = sendIn o x w s := by unfold SendIn sendIn; mq
/-- a is self and obj. -/
def simplePut (a : V × V) : M V := do
  let x ← call "_ForkingPickler.dumps" [a.2]
  if (← readP a.1 "_wlock") = .none then sendIn a.1 x else do withW (← readP a.1 "_wlock") <| sendIn a.1 x
def SimplePutAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_ForkingPickler.dumps" [a.2] s) y fun x s => ReadP a.1 "_wlock" w s y fun l s => (l = .none → SendIn a.1 x w s y) ∧
  (¬l = .none → ReadP a.1 "_wlock" w s y fun l s => WithW l (fun s r => SendIn a.1 x w s r) w s y fun v s => y = (.ok v, s))
theorem simplePut_iff {a w s y} : SimplePutAt a w s y ↔ y = simplePut a w s := by
  unfold SimplePutAt simplePut; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => readP_iff fun _ _ => if_iff sendIn_iff (readP_iff fun _ _ => (withW_iff (k := fun v s => (.ok v, s)) (fun _ _ => sendIn_iff) fun _ _ => Iff.rfl).trans (by rw [then_pure]))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq
