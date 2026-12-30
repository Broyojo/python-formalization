import PyLean.TextLibs.Mp.Give

/-! Lib/multiprocessing/pool.py: the three threads of a Pool, and its end -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw (newList NewList newList_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (neV NeV neV_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn (toIndex ToIndex toIndex_iff)

/-! ### _wait_for_updates (:501-504, :956-957), _handle_workers (:507-525) -/
/-- One turn: something is taken out of the notifier when it is not empty -/
def emptyOut (q : V) : M (Unit ⊕ V) := do
  let b ← method "empty" q []
  ifV b (return (Sum.inr V.none)) (do let _ ← method "get" q []; return (Sum.inl ()))
def EmptyOutAt (q : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := Got (Method "empty" q [] [] w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok (Sum.inr V.none), s)) fun s => Got (Method "get" q [] [] w s) y fun _ s =>
  y = (.ok (Sum.inl ()), s)
theorem emptyOut_iff {q : V} {w s y} : EmptyOutAt q w s y ↔ y = emptyOut q w s := by
  unfold EmptyOutAt emptyOut; mq

/-- The sentinels are waited for, with the time that is given, and then the notifier is emptied. -/
def waitUpdates (n : Nat) (sentinels : V) (q : V) (timeout0 : O) : M (V) := do
  let timeout := dflt timeout0 V.none
  let _ ← call "wait" [sentinels] [(cs "timeout", timeout)]
  loopW (fun _ => emptyOut q) n ()
def WaitUpdatesAt (n : Nat) (sentinels : V) (q : V) (timeout0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ timeout : V, Arg timeout0 V.none timeout → On (w.ask "wait" [sentinels] s [(cs "timeout", timeout)]) y fun _ s =>
  LoopW (fun _ s x => EmptyOutAt q w s x) y n () s
theorem waitUpdates_iff {n : Nat} {sentinels : V} {q : V} {timeout0 : O} {w s y} : WaitUpdatesAt n sentinels q timeout0 w s y ↔ y = waitUpdates n sentinels q timeout0 w s := by
  unfold WaitUpdatesAt waitUpdates; simp only [arg_all]; mq

theorem waitUpdates_settled (a b : V) (t : O) : Settled fun n => waitUpdates n a b t := settled fun n => by unfold waitUpdates; more
/-- time.sleep(timeout); the other two are not looked at. -/
def tpWait (sentinels : V) (q : V) (timeout : V) : M (V) := do
  let _ ← call "time.sleep" [timeout]
  return V.none
def TpWaitAt (sentinels : V) (q : V) (timeout : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "time.sleep" [timeout] s) y fun _ s =>
  y = (.ok V.none, s)
theorem tpWait_iff {sentinels : V} {q : V} {timeout : V} {w s y} : TpWaitAt sentinels q timeout w s y ↔ y = tpWait sentinels q timeout w s := by
  unfold TpWaitAt tpWait; mq

/-- `thread._state == RUN or (cache and thread._state != TERMINATE)` -/
def goesOn (t : V) (cache : V) : M (V) := do
  let a ← method "._state" t []
  let b ← eqV a (st "RUN")
  ifV b (return (V.bool true)) (ifV cache (do let a ← method "._state" t []; let b ← neV a (st "TERMINATE"); ifV b (return (V.bool true)) (return (V.bool false))) (return (V.bool false)))
def GoesOnAt (t : V) (cache : V) (w : World) (s : S) (y : R (V)) : Prop := Got (Method "._state" t [] [] w s) y fun a s =>
  Got (Wb.EqV a (st "RUN") w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok (V.bool true), s)) fun s => IfV cache w s y (fun s => Got (Method "._state" t [] [] w s) y fun a s =>
  Got (NeV a (st "TERMINATE") w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok (V.bool true), s)) fun s => y = (.ok (V.bool false), s)) fun s => y = (.ok (V.bool false), s)
theorem goesOn_iff {t : V} {cache : V} {w s y} : GoesOnAt t cache w s y ↔ y = goesOn t cache w s := by
  unfold GoesOnAt goesOn; mq

/-- One turn: the workers are maintained, and then the sentinels of the workers, those that were given and the notifier are waited for. -/
def keepTurn (n : Nat) (t : V) (cache : V) (ctx : V) (process : V) (processes : V) (pool : V) (inq : V) (outq : V) (init : V) (initargs : V) (maxtasks : V) (wrap : V) (sentinels : V) (q : V) : M (Unit ⊕ V) := do
  let b ← goesOn t cache
  if b = .bool true then (do let _ ← call "cls._maintain_pool" [ctx, process, processes, pool, inq, outq, init, initargs, maxtasks, wrap]; let l ← call "cls._get_worker_sentinels" [pool]; let l ← gather (noStar l) n l; let k ← gather (noStar sentinels) n sentinels; let _ ← call "cls._wait_for_updates" [V.list (l ++ k), q]; return (Sum.inl ())) else (return (Sum.inr V.none))
def KeepTurnAt (n : Nat) (t : V) (cache : V) (ctx : V) (process : V) (processes : V) (pool : V) (inq : V) (outq : V) (init : V) (initargs : V) (maxtasks : V) (wrap : V) (sentinels : V) (q : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := Got (GoesOnAt t cache w s) y fun b s =>
  (b = .bool true → On (w.ask "cls._maintain_pool" [ctx, process, processes, pool, inq, outq, init, initargs, maxtasks, wrap] s) y fun _ s =>
  On (w.ask "cls._get_worker_sentinels" [pool] s) y fun l s =>
  Got (Gathered (noStar l) n l w s) y fun l s =>
  Got (Gathered (noStar sentinels) n sentinels w s) y fun k s =>
  On (w.ask "cls._wait_for_updates" [V.list (l ++ k), q] s) y fun _ s =>
  y = (.ok (Sum.inl ()), s)) ∧ (¬(b = .bool true) → y = (.ok (Sum.inr V.none), s))
theorem keepTurn_iff {n : Nat} {t : V} {cache : V} {ctx : V} {process : V} {processes : V} {pool : V} {inq : V} {outq : V} {init : V} {initargs : V} {maxtasks : V} {wrap : V} {sentinels : V} {q : V} {w s y} : KeepTurnAt n t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q w s y ↔ y = keepTurn n t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q w s := by
  unfold KeepTurnAt keepTurn; mq

/-- All the turns -/
def KeepAll (n : Nat) (t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q : V) (w : World) (s : S) (y : R V) : Prop := LoopW (fun _ s x => KeepTurnAt n t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q w s x) y n () s
theorem keepAll_iff {n t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q w s y} : KeepAll n t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q w s y ↔ y = loopW (fun _ => keepTurn n t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q) n () w s := loopW_iff (fun _ _ _ => keepTurn_iff) _ _ _
/-- The thread that keeps the workers: turns while it goes on, and then a None for the thread of the tasks -/
def handleWorkers (n : Nat) (cache : V) (tasks : V) (ctx : V) (process : V) (processes : V) (pool : V) (inq : V) (outq : V) (init : V) (initargs : V) (maxtasks : V) (wrap : V) (sentinels : V) (q : V) : M (V) := do
  let t ← call "threading.current_thread" []
  let _ ← loopW (fun _ => keepTurn n t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q) n ()
  let _ ← method "put" tasks [.none]
  let _ ← call "util.debug" [st "worker handler exiting"]
  return V.none
def HandleWorkersAt (n : Nat) (cache : V) (tasks : V) (ctx : V) (process : V) (processes : V) (pool : V) (inq : V) (outq : V) (init : V) (initargs : V) (maxtasks : V) (wrap : V) (sentinels : V) (q : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "threading.current_thread" [] s) y fun t s =>
  Got (KeepAll n t cache ctx process processes pool inq outq init initargs maxtasks wrap sentinels q w s) y fun _ s =>
  Got (Method "put" tasks [.none] [] w s) y fun _ s =>
  On (w.ask "util.debug" [st "worker handler exiting"] s) y fun _ s =>
  y = (.ok V.none, s)
theorem handleWorkers_iff {n : Nat} {cache : V} {tasks : V} {ctx : V} {process : V} {processes : V} {pool : V} {inq : V} {outq : V} {init : V} {initargs : V} {maxtasks : V} {wrap : V} {sentinels : V} {q : V} {w s y} : HandleWorkersAt n cache tasks ctx process processes pool inq outq init initargs maxtasks wrap sentinels q w s y ↔ y = handleWorkers n cache tasks ctx process processes pool inq outq init initargs maxtasks wrap sentinels q w s := by
  unfold HandleWorkersAt handleWorkers; mq

theorem handleWorkers_settled (cache tasks ctx process processes pool inq outq init initargs maxtasks wrap sentinels q : V) : Settled fun n => handleWorkers n cache tasks ctx process processes pool inq outq init initargs maxtasks wrap sentinels q := settled fun n => by unfold handleWorkers keepTurn; more
/-! ### _handle_tasks (:528-571) -/
/-- `v[:2]` of a task: of a tuple, a list and a text the first two; an object is asked, and a number and None are not subscriptable. -/
def firstTwo (v : V) (kw : List (T × V)) : M V := onSome (tupleOf v) (fun l => return tup (l.take 2)) <| onSome (listOf v) (fun l => return V.list (l.take 2)) <| onSome (textOf v) (fun t => return .str (t.take 2)) <| if (numOf v).isSome = true ∨ (Dt.Ut.fltOf v).isSome = true ∨ v = .none then raise (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))) else if known v = true then raise badShape else call "[:2]" [v] kw
def FirstTwo (v : V) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop := OnSome (tupleOf v) (fun l => y = (.ok (tup (l.take 2)), s)) <| OnSome (listOf v) (fun l => y = (.ok (V.list (l.take 2)), s)) <| OnSome (textOf v) (fun t => y = (.ok (.str (t.take 2)), s)) (((numOf v).isSome = true ∨ (Dt.Ut.fltOf v).isSome = true ∨ v = .none → y = (.error (typeX (cs "'" ++ (kindOf v ++ cs "' object is not subscriptable"))), s)) ∧ (¬((numOf v).isSome = true ∨ (Dt.Ut.fltOf v).isSome = true ∨ v = .none) → (known v = true → y = (.error badShape, s)) ∧ (¬known v = true → y = w.ask "[:2]" [v] s kw)))
theorem firstTwo_iff {v kw w s y} : FirstTwo v kw w s y ↔ y = firstTwo v kw w s := onSome_iff (fun _ => Iff.rfl) (onSome_iff (fun _ => Iff.rfl) (onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl))))
/-- `cache[k]`, for the cache of a pool, an object -/
def cached (c k : V) (kw : List (T × V)) : M V := if known c = true then raise badShape else call "[]" [c, k] kw
def Cached (c k : V) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop := (known c = true → y = (.error badShape, s)) ∧ (¬known c = true → y = w.ask "[]" [c, k] s kw)
theorem cached_iff {c k kw w s y} : Cached c k kw w s y ↔ y = cached c k kw w s := by unfold cached; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `cache[job]._set(i, obj)`; a KeyError, of the cache or of _set, is passed over. -/
def tellCache (cache : V) (job : V) (i : V) (obj : V) (kw : List (T × V)) : M (V) := do
  tryX (do let c ← cached cache job kw; let _ ← method "_set" c [i, obj] kw; return V.none) ["KeyError"] fun _ => (return V.none)
def TellCacheAt (cache : V) (job : V) (i : V) (obj : V) (kw : List (T × V)) (w : World) (s : S) (y : R (V)) : Prop := Tried (fun z0 : R V => Got (Cached cache job kw w s) z0 fun c s =>
  Got (Method "_set" c [i, obj] kw w s) z0 fun _ s =>
  z0 = (.ok V.none, s)) ["KeyError"] y (fun _ s => y = (.ok V.none, s)) fun v s => y = (.ok v, s)
theorem tellCache_iff {cache : V} {job : V} {i : V} {obj : V} {kw : List (T × V)} {w s y} : TellCacheAt cache job i obj kw w s y ↔ y = tellCache cache job i obj kw w s := by
  unfold TellCacheAt tellCache; mq

/-- `put(task)`; after an Exception the result of the task is a failure with it. -/
def sendTask (put : V) (cache : V) (task : V) : M (V) := do
  tryK (applyV put [task]) ["Exception"] (fun e => (do let p ← firstTwo task (within e); let q ← unpack2 p; let job := q.1; let i := q.2; let _ ← tellCache cache job i (tup [.bool false, excV e]) (within e); return V.none)) fun _ => (return V.none)
def SendTaskAt (put : V) (cache : V) (task : V) (w : World) (s : S) (y : R (V)) : Prop := Tried (fun z0 => ApplyAt put [task] w s z0) ["Exception"] y (fun e s => Got (FirstTwo task (within e) w s) y fun p s =>
  Unpack2 p w s y fun job i s =>
  Got (TellCacheAt cache job i (tup [.bool false, excV e]) (within e) w s) y fun _ s =>
  y = (.ok V.none, s)) fun _ s => y = (.ok V.none, s)
theorem sendTask_iff {put : V} {cache : V} {task : V} {w s y} : SendTaskAt put cache task w s y ↔ y = sendTask put cache task w s := by
  unfold SendTaskAt sendTask; mq

/-- One task of a sequence: none is the end of all when the thread is not to run any more. The state is what is left, and the task that was the last one (None before the first). -/
def taskTurn (t put cache : V) (p : Src × V) : M ((Src × V) ⊕ Option V) := do
  let r ← takeS p.1
  onSome r (fun x => do
    let a ← method "._state" t []
    let b ← neV a (st "RUN")
    ifV b (do let _ ← call "util.debug" [st "task handler found thread._state != RUN"]; return Sum.inr none) (do let _ ← sendTask put cache x.1; return Sum.inl (x.2, x.1))) (return Sum.inr (some p.2))
def TaskTurn (t put cache : V) (p : Src × V) (w : World) (s : S) (y : R ((Src × V) ⊕ Option V)) : Prop := Got (fun z => TakeS w s z p.1) y fun r s => OnSome r (fun x =>
  Got (Method "._state" t [] [] w s) y fun a s => Got (NeV a (st "RUN") w s) y fun b s => IfV b w s y
    (fun s => On (w.ask "util.debug" [st "task handler found thread._state != RUN"] s) y fun _ s => y = (.ok (Sum.inr none), s))
    fun s => Got (SendTaskAt put cache x.1 w s) y fun _ s => y = (.ok (Sum.inl (x.2, x.1)), s)) (y = (.ok (Sum.inr (some p.2)), s))
theorem taskTurn_iff {t put cache p w s y} : TaskTurn t put cache p w s y ↔ y = taskTurn t put cache p w s := by
  unfold TaskTurn taskTurn; rw [bind_run]
  exact got_iff (fun _ => takeS_iff) fun _ _ => onSome_iff (fun _ => by mq) Iff.rfl
/-- `iter(get, None)`: one more answer of get; none after a None, and after a StopIteration of get -/
def nextSeq (get : V) : M (Option V) := tryX (do
  let x ← call "call" [get]
  let b ← eqV .none x
  ifV b (return none) (return some x)) ["StopIteration"] fun _ => return none
def NextSeq (get : V) (w : World) (s : S) (y : R (Option V)) : Prop := Tried (fun z => On (w.ask "call" [get] s) z fun x s => Got (Wb.EqV .none x w s) z fun b s => IfV b w s z (fun s => z = (.ok none, s)) fun s => z = (.ok (some x), s)) ["StopIteration"] y (fun _ s => y = (.ok none, s)) fun v s => y = (.ok v, s)
theorem nextSeq_iff {get w s y} : NextSeq get w s y ↔ y = nextSeq get w s := by unfold NextSeq nextSeq; mq
/-- One turn over the queue of the tasks: false is the end by a break, true the end by the sentinel. -/
def seqTurn (n : Nat) (t get put cache : V) : M (Unit ⊕ V) := do
  let r ← nextSeq get
  onSome r (fun x => do
    let q ← unpack2 x; let sq := q.1; let last := q.2
    let i ← openS sq
    let r ← loopW (taskTurn t put cache) n (i, .none)
    onSome r (fun task => ifV last (do
        let _ ← call "util.debug" [st "doing set_length()"]
        let i ← ifV task (nthM task 1) (return .int (-1))
        let i ← addM i (.int 1)
        let _ ← applyV last [i]
        return Sum.inl ()) (return Sum.inl ())) (return Sum.inr (.bool false))) (do let _ ← call "util.debug" [st "task handler got sentinel"]; return Sum.inr (.bool true))
def SeqTurn (n : Nat) (t get put cache : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := Got (NextSeq get w s) y fun r s => OnSome r (fun x => Unpack2 x w s y fun sq last s => Got (OpenS sq w s) y fun i s =>
  Got (fun z => LoopW (fun p s x => TaskTurn t put cache p w s x) z n (i, .none) s) y fun r s => OnSome r (fun task => IfV last w s y (fun s =>
      On (w.ask "util.debug" [st "doing set_length()"] s) y fun _ s =>
      Got (fun z => IfV task w s z (fun s => NthAt task 1 w s z) fun s => z = (.ok (.int (-1)), s)) y fun i s =>
      Got (AddAt i (.int 1) w s) y fun i s =>
      Got (ApplyAt last [i] w s) y fun _ s => y = (.ok (Sum.inl ()), s)) fun s => y = (.ok (Sum.inl ()), s)) (y = (.ok (Sum.inr (.bool false)), s)))
  (On (w.ask "util.debug" [st "task handler got sentinel"] s) y fun _ s => y = (.ok (Sum.inr (.bool true)), s))
theorem seqTurn_iff {n t get put cache w s y} : SeqTurn n t get put cache w s y ↔ y = seqTurn n t get put cache w s := by
  unfold SeqTurn seqTurn; rw [bind_run]
  refine got_iff (fun _ => nextSeq_iff) fun _ _ => onSome_iff (fun _ => ?_) (by mq)
  rw [bind_run]; refine unpack2_iff fun _ _ _ => ?_
  simp only [bind_run]
  exact got_iff (fun _ => openS_iff) fun _ _ => got_iff (fun _ => loopW_iff (fun p s x => taskTurn_iff (t := t) (put := put) (cache := cache) (w := w) (p := p) (s := s) (y := x)) _ _ _) fun _ _ => onSome_iff (fun _ => by mq) Iff.rfl
theorem seqTurn_le {n t get put cache} : Le (seqTurn n t get put cache) (seqTurn (n + 1) t get put cache) := by unfold seqTurn; more
def noCall : X := typeX (cs "iter(v, w): v must be callable")
def SeqAll (n : Nat) (t get put cache : V) (w : World) (s : S) (y : R V) : Prop := LoopW (fun _ s x => SeqTurn n t get put cache w s x) y n () s
theorem seqAll_iff {n t get put cache w s y} : SeqAll n t get put cache w s y ↔ y = loopW (fun _ => seqTurn n t get put cache) n () w s := loopW_iff (fun _ _ _ => seqTurn_iff) _ _ _
/-- The sentinels at the end: one for the thread of the results, and one for each worker; an OSError ends this. -/
def sentinels3 (n : Nat) (put : V) (outq : V) (pool : V) : M (V) := do
  tryX (do let _ ← call "util.debug" [st "task handler sending sentinel to result handler"]; let _ ← method "put" outq [.none]; let _ ← call "util.debug" [st "task handler sending sentinel to workers"]; forL pool (fun _ a => do let _ ← applyV put [.none]; return a) n .none) ["OSError"] fun e => (do let _ ← call "util.debug" [st "task handler got OSError when sending sentinels"] (within e); return V.none)
def Sentinels3At (n : Nat) (put : V) (outq : V) (pool : V) (w : World) (s : S) (y : R (V)) : Prop := Tried (fun z0 : R V => On (w.ask "util.debug" [st "task handler sending sentinel to result handler"] s) z0 fun _ s =>
  Got (Method "put" outq [.none] [] w s) z0 fun _ s =>
  On (w.ask "util.debug" [st "task handler sending sentinel to workers"] s) z0 fun _ s =>
  ForL pool (fun _ a s z => Got (ApplyAt put [.none] w s) z fun _ s => z = (.ok a, s)) n .none w s z0) ["OSError"] y (fun e s => On (w.ask "util.debug" [st "task handler got OSError when sending sentinels"] s (within e)) y fun _ s =>
  y = (.ok V.none, s)) fun v s => y = (.ok v, s)
theorem sentinels3_iff {n : Nat} {put : V} {outq : V} {pool : V} {w s y} : Sentinels3At n put outq pool w s y ↔ y = sentinels3 n put outq pool w s := by
  unfold Sentinels3At sentinels3; mq

def NoCall (g : V) (_ : World) (s : S) (y : R V) : Prop := (known g = true → y = (.error noCall, s)) ∧ (¬known g = true → y = (.ok .none, s))
theorem noCall_iff {g w s y} : NoCall g w s y ↔ y = (if known g = true then raise noCall else return .none : M V) w s := by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- The thread that sends the tasks: each sequence of the queue in turn, and then the sentinels -/
def handleTasks (n : Nat) (tasks : V) (put : V) (outq : V) (pool : V) (cache : V) : M (V) := do
  let t ← call "threading.current_thread" []
  let g ← method ".get" tasks []
  let _ ← (if known g = true then raise noCall else return .none : M V)
  let _ ← loopW (fun _ => seqTurn n t g put cache) n ()
  let _ ← sentinels3 n put outq pool
  let _ ← call "util.debug" [st "task handler exiting"]
  return V.none
def HandleTasksAt (n : Nat) (tasks : V) (put : V) (outq : V) (pool : V) (cache : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "threading.current_thread" [] s) y fun t s =>
  Got (Method ".get" tasks [] [] w s) y fun g s =>
  Got (NoCall g w s) y fun _ s =>
  Got (SeqAll n t g put cache w s) y fun _ s =>
  Got (Sentinels3At n put outq pool w s) y fun _ s =>
  On (w.ask "util.debug" [st "task handler exiting"] s) y fun _ s =>
  y = (.ok V.none, s)
theorem handleTasks_iff {n : Nat} {tasks : V} {put : V} {outq : V} {pool : V} {cache : V} {w s y} : HandleTasksAt n tasks put outq pool cache w s y ↔ y = handleTasks n tasks put outq pool cache w s := by
  unfold HandleTasksAt handleTasks; mq

theorem handleTasks_settled (a b c d e : V) : Settled fun n => handleTasks n a b c d e := settled fun n => by
  unfold handleTasks sentinels3
  repeat' first | with_reducible exact le_refl _ | refine loopW_le (fun _ => seqTurn_le) _ _ | refine le_bind ?_ (fun _ => ?_) | refine le_ite ?_ ?_ | refine le_try (by decide) ?_ (fun _ => ?_) | refine forL_le (fun _ _ => ?_)
/-! ### _handle_results (:574-631) -/
/-- One turn of the first loop: true is the end by a sentinel or by TERMINATE, and false the end of the thread -/
def resultTurn (t : V) (get : V) (cache : V) : M (Unit ⊕ V) := do
  tryK (applyV get []) ["OSError", "EOFError"] (fun e => (do let _ ← call "util.debug" [st "result handler got EOFError/OSError -- exiting"] (within e); return (Sum.inr (.bool false)))) fun task => (do let a ← method "._state" t []; let b ← neV a (st "RUN"); ifV b (do let a ← method "._state" t []; let b ← eqV a (st "TERMINATE"); ifV b (do let _ ← call "util.debug" [st "result handler found thread._state=TERMINATE"]; return (Sum.inr (.bool true))) (raise (builtinX "AssertionError" [] (cs "Thread not in TERMINATE")))) (if task = .none then (do let _ ← call "util.debug" [st "result handler got sentinel"]; return (Sum.inr (.bool true))) else (do let q ← unpack3 task; let job := q.1; let i := q.2.1; let obj := q.2.2; let _ ← tellCache cache job i obj []; return (Sum.inl ()))))
def ResultTurnAt (t : V) (get : V) (cache : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := Tried (fun z0 => ApplyAt get [] w s z0) ["OSError", "EOFError"] y (fun e s => On (w.ask "util.debug" [st "result handler got EOFError/OSError -- exiting"] s (within e)) y fun _ s =>
  y = (.ok (Sum.inr (.bool false)), s)) fun task s => Got (Method "._state" t [] [] w s) y fun a s =>
  Got (NeV a (st "RUN") w s) y fun b s =>
  IfV b w s y (fun s => Got (Method "._state" t [] [] w s) y fun a s =>
  Got (Wb.EqV a (st "TERMINATE") w s) y fun b s =>
  IfV b w s y (fun s => On (w.ask "util.debug" [st "result handler found thread._state=TERMINATE"] s) y fun _ s =>
  y = (.ok (Sum.inr (.bool true)), s)) fun s => y = (.error (builtinX "AssertionError" [] (cs "Thread not in TERMINATE")), s)) fun s => (task = .none → On (w.ask "util.debug" [st "result handler got sentinel"] s) y fun _ s =>
  y = (.ok (Sum.inr (.bool true)), s)) ∧ (¬(task = .none) → Unpack3 task w s y fun job i obj s =>
  Got (TellCacheAt cache job i obj [] w s) y fun _ s =>
  y = (.ok (Sum.inl ()), s))
theorem resultTurn_iff {t : V} {get : V} {cache : V} {w s y} : ResultTurnAt t get cache w s y ↔ y = resultTurn t get cache w s := by
  unfold ResultTurnAt resultTurn; mq

/-- One turn of the second loop, while the cache has jobs and the thread is not TERMINATE; a sentinel is passed over. -/
def drainTurn (t : V) (get : V) (cache : V) : M (Unit ⊕ V) := do
  let b ← (ifV cache (do let a ← method "._state" t []; let b ← neV a (st "TERMINATE"); ifV b (return (V.bool true)) (return (V.bool false))) (return (V.bool false)))
  if b = .bool true then (tryK (applyV get []) ["OSError", "EOFError"] (fun e => (do let _ ← call "util.debug" [st "result handler got EOFError/OSError -- exiting"] (within e); return (Sum.inr (.bool false)))) fun task => (if task = .none then (do let _ ← call "util.debug" [st "result handler ignoring extra sentinel"]; return (Sum.inl ())) else (do let q ← unpack3 task; let job := q.1; let i := q.2.1; let obj := q.2.2; let _ ← tellCache cache job i obj []; return (Sum.inl ())))) else (return (Sum.inr (.bool true)))
def DrainTurnAt (t : V) (get : V) (cache : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := Got (fun z0 => IfV cache w s z0 (fun s => Got (Method "._state" t [] [] w s) z0 fun a s =>
  Got (NeV a (st "TERMINATE") w s) z0 fun b s =>
  IfV b w s z0 (fun s => z0 = (.ok (V.bool true), s)) fun s => z0 = (.ok (V.bool false), s)) fun s => z0 = (.ok (V.bool false), s)) y fun b s =>
  (b = .bool true → Tried (fun z0 => ApplyAt get [] w s z0) ["OSError", "EOFError"] y (fun e s => On (w.ask "util.debug" [st "result handler got EOFError/OSError -- exiting"] s (within e)) y fun _ s =>
  y = (.ok (Sum.inr (.bool false)), s)) fun task s => (task = .none → On (w.ask "util.debug" [st "result handler ignoring extra sentinel"] s) y fun _ s =>
  y = (.ok (Sum.inl ()), s)) ∧ (¬(task = .none) → Unpack3 task w s y fun job i obj s =>
  Got (TellCacheAt cache job i obj [] w s) y fun _ s =>
  y = (.ok (Sum.inl ()), s))) ∧ (¬(b = .bool true) → y = (.ok (Sum.inr (.bool true)), s))
theorem drainTurn_iff {t : V} {get : V} {cache : V} {w s y} : DrainTurnAt t get cache w s y ↔ y = drainTurn t get cache w s := by
  unfold DrainTurnAt drainTurn; mq

/-- One of ten turns: what is ready is taken out -/
def roomTurn (get : V) (outq : V) : M (V) := do
  let p ← method "._reader" outq []
  let b ← method "poll" p []
  ifV b (do let _ ← applyV get []; return (V.bool true)) (return (V.bool false))
def RoomTurnAt (get : V) (outq : V) (w : World) (s : S) (y : R (V)) : Prop := Got (Method "._reader" outq [] [] w s) y fun p s =>
  Got (Method "poll" p [] [] w s) y fun b s =>
  IfV b w s y (fun s => Got (ApplyAt get [] w s) y fun _ s =>
  y = (.ok (V.bool true), s)) fun s => y = (.ok (V.bool false), s)
theorem roomTurn_iff {get : V} {outq : V} {w s y} : RoomTurnAt get outq w s y ↔ y = roomTurn get outq w s := by
  unfold RoomTurnAt roomTurn; mq

def room (get outq : V) : Nat → M V | 0 => return .none | n + 1 => do let b ← roomTurn get outq; if b = .bool true then room get outq n else return .none
def Room (get outq : V) (w : World) (y : R V) : Nat → S → Prop | 0, s => y = (.ok .none, s) | n + 1, s => Got (RoomTurnAt get outq w s) y fun b s => (b = .bool true → Room get outq w y n s) ∧ (¬b = .bool true → y = (.ok .none, s))
theorem room_iff {get outq w y} : ∀ n s, Room get outq w y n s ↔ y = room get outq n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by unfold Room room; rw [bind_run]; exact got_iff (fun _ => roomTurn_iff) fun _ _ => by rw [ite_run]; exact if_iff (room_iff n _) Iff.rfl
def TenTurns (get outq : V) (w : World) (s : S) (y : R V) : Prop := Room get outq w y 10 s
theorem tenTurns_iff {get outq w s y} : TenTurns get outq w s y ↔ y = room get outq 10 w s := room_iff _ _
def ResultAll (n : Nat) (t get cache : V) (w : World) (s : S) (y : R V) : Prop := LoopW (fun _ s x => ResultTurnAt t get cache w s x) y n () s
theorem resultAll_iff {n t get cache w s y} : ResultAll n t get cache w s y ↔ y = loopW (fun _ => resultTurn t get cache) n () w s := loopW_iff (fun _ _ _ => resultTurn_iff) _ _ _
def DrainAll (n : Nat) (t get cache : V) (w : World) (s : S) (y : R V) : Prop := LoopW (fun _ s x => DrainTurnAt t get cache w s x) y n () s
theorem drainAll_iff {n t get cache w s y} : DrainAll n t get cache w s y ↔ y = loopW (fun _ => drainTurn t get cache) n () w s := loopW_iff (fun _ _ _ => drainTurn_iff) _ _ _
/-- The thread that takes the results: the two loops, room in the queue for the sentinels, and a last line in the log with the size of the cache -/
def handleResults (n : Nat) (outq : V) (get : V) (cache : V) : M (V) := do
  let t ← call "threading.current_thread" []
  let a ← loopW (fun _ => resultTurn t get cache) n ()
  if a = .bool true then (do let a ← loopW (fun _ => drainTurn t get cache) n (); if a = .bool true then (do let b ← hasN outq "_reader"; let _ ← (ifV b (do let _ ← call "util.debug" [st "ensuring that outqueue is not full"]; tryX (room get outq 10) ["OSError", "EOFError"] fun _ => (return V.none)) (return V.none)); let k ← lenM cache; let a ← method "._state" t []; let _ ← call "util.debug" [st "result handler exiting: len(cache)=%s, thread._state=%s", k, a]; return V.none) else (return V.none)) else (return V.none)
def HandleResultsAt (n : Nat) (outq : V) (get : V) (cache : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "threading.current_thread" [] s) y fun t s =>
  Got (ResultAll n t get cache w s) y fun a s =>
  (a = .bool true → Got (DrainAll n t get cache w s) y fun a s =>
  (a = .bool true → Got (HasN outq "_reader" w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => On (w.ask "util.debug" [st "ensuring that outqueue is not full"] s) z0 fun _ s =>
  Tried (fun z1 : R V => TenTurns get outq w s z1) ["OSError", "EOFError"] z0 (fun _ s => z0 = (.ok V.none, s)) fun v s => z0 = (.ok v, s)) fun s => z0 = (.ok V.none, s)) y fun _ s =>
  Got (LenAt cache w s) y fun k s =>
  Got (Method "._state" t [] [] w s) y fun a s =>
  On (w.ask "util.debug" [st "result handler exiting: len(cache)=%s, thread._state=%s", k, a] s) y fun _ s =>
  y = (.ok V.none, s)) ∧ (¬(a = .bool true) → y = (.ok V.none, s))) ∧ (¬(a = .bool true) → y = (.ok V.none, s))
theorem handleResults_iff {n : Nat} {outq : V} {get : V} {cache : V} {w s y} : HandleResultsAt n outq get cache w s y ↔ y = handleResults n outq get cache w s := by
  unfold HandleResultsAt handleResults; mq

theorem handleResults_settled (a b c : V) : Settled fun n => handleResults n a b c := settled fun n => by unfold handleResults; more
/-! ### _help_stuff_finish (:672-678, :946-954), _terminate_pool (:681-732) -/
/-- One turn: while the thread of the tasks lives and something is in the pipe, it is taken out. -/
def helpTurn (inq : V) (h : V) : M (Unit ⊕ V) := do
  let b ← method "is_alive" h []
  let b ← (ifV b (do let p ← method "._reader" inq []; method "poll" p []) (return (V.bool false)))
  ifV b (do let p ← method "._reader" inq []; let _ ← method "recv" p []; let _ ← call "time.sleep" [.int 0]; return (Sum.inl ())) (return (Sum.inr V.none))
def HelpTurnAt (inq : V) (h : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := Got (Method "is_alive" h [] [] w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => Got (Method "._reader" inq [] [] w s) z0 fun p s =>
  Method "poll" p [] [] w s z0) fun s => z0 = (.ok (V.bool false), s)) y fun b s =>
  IfV b w s y (fun s => Got (Method "._reader" inq [] [] w s) y fun p s =>
  Got (Method "recv" p [] [] w s) y fun _ s =>
  On (w.ask "time.sleep" [.int 0] s) y fun _ s =>
  y = (.ok (Sum.inl ()), s)) fun s => y = (.ok (Sum.inr V.none), s)
theorem helpTurn_iff {inq : V} {h : V} {w s y} : HelpTurnAt inq h w s y ↔ y = helpTurn inq h w s := by
  unfold HelpTurnAt helpTurn; mq

/-- The lock of the pipe is taken and not given back, and then the pipe is emptied; size is not looked at. -/
def helpFinish (n : Nat) (inq : V) (h : V) (size : V) : M (V) := do
  let _ ← call "util.debug" [st "removing tasks from inqueue until task handler finished"]
  let l ← method "._rlock" inq []
  let _ ← method "acquire" l []
  loopW (fun _ => helpTurn inq h) n ()
def HelpFinishAt (n : Nat) (inq : V) (h : V) (size : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "util.debug" [st "removing tasks from inqueue until task handler finished"] s) y fun _ s =>
  Got (Method "._rlock" inq [] [] w s) y fun l s =>
  Got (Method "acquire" l [] [] w s) y fun _ s =>
  LoopW (fun _ s x => HelpTurnAt inq h w s x) y n () s
theorem helpFinish_iff {n : Nat} {inq : V} {h : V} {size : V} {w s y} : HelpFinishAt n inq h size w s y ↔ y = helpFinish n inq h size w s := by
  unfold HelpFinishAt helpFinish; mq

theorem helpFinish_settled (a b c : V) : Settled fun n => helpFinish n a b c := settled fun n => by unfold helpFinish; more
/-- `inqueue.get(block=False)` again and again -/
def getAll (inq : V) : M (Unit ⊕ V) := do
  let _ ← method "get" inq [] [(cs "block", .bool false)]
  return (Sum.inl ())
def GetAllAt (inq : V) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := Got (Method "get" inq [] [(cs "block", .bool false)] w s) y fun _ s =>
  y = (.ok (Sum.inl ()), s)
theorem getAll_iff {inq : V} {w s y} : GetAllAt inq w s y ↔ y = getAll inq w s := by
  unfold GetAllAt getAll; mq

/-- The queue is emptied up to its queue.Empty, and then it gets a None for each of the size workers. -/
def tpHelpFinish (n : Nat) (inq : V) (h : V) (size : V) : M (V) := do
  let _ ← (tryX (loopW (fun _ => getAll inq) n ()) ["Empty"] fun _ => (return V.none))
  let i ← toIndex size
  times (method "put" inq [.none]) i.toNat
def TpHelpFinishAt (n : Nat) (inq : V) (h : V) (size : V) (w : World) (s : S) (y : R (V)) : Prop := Got (fun z0 => Tried (fun z1 : R V => LoopW (fun _ s x => GetAllAt inq w s x) z1 n () s) ["Empty"] z0 (fun _ s => z0 = (.ok V.none, s)) fun v s => z0 = (.ok v, s)) y fun _ s =>
  Got (ToIndex size w s) y fun i s =>
  Times (fun s z => Method "put" inq [.none] [] w s z) y i.toNat s
theorem tpHelpFinish_iff {n : Nat} {inq : V} {h : V} {size : V} {w s y} : TpHelpFinishAt n inq h size w s y ↔ y = tpHelpFinish n inq h size w s := by
  unfold TpHelpFinishAt tpHelpFinish; simp only [bind_run]
  exact got_iff (fun _ => by mq) fun _ _ => got_iff (fun _ => toIndex_iff) fun _ _ => times_iff (fun _ _ => method_iff) _ _

theorem tpHelpFinish_settled (a b c : V) : Settled fun n => tpHelpFinish n a b c := settled fun n => by unfold tpHelpFinish; more
/-- `"%d" % v` for the number of a process: an object is asked for its int. -/
def pidText (v : V) : M T := onSome (numOf v) (fun i => Dt.numT i) (if known v = true then raise (typeX (cs "format argument: %d requires a real number, not " ++ kindOf v)) else do let r ← call "%d" [v]; onSome (numOf r) (fun i => Dt.numT i) (raise badShape))
def PidText (v : V) (w : World) (s : S) (y : R T) : Prop := OnSome (numOf v) (fun i => Dt.IsNumT i s y fun t => y = (.ok t, s)) ((known v = true → y = (.error (typeX (cs "format argument: %d requires a real number, not " ++ kindOf v)), s)) ∧
  (¬known v = true → On (w.ask "%d" [v] s) y fun r s => OnSome (numOf r) (fun i => Dt.IsNumT i s y fun t => y = (.ok t, s)) (y = (.error badShape, s))))
theorem endN {i w s} {y : R T} : (Dt.IsNumT i s y fun t => y = (.ok t, s)) ↔ y = Dt.numT i w s := (Dt.isNumT_iff (w := w) (k := fun t s => (.ok t, s)) fun _ => Iff.rfl).trans (by rw [endT])
theorem pidText_iff {v w s y} : PidText v w s y ↔ y = pidText v w s := onSome_iff (fun _ => endN) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => onSome_iff (fun _ => endN) Iff.rfl))
/-- `pool and hasattr(pool[0], 'terminate')` -/
def canEnd (pool : V) : M (V) := do
  let b ← anyL pool
  ifV b (do let p ← atI pool 0; hasN p "terminate") (return (V.bool false))
def CanEndAt (pool : V) (w : World) (s : S) (y : R (V)) : Prop := Got (AnyL pool w s) y fun b s =>
  IfV b w s y (fun s => Got (AtI pool 0 w s) y fun p s =>
  HasN p "terminate" w s y) fun s => y = (.ok (V.bool false), s)
theorem canEnd_iff {pool : V} {w s y} : CanEndAt pool w s y ↔ y = canEnd pool w s := by
  unfold CanEndAt canEnd; mq

/-- `if p.exitcode is None: p.terminate()` -/
def endEach (p : V) (a : V) : M (V) := do
  let c ← method ".exitcode" p []
  if c = .none then (do let _ ← method "terminate" p []; return a) else (return a)
def EndEachAt (p : V) (a : V) (w : World) (s : S) (y : R (V)) : Prop := Got (Method ".exitcode" p [] [] w s) y fun c s =>
  (c = .none → Got (Method "terminate" p [] [] w s) y fun _ s =>
  y = (.ok a, s)) ∧ (¬(c = .none) → y = (.ok a, s))
theorem endEach_iff {p : V} {a : V} {w s y} : EndEachAt p a w s y ↔ y = endEach p a w s := by
  unfold EndEachAt endEach; mq

/-- A worker that is alive is joined. -/
def reapEach (p : V) (a : V) : M (V) := do
  let b ← method "is_alive" p []
  ifV b (do let i ← method ".pid" p []; let t ← pidText i; let _ ← call "util.debug" [.str (cs "cleaning up worker " ++ t)]; let _ ← method "join" p []; return a) (return a)
def ReapEachAt (p : V) (a : V) (w : World) (s : S) (y : R (V)) : Prop := Got (Method "is_alive" p [] [] w s) y fun b s =>
  IfV b w s y (fun s => Got (Method ".pid" p [] [] w s) y fun i s =>
  Got (PidText i w s) y fun t s =>
  On (w.ask "util.debug" [.str (cs "cleaning up worker " ++ t)] s) y fun _ s =>
  Got (Method "join" p [] [] w s) y fun _ s =>
  y = (.ok a, s)) fun s => y = (.ok a, s)
theorem reapEach_iff {p : V} {a : V} {w s y} : ReapEachAt p a w s y ↔ y = reapEach p a w s := by
  unfold ReapEachAt reapEach; mq

/-- `h.join()`, unless h is the thread that runs -/
def joinOther (h : V) : M (V) := do
  let c ← call "threading.current_thread" []
  if c = h then (return V.none) else (method "join" h [])
def JoinOtherAt (h : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "threading.current_thread" [] s) y fun c s =>
  (c = h → y = (.ok V.none, s)) ∧ (¬(c = h) → Method "join" h [] [] w s y)
theorem joinOther_iff {h : V} {w s y} : JoinOtherAt h w s y ↔ y = joinOther h w s := by
  unfold JoinOtherAt joinOther; mq

/-- The first half: the states and the sentinels -/
def tellThreads (inq : V) (outq : V) (pool : V) (q : V) (wh : V) (th : V) (rh : V) (cache : V) : M (V) := do
  let _ ← call "util.debug" [st "finalizing pool"]
  let _ ← setTo wh "_state" (st "TERMINATE")
  let _ ← method "put" q [.none]
  let _ ← setTo th "_state" (st "TERMINATE")
  let _ ← call "util.debug" [st "helping task handler/workers to finish"]
  let k ← sizeOf' pool
  let _ ← call "cls._help_stuff_finish" [inq, th, k]
  let b ← method "is_alive" rh []
  let b ← (ifV b (return (V.bool false)) (do let k ← lenM cache; neV k (.int 0)))
  ifV b (raise (builtinX "AssertionError" [] (cs "Cannot have cache with result_handler not alive"))) (do let _ ← setTo rh "_state" (st "TERMINATE"); let _ ← method "put" q [.none]; let _ ← method "put" outq [.none]; return V.none)
def TellThreadsAt (inq : V) (outq : V) (pool : V) (q : V) (wh : V) (th : V) (rh : V) (cache : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "util.debug" [st "finalizing pool"] s) y fun _ s =>
  Got (SetTo wh "_state" (st "TERMINATE") w s) y fun _ s =>
  Got (Method "put" q [.none] [] w s) y fun _ s =>
  Got (SetTo th "_state" (st "TERMINATE") w s) y fun _ s =>
  On (w.ask "util.debug" [st "helping task handler/workers to finish"] s) y fun _ s =>
  Got (SizeOf' pool w s) y fun k s =>
  On (w.ask "cls._help_stuff_finish" [inq, th, k] s) y fun _ s =>
  Got (Method "is_alive" rh [] [] w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => z0 = (.ok (V.bool false), s)) fun s => Got (LenAt cache w s) z0 fun k s =>
  NeV k (.int 0) w s z0) y fun b s =>
  IfV b w s y (fun s => y = (.error (builtinX "AssertionError" [] (cs "Cannot have cache with result_handler not alive")), s)) fun s => Got (SetTo rh "_state" (st "TERMINATE") w s) y fun _ s =>
  Got (Method "put" q [.none] [] w s) y fun _ s =>
  Got (Method "put" outq [.none] [] w s) y fun _ s =>
  y = (.ok V.none, s)
theorem tellThreads_iff {inq : V} {outq : V} {pool : V} {q : V} {wh : V} {th : V} {rh : V} {cache : V} {w s y} : TellThreadsAt inq outq pool q wh th rh cache w s y ↔ y = tellThreads inq outq pool q wh th rh cache w s := by
  unfold TellThreadsAt tellThreads; mq

/-- The second half: the thread of the workers is joined before the workers are terminated, then the other two threads, then the workers. -/
def reapAll (n : Nat) (pool : V) (wh : V) (th : V) (rh : V) : M (V) := do
  let _ ← call "util.debug" [st "joining worker handler"]
  let _ ← joinOther wh
  let b ← canEnd pool
  let _ ← (ifV b (do let _ ← call "util.debug" [st "terminating workers"]; forL pool endEach n .none) (return V.none))
  let _ ← call "util.debug" [st "joining task handler"]
  let _ ← joinOther th
  let _ ← call "util.debug" [st "joining result handler"]
  let _ ← joinOther rh
  let b ← canEnd pool
  ifV b (do let _ ← call "util.debug" [st "joining pool workers"]; let _ ← forL pool reapEach n .none; return V.none) (return V.none)
def ReapAllAt (n : Nat) (pool : V) (wh : V) (th : V) (rh : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "util.debug" [st "joining worker handler"] s) y fun _ s =>
  Got (JoinOtherAt wh w s) y fun _ s =>
  Got (CanEndAt pool w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => On (w.ask "util.debug" [st "terminating workers"] s) z0 fun _ s =>
  ForL pool (fun p a s z => EndEachAt p a w s z) n .none w s z0) fun s => z0 = (.ok V.none, s)) y fun _ s =>
  On (w.ask "util.debug" [st "joining task handler"] s) y fun _ s =>
  Got (JoinOtherAt th w s) y fun _ s =>
  On (w.ask "util.debug" [st "joining result handler"] s) y fun _ s =>
  Got (JoinOtherAt rh w s) y fun _ s =>
  Got (CanEndAt pool w s) y fun b s =>
  IfV b w s y (fun s => On (w.ask "util.debug" [st "joining pool workers"] s) y fun _ s =>
  Got (ForL pool (fun p a s z => ReapEachAt p a w s z) n .none w s) y fun _ s =>
  y = (.ok V.none, s)) fun s => y = (.ok V.none, s)
theorem reapAll_iff {n : Nat} {pool : V} {wh : V} {th : V} {rh : V} {w s y} : ReapAllAt n pool wh th rh w s y ↔ y = reapAll n pool wh th rh w s := by
  unfold ReapAllAt reapAll; mq

/-- _terminate_pool, the finalizer of a pool; the queue of the tasks is not looked at. -/
def terminatePool (n : Nat) (tasks : V) (inq : V) (outq : V) (pool : V) (q : V) (wh : V) (th : V) (rh : V) (cache : V) : M (V) := do
  let _ ← tellThreads inq outq pool q wh th rh cache
  reapAll n pool wh th rh
def TerminatePoolAt (n : Nat) (tasks : V) (inq : V) (outq : V) (pool : V) (q : V) (wh : V) (th : V) (rh : V) (cache : V) (w : World) (s : S) (y : R (V)) : Prop := Got (TellThreadsAt inq outq pool q wh th rh cache w s) y fun _ s =>
  ReapAllAt n pool wh th rh w s y
theorem terminatePool_iff {n : Nat} {tasks : V} {inq : V} {outq : V} {pool : V} {q : V} {wh : V} {th : V} {rh : V} {cache : V} {w s y} : TerminatePoolAt n tasks inq outq pool q wh th rh cache w s y ↔ y = terminatePool n tasks inq outq pool q wh th rh cache w s := by
  unfold TerminatePoolAt terminatePool; mq

theorem terminatePool_settled (a b c d e f g h i : V) : Settled fun n => terminatePool n a b c d e f g h i := settled fun n => by unfold terminatePool reapAll; more
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
