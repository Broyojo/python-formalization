import PyLean.TextLibs.Mp.Loops

/-! Lib/multiprocessing/pool.py: worker, _PoolCache and the workers of a Pool -/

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

/-- A sum type for a step of a loop: go on with a number, or end with it -/
abbrev Turn := Nat ⊕ V
/-! ### worker (:97-140) -/
/-- `(True, func(*args, **kwds))`, or `(False, e)`, where e is wrapped with its traceback when wrap is true and func is not _helper_reraises_exception -/
def doTask (n : Nat) (wrap : V) (f : V) (args : V) (kwds : V) : M (V) := do
  tryK (callAll n f args kwds) ["Exception"] (fun e => (ifV wrap (if f = cls "_helper_reraises_exception" then (return (tup [.bool false, excV e])) else (do let x ← call "ExceptionWithTraceback" [excV e, cls "traceback"] (within e); return (tup [.bool false, x]))) (return (tup [.bool false, excV e])))) fun r => (return (tup [.bool true, r]))
def DoTaskAt (n : Nat) (wrap : V) (f : V) (args : V) (kwds : V) (w : World) (s : S) (y : R (V)) : Prop := Tried (fun z0 => CallAll n f args kwds w s z0) ["Exception"] y (fun e s => IfV wrap w s y (fun s => (f = cls "_helper_reraises_exception" → y = (.ok (tup [.bool false, excV e]), s)) ∧ (¬(f = cls "_helper_reraises_exception") → On (w.ask "ExceptionWithTraceback" [excV e, cls "traceback"] s (within e)) y fun x s =>
  y = (.ok (tup [.bool false, x]), s))) fun s => y = (.ok (tup [.bool false, excV e]), s)) fun r s => y = (.ok (tup [.bool true, r]), s)
theorem doTask_iff {n : Nat} {wrap : V} {f : V} {args : V} {kwds : V} {w s y} : DoTaskAt n wrap f args kwds w s y ↔ y = doTask n wrap f args kwds w s := by
  unfold DoTaskAt doTask; mq

/-- `put((job, i, result))`; what cannot be sent is told by a MaybeEncodingError in its place, whose text goes to the log of util. -/
def sendBack (put : V) (job : V) (i : V) (res : V) : M (V) := do
  tryX (applyV put [tup [job, i, res]]) ["Exception"] fun e => (do let v ← nthM res 1; let m ← call "MaybeEncodingError" [excV e, v] (within e); let t ← call "str" [m] (within e); let t ← strN t; let _ ← call "util.debug" [.str (cs "Possible encoding error while sending result: " ++ t)] (within e); callK put [tup [job, i, tup [.bool false, m]]] (within e))
def SendBackAt (put : V) (job : V) (i : V) (res : V) (w : World) (s : S) (y : R (V)) : Prop := Tried (fun z0 : R V => ApplyAt put [tup [job, i, res]] w s z0) ["Exception"] y (fun e s => Got (NthAt res 1 w s) y fun v s =>
  On (w.ask "MaybeEncodingError" [excV e, v] s (within e)) y fun m s =>
  On (w.ask "str" [m] s (within e)) y fun t s =>
  StrN t w s y fun t s =>
  On (w.ask "util.debug" [.str (cs "Possible encoding error while sending result: " ++ t)] s (within e)) y fun _ s =>
  CallK put [tup [job, i, tup [.bool false, m]]] (within e) w s y) fun v s => y = (.ok v, s)
theorem sendBack_iff {put : V} {job : V} {i : V} {res : V} {w s y} : SendBackAt put job i res w s y ↔ y = sendBack put job i res w s := by
  unfold SendBackAt sendBack; mq

/-- One turn of the loop of worker, behind k tasks: no more turn after a None, an EOFError or an OSError of get -/
def workTurn (n : Nat) (get : V) (put : V) (wrap : V) (k : Nat) : M (Nat ⊕ V) := do
  tryK (applyV get []) ["EOFError", "OSError"] (fun e => (do let _ ← call "util.debug" [st "worker got EOFError or OSError -- exiting"] (within e); return (Sum.inr (.int k)))) fun task => (if task = .none then (do let _ ← call "util.debug" [st "worker got sentinel -- exiting"]; return (Sum.inr (.int k))) else (do let u ← fives task; let r ← doTask n wrap u.r u.v u.m; let _ ← sendBack put u.s u.n r; return (Sum.inl (k + 1))))
def WorkTurnAt (n : Nat) (get : V) (put : V) (wrap : V) (k : Nat) (w : World) (s : S) (y : R (Nat ⊕ V)) : Prop := Tried (fun z0 => ApplyAt get [] w s z0) ["EOFError", "OSError"] y (fun e s => On (w.ask "util.debug" [st "worker got EOFError or OSError -- exiting"] s (within e)) y fun _ s =>
  y = (.ok (Sum.inr (.int k)), s)) fun task s => (task = .none → On (w.ask "util.debug" [st "worker got sentinel -- exiting"] s) y fun _ s =>
  y = (.ok (Sum.inr (.int k)), s)) ∧ (¬(task = .none) → Unpack5 task w s y fun u s =>
  Got (DoTaskAt n wrap u.r u.v u.m w s) y fun r s =>
  Got (SendBackAt put u.s u.n r w s) y fun _ s =>
  y = (.ok (Sum.inl (k + 1)), s))
theorem workTurn_iff {n : Nat} {get : V} {put : V} {wrap : V} {k : Nat} {w s y} : WorkTurnAt n get put wrap k w s y ↔ y = workTurn n get put wrap k w s := by
  unfold WorkTurnAt workTurn; mq

/-- The condition of the loop behind k tasks, and a turn when it is true -/
def workMay (n : Nat) (get : V) (put : V) (maxtasks : V) (wrap : V) (k : Nat) : M (Nat ⊕ V) := do
  if maxtasks = .none then (workTurn n get put wrap k) else (do let b ← (ifV maxtasks (cmpM .lt (.int k) maxtasks) (return (V.bool false))); ifV b (workTurn n get put wrap k) (return (Sum.inr (.int k))))
def WorkMayAt (n : Nat) (get : V) (put : V) (maxtasks : V) (wrap : V) (k : Nat) (w : World) (s : S) (y : R (Nat ⊕ V)) : Prop := (maxtasks = .none → WorkTurnAt n get put wrap k w s y) ∧ (¬(maxtasks = .none) → Got (fun z0 => IfV maxtasks w s z0 (fun s => CmpAt .lt (.int k) maxtasks w s z0) fun s => z0 = (.ok (V.bool false), s)) y fun b s =>
  IfV b w s y (fun s => WorkTurnAt n get put wrap k w s y) fun s => y = (.ok (Sum.inr (.int k)), s))
theorem workMay_iff {n : Nat} {get : V} {put : V} {maxtasks : V} {wrap : V} {k : Nat} {w s y} : WorkMayAt n get put maxtasks wrap k w s y ↔ y = workMay n get put maxtasks wrap k w s := by
  unfold WorkMayAt workMay; mq

/-- `while maxtasks is None or (maxtasks and completed < maxtasks)`; the answer is the number of the tasks. -/
def workLoop (n : Nat) (get : V) (put : V) (maxtasks : V) (wrap : V) : M (V) := do
  loopW (fun k => workMay n get put maxtasks wrap k) n 0
def WorkLoopAt (n : Nat) (get : V) (put : V) (maxtasks : V) (wrap : V) (w : World) (s : S) (y : R (V)) : Prop := LoopW (fun k s z => WorkMayAt n get put maxtasks wrap k w s z) y n 0 s
theorem workLoop_iff {n : Nat} {get : V} {put : V} {maxtasks : V} {wrap : V} {w s y} : WorkLoopAt n get put maxtasks wrap w s y ↔ y = workLoop n get put maxtasks wrap w s := by
  unfold WorkLoopAt workLoop; mq

/-- The check of maxtasks (:99-101) -/
def workStart (maxtasks : V) : M (V) := do
  if maxtasks = .none then (return V.none) else (do let b ← isInt maxtasks; let b ← (ifV b (cmpM .ge maxtasks (.int 1)) (return (V.bool false))); ifV b (return V.none) (do let t ← reprV maxtasks; raise (builtinX "AssertionError" [] (cs "Maxtasks " ++ (t ++ cs " is not valid")))))
def WorkStartAt (maxtasks : V) (w : World) (s : S) (y : R (V)) : Prop := (maxtasks = .none → y = (.ok V.none, s)) ∧ (¬(maxtasks = .none) → Got (IsInt maxtasks w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => CmpAt .ge maxtasks (.int 1) w s z0) fun s => z0 = (.ok (V.bool false), s)) y fun b s =>
  IfV b w s y (fun s => y = (.ok V.none, s)) fun s => ReprV w y maxtasks s fun t s =>
  y = (.error (builtinX "AssertionError" [] (cs "Maxtasks " ++ (t ++ cs " is not valid"))), s))
theorem workStart_iff {maxtasks : V} {w s y} : WorkStartAt maxtasks w s y ↔ y = workStart maxtasks w s := by
  unfold WorkStartAt workStart; mq

/-- worker: the methods put and get are looked up once, the ends of the pipes that the worker does not use are closed, the initializer runs, and then the tasks; the answer is None. -/
def work (n : Nat) (inq : V) (outq : V) (init0 : O) (initargs0 : O) (maxtasks0 : O) (wrap0 : O) : M (V) := do
  let init := dflt init0 V.none
  let initargs := dflt initargs0 (tup [])
  let maxtasks := dflt maxtasks0 V.none
  let wrap := dflt wrap0 (.bool false)
  let _ ← workStart maxtasks
  let put ← method ".put" outq []
  let get ← method ".get" inq []
  let b ← hasN inq "_writer"
  let _ ← (ifV b (do let p ← method "._writer" inq []; let _ ← method "close" p []; let p ← method "._reader" outq []; let _ ← method "close" p []; return V.none) (return V.none))
  let _ ← (if init = .none then (return V.none) else (starCall n init initargs))
  let k ← workLoop n get put maxtasks wrap
  let t ← strN k
  let _ ← call "util.debug" [.str (cs "worker exiting after " ++ (t ++ cs " tasks"))]
  return V.none
def WorkAt (n : Nat) (inq : V) (outq : V) (init0 : O) (initargs0 : O) (maxtasks0 : O) (wrap0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ init : V, Arg init0 V.none init → ∀ initargs : V, Arg initargs0 (tup []) initargs → ∀ maxtasks : V, Arg maxtasks0 V.none maxtasks → ∀ wrap : V, Arg wrap0 (.bool false) wrap → Got (WorkStartAt maxtasks w s) y fun _ s =>
  Got (Method ".put" outq [] [] w s) y fun put s =>
  Got (Method ".get" inq [] [] w s) y fun get s =>
  Got (HasN inq "_writer" w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => Got (Method "._writer" inq [] [] w s) z0 fun p s =>
  Got (Method "close" p [] [] w s) z0 fun _ s =>
  Got (Method "._reader" outq [] [] w s) z0 fun p s =>
  Got (Method "close" p [] [] w s) z0 fun _ s =>
  z0 = (.ok V.none, s)) fun s => z0 = (.ok V.none, s)) y fun _ s =>
  Got (fun z0 => (init = .none → z0 = (.ok V.none, s)) ∧ (¬(init = .none) → StarCall n init initargs w s z0)) y fun _ s =>
  Got (WorkLoopAt n get put maxtasks wrap w s) y fun k s =>
  StrN k w s y fun t s =>
  On (w.ask "util.debug" [.str (cs "worker exiting after " ++ (t ++ cs " tasks"))] s) y fun _ s =>
  y = (.ok V.none, s)
theorem work_iff {n : Nat} {inq : V} {outq : V} {init0 : O} {initargs0 : O} {maxtasks0 : O} {wrap0 : O} {w s y} : WorkAt n inq outq init0 initargs0 maxtasks0 wrap0 w s y ↔ y = work n inq outq init0 initargs0 maxtasks0 wrap0 w s := by
  unfold WorkAt work; simp only [arg_all]; mq

theorem work_settled (a b : V) (c d e f : O) : Settled fun n => work n a b c d e f := settled fun n => by
  unfold work workLoop workMay workTurn doTask
  repeat' first | with_reducible exact le_refl _ | exact callAll_le | exact starCall_le | exact tryK_le' callAll_le (fun _ => le_refl _) (fun _ => le_refl _) | refine loopW_le (fun _ => ?_) _ _ | refine tryK_le (fun _ => ?_) (fun _ => ?_) | refine le_bind ?_ (fun _ => ?_) | refine le_ifV ?_ ?_ | refine le_ite ?_ ?_
/-! ### _PoolCache (:157-171), Pool.Process (:180-181), ThreadPool.Process (:925-927) -/
/-- The notifier is kept, and all else goes to dict.__init__. -/
def pcInit (args : List V) (kwds : List (T × V)) (notifier0 : O) : M (V) := do
  let notifier := dflt notifier0 V.none
  let _ ← keep [("self.notifier", notifier)]
  let _ ← call "dict.__init__" (cls "self" :: args) kwds
  return V.none
def PcInitAt (args : List V) (kwds : List (T × V)) (notifier0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ notifier : V, Arg notifier0 V.none notifier → Got (fun z0 : R V => z0 = (.ok .none, told [("self.notifier", notifier)] s)) y fun _ s =>
  On (w.ask "dict.__init__" (cls "self" :: args) s kwds) y fun _ s =>
  y = (.ok V.none, s)
theorem pcInit_iff {args : List V} {kwds : List (T × V)} {notifier0 : O} {w s y} : PcInitAt args kwds notifier0 w s y ↔ y = pcInit args kwds notifier0 w s := by
  unfold PcInitAt pcInit; simp only [arg_all]; mq

/-- Is the dict d empty? -/
def NoPairs (d : V) (_ : World) (s : S) (y : R V) : Prop := Sc.OnPairs d s (fun l => (l = [] → y = (.ok (.bool true), s)) ∧ (¬l = [] → y = (.ok (.bool false), s))) (y = (.error badShape, s))
theorem noPairs_iff {d w s y} : NoPairs d w s y ↔ y = (Sc.onPairs d (fun l => return .bool (decide (l = []))) (raise badShape) : M V) w s := Sc.onPairs_iff (fun _ => yes_no) Iff.rfl
/-- The key is deleted; when the dict is then empty, None is put into the notifier. -/
def pcDel (item : V) : M (V) := do
  let d ← glob "self is"
  let _ ← popD d item
  let b ← Sc.onPairs d (fun l => return .bool (decide (l = []))) (raise badShape)
  ifV b (do let q ← ownA "self.notifier" "_PoolCache"; let _ ← method "put" q [.none]; return V.none) (return V.none)
def PcDelAt (item : V) (w : World) (s : S) (y : R (V)) : Prop := Glob s "self is" y fun d =>
  Got (PopD d item w s) y fun _ s =>
  Got (NoPairs d w s) y fun b s =>
  IfV b w s y (fun s => Own s "self.notifier" "_PoolCache" y fun q =>
  Got (Method "put" q [.none] [] w s) y fun _ s =>
  y = (.ok V.none, s)) fun s => y = (.ok V.none, s)
theorem pcDel_iff {item : V} {w s y} : PcDelAt item w s y ↔ y = pcDel item w s := by
  unfold PcDelAt pcDel; mq

/-- ctx.Process with the same arguments -/
def poolProcess (ctx : V) (args : List V) (kwds : List (T × V)) : M (V) := do
  method "Process" ctx args kwds
def PoolProcessAt (ctx : V) (args : List V) (kwds : List (T × V)) (w : World) (s : S) (y : R (V)) : Prop := Method "Process" ctx args kwds w s y
theorem poolProcess_iff {ctx : V} {args : List V} {kwds : List (T × V)} {w s y} : PoolProcessAt ctx args kwds w s y ↔ y = poolProcess ctx args kwds w s := by
  unfold PoolProcessAt poolProcess; mq

/-- multiprocessing.dummy.Process with the same arguments; ctx is not looked at. -/
def threadProcess (ctx : V) (args : List V) (kwds : List (T × V)) : M (V) := do
  let p ← call "import" [st "dummy", st "Process"]
  callK p args kwds
def ThreadProcessAt (ctx : V) (args : List V) (kwds : List (T × V)) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "import" [st "dummy", st "Process"] s) y fun p s =>
  CallK p args kwds w s y
theorem threadProcess_iff {ctx : V} {args : List V} {kwds : List (T × V)} {w s y} : ThreadProcessAt ctx args kwds w s y ↔ y = threadProcess ctx args kwds w s := by
  unfold ThreadProcessAt threadProcess; mq

/-! ### The workers of a pool (:279-343, :938-943) -/
/-- A new list of the two readers -/
def getSentinels : M (V) := do
  let a ← ownA "self._outqueue" "Pool"
  let a ← method "._reader" a []
  let b ← ownA "self._change_notifier" "Pool"
  let b ← method "._reader" b []
  return (V.list [a, b])
def GetSentinelsAt (w : World) (s : S) (y : R (V)) : Prop := Own s "self._outqueue" "Pool" y fun a =>
  Got (Method "._reader" a [] [] w s) y fun a s =>
  Own s "self._change_notifier" "Pool" y fun b =>
  Got (Method "._reader" b [] [] w s) y fun b s =>
  y = (.ok (V.list [a, b]), s)
theorem getSentinels_iff {w s y} : GetSentinelsAt w s y ↔ y = getSentinels w s := by
  unfold GetSentinelsAt getSentinels; mq

/-- A new list of the one reader -/
def tpSentinels : M (V) := do
  let b ← ownA "self._change_notifier" "ThreadPool"
  let b ← method "._reader" b []
  return (V.list [b])
def TpSentinelsAt (w : World) (s : S) (y : R (V)) : Prop := Own s "self._change_notifier" "ThreadPool" y fun b =>
  Got (Method "._reader" b [] [] w s) y fun b s =>
  y = (.ok (V.list [b]), s)
theorem tpSentinels_iff {w s y} : TpSentinelsAt w s y ↔ y = tpSentinels w s := by
  unfold TpSentinelsAt tpSentinels; mq

/-- The sentinel of each worker that has one, behind those of a -/
def sentOf (v : V) (a : List V) : M (List V) := do let b ← hasN v "sentinel"; ifV b (do let x ← method ".sentinel" v []; return a ++ [x]) (return a)
def SentOf (v : V) (a : List V) (w : World) (s : S) (y : R (List V)) : Prop := Got (HasN v "sentinel" w s) y fun b s => IfV b w s y (fun s => Got (Method ".sentinel" v [] [] w s) y fun x s => y = (.ok (a ++ [x]), s)) fun s => y = (.ok a, s)
theorem sentOf_iff {v a w s y} : SentOf v a w s y ↔ y = sentOf v a w s := by unfold SentOf sentOf; mq
/-- `[worker.sentinel for worker in workers if hasattr(worker, "sentinel")]` -/
def workerSentinels (n : Nat) (workers : V) : M V := do let l ← forL workers sentOf n []; return V.list l
def WorkerSentinelsAt (n : Nat) (workers : V) (w : World) (s : S) (y : R V) : Prop := Got (ForL workers (fun v a s z => SentOf v a w s z) n [] w s) y fun l s => y = (.ok (V.list l), s)
theorem workerSentinels_iff {n workers w s y} : WorkerSentinelsAt n workers w s y ↔ y = workerSentinels n workers w s := by
  unfold WorkerSentinelsAt workerSentinels; rw [bind_run]; exact got_iff (fun _ => forL_iff fun _ _ _ _ => sentOf_iff) fun _ _ => Iff.rfl
theorem workerSentinels_settled (a : V) : Settled fun n => workerSentinels n a := settled fun _ => le_bind (forL_le fun _ _ => le_refl _) fun _ => le_refl _
/-- A new empty list; the workers are not looked at. -/
def tpWorkerSentinels (workers : V) : M (V) := do
  return (V.list [])
def TpWorkerSentinelsAt (workers : V) (w : World) (s : S) (y : R (V)) : Prop := y = (.ok (V.list []), s)
theorem tpWorkerSentinels_iff {workers : V} {w s y} : TpWorkerSentinelsAt workers w s y ↔ y = tpWorkerSentinels workers w s := by
  unfold TpWorkerSentinelsAt tpWorkerSentinels; exact Iff.rfl

/-- The worker at the place i: one with an exit code is joined and leaves the list. -/
def joinTurn (pool : V) (i : Nat) (a : V) : M (V) := do
  let v ← atI pool i
  let c ← method ".exitcode" v []
  if c = .none then (return a) else (do let _ ← call "util.debug" [.str (cs "cleaning up worker " ++ Bd.num i)]; let _ ← method "join" v []; let _ ← dropI pool i; return (V.bool true))
def JoinTurnAt (pool : V) (i : Nat) (a : V) (w : World) (s : S) (y : R (V)) : Prop := Got (AtI pool i w s) y fun v s =>
  Got (Method ".exitcode" v [] [] w s) y fun c s =>
  (c = .none → y = (.ok a, s)) ∧ (¬(c = .none) → On (w.ask "util.debug" [.str (cs "cleaning up worker " ++ Bd.num i)] s) y fun _ s =>
  Got (Method "join" v [] [] w s) y fun _ s =>
  Got (DropI pool i w s) y fun _ s =>
  y = (.ok (V.bool true), s))
theorem joinTurn_iff {pool : V} {i : Nat} {a : V} {w s y} : JoinTurnAt pool i a w s y ↔ y = joinTurn pool i a w s := by
  unfold JoinTurnAt joinTurn; mq

/-- The places i, i - 1, ... 0 -/
def joinDown (pool : V) : Nat → V → M V | 0, a => return a | i + 1, a => do let a ← joinTurn pool i a; joinDown pool i a
def JoinDown (pool : V) (w : World) (y : R V) : Nat → V → S → Prop | 0, a, s => y = (.ok a, s) | i + 1, a, s => Got (JoinTurnAt pool i a w s) y fun a s => JoinDown pool w y i a s
theorem joinDown_iff {pool w y} : ∀ i a s, JoinDown pool w y i a s ↔ y = joinDown pool i a w s
  | 0, _, _ => Iff.rfl
  | i + 1, a, s => by unfold JoinDown joinDown; rw [bind_run]; exact got_iff (fun _ => joinTurn_iff) fun _ _ => joinDown_iff i _ _
/-- _join_exited_workers: from the last place of the list to the first; True when one was joined -/
def joinExited (pool : V) : M V := do let l ← readL pool; joinDown pool l.length (.bool false)
def JoinExitedAt (pool : V) (w : World) (s : S) (y : R V) : Prop := ReadL pool s y fun l => JoinDown pool w y l.length (.bool false) s
theorem joinExited_iff {pool w s y} : JoinExitedAt pool w s y ↔ y = joinExited pool w s := by unfold JoinExitedAt joinExited; rw [bind_run]; exact readL_iff fun _ => joinDown_iff _ _ _
/-- _repopulate_pool_static with ten attributes of self, which are read in this order -/
def repopulate : M (V) := do
  let l ← owns "Pool" ["self._ctx", "self.Process", "self._processes", "self._pool", "self._inqueue", "self._outqueue", "self._initializer", "self._initargs", "self._maxtasksperchild", "self._wrap_exception"]
  call "self._repopulate_pool_static" l
def RepopulateAt (w : World) (s : S) (y : R (V)) : Prop := Got (OwnsAt "Pool" ["self._ctx", "self.Process", "self._processes", "self._pool", "self._inqueue", "self._outqueue", "self._initializer", "self._initargs", "self._maxtasksperchild", "self._wrap_exception"] w s) y fun l s =>
  y = w.ask "self._repopulate_pool_static" l s
theorem repopulate_iff {w s y} : RepopulateAt w s y ↔ y = repopulate w s := by
  unfold RepopulateAt repopulate; mq

/-- One new worker: made, named, a daemon, started, and put behind the others -/
def addWorker (ctx : V) (process : V) (pool : V) (inq : V) (outq : V) (init : V) (initargs : V) (maxtasks : V) (wrap : V) : M (V) := do
  let v ← callK process [ctx] [(cs "target", cls "worker"), (cs "args", tup [inq, outq, init, initargs, maxtasks, wrap])]
  let m ← method ".name" v []
  let m ← replaceAny m (st "Process") (st "PoolWorker")
  let _ ← setTo v "name" m
  let _ ← setTo v "daemon" (.bool true)
  let _ ← method "start" v []
  let _ ← pushL pool v
  let _ ← call "util.debug" [st "added worker"]
  return V.none
def AddWorkerAt (ctx : V) (process : V) (pool : V) (inq : V) (outq : V) (init : V) (initargs : V) (maxtasks : V) (wrap : V) (w : World) (s : S) (y : R (V)) : Prop := Got (CallK process [ctx] [(cs "target", cls "worker"), (cs "args", tup [inq, outq, init, initargs, maxtasks, wrap])] w s) y fun v s =>
  Got (Method ".name" v [] [] w s) y fun m s =>
  Got (ReplaceAny m (st "Process") (st "PoolWorker") w s) y fun m s =>
  Got (SetTo v "name" m w s) y fun _ s =>
  Got (SetTo v "daemon" (.bool true) w s) y fun _ s =>
  Got (Method "start" v [] [] w s) y fun _ s =>
  Got (PushL pool v w s) y fun _ s =>
  On (w.ask "util.debug" [st "added worker"] s) y fun _ s =>
  y = (.ok V.none, s)
theorem addWorker_iff {ctx : V} {process : V} {pool : V} {inq : V} {outq : V} {init : V} {initargs : V} {maxtasks : V} {wrap : V} {w s y} : AddWorkerAt ctx process pool inq outq init initargs maxtasks wrap w s y ↔ y = addWorker ctx process pool inq outq init initargs maxtasks wrap w s := by
  unfold AddWorkerAt addWorker; mq

/-- The same step n times -/
def times (m : M V) : Nat → M V | 0 => return .none | n + 1 => do let _ ← m; times m n
def Times (P : S → R V → Prop) (y : R V) : Nat → S → Prop | 0, s => y = (.ok .none, s) | n + 1, s => Got (P s) y fun _ s => Times P y n s
theorem times_iff {P : S → R V → Prop} {m w y} (h : ∀ s z, P s z ↔ z = m w s) : ∀ n s, Times P y n s ↔ y = times m n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by unfold Times times; rw [bind_run]; exact got_iff (h s) fun _ _ => times_iff h n _
/-- `processes - k` for range(): of a float this is a float, which range() refuses. -/
def lessK (p k : V) : M V := onSome (Dt.Ut.fltOf p) (fun _ => raise (typeX (cs "'float' object cannot be interpreted as an integer"))) (subM p k)
def LessK (p k : V) (w : World) (s : S) (y : R V) : Prop := OnSome (Dt.Ut.fltOf p) (fun _ => y = (.error (typeX (cs "'float' object cannot be interpreted as an integer")), s)) (SubAt p k w s y)
theorem lessK_iff {p k w s y} : LessK p k w s y ↔ y = lessK p k w s := onSome_iff (fun _ => Iff.rfl) sub_iff
/-- _repopulate_pool_static: `processes - len(pool)` new workers, a number that is known before the first is made -/
def repopStatic (ctx process processes pool inq outq init initargs maxtasks wrap : V) : M V := do
  let k ← sizeOf' pool
  let d ← lessK processes k
  let i ← toIndex d
  times (addWorker ctx process pool inq outq init initargs maxtasks wrap) i.toNat
def RepopStaticAt (ctx process processes pool inq outq init initargs maxtasks wrap : V) (w : World) (s : S) (y : R V) : Prop := Got (SizeOf' pool w s) y fun k s => Got (LessK processes k w s) y fun d s => Got (ToIndex d w s) y fun i s =>
  Times (fun s z => AddWorkerAt ctx process pool inq outq init initargs maxtasks wrap w s z) y i.toNat s
theorem repopStatic_iff {ctx process processes pool inq outq init initargs maxtasks wrap w s y} : RepopStaticAt ctx process processes pool inq outq init initargs maxtasks wrap w s y ↔ y = repopStatic ctx process processes pool inq outq init initargs maxtasks wrap w s := by
  unfold RepopStaticAt repopStatic; simp only [bind_run]
  exact got_iff (fun _ => sizeOf'_iff) fun _ _ => got_iff (fun _ => lessK_iff) fun _ _ => got_iff (fun _ => toIndex_iff) fun _ _ => times_iff (fun _ _ => addWorker_iff) _ _
/-- New workers take the places of those that have ended, when there was one. -/
def maintain (ctx : V) (process : V) (processes : V) (pool : V) (inq : V) (outq : V) (init : V) (initargs : V) (maxtasks : V) (wrap : V) : M (V) := do
  let b ← call "Pool._join_exited_workers" [pool]
  ifV b (do let _ ← call "Pool._repopulate_pool_static" [ctx, process, processes, pool, inq, outq, init, initargs, maxtasks, wrap]; return V.none) (return V.none)
def MaintainAt (ctx : V) (process : V) (processes : V) (pool : V) (inq : V) (outq : V) (init : V) (initargs : V) (maxtasks : V) (wrap : V) (w : World) (s : S) (y : R (V)) : Prop := On (w.ask "Pool._join_exited_workers" [pool] s) y fun b s =>
  IfV b w s y (fun s => On (w.ask "Pool._repopulate_pool_static" [ctx, process, processes, pool, inq, outq, init, initargs, maxtasks, wrap] s) y fun _ s =>
  y = (.ok V.none, s)) fun s => y = (.ok V.none, s)
theorem maintain_iff {ctx : V} {process : V} {processes : V} {pool : V} {inq : V} {outq : V} {init : V} {initargs : V} {maxtasks : V} {wrap : V} {w s y} : MaintainAt ctx process processes pool inq outq init initargs maxtasks wrap w s y ↔ y = maintain ctx process processes pool inq outq init initargs maxtasks wrap w s := by
  unfold MaintainAt maintain; mq

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
