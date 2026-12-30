import PyLean.TextLibs.Cp.Executor

/-! Lib/concurrent/futures/process.py: wrong functions that the laws of Cp/Worker.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### What is done to a function -/
/-- What p gives and what it asks for go through f, a change of a function without loops. -/
def post (f : M V → M V) (p : L V) : L V := ⟨fun n w s => (p.run n w s).map fun r => f (fun _ _ => r) w s, fun {n m w s y} l h => by
  cases e : p.run n w s with
  | none => rw [e] at h; cases h
  | some r => rw [e] at h; rw [p.mono l e]; exact h⟩
/-- p, which gets the answer v where c asks. -/
def fake (c : Call → Bool) (v : A) (p : L V) : L V := ⟨fun n w s => p.run n { w with run := fun d s => if c d then (v, s.attrs) else w.run d s } s, fun l h => p.mono l h⟩
def hear (n : String) (v : A) : L V → L V := fake (fun c => decide (target c = cs n)) v
def seeA (n : String) (v : A) : L V → L V := fake (isAttr n) v
/-- The call of n is left out; `x.n = v` is; the names of its arguments and their values are. -/
def sk (n : String) := post (skip n)
def ns (n : String) := post (noSet n)
def nk (n : String) := post (noKw n)
/-- `x.b` in the place of `x.a` -/
def asA (a b : String) := post (attrAs a b)
def setTo (n : String) (v : V) := post (setAs n v)
/-- Other arguments for the function n; for the method n; other named ones for either -/
def argF (n : String) (g : List V → List V) := post (reArg n g)
def argM (n : String) (g : List V → List V) := post (giving n g)
def argK (n : String) (g : Names → Names) := post (kwNow n g)
/-- An exception of the class c goes no further. -/
def passL (c : String) (p : L V) : L V := do match ← tryL p [c] with | .inl _ => return .none | .inr v => return v
/-- p, and then v is given. -/
def andV (v : V) (p : L V) : L V := do let _ ← p; return v
/-- A law fails for p: it does not say what f says, with the names ns of the globals looked at too. -/
theorem no_lawG {α β : Type} [DecidableEq β] {At : α → World → S → R β → Prop} {f p : α → L β} (h : ∀ {a w s y}, At a w s y ↔ Gives (f a) w s y) (ns : List String) (n : Nat) (a : α) (w : World) (s : S)
    (d : (seen ns ((p a).run n w s)).isSome = true ∧ (seen ns ((f a).run n w s)).isSome = true ∧ seen ns ((p a).run n w s) ≠ seen ns ((f a).run n w s)) : ¬Law At p := fun l => by
  obtain ⟨h1, h2, h3⟩ := d
  cases hp : (p a).run n w s with
  | none => rw [hp] at h1; cases h1
  | some y => cases hf : (f a).run n w s with
    | none => rw [hf] at h2; cases h2
    | some z => exact h3 (by rw [hp, hf, gives_one (h.1 ((l a w s y).2 ⟨n, hp⟩)) ⟨n, hf⟩])
macro "refutedBy" i:term:max a:term:max w:term:max : term => `(no_law $i 40 $a $w (by decide +kernel))
def err (c : String) (l : List String := ["Exception"]) : A := oops c l
/-- An exception that is no Exception -/
def brk : A := oops "KeyboardInterrupt"
def two : A := tuple [V.list [.obj 11, .obj 12], V.list [.obj 13, .obj 14]]
def w0 : World := slW []
/-- The globals: the interpreter runs, the limits are not checked. -/
def gS (down : Bool := false) (seen : Bool := false) (few : V := .none) : S := have_ [("process._global_shutdown", .bool down), ("process._system_limits_checked", .bool seen), ("process._system_limited", few)]

/-! ### _ThreadWakeup -/
def wiW : World := slW [] [("mp.Pipe", [tuple [.obj 3, .obj 4]])]
theorem wakeInit_wrong1 : ¬Law WakeInitAt (fun a => nk "mp.Pipe" (wakeInit a)) := refutedBy wakeInit_iff me1 wiW
/-- The two ends change places. -/
theorem wakeInit_wrong2 : ¬Law WakeInitAt (fun a => hear "mp.Pipe" (tuple [.obj 4, .obj 3]) (wakeInit a)) := refutedBy wakeInit_iff me1 wiW
theorem wakeInit_wrong3 : ¬Law WakeInitAt (fun a => setTo "_closed" (.bool true) (wakeInit a)) := refutedBy wakeInit_iff me1 wiW
theorem wakeInit_wrong4 : ¬Law WakeInitAt (fun a => ns "_lock" (wakeInit a)) := refutedBy wakeInit_iff me1 wiW
theorem wakeInit_wrong5 : ¬Law WakeInitAt (fun a => passL "OSError" (wakeInit a)) := refutedBy wakeInit_iff me1 (slW [] [("mp.Pipe", [ose])])
def wcW (c : A := no) (e : A := ok) (p : List A := [yes, yes, no]) : World := slW [("_closed", c)] [("close", [e]), ("send_bytes", [e]), ("poll", p)]
theorem wakeClose_wrong1 : ¬Law WakeCloseAt (fun a => ns "_closed" (wakeClose a)) := refutedBy wakeClose_iff me1 wcW
/-- The writer is closed twice and the reader not. -/
theorem wakeClose_wrong2 : ¬Law WakeCloseAt (fun a => asA "_reader" "_writer" (wakeClose a)) := refutedBy wakeClose_iff me1 wcW
/-- A second close() closes again. -/
theorem wakeClose_wrong3 : ¬Law WakeCloseAt (fun a => seeA "_closed" no (wakeClose a)) := refutedBy wakeClose_iff me1 (wcW yes)
theorem wakeClose_wrong4 : ¬Law WakeCloseAt (fun a => sk "with" (wakeClose a)) := refutedBy wakeClose_iff me1 wcW
theorem wakeClose_wrong5 : ¬Law WakeCloseAt (fun a => passL "OSError" (wakeClose a)) := refutedBy wakeClose_iff me1 (wcW no ose)
theorem wakeUp_wrong1 : ¬Law WakeUpAt (fun a => seeA "_closed" no (wakeUp a)) := refutedBy wakeUp_iff me1 (wcW yes)
theorem wakeUp_wrong2 : ¬Law WakeUpAt (fun a => argM "send_bytes" (fun _ => [bytesV (cs "x")]) (wakeUp a)) := refutedBy wakeUp_iff me1 wcW
theorem wakeUp_wrong3 : ¬Law WakeUpAt (fun a => sk "with" (wakeUp a)) := refutedBy wakeUp_iff me1 wcW
theorem wakeUp_wrong4 : ¬Law WakeUpAt (fun a => passL "OSError" (wakeUp a)) := refutedBy wakeUp_iff me1 (wcW no ose)
/-- One message is read, not all. -/
theorem wakeClear_wrong1 : ¬Law WakeClearAt (fun o => do if (← is (← rd o "_closed")) = true then fail (builtinX "RuntimeError" [] (cs "operation on closed _ThreadWakeup")) else do let _ ← clearTurn o (); return .none) := refutedBy wakeClear_iff me1 wcW
theorem wakeClear_wrong2 : ¬Law WakeClearAt (fun a => seeA "_closed" no (wakeClear a)) := refutedBy wakeClear_iff me1 (wcW yes)
theorem wakeClear_wrong3 : ¬Law WakeClearAt (fun a => passL "RuntimeError" (wakeClear a)) := refutedBy wakeClear_iff me1 (wcW yes)
theorem wakeClear_wrong4 : ¬Law WakeClearAt (fun a => asA "recv_bytes" "recv" (wakeClear a)) := refutedBy wakeClear_iff me1 wcW

/-! ### _python_exit -/
def exitW : World := slW [] [("items", [two])]
theorem pythonExit_wrong1 : ¬Law PythonExitAt (fun _ => do
    let l ← listL (← me (cls "_threads_wakeups") "items"); let _ ← pairsL (fun _ x => do let v ← me x "wakeup"; return v) l; let _ ← pairsL (fun t _ => do let v ← me t "join"; return v) l; return .none) :=
  no_lawG pythonExit_iff ["process._global_shutdown"] 40 () exitW gS (by decide +kernel)
/-- Each thread is waited for before the next one is woken up. -/
theorem pythonExit_wrong2 : ¬Law PythonExitAt (fun _ => do
    let _ ← lift (setP "_global_shutdown" (.bool true)); let l ← listL (← me (cls "_threads_wakeups") "items")
    let _ ← pairsL (fun t x => do let _ ← me x "wakeup"; let v ← me t "join"; return v) l; return .none) := refutedBy pythonExit_iff () exitW
theorem pythonExit_wrong3 : ¬Law PythonExitAt (fun a => sk "join" (pythonExit a)) := refutedBy pythonExit_iff () exitW
theorem pythonExit_wrong4 : ¬Law PythonExitAt (fun a => passL "RuntimeError" (pythonExit a)) := refutedBy pythonExit_iff () (slW [] [("items", [two]), ("join", [err "RuntimeError"])])

/-! ### The text of a traceback -/
theorem remoteInit_wrong1 : ¬Law RemoteInitAt (fun a => remoteInit (a.1, .none)) := refutedBy remoteInit_iff (me1, .obj 2) w0
theorem remoteInit_wrong2 : ¬Law RemoteInitAt (fun a => andV a.1 (remoteInit a)) := refutedBy remoteInit_iff (me1, .obj 2) w0
theorem remoteInit_wrong3 : ¬Law RemoteInitAt (fun a => do let _ ← fn "super().__init__" [a.2]; remoteInit a) := refutedBy remoteInit_iff (me1, .obj 2) w0
/-- What is no text is made one. -/
theorem remoteStr_wrong1 : ¬Law RemoteStrAt (fun o => do let v ← rd o "tb"; let t ← lift (strA v); return .str t) := refutedBy remoteStr_iff me1 (slW [("tb", int 5)])
theorem remoteStr_wrong2 : ¬Law RemoteStrAt (fun a => asA "tb" "exc" (remoteStr a)) := refutedBy remoteStr_iff me1 w0
theorem remoteStr_wrong3 : ¬Law RemoteStrAt (fun o => do let v ← rd o "tb"; if v = .none then return st "" else return v) := refutedBy remoteStr_iff me1 (slW [("tb", .ok .none)])
def wtA : V × V × V := (me1, .obj 2, .obj 3)
def wtW (l : A := tuple [st "a\n", st "b"]) : World := slW [] [("type", [o 5]), ("format_exception", [l])]
theorem withTbInit_wrong1 : ¬Law WithTbInitAt (fun a => argF "format_exception" (·.take 2) (withTbInit a)) := refutedBy withTbInit_iff wtA wtW
theorem withTbInit_wrong2 : ¬Law WithTbInitAt (fun a => setTo "tb" (st "a\nb") (withTbInit a)) := refutedBy withTbInit_iff wtA wtW
/-- The exception keeps its traceback and with it the frames. -/
theorem withTbInit_wrong3 : ¬Law WithTbInitAt (fun a => ns "__traceback__" (withTbInit a)) := refutedBy withTbInit_iff wtA wtW
/-- The lines are joined by a newline. -/
theorem withTbInit_wrong4 : ¬Law WithTbInitAt (fun a => setTo "tb" (st "\n\"\"\"\na\n\nb\"\"\"") (withTbInit a)) := refutedBy withTbInit_iff wtA wtW
theorem withTbInit_wrong5 : ¬Law WithTbInitAt (fun a => passL "TypeError" (withTbInit a)) := refutedBy withTbInit_iff wtA (wtW (int 5))
theorem withTbReduce_wrong1 : ¬Law WithTbReduceAt (fun o => do let e ← rd o "exc"; let t ← rd o "tb"; return V.list [cls "_rebuild_exc", V.list [t, e]]) := refutedBy withTbReduce_iff me1 w0
theorem withTbReduce_wrong2 : ¬Law WithTbReduceAt (fun o => do let e ← rd o "exc"; let t ← rd o "tb"; return V.list [cls "_ExceptionWithTraceback", V.list [e, t]]) := refutedBy withTbReduce_iff me1 w0
theorem withTbReduce_wrong3 : ¬Law WithTbReduceAt (fun o => do let e ← rd o "exc"; return V.list [cls "_rebuild_exc", V.list [e]]) := refutedBy withTbReduce_iff me1 w0
def rbW : World := slW [] [("_RemoteTraceback", [o 5])]
theorem rebuildExc_wrong1 : ¬Law RebuildExcAt (fun a => ns "__cause__" (rebuildExc a)) := refutedBy rebuildExc_iff (me1, .obj 2) rbW
theorem rebuildExc_wrong2 : ¬Law RebuildExcAt (fun a => andV (.obj 5) (rebuildExc a)) := refutedBy rebuildExc_iff (me1, .obj 2) rbW
theorem rebuildExc_wrong3 : ¬Law RebuildExcAt (fun a => do let r ← fn "_RemoteTraceback" [a.2]; let _ ← sets a.1 "__context__" r; return a.1) := refutedBy rebuildExc_iff (me1, .obj 2) rbW
theorem rebuildExc_wrong4 : ¬Law RebuildExcAt (fun a => argF "_RemoteTraceback" (fun _ => [a.1]) (rebuildExc a)) := refutedBy rebuildExc_iff (me1, .obj 2) rbW

/-! ### The items and _SafeQueue -/
def fiveV : V × V × V × V × V := (me1, .obj 2, .obj 3, .obj 4, .obj 5)
theorem workInit_wrong1 : ¬Law WorkInitAt (fun a => ns "future" (workInit a)) := refutedBy workInit_iff fiveV w0
theorem workInit_wrong2 : ¬Law WorkInitAt (fun a => workInit (a.1, a.2.1, a.2.2.1, a.2.2.2.2, a.2.2.2.1)) := refutedBy workInit_iff fiveV w0
theorem workInit_wrong3 : ¬Law WorkInitAt (fun a => setTo "kwargs" (.dict .nil) (workInit a)) := refutedBy workInit_iff fiveV w0
theorem workInit_wrong4 : ¬Law WorkInitAt (fun a => andV a.1 (workInit a)) := refutedBy workInit_iff fiveV w0
theorem resultInit_wrong1 : ¬Law ResultInitAt (fun a => resultInit { a with exception := some (dflt a.exception (.bool false)) }) := refutedBy resultInit_iff ⟨me1, .obj 2, none, none, none⟩ w0
theorem resultInit_wrong2 : ¬Law ResultInitAt (fun a => resultInit { a with exception := a.result, result := a.exception }) := refutedBy resultInit_iff ⟨me1, .obj 2, none, some (.obj 3), none⟩ w0
theorem resultInit_wrong3 : ¬Law ResultInitAt (fun a => resultInit { a with exitPid := none }) := refutedBy resultInit_iff ⟨me1, .obj 2, none, none, some (.int 9)⟩ w0
theorem resultInit_wrong4 : ¬Law ResultInitAt (fun a => ns "work_id" (resultInit a)) := refutedBy resultInit_iff ⟨me1, .obj 2, none, none, none⟩ w0
theorem callInit_wrong1 : ¬Law CallInitAt (fun a => ns "work_id" (callInit a)) := refutedBy callInit_iff fiveV w0
theorem callInit_wrong2 : ¬Law CallInitAt (fun a => callInit (a.1, a.2.1, a.2.2.1, a.2.2.2.2, a.2.2.2.1)) := refutedBy callInit_iff fiveV w0
theorem callInit_wrong3 : ¬Law CallInitAt (fun a => setTo "fn" .none (callInit a)) := refutedBy callInit_iff fiveV w0
theorem callInit_wrong4 : ¬Law CallInitAt (fun a => andV a.1 (callInit a)) := refutedBy callInit_iff fiveV w0
def sfA (m : Option V := none) : SafeArgs := ⟨me1, m, .obj 2, .obj 3, .obj 4⟩
theorem safeInit_wrong1 : ¬Law SafeInitAt (fun a => safeInit { a with maxSize := some (dflt a.maxSize (.int 1)) }) := refutedBy safeInit_iff sfA w0
theorem safeInit_wrong2 : ¬Law SafeInitAt (fun a => safeInit { a with maxSize := none }) := refutedBy safeInit_iff (sfA (some (.int 3))) w0
theorem safeInit_wrong3 : ¬Law SafeInitAt (fun a => nk "super().__init__" (safeInit a)) := refutedBy safeInit_iff sfA w0
theorem safeInit_wrong4 : ¬Law SafeInitAt (fun a => ns "thread_wakeup" (safeInit a)) := refutedBy safeInit_iff sfA w0
def seW (i : A := yes) (k : A := o 9) : World := slW [] [("isinstance", [i]), ("format_exception", [tuple [st "a\n"]]), ("pop", [k]), ("_RemoteTraceback", [o 6])]
theorem safeError_wrong1 : ¬Law SafeErrorAt (fun a => hear "isinstance" yes (safeError a)) := refutedBy safeError_iff wtA (seW no)
/-- `pop(obj.work_id)` without None: a KeyError when the item is gone. -/
theorem safeError_wrong2 : ¬Law SafeErrorAt (fun a => argM "pop" (·.take 1) (safeError a)) := refutedBy safeError_iff wtA seW
theorem safeError_wrong3 : ¬Law SafeErrorAt (fun a => sk "wakeup" (safeError a)) := refutedBy safeError_iff wtA seW
theorem safeError_wrong4 : ¬Law SafeErrorAt (fun a => ns "__cause__" (safeError a)) := refutedBy safeError_iff wtA seW
theorem safeError_wrong5 : ¬Law SafeErrorAt (fun a => hear "pop" (o 9) (safeError a)) := refutedBy safeError_iff wtA (seW yes ok)
theorem safeError_wrong6 : ¬Law SafeErrorAt (fun a => sk "super()._on_queue_feeder_error" (safeError a)) := refutedBy safeError_iff wtA (seW no)

/-! ### The worker process -/
def pcA : V × V := (mth "f", V.list [V.list [.int 1, .int 2], V.list [.int 3]])
def pcW (l : List A := [o 7, o 8]) : World := slW [] [("f", l)]
/-- `fn(args)` -/
theorem processChunk_wrong1 : ¬Law ProcessChunkAt (fun a => do
      let l ← forL a.2 [] fun l x => do let v ← app a.1 [x]; return l ++ [v]
      let v ← lift (newM 0 (V.list l)); return v) := refutedBy processChunk_iff pcA pcW
/-- A tuple is given. -/
theorem processChunk_wrong2 : ¬Law ProcessChunkAt (fun a => do
      let l ← forL a.2 [] fun l x => do let x ← lift (argsM x); let v ← app a.1 x; return l ++ [v]
      return V.list l) := refutedBy processChunk_iff pcA pcW
theorem processChunk_wrong3 : ¬Law ProcessChunkAt (fun a => passL "ValueError" (processChunk a)) := refutedBy processChunk_iff pcA (pcW [o 7, err "ValueError"])
/-- The last result comes first. -/
theorem processChunk_wrong4 : ¬Law ProcessChunkAt (fun a => do
      let l ← forL a.2 [] fun l x => do let x ← lift (argsM x); let v ← app a.1 x; return v :: l
      let v ← lift (newM 0 (V.list l)); return v) := refutedBy processChunk_iff pcA pcW
def sbA : SendArgs := ⟨me1, .int 4, some (.obj 2), none, some (.int 9)⟩
def sbW (l : List A := [ok]) : World := slW [] [("put", l), ("_ResultItem", [o 5, o 6])]
theorem sendBack_wrong1 : ¬Law SendBackAt (fun a => sendBack { a with result := none }) := refutedBy sendBack_iff sbA sbW
theorem sendBack_wrong2 : ¬Law SendBackAt (fun a => sendBack { a with exitPid := none }) := refutedBy sendBack_iff sbA sbW
/-- What cannot be sent is not told: the future waits for ever. -/
theorem sendBack_wrong3 : ¬Law SendBackAt (fun a => do
    match ← tryL (do let p ← rd a.queue "put"; let i ← fn "_ResultItem" [a.workId] [(cs "result", dflt a.result .none), (cs "exception", dflt a.exception .none), (cs "exit_pid", dflt a.exitPid .none)]; let v ← app p [i]; return v) ["BaseException"] with
    | .inl _ => return .none | .inr _ => return .none) := refutedBy sendBack_iff sbA (sbW [err "ValueError", ok])
/-- The second item has no exit_pid. -/
theorem sendBack_wrong4 : ¬Law SendBackAt (fun a => argK "_ResultItem" (fun l => if (l.find? fun p => p.1 = cs "result").isSome = true then l else l.filter fun p => p.1 ≠ cs "exit_pid") (sendBack a)) := refutedBy sendBack_iff sbA (sbW [err "ValueError", ok])
theorem sendBack_wrong5 : ¬Law SendBackAt (fun a => passL "ValueError" (sendBack a)) := refutedBy sendBack_iff sbA (sbW [err "ValueError", err "ValueError"])
def pwA (i : V := .none) (m : Option V := none) : WorkerArgs := ⟨me1, .obj 2, i, V.list [.int 1], m⟩
def pwW (c : A := o 7) (i : A := ok) : World := slW [("args", tuple [.int 1]), ("kwargs", .ok (.dict .nil)), ("fn", .ok (mth "f"))] [("get", [o 5, o 6, .ok .none]), ("f", [c]), ("init", [i]), ("os.getpid", [int 9])]
/-- max_tasks is not looked at. -/
theorem processWorker_wrong1 : ¬Law ProcessWorkerAt (fun a => processWorker { a with maxTasks := none }) := refutedBy processWorker_iff (pwA .none (some (.int 1))) pwW
/-- One task more than max_tasks is done. -/
theorem processWorker_wrong2 : ¬Law ProcessWorkerAt (fun a => processWorker { a with maxTasks := a.maxTasks.map fun v => match v with | .int n => .int (n + 1) | v => v }) := refutedBy processWorker_iff (pwA .none (some (.int 1))) pwW
/-- When the initializer fails the worker goes on. -/
theorem processWorker_wrong3 : ¬Law ProcessWorkerAt (fun a => hear "init" ok (processWorker a)) := refutedBy processWorker_iff (pwA (mth "init")) (pwW (i := err "ValueError"))
theorem processWorker_wrong4 : ¬Law ProcessWorkerAt (fun a => sk "_base.LOGGER.critical" (processWorker a)) := refutedBy processWorker_iff (pwA (mth "init")) (pwW (i := err "ValueError"))
/-- At the end None is put, not the pid. -/
theorem processWorker_wrong5 : ¬Law ProcessWorkerAt (fun a => argM "put" (fun _ => [.none]) (processWorker a)) := refutedBy processWorker_iff pwA pwW
theorem processWorker_wrong6 : ¬Law ProcessWorkerAt (fun a => nk "get" (processWorker a)) := refutedBy processWorker_iff pwA pwW
/-- An exception of the function is given as its result. -/
theorem processWorker_wrong7 : ¬Law ProcessWorkerAt (fun a => argK "_sendback_result" (fun l => l.map fun p => (if p.1 = cs "exception" then cs "result" else p.1, p.2)) (processWorker a)) := refutedBy processWorker_iff pwA (pwW (err "ValueError"))
theorem processWorker_wrong8 : ¬Law ProcessWorkerAt (fun a => argK "_sendback_result" (fun l => l.filter fun p => p.1 ≠ cs "exit_pid") (processWorker a)) := refutedBy processWorker_iff (pwA .none (some (.int 2))) pwW
def spA : SpawnArgs := ⟨me1, .obj 2, .obj 3, .obj 4, .obj 5, .obj 6, .obj 7⟩
def spW : World := slW [("pid", int 77)] [("Process", [o 9])]
theorem spawnWorker_wrong1 : ¬Law SpawnWorkerAt (fun a => sk "start" (spawnWorker a)) := refutedBy spawnWorker_iff spA spW
/-- max_tasks_per_child is not handed on. -/
theorem spawnWorker_wrong2 : ¬Law SpawnWorkerAt (fun a => argK "Process" (fun l => l.map fun p => (p.1, if p.1 = cs "args" then V.list [a.calls, a.results, a.initializer, a.initargs] else p.2)) (spawnWorker a)) := refutedBy spawnWorker_iff spA spW
theorem spawnWorker_wrong3 : ¬Law SpawnWorkerAt (fun a => argF "[]=" (fun l => match l with | [d, k, v] => [d, v, k] | l => l) (spawnWorker a)) := refutedBy spawnWorker_iff spA spW
/-- The pid is read before there is one. -/
theorem spawnWorker_wrong4 : ¬Law SpawnWorkerAt (fun a => do
    let p ← me a.context "Process" [] [(cs "target", cls "_process_worker"), (cs "args", V.list [a.calls, a.results, a.initializer, a.initargs, a.maxTasks])]
    let i ← rd p "pid"; let _ ← me p "start"; let _ ← lift (itemSet a.processes i p); return .none) := refutedBy spawnWorker_iff spA spW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp
