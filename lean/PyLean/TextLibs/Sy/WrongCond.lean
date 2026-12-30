import PyLean.TextLibs.Sy.Cond
import PyLean.TextLibs.Sy.WrongSem

/-! Lib/multiprocessing/synchronize.py: wrong functions that the laws of Sy/Cond.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Condition -/
def cnW (l : A := yes) : World := slW [] [("bool", [l]), ("RLock", [o 5]), ("Semaphore", [o 6, o 7, o 8])]
theorem condInit_wrong1 : ¬Law CondInitAt (fun a => condInit (a.1, none, a.2.2)) := refutedBy condInit_iff ((me1, some (.obj 3), .obj 2)) cnW
/-- Without a lock it is ctx.Lock(). -/
theorem condInit_wrong2 : ¬Law CondInitAt (fun a => do let _ ← me a.2.2 "Lock"; condInit a) := refutedBy condInit_iff ((me1, none, .obj 2)) cnW
theorem condInit_wrong3 : ¬Law CondInitAt (fun a => argM "Semaphore" (fun _ => [.int 1]) (condInit a)) := refutedBy condInit_iff ((me1, none, .obj 2)) cnW
theorem condInit_wrong4 : ¬Law CondInitAt (fun a => sk "_make_methods" (condInit a)) := refutedBy condInit_iff ((me1, none, .obj 2)) cnW
/-- One semaphore for all three -/
theorem condInit_wrong5 : ¬Law CondInitAt (fun a => hear "Semaphore" (o 6) (condInit a)) := refutedBy condInit_iff ((me1, none, .obj 2)) cnW
/-- A lock that is false is taken. -/
theorem condInit_wrong6 : ¬Law CondInitAt (fun a => hear "bool" yes (condInit a)) := refutedBy condInit_iff ((me1, some (.obj 3), .obj 2)) (cnW no)
theorem condState_wrong1 : ¬Law CondStateAt (fun a => sk "context.assert_spawning" (condState a)) := refutedBy condState_iff me1 w0
theorem condState_wrong2 : ¬Law CondStateAt (fun a => asA "_woken_count" "_sleeping_count" (condState a)) := refutedBy condState_iff me1 w0
theorem condState_wrong3 : ¬Law CondStateAt (fun a => do let v ← condState a; return listV (v.members.getD [])) := refutedBy condState_iff me1 w0
def cbA' : V × V := (me1, V.list [.obj 2, .obj 3, .obj 4, .obj 5])
theorem condBack_wrong1 : ¬Law CondBackAt (fun a => sk "_make_methods" (condBack a)) := refutedBy condBack_iff cbA' w0
theorem condBack_wrong2 : ¬Law CondBackAt (fun a => ns "_wait_semaphore" (condBack a)) := refutedBy condBack_iff cbA' w0
/-- What is over is left. -/
theorem condBack_wrong3 : ¬Law CondBackAt (fun a => condBack (a.1, V.list ((a.2.members.getD []).take 4))) := refutedBy condBack_iff ((me1, V.list [.int 1, .int 2, .int 3, .int 4, .int 5])) w0
def coW (r : A := o 4) : World := slW [] [("__enter__", [r]), ("__exit__", [r])]
theorem condEnter_wrong1 : ¬Law (PassOnAt "_lock" "__enter__") (fun a => andV a.1 (passOn "_lock" "__enter__" a)) := refutedBy passOn_iff ((me1, [])) coW
theorem condEnter_wrong2 : ¬Law (PassOnAt "_lock" "__enter__") (passOn "_semlock" "__enter__") := refutedBy passOn_iff ((me1, [])) coW
theorem condEnter_wrong3 : ¬Law (PassOnAt "_lock" "__enter__") (fun a => passL "OSError" (passOn "_lock" "__enter__" a)) := refutedBy passOn_iff ((me1, [])) (coW ose)
theorem condExit_wrong1 : ¬Law (PassOnAt "_lock" "__exit__") (fun a => andV .none (passOn "_lock" "__exit__" a)) := refutedBy passOn_iff exA3 coW
theorem condExit_wrong2 : ¬Law (PassOnAt "_lock" "__exit__") (fun a => passOn "_lock" "__exit__" (a.1, [])) := refutedBy passOn_iff exA3 coW
theorem condExit_wrong3 : ¬Law (PassOnAt "_lock" "__exit__") (fun a => passL "OSError" (passOn "_lock" "__exit__" a)) := refutedBy passOn_iff exA3 (coW ose)
theorem condMethods_wrong1 : ¬Law (MakeMethodsAt "_lock") (makeMethods "_semlock") := refutedBy makeMethods_iff me1 w0
theorem condMethods_wrong2 : ¬Law (MakeMethodsAt "_lock") (fun a => ns "acquire" (makeMethods "_lock" a)) := refutedBy makeMethods_iff me1 w0
theorem condMethods_wrong3 : ¬Law (MakeMethodsAt "_lock") (fun a => asA "acquire" "release" (makeMethods "_lock" a)) := refutedBy makeMethods_iff me1 w0
def ceW (a : A := int 5) (b : A := int 2) : World := slW [("__name__", txt "Condition"), ("_lock", int 7)] [("get_value", [a, b])]
/-- The number that sleep, without those that woke up -/
theorem condRepr_wrong1 : ¬Law CondReprAt (fun a => do let v ← condRepr a; if v = st "<Condition(7, 3)>" then return st "<Condition(7, 5)>" else return v) := refutedBy condRepr_iff me1 ceW
theorem condRepr_wrong2 : ¬Law CondReprAt (fun a => hear "get_value" (int 1) (condRepr a)) := refutedBy condRepr_iff me1 (ceW (err "NotImplementedError"))
theorem condRepr_wrong3 : ¬Law CondReprAt (fun a => passL "KeyboardInterrupt" (condRepr a)) := refutedBy condRepr_iff me1 (ceW halt)
theorem condRepr_wrong4 : ¬Law CondReprAt (fun a => asA "_lock" "_sleeping_count" (condRepr a)) := refutedBy condRepr_iff me1 ceW
def wtW (mine : A := yes) (n : A := int 2) (got : A := yes) : World := slW [("_lock", o 5), ("_semlock", o 6), ("_wait_semaphore", o 7), ("_woken_count", o 8), ("_sleeping_count", o 9)] [("_is_mine", [mine]), ("_count", [n]), ("acquire", [got, yes])]
def wtA (t : Option V := none) : V × Option V := (me1, t)
/-- The lock is given back once, however often it was taken. -/
theorem condWait_wrong1 : ¬Law CondWaitAt (fun a => hear "_count" (int 1) (condWait a)) := refutedBy condWait_iff wtA wtW
theorem condWait_wrong2 : ¬Law CondWaitAt (fun a => condWait (a.1, none)) := refutedBy condWait_iff (wtA (some (.int 3))) wtW
theorem condWait_wrong3 : ¬Law CondWaitAt (fun a => hear "_is_mine" yes (condWait a)) := refutedBy condWait_iff wtA (wtW no)
/-- None is given, and not whether it was woken. -/
theorem condWait_wrong4 : ¬Law CondWaitAt (fun a => andV .none (condWait a)) := refutedBy condWait_iff wtA wtW
/-- After an exception the lock is not taken again. -/
theorem condWait_wrong5 : ¬Law CondWaitAt (fun a => do
    let _ ← mustOwn a.1 "must acquire() condition before using wait()"; let _ ← me (← rd a.1 "_sleeping_count") "release"; let c ← me (← rd (← rd a.1 "_lock") "_semlock") "_count"; let k ← lift (turnsM 0 c)
    let _ ← times a.1 "_lock" "release" [] k; let v ← me (← rd a.1 "_wait_semaphore") "acquire" [.bool true, .none]; let _ ← awake a.1 c []; return v) := refutedBy condWait_iff wtA (wtW (got := halt))
theorem condWait_wrong6 : ¬Law CondWaitAt (fun a => passL "KeyboardInterrupt" (condWait a)) := refutedBy condWait_iff wtA (wtW (got := halt))
theorem condWait_wrong7 : ¬Law CondWaitAt (fun a => do let v ← condWait a; let _ ← me (← rd a.1 "_woken_count") "release"; return v) := refutedBy condWait_iff wtA wtW
def noA (n : Option V := none) : V × Option V := (me1, n)
/-- got are the answers of acquire(), one after the other. -/
def noW (got : List A := [no, no, yes, yes, no]) (mine : A := yes) : World := slW [("_lock", o 5), ("_semlock", o 6), ("_wait_semaphore", o 7), ("_woken_count", o 8), ("_sleeping_count", o 9)] [("_is_mine", [mine]), ("acquire", got)]
theorem condNotify_wrong1 : ¬Law CondNotifyAt (fun a => condNotify (a.1, some (dflt a.2 (.int 2)))) := refutedBy condNotify_iff noA noW
theorem condNotify_wrong2 : ¬Law CondNotifyAt (fun a => condNotify (a.1, none)) := refutedBy condNotify_iff (noA (some (.int 2))) noW
theorem condNotify_wrong3 : ¬Law CondNotifyAt (fun a => notifyIn a.1 (dflt a.2 (.int 1))) := refutedBy condNotify_iff noA (noW (mine := no))
/-- The assert statements that acquire something are gone. -/
theorem condNotify_wrong4 : ¬Law CondNotifyAt (fun a => passL "AssertionError" (condNotify a)) := refutedBy condNotify_iff noA (noW [yes])
/-- It is not waited for the sleeper that wakes up. -/
theorem condNotify_wrong5 : ¬Law CondNotifyAt (fun a => do let _ ← mustOwn a.1 "lock is not owned"; let _ ← me (← rd a.1 "_wait_semaphore") "acquire" [.bool false]; let _ ← loop (lateTurn a.1) (); let _ ← loop (wakeTurn a.1 (dflt a.2 (.int 1))) 0; return .none) := refutedBy condNotify_iff noA noW
/-- What is left in _wait_semaphore stays. -/
theorem condNotify_wrong6 : ¬Law CondNotifyAt (fun a => do let _ ← mustOwn a.1 "lock is not owned"; let _ ← me (← rd a.1 "_wait_semaphore") "acquire" [.bool false]; let _ ← loop (lateTurn a.1) (); let k ← loop (wakeTurn a.1 (dflt a.2 (.int 1))) 0; times a.1 "_woken_count" "acquire" [] k) := refutedBy condNotify_iff noA noW
/-- The times of wait() that were over are not taken away. -/
theorem condNotify_wrong7 : ¬Law CondNotifyAt (fun a => do let _ ← mustOwn a.1 "lock is not owned"; let _ ← me (← rd a.1 "_wait_semaphore") "acquire" [.bool false]; let k ← loop (wakeTurn a.1 (dflt a.2 (.int 1))) 0; let _ ← times a.1 "_woken_count" "acquire" [] k; loop (drainTurn a.1) ()) := refutedBy condNotify_iff noA noW
/-- `sleepers <= n` -/
theorem condNotify_wrong8 : ¬Law CondNotifyAt (fun a => condNotify (a.1, some (match dflt a.2 (.int 1) with | .int i => .int (i + 1) | v => v))) := refutedBy condNotify_iff (noA (some (.int 0))) noW
def naW (e : A := ok) : World := slW [("maxsize", int 99)] [("notify", [e])]
theorem notifyAll_wrong1 : ¬Law NotifyAllAt (fun a => seeA "maxsize" (int 1) (notifyAll a)) := refutedBy notifyAll_iff me1 naW
theorem notifyAll_wrong2 : ¬Law NotifyAllAt (fun a => nk "notify" (notifyAll a)) := refutedBy notifyAll_iff me1 naW
theorem notifyAll_wrong3 : ¬Law NotifyAllAt (fun a => passL "OSError" (notifyAll a)) := refutedBy notifyAll_iff me1 (naW ose)
def wfA (t : Option V := none) : V × V × Option V := (me1, mth "ask", t)
/-- r are the answers of the predicate, n the times. -/
def wfW (r : List A := [no, no, yes]) (n : List A := [int 10, int 11, int 12, int 15]) : World := slW [] [("ask", r), ("time.monotonic", n)]
theorem waitFor_wrong1 : ¬Law WaitForAt (fun a => waitFor (a.1, a.2.1, none)) := refutedBy waitFor_iff (wfA (some (.int 3))) wfW
/-- The predicate is asked once. -/
theorem waitFor_wrong2 : ¬Law WaitForAt (fun a => do let r ← app a.2.1; if (← is r) = true then return r else do let r ← me a.1 "wait" [dflt a.2.2 .none]; return r) := refutedBy waitFor_iff wfA wfW
/-- Each wait has the whole time again. -/
theorem waitFor_wrong3 : ¬Law WaitForAt (fun a => argM "wait" (fun _ => [dflt a.2.2 .none]) (waitFor a)) := refutedBy waitFor_iff (wfA (some (.int 3))) wfW
/-- True and False, and not what the predicate gave -/
theorem waitFor_wrong4 : ¬Law WaitForAt (fun a => do let r ← waitFor a; let b ← is r; return .bool b) := refutedBy waitFor_iff wfA (wfW [int 5])
/-- A time that is over is an error. -/
theorem waitFor_wrong5 : ¬Law WaitForAt (fun a => do let r ← waitFor a; if (← is r) = true then return r else fail (builtinX "TimeoutError" ["OSError"] [])) := refutedBy waitFor_iff (wfA (some (.int 1))) (wfW [no])
/-- When the time is over at once, it is waited once. -/
theorem waitFor_wrong6 : ¬Law WaitForAt (fun a => do let r ← app a.2.1; if (← is r) = true then return r else do let _ ← me a.1 "wait" [dflt a.2.2 .none]; let r ← app a.2.1; return r) := refutedBy waitFor_iff (wfA (some (.int 0))) (wfW [no] [int 10])

/-! ### Event -/
def evW (c : List A := [o 5]) : World := slW [] [("Condition", c), ("Lock", [o 6]), ("Semaphore", [o 7])]
theorem eventInit_wrong1 : ¬Law EventInitAt (fun a => argM "Condition" (fun _ => []) (eventInit a)) := refutedBy eventInit_iff ((me1, .obj 2)) evW
theorem eventInit_wrong2 : ¬Law EventInitAt (fun a => argM "Semaphore" (fun _ => [.int 1]) (eventInit a)) := refutedBy eventInit_iff ((me1, .obj 2)) evW
theorem eventInit_wrong3 : ¬Law EventInitAt (fun a => ns "_flag" (eventInit a)) := refutedBy eventInit_iff ((me1, .obj 2)) evW
theorem eventInit_wrong4 : ¬Law EventInitAt (fun a => asA "Lock" "RLock" (eventInit a)) := refutedBy eventInit_iff ((me1, .obj 2)) evW
def isW (got : List A := [yes]) (x : A := no) (e : A := ok) : World := slW [("_cond", o 5)] [("acquire", got), ("with end", [x]), ("release", [e])]
theorem isSet_wrong1 : ¬Law IsSetAt (fun a => sk "release" (isSet a)) := refutedBy isSet_iff me1 isW
theorem isSet_wrong2 : ¬Law IsSetAt (fun a => flagUp a) := refutedBy isSet_iff me1 isW
theorem isSet_wrong3 : ¬Law IsSetAt (fun a => andV (.bool true) (isSet a)) := refutedBy isSet_iff me1 (isW [no])
theorem isSet_wrong4 : ¬Law IsSetAt (fun a => argM "acquire" (fun _ => []) (isSet a)) := refutedBy isSet_iff me1 isW
/-- What acquire() gave, and not a bool -/
theorem isSet_wrong5 : ¬Law IsSetAt (fun a => andV (.int 1) (isSet a)) := refutedBy isSet_iff me1 (isW [int 1])
theorem eventSet_wrong1 : ¬Law EventSetAt (fun a => sk "notify_all" (eventSet a)) := refutedBy eventSet_iff me1 isW
/-- A second set() counts the semaphore up. -/
theorem eventSet_wrong2 : ¬Law EventSetAt (fun a => sk "acquire" (eventSet a)) := refutedBy eventSet_iff me1 isW
theorem eventSet_wrong3 : ¬Law EventSetAt (fun a => sk "with" (eventSet a)) := refutedBy eventSet_iff me1 isW
theorem eventSet_wrong4 : ¬Law EventSetAt (fun a => passL "OSError" (eventSet a)) := refutedBy eventSet_iff me1 (isW (e := ose))
theorem eventClear_wrong1 : ¬Law EventClearAt (fun a => do let _ ← isSet a; return .none) := refutedBy eventClear_iff me1 isW
theorem eventClear_wrong2 : ¬Law EventClearAt (fun a => sk "acquire" (eventClear a)) := refutedBy eventClear_iff me1 isW
/-- It would wait for the flag. -/
theorem eventClear_wrong3 : ¬Law EventClearAt (fun a => argM "acquire" (fun _ => []) (eventClear a)) := refutedBy eventClear_iff me1 isW
theorem eventClear_wrong4 : ¬Law EventClearAt (fun a => andV (.bool true) (eventClear a)) := refutedBy eventClear_iff me1 isW
def ewA (t : Option V := none) : V × Option V := (me1, t)
theorem eventWait_wrong1 : ¬Law EventWaitAt (fun a => eventWait (a.1, none)) := refutedBy eventWait_iff (ewA (some (.int 3))) (isW [no, yes])
/-- It is not looked at the flag again after the wait. -/
theorem eventWait_wrong2 : ¬Law EventWaitAt (fun a => andV (.bool true) (eventWait a)) := refutedBy eventWait_iff ewA (isW [no])
theorem eventWait_wrong3 : ¬Law EventWaitAt (fun a => sk "wait" (eventWait a)) := refutedBy eventWait_iff ewA (isW [no, yes])
/-- One look at the flag when it is set -/
theorem eventWait_wrong4 : ¬Law EventWaitAt (fun a => isSet a.1) := refutedBy eventWait_iff ewA isW
def erW (b : A := yes) : World := slW [("__qualname__", txt "Event")] [("is_set", [b]), ("type", [o 5]), ("id", [int 255])]
theorem eventRepr_wrong1 : ¬Law EventReprAt (fun a => hear "is_set" yes (eventRepr a)) := refutedBy eventRepr_iff me1 (erW no)
theorem eventRepr_wrong2 : ¬Law EventReprAt (fun a => asA "__qualname__" "__name__" (eventRepr a)) := refutedBy eventRepr_iff me1 erW
/-- The number is written in tens. -/
theorem eventRepr_wrong3 : ¬Law EventReprAt (fun a => do let v ← eventRepr a; if v = st "<Event at 0xff set>" then return st "<Event at 255 set>" else return v) := refutedBy eventRepr_iff me1 erW

/-! ### Barrier -/
def baA (f t : Option V := none) : BarrierArgs := ⟨me1, .int 3, f, t, .obj 2⟩
def baW : World := slW [] [("import", [o 5, .ok (V.list [st "Buffer"])]), ("calcsize", [int 4]), ("Buffer", [o 6]), ("Condition", [o 7])]
theorem barrierInit_wrong1 : ¬Law BarrierInitAt (fun a => barrierInit { a with timeout := none }) := refutedBy barrierInit_iff (baA none (some (.int 5))) baW
theorem barrierInit_wrong2 : ¬Law BarrierInitAt (fun a => barrierInit { a with action := none }) := refutedBy barrierInit_iff (baA (some (.obj 9))) baW
/-- Room for one number -/
theorem barrierInit_wrong3 : ¬Law BarrierInitAt (fun a => argM "Buffer" (fun _ => [.int 4]) (barrierInit a)) := refutedBy barrierInit_iff baA baW
theorem barrierInit_wrong4 : ¬Law BarrierInitAt (fun a => ns "_count" (barrierInit a)) := refutedBy barrierInit_iff baA baW
theorem barrierInit_wrong5 : ¬Law BarrierInitAt (fun a => argM "Condition" (fun _ => [.obj 8]) (barrierInit a)) := refutedBy barrierInit_iff baA baW
def bbW : World := slW [] [("create_memoryview", [o 6]), ("cast", [o 7])]
def bbA : V × V := (me1, V.list [.int 3, .none, .none, .obj 4, .obj 5])
theorem barrierBack_wrong1 : ¬Law BarrierBackAt (fun a => ns "_array" (barrierBack a)) := refutedBy barrierBack_iff bbA bbW
theorem barrierBack_wrong2 : ¬Law BarrierBackAt (fun a => argM "cast" (fun _ => [st "B"]) (barrierBack a)) := refutedBy barrierBack_iff bbA bbW
theorem barrierBack_wrong3 : ¬Law BarrierBackAt (fun a => ns "_timeout" (barrierBack a)) := refutedBy barrierBack_iff bbA bbW
theorem barrierState_wrong1 : ¬Law BarrierStateAt (fun a => asA "_timeout" "_action" (barrierState a)) := refutedBy barrierState_iff me1 w0
theorem barrierState_wrong2 : ¬Law BarrierStateAt (fun a => asA "_wrapper" "_array" (barrierState a)) := refutedBy barrierState_iff me1 w0
theorem barrierState_wrong3 : ¬Law BarrierStateAt (fun a => do let v ← barrierState a; return V.list ((v.members.getD []).take 4)) := refutedBy barrierState_iff me1 w0
def ceV (v : A := int 3) : World := slW [("_array", o 5)] [("[]", [v])]
theorem stateGet_wrong1 : ¬Law (CellGetAt 0) (cellGet 1) := refutedBy cellGet_iff me1 ceV
theorem stateGet_wrong2 : ¬Law (CellGetAt 0) (fun a => andV .none (cellGet 0 a)) := refutedBy cellGet_iff me1 ceV
theorem stateGet_wrong3 : ¬Law (CellGetAt 0) (fun a => passL "IndexError" (cellGet 0 a)) := refutedBy cellGet_iff me1 (ceV (err "IndexError"))
theorem countGet_wrong1 : ¬Law (CellGetAt 1) (cellGet 0) := refutedBy cellGet_iff me1 ceV
theorem countGet_wrong2 : ¬Law (CellGetAt 1) (fun a => andV .none (cellGet 1 a)) := refutedBy cellGet_iff me1 ceV
theorem countGet_wrong3 : ¬Law (CellGetAt 1) (fun a => passL "IndexError" (cellGet 1 a)) := refutedBy cellGet_iff me1 (ceV (err "IndexError"))
def csA : V × V := (me1, .int 7)
def csW (e : A := ok) : World := slW [("_array", o 5)] [("[]=", [e])]
theorem stateSet_wrong1 : ¬Law (CellSetAt 0) (cellSet 1) := refutedBy cellSet_iff csA csW
theorem stateSet_wrong2 : ¬Law (CellSetAt 0) (fun a => cellSet 0 (a.1, .int 0)) := refutedBy cellSet_iff csA csW
theorem stateSet_wrong3 : ¬Law (CellSetAt 0) (fun a => passL "TypeError" (cellSet 0 a)) := refutedBy cellSet_iff csA (csW (err "TypeError"))
theorem countSet_wrong1 : ¬Law (CellSetAt 1) (cellSet 0) := refutedBy cellSet_iff csA csW
theorem countSet_wrong2 : ¬Law (CellSetAt 1) (fun a => cellSet 1 (a.1, .int 0)) := refutedBy cellSet_iff csA csW
theorem countSet_wrong3 : ¬Law (CellSetAt 1) (fun a => passL "TypeError" (cellSet 1 a)) := refutedBy cellSet_iff csA (csW (err "TypeError"))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy
