import PyLean.TextLibs.Sy.Sem
import PyLean.TextLibs.Cn.Wrong

/-! Lib/multiprocessing/synchronize.py: wrong functions that the laws of Sy/Sem.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The global SEM_VALUE_MAX is 9. -/
def gM : S := have_ [("synchronize.SEM_VALUE_MAX", .int 9)]
macro "refutedAt" i:term:max a:term:max w:term:max : term => `(no_lawG $i ["synchronize.SEM_VALUE_MAX"] 40 $a $w gM (by decide +kernel))

/-! ### SemLock -/
def fee : A := oops "FileExistsError" ["OSError", "Exception"]
def siA (c : V := .obj 2) : SemArgs := ⟨me1, .int 1, .int 3, .int 4, c⟩
def siW (sl : List A := [o 7]) (start : String := "spawn") (plat : String := "linux") (name : A := txt "/mp") (reg : A := ok) : World :=
  slW [("platform", txt plat), ("name", name), ("handle", int 5), ("_is_fork_ctx", if start = "fork" then yes else no), ("_semlock", o 7)] [("get_start_method", [txt start]), ("_multiprocessing.SemLock", sl), ("_make_name", [txt "a", txt "b", txt "c"]), ("import", [.ok (V.list [st "register"])]), ("register", [reg]), ("context._default_context.get_context", [o 3])]
/-- get_start_method() is asked twice. -/
theorem semInit_wrong1 : ¬Law SemInitAt (fun a => do if a.ctx = .none then semInit a else do let _ ← me a.ctx "get_start_method"; semInit a) := refutedBy semInit_iff siA siW
/-- A name that is taken is not tried again. -/
theorem semInit_wrong2 : ¬Law SemInitAt (fun a => hear "_multiprocessing.SemLock" (o 7) (semInit a)) := refutedBy semInit_iff siA (siW [fee, o 8])
/-- The start method is not looked at: the name goes at once. -/
theorem semInit_wrong3 : ¬Law SemInitAt (fun a => hear "get_start_method" (txt "fork") (semInit a)) := refutedBy semInit_iff siA siW
/-- kind, maxvalue and value in another order -/
theorem semInit_wrong4 : ¬Law SemInitAt (fun a => semInit { a with value := a.maxvalue, maxvalue := a.value }) := refutedBy semInit_iff siA siW
theorem semInit_wrong5 : ¬Law SemInitAt (fun a => sk "register" (semInit a)) := refutedBy semInit_iff siA siW
theorem semInit_wrong6 : ¬Law SemInitAt (fun a => nk "util.Finalize" (semInit a)) := refutedBy semInit_iff siA siW
theorem semInit_wrong7 : ¬Law SemInitAt (fun a => sk "util.register_after_fork" (semInit a)) := refutedBy semInit_iff siA siW
theorem semInit_wrong8 : ¬Law SemInitAt (fun a => sk "_make_methods" (semInit a)) := refutedBy semInit_iff siA siW
/-- On Windows too a function for the fork is registered. -/
theorem semInit_wrong9 : ¬Law SemInitAt (fun a => seeA "platform" (txt "linux") (semInit a)) := refutedBy semInit_iff siA (siW (plat := "win32"))
/-- An OSError of another kind is no taken name. -/
theorem semInit_wrong10 : ¬Law SemInitAt (fun a => passL "OSError" (semInit a)) := refutedBy semInit_iff siA (siW [ose])
/-- A semaphore without a name is registered. -/
theorem semInit_wrong11 : ¬Law SemInitAt (fun a => seeA "name" (txt "/mp") (semInit a)) := refutedBy semInit_iff siA (siW (name := .ok .none))
/-- A ctx of None is asked itself. -/
theorem semInit_wrong12 : ¬Law SemInitAt (fun a => semWith a a.ctx) := refutedBy semInit_iff (siA .none) siW
/-- The search ends after 99 attempts, and after 101; the law here is that of one turn. -/
theorem semInit_wrong13 : ¬Law (fun i w s y => SemTurn siA (.bool false) w i s y) (fun i => semTurn siA (.bool false) (i + 1)) := no_law (fun {i w s y} => semTurn_iff (a := siA) (u := .bool false) (w := w) i s y) 40 98 (siW [fee]) (by decide +kernel)
theorem semInit_wrong14 : ¬Law (fun i w s y => SemTurn siA (.bool false) w i s y) (fun i => semTurn siA (.bool false) (i - 1)) := no_law (fun {i w s y} => semTurn_iff (a := siA) (u := .bool false) (w := w) i s y) 40 99 (siW [fee]) (by decide +kernel)
def owW (r : A := o 4) (n : A := ok) : World := slW [] [("_after_fork", [r]), ("import", [.ok (V.list [st "unregister"])]), ("sem_unlink", [n]), ("_is_zero", [r]), ("__enter__", [r]), ("__exit__", [r]), ("_get_value", [r])]
theorem afterFork_wrong1 : ¬Law AfterForkAt (fun a => sk "_after_fork" (afterFork a)) := refutedBy afterFork_iff me1 owW
theorem afterFork_wrong2 : ¬Law AfterForkAt (fun a => do let v ← me (← rd a "_semlock") "_after_fork"; return v) := refutedBy afterFork_iff me1 owW
theorem afterFork_wrong3 : ¬Law AfterForkAt (fun a => passL "OSError" (afterFork a)) := refutedBy afterFork_iff me1 (owW ose)
theorem semClean_wrong1 : ¬Law SemCleanAt (fun a => sk "unregister" (semClean a)) := refutedBy semClean_iff (st "/mp") owW
theorem semClean_wrong2 : ¬Law SemCleanAt (fun a => passL "OSError" (semClean a)) := refutedBy semClean_iff (st "/mp") (owW (n := ose))
/-- It is registered as shared memory. -/
theorem semClean_wrong3 : ¬Law SemCleanAt (fun a => argM "unregister" (fun _ => [a, st "shared_memory"]) (semClean a)) := refutedBy semClean_iff (st "/mp") owW
theorem semMethods_wrong1 : ¬Law (MakeMethodsAt "_semlock") (fun a => ns "release" (makeMethods "_semlock" a)) := refutedBy makeMethods_iff me1 owW
theorem semMethods_wrong2 : ¬Law (MakeMethodsAt "_semlock") (fun a => asA "release" "acquire" (makeMethods "_semlock" a)) := refutedBy makeMethods_iff me1 owW
theorem semMethods_wrong3 : ¬Law (MakeMethodsAt "_semlock") (makeMethods "_lock") := refutedBy makeMethods_iff me1 owW
theorem locked_wrong1 : ¬Law (PassOnAt "_semlock" "_is_zero") (fun a => andV .none (passOn "_semlock" "_is_zero" a)) := refutedBy passOn_iff ((me1, [])) owW
theorem locked_wrong2 : ¬Law (PassOnAt "_semlock" "_is_zero") (passOn "_semlock" "_is_mine") := refutedBy passOn_iff ((me1, [])) owW
theorem locked_wrong3 : ¬Law (PassOnAt "_semlock" "_is_zero") (fun a => passL "OSError" (passOn "_semlock" "_is_zero" a)) := refutedBy passOn_iff ((me1, [])) (owW ose)
/-- The object itself is given. -/
theorem semEnter_wrong1 : ¬Law (PassOnAt "_semlock" "__enter__") (fun a => andV a.1 (passOn "_semlock" "__enter__" a)) := refutedBy passOn_iff ((me1, [])) owW
theorem semEnter_wrong2 : ¬Law (PassOnAt "_semlock" "__enter__") (passOn "_semlock" "acquire") := refutedBy passOn_iff ((me1, [])) owW
theorem semEnter_wrong3 : ¬Law (PassOnAt "_semlock" "__enter__") (fun a => passL "OSError" (passOn "_semlock" "__enter__" a)) := refutedBy passOn_iff ((me1, [])) (owW ose)
def exA3 : V × List V := (me1, [.obj 2, .obj 3, .obj 4])
/-- What __exit__() of the semaphore answers is lost. -/
theorem semExit_wrong1 : ¬Law (PassOnAt "_semlock" "__exit__") (fun a => andV .none (passOn "_semlock" "__exit__" a)) := refutedBy passOn_iff exA3 owW
theorem semExit_wrong2 : ¬Law (PassOnAt "_semlock" "__exit__") (fun a => passOn "_semlock" "__exit__" (a.1, [])) := refutedBy passOn_iff exA3 owW
theorem semExit_wrong3 : ¬Law (PassOnAt "_semlock" "__exit__") (fun a => passL "OSError" (passOn "_semlock" "__exit__" a)) := refutedBy passOn_iff exA3 (owW ose)
theorem getValue_wrong1 : ¬Law (PassOnAt "_semlock" "_get_value") (passOn "_semlock" "_count") := refutedBy passOn_iff ((me1, [])) owW
theorem getValue_wrong2 : ¬Law (PassOnAt "_semlock" "_get_value") (fun a => andV .none (passOn "_semlock" "_get_value" a)) := refutedBy passOn_iff ((me1, [])) owW
theorem getValue_wrong3 : ¬Law (PassOnAt "_semlock" "_get_value") (fun a => passL "NotImplementedError" (passOn "_semlock" "_get_value" a)) := refutedBy passOn_iff ((me1, [])) (owW (err "NotImplementedError"))
def ssW (plat : String := "linux") (fork : A := no) : World := slW [("platform", txt plat), ("_is_fork_ctx", fork), ("handle", int 5)] [("duplicate_for_child", [int 6]), ("context.get_spawning_popen", [o 8])]
theorem semState_wrong1 : ¬Law SemStateAt (fun a => seeA "_is_fork_ctx" no (semState a)) := refutedBy semState_iff me1 (ssW (fork := yes))
theorem semState_wrong2 : ¬Law SemStateAt (fun a => sk "context.assert_spawning" (semState a)) := refutedBy semState_iff me1 ssW
/-- On Windows the handle is not copied. -/
theorem semState_wrong3 : ¬Law SemStateAt (fun a => seeA "platform" (txt "linux") (semState a)) := refutedBy semState_iff me1 (ssW "win32")
theorem semState_wrong4 : ¬Law SemStateAt (fun a => asA "maxvalue" "kind" (semState a)) := refutedBy semState_iff me1 ssW
/-- On Windows too a fork context is refused. -/
theorem semState_wrong5 : ¬Law SemStateAt (fun a => do if (← is (← rd a "_is_fork_ctx")) = true then fail (builtinX "RuntimeError" [] (cs forkT)) else semState a) := refutedBy semState_iff me1 (ssW "win32" yes)
def sbA (h : V := .int 5) : V × V := (me1, V.list [h, .int 1, .int 2, .none])
def sbW : World := slW [] [("_multiprocessing.SemLock._rebuild", [o 7])]
theorem semBack_wrong1 : ¬Law SemBackAt (fun a => ns "_is_fork_ctx" (semBack a)) := refutedBy semBack_iff sbA sbW
theorem semBack_wrong2 : ¬Law SemBackAt (fun a => setTo "_is_fork_ctx" (.bool true) (semBack a)) := refutedBy semBack_iff sbA sbW
theorem semBack_wrong3 : ¬Law SemBackAt (fun a => sk "_make_methods" (semBack a)) := refutedBy semBack_iff sbA sbW
/-- The state is one argument. -/
theorem semBack_wrong4 : ¬Law SemBackAt (fun a => argF "_multiprocessing.SemLock._rebuild" (fun _ => [a.2]) (semBack a)) := refutedBy semBack_iff sbA sbW
/-- %s and not %r: a handle that is a text has no quotes. -/
theorem semBack_wrong5 : ¬Law SemBackAt (fun a => argF "util.debug" (fun _ => [st "recreated blocker with handle a"]) (semBack a)) := refutedBy semBack_iff (sbA (st "a")) sbW
def mnW : World := slW [] [("process.current_process", [o 4]), ("[]", [txt "/mp-1"]), ("next", [txt "ab_c"])]
theorem makeName_wrong1 : ¬Law MakeNameAt (fun a => hear "next" (txt "x") (makeName a)) := refutedBy makeName_iff () mnW
theorem makeName_wrong2 : ¬Law MakeNameAt (fun a => argF "[]" (fun l => [l.headD .none, st "authkey"]) (makeName a)) := refutedBy makeName_iff () mnW
/-- No '-' between the two -/
theorem makeName_wrong3 : ¬Law MakeNameAt (fun a => do let v ← makeName a; if v = st "/mp-1-ab_c" then return st "/mp-1ab_c" else return v) := refutedBy makeName_iff () mnW

/-! ### Semaphore, BoundedSemaphore, Lock and RLock -/
def ciV (v : Option V := none) : V × Option V × V := (me1, v, .obj 2)
theorem countInit_wrong1 : ¬Law CountInitAt (fun a => countInit (a.1, some (dflt a.2.1 (.int 0)), a.2.2)) := refutedAt countInit_iff ciV w0
theorem countInit_wrong2 : ¬Law CountInitAt boundInit := refutedAt countInit_iff ciV w0
theorem countInit_wrong3 : ¬Law CountInitAt (fun a => countInit (a.1, a.2.1, .none)) := refutedAt countInit_iff ciV w0
theorem countInit_wrong4 : ¬Law CountInitAt (fun a => countInit (a.1, none, a.2.2)) := refutedAt countInit_iff (ciV (some (.int 5))) w0
theorem countInit_wrong5 : ¬Law CountInitAt (fun a => argF "SemLock.__init__" (fun l => l.set 1 (.int 0)) (countInit a)) := refutedAt countInit_iff ciV w0
theorem boundInit_wrong1 : ¬Law BoundInitAt countInit := refutedAt boundInit_iff ciV w0
theorem boundInit_wrong2 : ¬Law BoundInitAt (fun a => boundInit (a.1, some (dflt a.2.1 (.int 0)), a.2.2)) := refutedAt boundInit_iff ciV w0
theorem boundInit_wrong3 : ¬Law BoundInitAt (fun a => boundInit (a.1, a.2.1, .none)) := refutedAt boundInit_iff ciV w0
theorem lockInit_wrong1 : ¬Law (LockInitAt 1) (lockInit 0) := refutedBy lockInit_iff ((me1, .obj 2)) w0
theorem lockInit_wrong2 : ¬Law (LockInitAt 1) (fun a => nk "SemLock.__init__" (lockInit 1 a)) := refutedBy lockInit_iff ((me1, .obj 2)) w0
theorem lockInit_wrong3 : ¬Law (LockInitAt 1) (fun a => argF "SemLock.__init__" (fun l => l.set 3 (.int 0)) (lockInit 1 a)) := refutedBy lockInit_iff ((me1, .obj 2)) w0
theorem rlockInit_wrong1 : ¬Law (LockInitAt 0) (lockInit 1) := refutedBy lockInit_iff ((me1, .obj 2)) w0
theorem rlockInit_wrong2 : ¬Law (LockInitAt 0) (fun a => nk "SemLock.__init__" (lockInit 0 a)) := refutedBy lockInit_iff ((me1, .obj 2)) w0
theorem rlockInit_wrong3 : ¬Law (LockInitAt 0) (fun a => argF "SemLock.__init__" (fun l => l.set 2 (.int 0)) (lockInit 0 a)) := refutedBy lockInit_iff ((me1, .obj 2)) w0
/-- A KeyboardInterrupt, which is no Exception -/
def halt : A := .error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
def crW (v : A := int 3) : World := slW [("__name__", txt "Semaphore"), ("maxvalue", int 4)] [("get_value", [v])]
/-- The error of get_value() goes on, as before it was caught. -/
theorem countRepr_wrong1 : ¬Law CountReprAt (fun a => do let v ← me a "get_value"; let n ← rd (← rd a "__class__") "__name__"; let t ← lift (strA n); let u ← lift (strA v); return .str (cs "<" ++ (t ++ (cs "(value=" ++ (u ++ cs ")>"))))) := refutedBy countRepr_iff me1 (crW (err "NotImplementedError"))
/-- A KeyboardInterrupt is caught too. -/
theorem countRepr_wrong2 : ¬Law CountReprAt (fun a => do match ← tryL (countRepr a) ["KeyboardInterrupt"] with | .inl _ => return st "<Semaphore(value=unknown)>" | .inr v => return v) := refutedBy countRepr_iff me1 (crW halt)
theorem countRepr_wrong3 : ¬Law CountReprAt boundRepr := refutedBy countRepr_iff me1 crW
theorem countRepr_wrong4 : ¬Law CountReprAt (fun a => hear "get_value" (st "unknown" |> .ok) (countRepr a)) := refutedBy countRepr_iff me1 crW
theorem boundRepr_wrong1 : ¬Law BoundReprAt countRepr := refutedBy boundRepr_iff me1 crW
theorem boundRepr_wrong2 : ¬Law BoundReprAt (fun a => asA "maxvalue" "value" (boundRepr a)) := refutedBy boundRepr_iff me1 crW
theorem boundRepr_wrong3 : ¬Law BoundReprAt (fun a => hear "get_value" (int 4) (boundRepr a)) := refutedBy boundRepr_iff me1 crW
theorem boundRepr_wrong4 : ¬Law BoundReprAt (fun a => passL "NotImplementedError" (do let _ ← me a "get_value"; boundRepr a)) := refutedBy boundRepr_iff me1 (crW (err "NotImplementedError"))
/-- The attribute name gives n for the process and the thread. -/
def lrW (mine : A := yes) (zero : A := no) (count : A := int 1) (n : A := txt "P-1") : World := slW [("__name__", txt "Lock"), ("name", n)] [("_is_mine", [mine]), ("_is_zero", [zero]), ("_count", [count]), ("process.current_process", [o 4]), ("threading.current_thread", [o 5])]
/-- The name of the thread is left out. -/
theorem lockRepr_wrong1 : ¬Law LockReprAt (fun a => do match ← tryL (do let n ← rd (← fn "process.current_process") "name"; return n) ["Exception"] with | .inl _ => lockShow a (st "unknown") | .inr n => lockShow a n) := refutedBy lockRepr_iff me1 lrW
/-- _is_zero() is read the wrong way round. -/
theorem lockRepr_wrong2 : ¬Law LockReprAt (fun a => hear "_is_zero" yes (lockRepr a)) := refutedBy lockRepr_iff me1 (lrW no no)
/-- `_count() >= 0` -/
theorem lockRepr_wrong3 : ¬Law LockReprAt (fun a => hear "_count" (int 1) (lockRepr a)) := refutedBy lockRepr_iff me1 (lrW no yes (int 0))
/-- An exception goes on. -/
theorem lockRepr_wrong4 : ¬Law LockReprAt (fun a => do let n ← lockWho a; lockShow a n) := refutedBy lockRepr_iff me1 (lrW ose)
/-- 'MainThread' is shown too. -/
theorem lockRepr_wrong5 : ¬Law LockReprAt (fun a => hear "!=" yes (do let v ← lockRepr a; if v = st "<Lock(owner=MainThread)>" then return st "<Lock(owner=MainThread|MainThread)>" else return v)) := refutedBy lockRepr_iff me1 (lrW (n := txt "MainThread"))
theorem lockRepr_wrong6 : ¬Law LockReprAt rlockRepr := refutedBy lockRepr_iff me1 lrW
theorem rlockRepr_wrong1 : ¬Law RlockReprAt lockRepr := refutedBy rlockRepr_iff me1 lrW
/-- The count of a lock that nobody has is 'nonzero'. -/
theorem rlockRepr_wrong2 : ¬Law RlockReprAt (fun a => do let v ← rlockRepr a; if v = st "<Lock(None, 0)>" then return st "<Lock(None, nonzero)>" else return v) := refutedBy rlockRepr_iff me1 (lrW no)
/-- The count is shown for another owner. -/
theorem rlockRepr_wrong3 : ¬Law RlockReprAt (fun a => do let v ← rlockRepr a; if v = st "<Lock(SomeOtherThread, nonzero)>" then return st "<Lock(SomeOtherThread, 1)>" else return v) := refutedBy rlockRepr_iff me1 (lrW no yes)
theorem rlockRepr_wrong4 : ¬Law RlockReprAt (fun a => do let p ← rlockWho a; rlockShow a p) := refutedBy rlockRepr_iff me1 (lrW ose)
theorem rlockRepr_wrong5 : ¬Law RlockReprAt (fun a => hear "_count" (int 1) (rlockRepr a)) := refutedBy rlockRepr_iff me1 (lrW (count := int 2))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy
