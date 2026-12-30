import PyLean.TextLibs.Aio.Handle
import PyLean.TextLibs.Aio.WrongTrans

/-! Lib/asyncio/events.py: wrong functions that the laws of Aio/Policy.lean and Aio/Handle.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- A world where each name of ms is a method that gives these answers -/
def mW (ms : List (String × List A)) (at_ : List (String × A) := []) (fs : List (String × List A) := []) : World := slW (at_ ++ ms.map fun m => (m.1, .ok (mth m.1))) (ms ++ fs)
macro "refutedE" i:term:max a:term:max w:term:max s:term:max : term => `(no_lawG $i ["events._event_loop_policy"] 40 $a $w $s (by decide +kernel))

/-! ### The constant bodies, and those of the abstract classes -/
def syncS : Stub := ⟨"AbstractServer.close", false, ["self"], 1, false, [], false⟩
def coroS : Stub := ⟨"AbstractServer.start_serving", true, ["self"], 1, false, [], false⟩
/-- None -/
theorem evStub_wrong1 : ¬Law (StubAt syncS) (fun _ => return .none) := refutedBy stub_iff ⟨[me1], [], false, by decide⟩ w0
/-- The call of an `async def` raises at once. -/
theorem evStub_wrong2 : ¬Law (StubAt coroS) (fun _ => fail notImplX) := refutedBy stub_iff ⟨[me1], [], false, by decide⟩ w0
/-- The await gives None. -/
theorem evStub_wrong3 : ¬Law (StubAt coroS) (fun a => if a.awaited = true then return .none else stub coroS a) := refutedBy stub_iff ⟨[me1], [], true, by decide⟩ w0
/-- A function that is no coroutine gives one. -/
theorem evStub_wrong4 : ¬Law (StubAt syncS) (fun _ => return coroOf "AbstractServer.close") := refutedBy stub_iff ⟨[me1], [], false, by decide⟩ w0
/-- self is asked. -/
theorem evStub_wrong5 : ¬Law (StubAt syncS) (fun _ => do let _ ← rd me1 "close"; fail notImplX) := refutedBy stub_iff ⟨[me1], [], false, by decide⟩ w0
/-- None is entered. -/
theorem enterS_wrong1 : ¬Law EnterSAt (fun a => if a.2 = true then return .none else enterS a) := refutedBy enterS_iff (me1, true) w0
theorem enterS_wrong2 : ¬Law EnterSAt (fun a => return a.1) := refutedBy enterS_iff (me1, false) w0
/-- start_serving() is called first. -/
theorem enterS_wrong3 : ¬Law EnterSAt (fun a => do if a.2 = true then do let _ ← me a.1 "start_serving"; return a.1 else enterS a) := refutedBy enterS_iff (me1, true) w0
def exS (c : A := ok) (r : A := ok) : World := mW [("close", [c]), ("wait_closed", [o 8]), ("await", [r])]
def exA : V × List V × Bool := (me1, [.none, .none, .none], true)
/-- The server is not closed. -/
theorem exitS_wrong1 : ¬Law ExitSAt (fun a => sk "close" (exitS a)) := refutedBy exitS_iff exA exS
/-- wait_closed() is not awaited. -/
theorem exitS_wrong2 : ¬Law ExitSAt (fun a => sk "await" (exitS a)) := refutedBy exitS_iff exA exS
/-- True: the exception is taken. -/
theorem exitS_wrong3 : ¬Law ExitSAt (fun a => andV (.bool true) (exitS a)) := refutedBy exitS_iff exA exS
/-- An exception of the await is dropped. -/
theorem exitS_wrong4 : ¬Law ExitSAt (fun a => passL "OSError" (exitS a)) := refutedBy exitS_iff exA (exS ok ose)
/-- A StopIteration stays one. -/
theorem exitS_wrong5 : ¬Law ExitSAt (fun a => do let _ ← me a.1 "close"; let c ← me a.1 "wait_closed"; let _ ← awaitL c; return .none) := refutedBy exitS_iff exA (exS (err "StopIteration"))
def csA : SoonArgs := ⟨me1, .obj 2, [.obj 3], some (.obj 4)⟩
/-- The context is dropped. -/
theorem callSoon_wrong1 : ¬Law CallSoonAt (fun a => callSoon { a with context := none }) := refutedBy callSoon_iff csA (mW [("call_later", [o 8])])
theorem callSoon_wrong2 : ¬Law CallSoonAt (fun a => callSoon { a with args := [] }) := refutedBy callSoon_iff csA (mW [("call_later", [o 8])])
/-- context is not passed when it is left out. -/
theorem callSoon_wrong3 : ¬Law CallSoonAt (fun a => do if a.context = none then do let v ← me a.self "call_later" (.int 0 :: a.callback :: a.args); return v else callSoon a) := refutedBy callSoon_iff { csA with context := none } (mW [("call_later", [o 8])])
/-- None in the place of the handle -/
theorem callSoon_wrong4 : ¬Law CallSoonAt (fun a => andV .none (callSoon a)) := refutedBy callSoon_iff csA (mW [("call_later", [o 8])])
theorem callSoon_wrong5 : ¬Law CallSoonAt (fun a => do let v ← me a.self "call_later" (.int 1 :: a.callback :: a.args) [(cs "context", dflt a.context .none)]; return v) := refutedBy callSoon_iff csA (mW [("call_later", [o 8])])

/-! ### The policy and the functions of the module -/
theorem policyInit_wrong1 : ¬Law PolicyInitAt (fun o => do let _ ← sets o "_local" .none; return .none) := refutedBy policyInit_iff me1 (mW [("_Local", [o 8])])
theorem policyInit_wrong2 : ¬Law PolicyInitAt (fun o => ns "_local" (policyInit o)) := refutedBy policyInit_iff me1 (mW [("_Local", [o 8])])
/-- The class in the place of an instance -/
theorem policyInit_wrong3 : ¬Law PolicyInitAt (fun o => do let l ← rd o "_Local"; let _ ← sets o "_local" l; return .none) := refutedBy policyInit_iff me1 (mW [("_Local", [o 8])])
def pgW (l : A) (n : A := .ok (st "T'")) : World := slW [("_loop", l), ("name", n)] [("threading.current_thread", [o 6])]
/-- None without a loop -/
theorem policyGet_wrong1 : ¬Law PolicyGetAt (fun o => passL "RuntimeError" (policyGet o)) := refutedBy policyGet_iff me1 (pgW ok)
/-- The name as it is -/
theorem policyGet_wrong2 : ¬Law PolicyGetAt (fun _ => fail (builtinX "RuntimeError" [] (cs "There is no current event loop in thread T'."))) := refutedBy policyGet_iff me1 (pgW ok)
/-- A loop that is not true is none. -/
theorem policyGet_wrong3 : ¬Law PolicyGetAt (fun o => do let v ← policyGet o; if v = .int 0 then fail (builtinX "RuntimeError" [] []) else return v) := refutedBy policyGet_iff me1 (pgW (int 0))
/-- The loop is read once. -/
theorem policyGet_wrong4 : ¬Law PolicyGetAt (fun o => do let l ← rd o "_local"; let v ← rd l "_loop"; if v = .none then policyGet o else return v) := refutedBy policyGet_iff me1 (pgW (int 5))
/-- A tuple as the name is shown whole. -/
theorem policyGet_wrong5 : ¬Law PolicyGetAt (fun _ => do let _ ← fn "threading.current_thread"; fail (builtinX "RuntimeError" [] (cs "There is no current event loop in thread (1,)."))) := refutedBy policyGet_iff me1 (pgW ok (.ok (V.list [.int 1])))
def psW (b : A := no) : World := slW [("__name__", .ok (st "int"))] [("isinstance", [b]), ("type", [o 6])]
theorem policySet_wrong1 : ¬Law PolicySetAt (fun a => hear "isinstance" yes (policySet a)) := refutedBy policySet_iff (me1, .int 5) psW
/-- None is refused. -/
theorem policySet_wrong2 : ¬Law PolicySetAt (fun a => do if a.2 = .none then fail (typeX []) else policySet a) := refutedBy policySet_iff (me1, .none) psW
theorem policySet_wrong3 : ¬Law PolicySetAt (fun a => passL "TypeError" (policySet a)) := refutedBy policySet_iff (me1, .int 5) psW
theorem policySet_wrong4 : ¬Law PolicySetAt (fun a => ns "_loop" (policySet a)) := refutedBy policySet_iff (me1, .obj 5) (psW yes)
theorem policySet_wrong5 : ¬Law PolicySetAt (fun a => argF "isinstance" (fun l => l.take 1 ++ [cls "_AbstractEventLoopPolicy"]) (policySet a)) := refutedBy policySet_iff (me1, .obj 5) (psW yes)
/-- The new loop becomes the current one. -/
theorem policyNew_wrong1 : ¬Law PolicyNewAt (fun o => do let v ← policyNew o; let _ ← me o "set_event_loop" [v]; return v) := refutedBy policyNew_iff me1 (mW [("_loop_factory", [o 8]), ("set_event_loop", [ok])])
theorem policyNew_wrong2 : ¬Law PolicyNewAt (fun o => andV .none (policyNew o)) := refutedBy policyNew_iff me1 (mW [("_loop_factory", [o 8]), ("set_event_loop", [ok])])
/-- Without a factory None -/
theorem policyNew_wrong3 : ¬Law PolicyNewAt (fun o => passL "TypeError" (policyNew o)) := refutedBy policyNew_iff me1 (slW [("_loop_factory", ok)])
theorem runningLoop_wrong1 : ¬Law RunningLoopAt (fun a => passL "RuntimeError" (runningLoop a)) := refutedBy runningLoop_iff () (slW [] [("_get_running_loop", [ok])])
theorem runningLoop_wrong2 : ¬Law RunningLoopAt (fun a => do let v ← runningLoop a; if v = .int 0 then fail (builtinX "RuntimeError" [] (cs "no running event loop")) else return v) := refutedBy runningLoop_iff () (slW [] [("_get_running_loop", [int 0])])
theorem runningLoop_wrong3 : ¬Law RunningLoopAt (fun _ => do let l ← fn "_get_running_loop"; if l = .none then fail (builtinX "RuntimeError" [] (cs "There is no current event loop")) else return l) := refutedBy runningLoop_iff () (slW [] [("_get_running_loop", [ok])])
def grW (p : A) : World := slW [("loop_pid", p)] [("os.getpid", [int 100])]
/-- The process is not looked at. -/
theorem getRunning_wrong1 : ¬Law GetRunningAt (fun a => hear "os.getpid" (int 7) (getRunning a)) := refutedBy getRunning_iff () (grW (tuple [.obj 3, .int 7]))
theorem getRunning_wrong2 : ¬Law GetRunningAt (fun a => do let v ← getRunning a; if v = .none then fail (builtinX "RuntimeError" [] []) else return v) := refutedBy getRunning_iff () (grW (tuple [.none, .none]))
/-- The two are taken in the other order. -/
theorem getRunning_wrong3 : ¬Law GetRunningAt (fun a => seeA "loop_pid" (tuple [.int 100, .obj 3]) (getRunning a)) := refutedBy getRunning_iff () (grW (tuple [.obj 3, .int 100]))
/-- os.getpid() is asked although there is no loop. -/
theorem getRunning_wrong4 : ¬Law GetRunningAt (fun a => do let _ ← fn "os.getpid"; getRunning a) := refutedBy getRunning_iff () (grW (tuple [.none, .none]))
theorem setRunning_wrong1 : ¬Law SetRunningAt (fun l => do let g ← fn "os.getpid"; let _ ← sets (cls "_running_loop") "loop_pid" (V.list [g, l]); return .none) := refutedBy setRunning_iff (.obj 3) (grW ok)
theorem setRunning_wrong2 : ¬Law SetRunningAt (fun l => do if l = .none then do let _ ← sets (cls "_running_loop") "loop_pid" (V.list [.none, .none]); return .none else setRunning l) := refutedBy setRunning_iff .none (grW ok)
theorem setRunning_wrong3 : ¬Law SetRunningAt (fun l => ns "loop_pid" (setRunning l)) := refutedBy setRunning_iff (.obj 3) (grW ok)
def gsE (v : V) : S := have_ [("events._event_loop_policy", v)]
def ipW (p : A) : World := slW [("platform", p)] [("import", [.ok (cls "policy")]), ("policy", [o 8])]
theorem initPolicy_wrong1 : ¬Law InitPolicyAt (fun a => sk "with" (initPolicy a)) := refutedE initPolicy_iff () (ipW (.ok (st "linux"))) (gsE .none)
/-- The policy that is there is replaced. -/
theorem initPolicy_wrong2 : ¬Law InitPolicyAt (fun a => do let _ ← lift (setE .none); initPolicy a) := refutedE initPolicy_iff () (ipW (.ok (st "linux"))) (gsE (.obj 5))
theorem initPolicy_wrong3 : ¬Law InitPolicyAt (fun a => seeA "platform" (.ok (st "linux")) (initPolicy a)) := refutedE initPolicy_iff () (ipW (.ok (st "win32"))) (gsE .none)
/-- The class, not an instance -/
theorem initPolicy_wrong4 : ¬Law InitPolicyAt (fun a => do let _ ← initPolicy a; let _ ← lift (setE (cls "policy")); return .none) := refutedE initPolicy_iff () (ipW (.ok (st "linux"))) (gsE .none)
theorem initPolicy_wrong5 : ¬Law InitPolicyAt (fun a => passL "OSError" (initPolicy a)) := refutedE initPolicy_iff () (slW [("platform", .ok (st "linux"))] [("import", [ose])]) (gsE .none)
/-- None when there is none -/
theorem getPolicy_wrong1 : ¬Law GetPolicyAt (fun _ => do let v ← lift gE; return v) := refutedE getPolicy_iff () w0 (gsE .none)
/-- _init_event_loop_policy() is always called. -/
theorem getPolicy_wrong2 : ¬Law GetPolicyAt (fun _ => do let _ ← fn "_init_event_loop_policy"; let v ← lift gE; return v) := refutedE getPolicy_iff () w0 (gsE (.obj 5))
/-- What _init_event_loop_policy() gives is taken. -/
theorem getPolicy_wrong3 : ¬Law GetPolicyAt (fun a => do let p ← lift gE; if p = .none then do let v ← fn "_init_event_loop_policy"; return v else getPolicy a) := refutedE getPolicy_iff () (slW [] [("_init_event_loop_policy", [o 5])]) (gsE .none)
theorem getPolicyOld_wrong1 : ¬Law GetPolicyOldAt (fun a => sk "warnings._deprecated" (getPolicyOld a)) := refutedBy getPolicyOld_iff () (slW [] [("_get_event_loop_policy", [o 5])])
theorem getPolicyOld_wrong2 : ¬Law GetPolicyOldAt (fun a => argK "warnings._deprecated" (fun _ => [(cs "remove", V.list [.int 3, .int 17])]) (getPolicyOld a)) := refutedBy getPolicyOld_iff () (slW [] [("_get_event_loop_policy", [o 5])])
theorem getPolicyOld_wrong3 : ¬Law GetPolicyOldAt (fun a => andV .none (getPolicyOld a)) := refutedBy getPolicyOld_iff () (slW [] [("_get_event_loop_policy", [o 5])])
/-- A DeprecationWarning that is raised is dropped. -/
theorem getPolicyOld_wrong4 : ¬Law GetPolicyOldAt (fun a => passL "DeprecationWarning" (getPolicyOld a)) := refutedBy getPolicyOld_iff () (slW [] [("warnings._deprecated", [err "DeprecationWarning"])])
theorem setPolicy_wrong1 : ¬Law SetPolicyAt (fun a => hear "isinstance" yes (setPolicy a)) := refutedE setPolicy_iff (.int 5) psW (gsE .none)
/-- None is refused. -/
theorem setPolicy_wrong2 : ¬Law SetPolicyAt (fun a => do if a = .none then fail (typeX []) else setPolicy a) := refutedE setPolicy_iff .none psW (gsE (.obj 4))
theorem setPolicy_wrong3 : ¬Law SetPolicyAt (fun _ => return .none) := refutedE setPolicy_iff .none psW (gsE (.obj 4))
/-- The other name in the text -/
theorem setPolicy_wrong4 : ¬Law SetPolicyAt (fun a => onlyA "_AbstractEventLoopPolicy" "policy must be an instance of _AbstractEventLoopPolicy or None, not '" a do let _ ← lift (setE a); return .none) := refutedE setPolicy_iff (.int 5) psW (gsE .none)
theorem setPolicyOld_wrong1 : ¬Law SetPolicyOldAt (fun a => sk "warnings._deprecated" (setPolicyOld a)) := refutedBy setPolicyOld_iff (.obj 3) w0
theorem setPolicyOld_wrong2 : ¬Law SetPolicyOldAt (fun a => argF "_set_event_loop_policy" (fun _ => [.none]) (setPolicyOld a)) := refutedBy setPolicyOld_iff (.obj 3) w0
theorem setPolicyOld_wrong3 : ¬Law SetPolicyOldAt (fun a => argF "warnings._deprecated" (fun _ => [st "asyncio.get_event_loop_policy"]) (setPolicyOld a)) := refutedBy setPolicyOld_iff (.obj 3) w0
theorem getLoop_wrong1 : ¬Law GetLoopAt (fun a => hear "_get_running_loop" ok (getLoop a)) := refutedBy getLoop_iff () (slW [] [("_get_running_loop", [o 5])])
theorem getLoop_wrong2 : ¬Law GetLoopAt (fun a => runningLoop a) := refutedBy getLoop_iff () (slW [] [("_get_running_loop", [ok])])
/-- A loop that is not true counts as none. -/
theorem getLoop_wrong3 : ¬Law GetLoopAt (fun a => do let l ← getLoop a; if l = .int 0 then return .none else return l) := refutedBy getLoop_iff () (slW [] [("_get_running_loop", [int 0])])
def pcW : World := mW [("set_event_loop", [ok]), ("new_event_loop", [o 8]), ("get_event_loop", [o 9])] [] [("_get_event_loop_policy", [o 5])]
theorem setLoop_wrong1 : ¬Law SetLoopAt (fun a => setLoop (if a = .none then .int 0 else a)) := refutedBy setLoop_iff .none pcW
theorem setLoop_wrong2 : ¬Law SetLoopAt (fun a => andV a (setLoop a)) := refutedBy setLoop_iff (.obj 3) pcW
theorem setLoop_wrong3 : ¬Law SetLoopAt (fun a => do let _ ← fn "_set_running_loop" [a]; return .none) := refutedBy setLoop_iff (.obj 3) pcW
theorem newLoop_wrong1 : ¬Law NewLoopAt (fun a => andV .none (newLoop a)) := refutedBy newLoop_iff () pcW
theorem newLoop_wrong2 : ¬Law NewLoopAt (fun a => asA "new_event_loop" "get_event_loop" (newLoop a)) := refutedBy newLoop_iff () pcW
theorem newLoop_wrong3 : ¬Law NewLoopAt (fun a => do let v ← newLoop a; let _ ← setLoop v; return v) := refutedBy newLoop_iff () pcW
theorem onFork_wrong1 : ¬Law OnForkAt (fun a => ns "_local" (onFork a)) := refutedE onFork_iff () (slW [] [("_BaseDefaultEventLoopPolicy._Local", [o 8])]) (gsE (.obj 5))
theorem onFork_wrong2 : ¬Law OnForkAt (fun a => argF "signal.set_wakeup_fd" (fun _ => [.int 0]) (onFork a)) := refutedE onFork_iff () (slW [] [("_BaseDefaultEventLoopPolicy._Local", [o 8])]) (gsE .none)
/-- Without a policy nothing is done. -/
theorem onFork_wrong3 : ¬Law OnForkAt (fun a => do let p ← lift gE; if p = .none then return .none else onFork a) := refutedE onFork_iff () (slW [] [("_BaseDefaultEventLoopPolicy._Local", [o 8])]) (gsE .none)
theorem onFork_wrong4 : ¬Law OnForkAt (fun a => sk "_set_running_loop" (onFork a)) := refutedE onFork_iff () (slW [] [("_BaseDefaultEventLoopPolicy._Local", [o 8])]) (gsE .none)

/-! ### Handle -/
def hiA (c : Option V := none) : HandleArgs := ⟨me1, .obj 2, V.list [.int 1], .obj 3, c⟩
def hiW (d : A := no) : World := slW [("get_debug", .ok (mth "get_debug")), ("_source_traceback", ok)] [("get_debug", [d])]
/-- None stays the context. -/
theorem handleInit_wrong1 : ¬Law HandleInitAt (fun a => handleSet a (dflt a.context .none)) := refutedBy handleInit_iff hiA hiW
/-- A context that is given is copied. -/
theorem handleInit_wrong2 : ¬Law HandleInitAt (fun a => handleInit { a with context := none }) := refutedBy handleInit_iff (hiA (some (.obj 5))) hiW
theorem handleInit_wrong3 : ¬Law HandleInitAt (fun a => hear "get_debug" no (handleInit a)) := refutedBy handleInit_iff hiA (hiW yes)
theorem handleInit_wrong4 : ¬Law HandleInitAt (fun a => argF "sys._getframe" (fun _ => [.int 0]) (handleInit a)) := refutedBy handleInit_iff hiA (hiW yes)
theorem handleInit_wrong5 : ¬Law HandleInitAt (fun a => setTo "_cancelled" .none (handleInit a)) := refutedBy handleInit_iff hiA hiW
theorem handleInit_wrong6 : ¬Law HandleInitAt (fun a => ns "_source_traceback" (handleInit a)) := refutedBy handleInit_iff hiA hiW
def riW (c : A := no) (cb : A := o 4) (t : A := ok) (r : A := ok) : World := slW [("__name__", .ok (st "Handle")), ("_cancelled", c), ("_callback", cb), ("_source_traceback", t), ("_repr", r), ("_when", int 7), ("get_debug", .ok (mth "get_debug")), ("_repr_info", .ok (mth "_repr_info"))]
  [("get_debug", [no]), ("format_helpers._format_callback_source", [.ok (st "f()")]), ("_repr_info", [.ok (listV [st "Handle", st "f()"])])]
def fr2 : A := tuple [V.list [st "a.py", .int 1], V.list [st "b.py", .int 2]]
theorem handleInfo_wrong1 : ¬Law HandleInfoAt (fun a => seeA "_cancelled" no (handleInfo a)) := refutedBy handleInfo_iff me1 (riW yes)
theorem handleInfo_wrong2 : ¬Law HandleInfoAt (fun a => seeA "_callback" ok (handleInfo a)) := refutedBy handleInfo_iff me1 riW
/-- The first frame -/
theorem handleInfo_wrong3 : ¬Law HandleInfoAt (fun a => seeA "_source_traceback" (tuple [V.list [st "a.py", .int 1]]) (handleInfo a)) := refutedBy handleInfo_iff me1 (riW no ok fr2)
theorem handleInfo_wrong4 : ¬Law HandleInfoAt (fun a => argK "format_helpers._format_callback_source" (fun _ => []) (handleInfo a)) := refutedBy handleInfo_iff me1 riW
/-- A tuple -/
theorem handleInfo_wrong5 : ¬Law HandleInfoAt (fun a => do let l ← infoL a; return V.list l) := refutedBy handleInfo_iff me1 riW
/-- The texts have nothing between them. -/
theorem handleRepr_wrong1 : ¬Law HandleReprAt (fun o => do if (← rd o "_repr") = .none then do let i ← me o "_repr_info"; let l ← joinL i; let t ← lift (textsM 0 l); return .str (cs "<" ++ (t.flatten ++ cs ">")) else do let v ← rd o "_repr"; return v) := refutedBy handleRepr_iff me1 riW
/-- The text that cancel() kept is not looked at. -/
theorem handleRepr_wrong2 : ¬Law HandleReprAt (fun o => do let i ← me o "_repr_info"; let l ← joinL i; let t ← lift (textsM 0 l); return .str (cs "<" ++ (spaced t ++ cs ">"))) := refutedBy handleRepr_iff me1 (riW no ok ok (.ok (st "<H>")))
/-- An empty text counts as none. -/
theorem handleRepr_wrong3 : ¬Law HandleReprAt (fun o => do let v ← handleRepr o; if v = st "" then return st "<>" else return v) := refutedBy handleRepr_iff me1 (riW no ok ok (.ok (st "")))
theorem handleRepr_wrong4 : ¬Law HandleReprAt (fun o => do let v ← handleRepr o; if v = st "<Handle f()>" then return st "Handle f()" else return v) := refutedBy handleRepr_iff me1 riW
theorem readOf_wrong1 : ¬Law (ReadOfAt "_context") (fun _ => return .none) := refutedBy readOf_iff me1 w0
theorem readOf_wrong2 : ¬Law (ReadOfAt "_cancelled") (fun o => do let v ← rd o "_cancelled"; let b ← is v; return .bool b) := refutedBy readOf_iff me1 (slW [("_cancelled", int 1)])
theorem readOf_wrong3 : ¬Law (ReadOfAt "_when") (readOf "_scheduled") := refutedBy readOf_iff me1 w0
theorem readOf_wrong4 : ¬Law (ReadOfAt "_context") (fun o => passL "AttributeError" (readOf "_context" o)) := refutedBy readOf_iff me1 (slW [("_context", err "AttributeError")])
def hcW (c : A := no) (d : A := no) : World := slW [("_cancelled", c), ("get_debug", .ok (mth "get_debug"))] [("get_debug", [d]), ("repr", [.ok (st "<H>")])]
theorem handleCancel_wrong1 : ¬Law HandleCancelAt (fun a => seeA "_cancelled" no (handleCancel a)) := refutedBy handleCancel_iff me1 (hcW yes)
theorem handleCancel_wrong2 : ¬Law HandleCancelAt (fun a => ns "_cancelled" (handleCancel a)) := refutedBy handleCancel_iff me1 hcW
theorem handleCancel_wrong3 : ¬Law HandleCancelAt (fun a => ns "_args" (handleCancel a)) := refutedBy handleCancel_iff me1 hcW
theorem handleCancel_wrong4 : ¬Law HandleCancelAt (fun a => ns "_repr" (handleCancel a)) := refutedBy handleCancel_iff me1 (hcW no yes)
/-- True for a handle that is cancelled now -/
theorem handleCancel_wrong5 : ¬Law HandleCancelAt (fun a => andV (.bool true) (handleCancel a)) := refutedBy handleCancel_iff me1 hcW
def hrW (r : A := ok) (t : A := ok) (a : A := tuple [.int 1]) : World := slW [("run", .ok (mth "run")), ("_args", a), ("_source_traceback", t), ("get_debug", .ok (mth "get_debug")), ("call_exception_handler", .ok (mth "call_exception_handler")), ("_cancelled", no)]
  [("run", [r]), ("get_debug", [no]), ("format_helpers._format_callback_source", [.ok (st "f()")])]
/-- The arguments are one tuple. -/
theorem handleRun_wrong1 : ¬Law HandleRunAt (fun a => argM "run" (fun l => l.take 1) (handleRun a)) := refutedBy handleRun_iff me1 hrW
/-- The exception goes on. -/
theorem handleRun_wrong2 : ¬Law HandleRunAt (fun o => do let _ ← runCall o; return .none) := refutedBy handleRun_iff me1 (hrW ose)
theorem handleRun_wrong3 : ¬Law HandleRunAt (fun a => passL "KeyboardInterrupt" (handleRun a)) := refutedBy handleRun_iff me1 (hrW brk)
theorem handleRun_wrong4 : ¬Law HandleRunAt (fun a => passL "SystemExit" (handleRun a)) := refutedBy handleRun_iff me1 (hrW (oops "SystemExit"))
/-- A CancelledError goes on. -/
theorem handleRun_wrong5 : ¬Law HandleRunAt (fun o => do match ← tryL (runCall o) ["CancelledError"] with | .inl e => fail e | .inr _ => handleRun o) := refutedBy handleRun_iff me1 (hrW (oops "CancelledError"))
/-- The place where it was made is not told. -/
theorem handleRun_wrong6 : ¬Law HandleRunAt (fun a => seeA "_source_traceback" ok (handleRun a)) := refutedBy handleRun_iff me1 (hrW ose fr2)
/-- The handler does not see the exception. -/
theorem handleRun_wrong7 : ¬Law HandleRunAt (fun a => argK "call_exception_handler" (fun _ => []) (handleRun a)) := refutedBy handleRun_iff me1 (hrW ose)
/-- What the callback gives is given. -/
theorem handleRun_wrong8 : ¬Law HandleRunAt (fun a => andV (.bool true) (handleRun a)) := refutedBy handleRun_iff me1 hrW
/-- _args of None: nothing is called and nothing told. -/
theorem handleRun_wrong9 : ¬Law HandleRunAt (fun o => do if (← rd o "_args") = .none then return .none else handleRun o) := refutedBy handleRun_iff me1 (hrW ok ok ok)

/-! ### _ThreadSafeHandle -/
theorem safeInitH_wrong1 : ¬Law SafeInitHAt (fun a => ns "_lock" (safeInitH a)) := refutedBy safeInitH_iff hiA hiW
theorem safeInitH_wrong2 : ¬Law SafeInitHAt (fun a => handleInit a) := refutedBy safeInitH_iff hiA hiW
/-- The context is dropped. -/
theorem safeInitH_wrong3 : ¬Law SafeInitHAt (fun a => safeInitH { a with context := none }) := refutedBy safeInitH_iff (hiA (some (.obj 5))) hiW
theorem lockedCancel_wrong1 : ¬Law (LockedAt HandleCancelAt) handleCancel := refutedBy (locked_iff handleCancel_iff) me1 hcW
theorem lockedCancel_wrong2 : ¬Law (LockedAt HandleCancelAt) (fun a => sk "with end" (lockedH handleCancel a)) := refutedBy (locked_iff handleCancel_iff) me1 hcW
theorem lockedCancel_wrong3 : ¬Law (LockedAt HandleCancelAt) (fun a => ns "_callback" (lockedH handleCancel a)) := refutedBy (locked_iff handleCancel_iff) me1 hcW
theorem lockedRead_wrong1 : ¬Law (LockedAt (ReadOfAt "_cancelled")) (readOf "_cancelled") := refutedBy (locked_iff readOf_iff) me1 hcW
theorem lockedRead_wrong2 : ¬Law (LockedAt (ReadOfAt "_cancelled")) (fun a => andV .none (lockedH (readOf "_cancelled") a)) := refutedBy (locked_iff readOf_iff) me1 hcW
theorem lockedRead_wrong3 : ¬Law (LockedAt (ReadOfAt "_cancelled")) (fun a => passL "AttributeError" (lockedH (readOf "_cancelled") a)) := refutedBy (locked_iff readOf_iff) me1 (hcW (err "AttributeError"))
/-- It is not looked again whether the handle is cancelled. -/
theorem lockedRun_wrong1 : ¬Law (LockedAt RunLocked) (lockedH handleRun) := refutedBy (locked_iff runLocked_iff) me1 (hcW yes)
theorem lockedRun_wrong2 : ¬Law (LockedAt RunLocked) runLocked := refutedBy (locked_iff runLocked_iff) me1 hrW
theorem lockedRun_wrong3 : ¬Law (LockedAt RunLocked) (fun o => do if (← is (← rd o "_cancelled")) = true then return .none else lockedH handleRun o) := refutedBy (locked_iff runLocked_iff) me1 hrW

/-! ### TimerHandle -/
def tiA : V × HandleArgs := (.int 7, hiA)
theorem timerInit_wrong1 : ¬Law TimerInitAt (fun a => ns "_scheduled" (timerInit a)) := refutedBy timerInit_iff tiA hiW
theorem timerInit_wrong2 : ¬Law TimerInitAt (fun a => sk "del []" (timerInit a)) := refutedBy timerInit_iff tiA (slW [("get_debug", .ok (mth "get_debug")), ("_source_traceback", .ok (cls "stack"))])
theorem timerInit_wrong3 : ¬Law TimerInitAt (fun a => timerInit (.none, a.2)) := refutedBy timerInit_iff tiA hiW
theorem timerInit_wrong4 : ¬Law TimerInitAt (fun a => setTo "_scheduled" (.bool true) (timerInit a)) := refutedBy timerInit_iff tiA hiW
/-- The time comes at the end. -/
theorem timerInfo_wrong1 : ¬Law TimerInfoAt (fun o => do let l ← infoL o; let _ ← is (← rd o "_cancelled"); whenAt o l l.length) := refutedBy timerInfo_iff me1 riW
/-- One place for both -/
theorem timerInfo_wrong2 : ¬Law TimerInfoAt (fun o => do let l ← infoL o; let _ ← is (← rd o "_cancelled"); whenAt o l 1) := refutedBy timerInfo_iff me1 (riW yes)
theorem timerInfo_wrong3 : ¬Law TimerInfoAt (fun a => seeA "_when" (int 8) (timerInfo a)) := refutedBy timerInfo_iff me1 riW
theorem timerInfo_wrong4 : ¬Law TimerInfoAt (fun a => handleInfo a) := refutedBy timerInfo_iff me1 riW
theorem timerHash_wrong1 : ¬Law TimerHashAt (fun a => seeA "_when" (int 8) (timerHash a)) := refutedBy timerHash_iff me1 (slW [("_when", int 7)])
/-- The hash of self -/
theorem timerHash_wrong2 : ¬Law TimerHashAt (fun a => do let v ← lift (hashZ a); return v) := refutedBy timerHash_iff me1 (slW [("_when", int 7)])
theorem timerHash_wrong3 : ¬Law TimerHashAt (fun a => passL "TypeError" (timerHash a)) := refutedBy timerHash_iff me1 (slW [("_when", .ok (listV []))])
/-- The world for two timers: self is `obj 1`, and other gives the same attributes. -/
def teW (t : A := int 7) (c : A := no) (i : A := yes) (a : A := tuple [.int 1]) : World := slW [("_when", t), ("_callback", o 4), ("_args", a), ("_cancelled", c), ("__eq__", .ok (mth "__eq__"))] [("isinstance", [i]), ("==", [yes])]
def te2 : V × V := (me1, .obj 2)
theorem timerLt_wrong1 : ¬Law (TimerOrdAt false) (fun a => timerOrdEq false a) := refutedBy timerOrd_iff te2 teW
theorem timerLt_wrong2 : ¬Law (TimerOrdAt false) (fun a => hear "isinstance" yes (timerOrd false a)) := refutedBy timerOrd_iff te2 (teW (int 7) no no)
/-- False for another type, which stops Python from asking the other side -/
theorem timerLt_wrong3 : ¬Law (TimerOrdAt false) (fun a => do let v ← timerOrd false a; if v = cls "NotImplemented" then return .bool false else return v) := refutedBy timerOrd_iff te2 (teW (int 7) no no)
theorem timerLt_wrong4 : ¬Law (TimerOrdAt false) (fun a => passL "TypeError" (timerOrd false a)) := refutedBy timerOrd_iff te2 (teW ok)
theorem timerGt_wrong1 : ¬Law (TimerOrdAt true) (fun a => timerOrdEq true a) := refutedBy timerOrd_iff te2 teW
/-- not (a <= b) -/
theorem timerGt_wrong2 : ¬Law (TimerOrdAt true) (fun a => ifTimer a.2 do let x ← rd a.1 "_when"; let z ← rd a.2 "_when"; let r ← lift (loM x z); return .bool (r = .bool false)) := refutedBy timerOrd_iff te2 (teW (.ok (fltV (F64.ofBits 0x7FF8000000000000))))
theorem timerGt_wrong3 : ¬Law (TimerOrdAt true) (fun a => timerOrd false a) := refutedBy timerOrd_iff te2 (teW ok)
theorem timerLe_wrong1 : ¬Law (TimerOrdEqAt false) (fun a => timerOrd false a) := refutedBy timerOrdEq_iff te2 teW
/-- `<=` of the times -/
theorem timerLe_wrong2 : ¬Law (TimerOrdEqAt false) (fun a => ifTimer a.2 do let x ← rd a.1 "_when"; let z ← rd a.2 "_when"; let r ← lift (loM x z); return r) := refutedBy timerOrdEq_iff te2 teW
theorem timerLe_wrong3 : ¬Law (TimerOrdEqAt false) (fun a => argM "__eq__" (fun _ => [me1]) (timerOrdEq false a)) := refutedBy timerOrdEq_iff te2 teW
theorem timerGe_wrong1 : ¬Law (TimerOrdEqAt true) (fun a => timerOrd true a) := refutedBy timerOrdEq_iff te2 teW
theorem timerGe_wrong2 : ¬Law (TimerOrdEqAt true) (fun a => timerOrdEq false a) := refutedBy timerOrdEq_iff te2 (teW ok)
theorem timerGe_wrong3 : ¬Law (TimerOrdEqAt true) (fun a => sk "__eq__" (timerOrdEq true a)) := refutedBy timerOrdEq_iff te2 teW
/-- Only the time -/
theorem timerEq_wrong1 : ¬Law TimerEqAt (fun a => ifTimer a.2 (allSame a ["_when"])) := refutedBy timerEq_iff te2 teW
theorem timerEq_wrong2 : ¬Law TimerEqAt (fun a => ifTimer a.2 (allSame a ["_when", "_callback", "_args"])) := refutedBy timerEq_iff te2 (teW (int 7) (.ok (fltV (F64.ofBits 0x7FF8000000000000))))
/-- A nan is equal to itself. -/
theorem timerEq_wrong3 : ¬Law TimerEqAt (fun a => do let v ← timerEq a; if v = .bool false then return .bool true else return v) := refutedBy timerEq_iff te2 (teW (.ok (fltV (F64.ofBits 0x7FF8000000000000))))
theorem timerEq_wrong4 : ¬Law TimerEqAt (fun a => do let v ← timerEq a; if v = cls "NotImplemented" then return .bool false else return v) := refutedBy timerEq_iff te2 (teW (int 7) no no)
/-- In a tuple a nan that is the same object is equal. -/
theorem timerEq_wrong5 : ¬Law TimerEqAt (fun a => do let v ← timerEq a; if v = .bool true then return .bool false else return v) := refutedBy timerEq_iff te2 (teW (int 7) no yes (tuple [fltV (F64.ofBits 0x7FF8000000000000)]))
def tcW (c : A := no) : World := slW [("_cancelled", c), ("get_debug", .ok (mth "get_debug")), ("_timer_handle_cancelled", .ok (mth "_timer_handle_cancelled"))] [("get_debug", [no])]
theorem timerCancel_wrong1 : ¬Law TimerCancelAt (fun a => handleCancel a) := refutedBy timerCancel_iff me1 tcW
/-- The loop is told each time. -/
theorem timerCancel_wrong2 : ¬Law TimerCancelAt (fun o => do let l ← rd o "_loop"; let _ ← me l "_timer_handle_cancelled" [o]; let _ ← handleCancel o; return .none) := refutedBy timerCancel_iff me1 (tcW yes)
theorem timerCancel_wrong3 : ¬Law TimerCancelAt (fun a => argM "_timer_handle_cancelled" (fun _ => []) (timerCancel a)) := refutedBy timerCancel_iff me1 tcW
theorem timerCancel_wrong4 : ¬Law TimerCancelAt (fun a => ns "_callback" (timerCancel a)) := refutedBy timerCancel_iff me1 tcW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
