import PyLean.TextLibs.Cs.Manager
import PyLean.TextLibs.Cs.WrongServer

/-! Lib/multiprocessing/managers.py: wrong functions that the laws of Cs/Manager.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### __init__, get_server, connect -/
def miW : World := slW [("authkey", o 8)] [("process.current_process", [o 5]), ("State", [o 6]), ("[]", [tuple [.obj 11, .obj 12]]), ("get_context", [o 7])]
/-- shutdown_timeout is 5.0 when it is left out. -/
theorem mgrInit_wrong1 : ¬Law MgrInitAt (fun a => mgrInit { a with timeout := some (a.timeout.getD (fltV (F64.ofInt 5))) }) := refutedBy mgrInit_iff ⟨me1, none, none, none, none, none⟩ miW
theorem mgrInit_wrong2 : ¬Law MgrInitAt (fun a => mgrInit { a with serializer := some (a.serializer.getD (st "xmlrpclib")) }) := refutedBy mgrInit_iff ⟨me1, none, none, none, none, none⟩ miW
/-- The context that is given is not used. -/
theorem mgrInit_wrong3 : ¬Law MgrInitAt (fun a => mgrInit { a with ctx := none }) := refutedBy mgrInit_iff ⟨me1, none, none, none, some (.obj 9), none⟩ miW
theorem mgrInit_wrong4 : ¬Law MgrInitAt (fun a => sk "process.AuthenticationString" (mgrInit a)) := refutedBy mgrInit_iff ⟨me1, none, some (.obj 9), none, none, none⟩ miW
/-- The manager is started from the beginning. -/
theorem mgrInit_wrong5 : ¬Law MgrInitAt (fun a => setTo "value" (.int 1) (mgrInit a)) := refutedBy mgrInit_iff ⟨me1, none, none, none, none, none⟩ miW
theorem mgrInit_wrong6 : ¬Law MgrInitAt (fun a => mgrInit { a with address := none }) := refutedBy mgrInit_iff ⟨me1, some (st "h"), none, none, none, none⟩ miW
def stW (v : A) (s : List (String × List A) := []) : World := slW [("value", v)] s
theorem getServer_wrong1 : ¬Law GetServerAt (fun a => seeA "value" (int 0) (getServer a)) := refutedBy getServer_iff me1 (stW (int 1))
/-- The two texts change places. -/
theorem getServer_wrong2 : ¬Law GetServerAt (fun a => seeA "value" (int 1) (getServer a)) := refutedBy getServer_iff me1 (stW (int 2))
theorem getServer_wrong3 : ¬Law GetServerAt (fun a => argF "Server" (·.take 3) (getServer a)) := refutedBy getServer_iff me1 (stW (int 0))
theorem getServer_wrong4 : ¬Law GetServerAt (fun a => passL "ProcessError" (getServer a)) := refutedBy getServer_iff me1 (stW (int 5))
def cnW (d : A := ok) : World := slW [] [("[]", [tuple [mth "L", mth "Cl"]]), ("Cl", [o 20]), ("dispatch", [d])]
theorem connectM_wrong1 : ¬Law ConnectMAt (fun a => sk "dispatch" (connectM a)) := refutedBy connectM_iff me1 cnW
theorem connectM_wrong2 : ¬Law ConnectMAt (fun a => nk "Cl" (connectM a)) := refutedBy connectM_iff me1 cnW
theorem connectM_wrong3 : ¬Law ConnectMAt (fun a => ns "value" (connectM a)) := refutedBy connectM_iff me1 cnW
/-- A server that does not answer is taken for one that does. -/
theorem connectM_wrong4 : ¬Law ConnectMAt (fun a => hear "dispatch" ok (connectM a)) := refutedBy connectM_iff me1 (cnW (err "OSError"))

/-! ### start and _run_server -/
def srW (v : A := int 0) (c : A := yes) (i : V := V.list [.int 1, .int 2]) (e : A := ok) : World :=
  slW [("value", v), ("__name__", txt "M"), ("_identity", .ok i), ("Process", .ok (mth "P")), ("_process", o 21)] [("callable", [c]), ("connection.Pipe", [tuple [.obj 31, .obj 32]]), ("type", [o 5]), ("P", [o 21]), ("start", [e]), ("recv", [txt "addr"])]
theorem startM_wrong1 : ¬Law StartMAt (fun a => startM (a.1, a.2.1, none)) := refutedBy startM_iff (me1, some (.obj 8), some (V.list [.int 1])) srW
/-- An initializer that cannot be called is taken. -/
theorem startM_wrong2 : ¬Law StartMAt (fun a => hear "callable" yes (startM a)) := refutedBy startM_iff (me1, some (.obj 8), none) (srW (c := no))
theorem startM_wrong3 : ¬Law StartMAt (fun a => seeA "value" (int 0) (startM a)) := refutedBy startM_iff (me1, none, none) (srW (int 1))
/-- The name of the process has the first number only. -/
theorem startM_wrong4 : ¬Law StartMAt (fun a => seeA "_identity" (tuple [.int 1]) (startM a)) := refutedBy startM_iff (me1, none, none) srW
theorem startM_wrong5 : ¬Law StartMAt (fun a => nk "util.Finalize" (startM a)) := refutedBy startM_iff (me1, none, none) srW
/-- The address that the server tells is not kept. -/
theorem startM_wrong6 : ¬Law StartMAt (fun a => ns "_address" (startM a)) := refutedBy startM_iff (me1, none, none) srW
theorem startM_wrong7 : ¬Law StartMAt (fun a => nk "connection.Pipe" (startM a)) := refutedBy startM_iff (me1, none, none) srW
def ruA (i : Option V := none) (g : Option V := none) : RunServer := ⟨me1, .obj 2, .obj 3, .obj 4, .obj 5, .obj 6, i, g⟩
def ruW (e : A := ok) : World := slW [("_Server", .ok (mth "S")), ("address", txt "h")] [("S", [o 9]), ("ini", [e])]
theorem runServer_wrong1 : ¬Law RunServerAt (fun a => sk "signal.signal" (runServer a)) := refutedBy runServer_iff ruA ruW
theorem runServer_wrong2 : ¬Law RunServerAt (fun a => runServer { a with initargs := none }) := refutedBy runServer_iff (ruA (some (mth "ini")) (some (V.list [.int 1]))) ruW
theorem runServer_wrong3 : ¬Law RunServerAt (fun a => runServer { a with initializer := none }) := refutedBy runServer_iff (ruA (some (mth "ini"))) ruW
/-- The server runs though the initializer failed. -/
theorem runServer_wrong4 : ¬Law RunServerAt (fun a => hear "ini" ok (runServer a)) := refutedBy runServer_iff (ruA (some (mth "ini"))) (ruW (err "ValueError"))
theorem runServer_wrong5 : ¬Law RunServerAt (fun a => argM "send" (fun _ => [.obj 3]) (runServer a)) := refutedBy runServer_iff ruA ruW

/-! ### _create, join, _debug_info, _number_of_objects, __enter__, __exit__ -/
def maA : MakeArgs := ⟨me1, st "list", [.int 7], [(cs "k", .int 8)]⟩
def maW (v : A := int 1) (d : A := tuple [st "a1", V.list [st "pop"]]) : World := slW [("value", v), ("_Client", .ok (mth "Cl"))] [("Cl", [o 20]), ("dispatch", [d]), ("Token", [o 30])]
theorem createM_wrong1 : ¬Law CreateMAt (fun a => seeA "value" (int 1) (createM a)) := refutedBy createM_iff maA (maW (int 0))
theorem createM_wrong2 : ¬Law CreateMAt (fun a => createM { a with kwds := [] }) := refutedBy createM_iff maA maW
/-- The connection stays open after a failure. -/
theorem createM_wrong3 : ¬Law CreateMAt (fun a => sk "close" (createM a)) := refutedBy createM_iff maA (maW (d := err "OSError" ["Exception", "BaseException"]))
theorem createM_wrong4 : ¬Law CreateMAt (fun a => argF "Token" (·.take 2) (createM a)) := refutedBy createM_iff maA maW
def joW (b : A := no) (p : A := o 21) : World := slW [("_process", p)] [("is_alive", [b])]
theorem joinMgr_wrong1 : ¬Law JoinMgrAt (fun a => joinMgr (a.1, none)) := refutedBy joinMgr_iff (me1, some (.int 5)) joW
/-- The process is forgotten though it still runs. -/
theorem joinMgr_wrong2 : ¬Law JoinMgrAt (fun a => hear "is_alive" no (joinMgr a)) := refutedBy joinMgr_iff (me1, none) (joW yes)
theorem joinMgr_wrong3 : ¬Law JoinMgrAt (fun a => ns "_process" (joinMgr a)) := refutedBy joinMgr_iff (me1, none) joW
/-- A manager without a process is refused. -/
theorem joinMgr_wrong4 : ¬Law JoinMgrAt (fun a => seeA "_process" (o 21) (joinMgr a)) := refutedBy joinMgr_iff (me1, none) (joW no ok)
theorem debugInfoMgr_wrong1 : ¬Law (AskServerAt "debug_info") (askServer "number_of_objects") := refutedBy askServer_iff me1 maW
theorem debugInfoMgr_wrong2 : ¬Law (AskServerAt "debug_info") (fun a => sk "close" (askServer "debug_info" a)) := refutedBy askServer_iff me1 maW
theorem debugInfoMgr_wrong3 : ¬Law (AskServerAt "debug_info") (fun a => passL "OSError" (askServer "debug_info" a)) := refutedBy askServer_iff me1 (maW (d := err "OSError" ["Exception", "BaseException"]))
theorem debugInfoMgr_wrong4 : ¬Law (AskServerAt "debug_info") (fun a => andV .none (askServer "debug_info" a)) := refutedBy askServer_iff me1 maW
theorem numberMgr_wrong1 : ¬Law (AskServerAt "number_of_objects") (askServer "debug_info") := refutedBy askServer_iff me1 maW
theorem numberMgr_wrong2 : ¬Law (AskServerAt "number_of_objects") (fun a => sk "close" (askServer "number_of_objects" a)) := refutedBy askServer_iff me1 maW
theorem numberMgr_wrong3 : ¬Law (AskServerAt "number_of_objects") (fun a => nk "Cl" (askServer "number_of_objects" a)) := refutedBy askServer_iff me1 maW
theorem enterMgr_wrong1 : ¬Law EnterMgrAt (fun a => sk "start" (enterMgr a)) := refutedBy enterMgr_iff me1 (stW (int 0))
/-- A manager that has shut down is entered. -/
theorem enterMgr_wrong2 : ¬Law EnterMgrAt (fun a => seeA "value" (int 1) (enterMgr a)) := refutedBy enterMgr_iff me1 (stW (int 2))
theorem enterMgr_wrong3 : ¬Law EnterMgrAt (fun a => andV .none (enterMgr a)) := refutedBy enterMgr_iff me1 (stW (int 1))
theorem enterMgr_wrong4 : ¬Law EnterMgrAt (fun a => passL "RuntimeError" (enterMgr a)) := refutedBy enterMgr_iff me1 (stW (int 0) [("start", [err "RuntimeError"])])
def exA : V × V × V × V := (me1, .obj 2, .obj 3, .obj 4)
theorem exitMgr_wrong1 : ¬Law ExitMgrAt (fun a => sk "shutdown" (exitMgr a)) := refutedBy exitMgr_iff exA w0
/-- What shutdown() gives is given, so that a true one would keep the exception quiet. -/
theorem exitMgr_wrong2 : ¬Law ExitMgrAt (fun a => me a.1 "shutdown") := refutedBy exitMgr_iff exA (slW [] [("shutdown", [yes])])
theorem exitMgr_wrong3 : ¬Law ExitMgrAt (fun a => argM "shutdown" (fun _ => [.obj 2, .obj 3, .obj 4]) (exitMgr a)) := refutedBy exitMgr_iff exA w0
theorem exitMgr_wrong4 : ¬Law ExitMgrAt (fun a => passL "RuntimeError" (exitMgr a)) := refutedBy exitMgr_iff exA (slW [] [("shutdown", [err "RuntimeError"])])

/-! ### _finalize_manager, address -/
def fiA : FinArgs := ⟨.obj 1, st "h", .obj 3, .obj 4, mth "Cl", .int 5⟩
def fiW (l : List A := [yes, no]) (d : A := ok) (t : A := .ok (mth "terminate")) (e : A := ok) : World := slW [("terminate", t)] [("is_alive", l), ("Cl", [o 20]), ("dispatch", [d]), ("del []", [e])]
theorem finalizeM_wrong1 : ¬Law FinalizeMAt (fun a => finalizeM { a with timeout := .none }) := refutedBy finalizeM_iff fiA fiW
/-- A message that fails stops the end of the process. -/
theorem finalizeM_wrong2 : ¬Law FinalizeMAt (fun a => hear "dispatch" (err "OSError" ["BaseException"]) (finalizeM a)) := refutedBy finalizeM_iff fiA (fiW (d := err "OSError" ["Exception", "BaseException"]))
/-- The process is not killed. -/
theorem finalizeM_wrong3 : ¬Law FinalizeMAt (fun a => sk "kill" (finalizeM a)) := refutedBy finalizeM_iff fiA (fiW [yes, yes, yes])
theorem finalizeM_wrong4 : ¬Law FinalizeMAt (fun a => ns "value" (finalizeM a)) := refutedBy finalizeM_iff fiA (fiW [no])
/-- An address that is not there any more is an error. -/
theorem finalizeM_wrong5 : ¬Law FinalizeMAt (fun a => hear "del []" (err "IndexError") (finalizeM a)) := refutedBy finalizeM_iff fiA (fiW [no] (e := err "KeyError"))
/-- A process without terminate() is asked for it. -/
theorem finalizeM_wrong6 : ¬Law FinalizeMAt (fun a => seeA "terminate" (.ok (mth "terminate")) (finalizeM a)) := refutedBy finalizeM_iff fiA (fiW [yes, yes] (t := err "AttributeError"))
theorem addressP_wrong1 : ¬Law AddressPAt (fun a => asA "_address" "address" (addressP a)) := refutedBy addressP_iff me1 w0
theorem addressP_wrong2 : ¬Law AddressPAt (fun a => andV .none (addressP a)) := refutedBy addressP_iff me1 w0
theorem addressP_wrong3 : ¬Law AddressPAt (fun a => passL "AttributeError" (addressP a)) := refutedBy addressP_iff me1 (slW [("_address", err "AttributeError")])

/-! ### register, its temp and ProcessLocalSet -/
def rgA (t : V := st "list") : Register := { cls := me1, typeid := t }
def rgW (d : List V := []) : World := slW [("__dict__", .ok (.dict (V.list (d.map fun k => V.list [k, .none])))), ("_exposed_", tuple [st "pop"]), ("_method_to_typeid_", ok), ("_registry", o 41)] [("copy", [o 42])]
/-- The class shares the registry of its base. -/
theorem registerM_wrong1 : ¬Law RegisterMAt (fun a => seeA "__dict__" (.ok (.dict (V.list [V.list [st "_registry", .none]]))) (registerM a)) := refutedBy registerM_iff rgA rgW
/-- create_method is False when it is left out. -/
theorem registerM_wrong2 : ¬Law RegisterMAt (fun a => registerM { a with make := some (a.make.getD (.bool false)) }) := refutedBy registerM_iff rgA rgW
theorem registerM_wrong3 : ¬Law RegisterMAt (fun a => registerM { a with callable := none }) := refutedBy registerM_iff { rgA with callable := some (.obj 5) } rgW
/-- The names that are given are not used. -/
theorem registerM_wrong4 : ¬Law RegisterMAt (fun a => registerM { a with exposed := none }) := refutedBy registerM_iff { rgA with exposed := some (V.list [st "x"]) } rgW
/-- A name that is no text is taken. -/
theorem registerM_wrong5 : ¬Law RegisterMAt (fun a => passL "AssertionError" (registerM a)) := refutedBy registerM_iff { rgA with types := some (.dict (V.list [V.list [st "x", .int 5]])) } rgW
theorem registerM_wrong6 : ¬Law RegisterMAt (fun a => sk "setattr" (registerM a)) := refutedBy registerM_iff rgA (rgW [st "_registry"])
/-- The items of method_to_typeid are not asked for their length. -/
theorem registerM_wrong7 : ¬Law RegisterMAt (fun a => sk "len" (registerM a)) := refutedBy registerM_iff { rgA with types := some (.obj 8) } (slW [("__dict__", o 41), ("_registry", o 41)] [("copy", [o 42]), ("items", [o 8]), ("iter", [o 9]), ("next", [oops "StopIteration"])])
def tpA : MakeArgs := ⟨me1, st "list", [.int 7], []⟩
def tpW : World := slW [("_Client", .ok (mth "Cl")), ("id", txt "a1"), ("address", txt "h")] [("_create", [tuple [.obj 30, V.list [st "pop"]]]), ("Px", [o 31]), ("Cl", [o 20])]
theorem tempF_wrong1 : ¬Law (TempFAt (st "list") (mth "Px")) (fun a => sk "dispatch" (tempF (st "list") (mth "Px") a)) := refutedBy tempF_iff tpA tpW
theorem tempF_wrong2 : ¬Law (TempFAt (st "list") (mth "Px")) (fun a => argK "Px" (·.take 2) (tempF (st "list") (mth "Px") a)) := refutedBy tempF_iff tpA tpW
theorem tempF_wrong3 : ¬Law (TempFAt (st "list") (mth "Px")) (fun a => tempF (st "list") (mth "Px") { a with args := [] }) := refutedBy tempF_iff tpA tpW
/-- The type of the proxy that the first register() got is used. -/
theorem tempF_wrong4 : ¬Law (TempFAt (st "list") (mth "Px")) (tempF (st "list") (cls "AutoProxy")) := refutedBy tempF_iff tpA tpW
theorem localSetInit_wrong1 : ¬Law LocalSetInitAt (fun a => argF "util.register_after_fork" (·.take 1) (localSetInit a)) := refutedBy localSetInit_iff me1 w0
theorem localSetInit_wrong2 : ¬Law LocalSetInitAt (fun _ => return .none) := refutedBy localSetInit_iff me1 w0
theorem localSetInit_wrong3 : ¬Law LocalSetInitAt (fun a => passL "RuntimeError" (localSetInit a)) := refutedBy localSetInit_iff me1 (slW [] [("util.register_after_fork", [err "RuntimeError"])])
theorem clearL_wrong1 : ¬Law ClearLAt (fun a => sk "clear" (clearL a)) := refutedBy clearL_iff me1 w0
theorem clearL_wrong2 : ¬Law ClearLAt (fun a => andV (.int 5) (clearL a)) := refutedBy clearL_iff me1 w0
theorem clearL_wrong3 : ¬Law ClearLAt (fun a => passL "RuntimeError" (clearL a)) := refutedBy clearL_iff me1 (slW [] [("clear", [err "RuntimeError"])])
def lrW : World := slW [] [("type", [o 5])]
/-- The members go with it. -/
theorem localSetReduce_wrong1 : ¬Law LocalSetReduceAt (fun a => andV (V.list [.obj 5, V.list [me1]]) (localSetReduce a)) := refutedBy localSetReduce_iff me1 lrW
theorem localSetReduce_wrong2 : ¬Law LocalSetReduceAt (fun a => fn "type" [a]) := refutedBy localSetReduce_iff me1 lrW
theorem localSetReduce_wrong3 : ¬Law LocalSetReduceAt (fun a => andV (V.list [cls "set", V.list []]) (localSetReduce a)) := refutedBy localSetReduce_iff me1 lrW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
