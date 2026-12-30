import PyLean.TextLibs.Cs.Shared
import PyLean.TextLibs.Cs.WrongManager

/-! Lib/multiprocessing/managers.py: wrong functions that the laws of Cs/Proxy.lean and Cs/Kinds.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### BaseProxy -/
/-- A KeyboardInterrupt, which is no Exception -/
def kbd : A := .error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
def piA : ProxyInit := { self := me1, token := .obj 2, serializer := st "pickle" }
def piW (g : A := tuple [.obj 11, .obj 12]) : World := slW [("_next_serial", int 7), ("_manager", o 13), ("_authkey", o 14), ("authkey", o 15), ("_address_to_local", o 40)] [("get", [g]), ("[]", [tuple [mth "L", mth "Cl"]]), ("process.current_process", [o 5]), ("util.ForkAwareLocal", [o 16]), ("ProcessLocalSet", [o 17]), ("process.AuthenticationString", [o 18])]
theorem proxyInit_wrong1 : ¬Law ProxyInitAt (fun a => proxyInit { a with incref := some (a.incref.getD (.bool false)) }) := refutedBy proxyInit_iff piA piW
/-- The serial number does not go up. -/
theorem proxyInit_wrong2 : ¬Law ProxyInitAt (fun a => ns "_next_serial" (proxyInit a)) := refutedBy proxyInit_iff piA piW
/-- The key that is given is not used. -/
theorem proxyInit_wrong3 : ¬Law ProxyInitAt (fun a => proxyInit { a with authkey := none }) := refutedBy proxyInit_iff { piA with authkey := some (.obj 9) } piW
/-- A new address gets no entry that the next proxy finds. -/
theorem proxyInit_wrong4 : ¬Law ProxyInitAt (fun a => sk "[]=" (proxyInit a)) := refutedBy proxyInit_iff piA (piW ok)
theorem proxyInit_wrong5 : ¬Law ProxyInitAt (fun a => sk "util.register_after_fork" (proxyInit a)) := refutedBy proxyInit_iff piA piW
theorem proxyInit_wrong6 : ¬Law ProxyInitAt (fun a => proxyInit { a with manager := none }) := refutedBy proxyInit_iff { piA with manager := some (.obj 9) } piW
def cpW (n : String := "MainThread") (d : A := ok) : World := slW [("name", txt n), ("_Client", .ok (mth "Cl")), ("_token", o 6), ("_tls", o 7)] [("Cl", [o 20]), ("dispatch", [d]), ("process.current_process", [o 5]), ("threading.current_thread", [o 8, o 8])]
/-- The name of the thread is left out. -/
theorem connectP_wrong1 : ¬Law ConnectPAt (fun a => argF "dispatch" (fun _ => [.obj 20, .none, st "accept_connection", V.list [st "T1"]]) (connectP a)) := refutedBy connectP_iff me1 (cpW "T1")
theorem connectP_wrong2 : ¬Law ConnectPAt (fun a => ns "connection" (connectP a)) := refutedBy connectP_iff me1 cpW
theorem connectP_wrong3 : ¬Law ConnectPAt (fun a => nk "Cl" (connectP a)) := refutedBy connectP_iff me1 cpW
theorem connectP_wrong4 : ¬Law ConnectPAt (fun a => hear "dispatch" ok (connectP a)) := refutedBy connectP_iff me1 (cpW (d := err "OSError"))
def caA (k : Option V := none) : CallArgs := ⟨me1, st "pop", some (V.list [.int 7]), k⟩
def caW (r : A := tuple [st "#RETURN", .int 5]) (c : A := o 20) (x : A := .ok (V.list [st "a"])) : World :=
  slW [("connection", c), ("_tls", o 7), ("_token", o 6), ("_Client", .ok (mth "Cl")), ("name", txt "T1"), ("_registry", o 42), ("_manager", o 13)] [("recv", [r]), ("convert_to_error", [x]), ("[]", [tuple [.none, .none, .none, mth "Px"]]), ("Px", [o 31]), ("Cl", [o 21]), ("threading.current_thread", [o 8])]
theorem callMethodP_wrong1 : ¬Law CallMethodPAt (fun a => callMethodP { a with args := none }) := refutedBy callMethodP_iff caA caW
theorem callMethodP_wrong2 : ¬Law CallMethodPAt (fun a => callMethodP { a with kwds := none }) := refutedBy callMethodP_iff (caA (some (.obj 9))) caW
/-- A thread without a connection fails. -/
theorem callMethodP_wrong3 : ¬Law CallMethodPAt (fun a => sk "_connect" (callMethodP a)) := refutedBy callMethodP_iff caA (caW (c := err "AttributeError"))
/-- An exception of the server is given as an answer. -/
theorem callMethodP_wrong4 : ¬Law CallMethodPAt (fun a => passL "ValueError" (callMethodP a)) := refutedBy callMethodP_iff caA (caW (tuple [st "#ERROR", .int 5]) (x := .ok (excObj (builtinX "ValueError" []))))
/-- The server is not told that its own reference can go. -/
theorem callMethodP_wrong5 : ¬Law CallMethodPAt (fun a => sk "dispatch" (callMethodP a)) := refutedBy callMethodP_iff caA (caW (tuple [st "#PROXY", V.list [V.list [st "pop"], .obj 30]]))
theorem callMethodP_wrong6 : ¬Law CallMethodPAt (fun a => ns "address" (callMethodP a)) := refutedBy callMethodP_iff caA (caW (tuple [st "#PROXY", V.list [V.list [st "pop"], .obj 30]]))
theorem callMethodP_wrong7 : ¬Law CallMethodPAt (fun a => andV .none (callMethodP a)) := refutedBy callMethodP_iff caA caW
def gvW (r : A := int 5) : World := slW [] [("_callmethod", [r]), ("_getvalue", [r])]
theorem getValueP_wrong1 : ¬Law GetValuePAt (fun a => argM "_callmethod" (fun _ => [st "__repr__"]) (getValueP a)) := refutedBy getValueP_iff me1 gvW
theorem getValueP_wrong2 : ¬Law GetValuePAt (fun a => andV .none (getValueP a)) := refutedBy getValueP_iff me1 gvW
theorem getValueP_wrong3 : ¬Law GetValuePAt (fun a => passL "OSError" (getValueP a)) := refutedBy getValueP_iff me1 (gvW ose)
def inW (b : V := .bool false) (m : A := o 13) : World := slW [("_owned_by_manager", .ok b), ("_manager", m), ("_Client", .ok (mth "Cl")), ("_state", o 14), ("_token", o 6), ("_all_serials", o 9)] [("Cl", [o 20]), ("util.Finalize", [o 21])]
theorem increfP_wrong1 : ¬Law IncrefPAt (fun a => seeA "_owned_by_manager" no (increfP a)) := refutedBy increfP_iff me1 (inW (.bool true))
theorem increfP_wrong2 : ¬Law IncrefPAt (fun a => sk "add" (increfP a)) := refutedBy increfP_iff me1 inW
/-- The exit priority is 0. -/
theorem increfP_wrong3 : ¬Law IncrefPAt (fun a => argK "util.Finalize" (fun l => l.take 1 ++ [(cs "exitpriority", .int 0)]) (increfP a)) := refutedBy increfP_iff me1 inW
theorem increfP_wrong4 : ¬Law IncrefPAt (fun a => ns "_close" (increfP a)) := refutedBy increfP_iff me1 inW
theorem increfP_wrong5 : ¬Law IncrefPAt (fun a => sk "dispatch" (increfP a)) := refutedBy increfP_iff me1 inW
def deA (s : V := .obj 4) (i : V := V.list []) : DecArgs := ⟨.obj 2, .int 7, .obj 3, s, .obj 5, i, mth "Cl"⟩
def deW (v : A := int 1) (d : A := ok) : World := slW [("value", v), ("id", txt "a1"), ("address", txt "h"), ("name", txt "T1"), ("connection", o 22)] [("Cl", [o 20]), ("dispatch", [d]), ("threading.current_thread", [o 8])]
def deB : DecArgs := { deA with idset := .obj 9 }
def deV (b : V := .bool false) (v : A := int 1) (d : A := ok) : World := slW [("value", v), ("id", txt "a1"), ("address", txt "h"), ("name", txt "T1"), ("connection", o 22)] [("Cl", [o 20]), ("dispatch", [d]), ("threading.current_thread", [o 8]), ("bool", [.ok b])]
/-- A manager that has shut down is told too. -/
theorem decrefP_wrong1 : ¬Law DecrefPAt (fun a => seeA "value" (int 1) (decrefP a)) := refutedBy decrefP_iff deB (deV (v := int 2))
/-- A message that fails is an error. -/
theorem decrefP_wrong2 : ¬Law DecrefPAt (fun a => hear "dispatch" (err "OSError" ["BaseException"]) (decrefP a)) := refutedBy decrefP_iff deB (deV (d := err "OSError" ["Exception", "BaseException"]))
/-- The connection is closed though there are more proxies. -/
theorem decrefP_wrong3 : ¬Law DecrefPAt (fun a => hear "bool" no (decrefP a)) := refutedBy decrefP_iff deB (deV (.bool true))
theorem decrefP_wrong4 : ¬Law DecrefPAt (fun a => sk "delattr" (decrefP a)) := refutedBy decrefP_iff deB deV
theorem decrefP_wrong5 : ¬Law DecrefPAt (fun a => sk "discard" (decrefP a)) := refutedBy decrefP_iff deB deV
def afW (r : A := ok) : World := slW [] [("_incref", [r])]
theorem afterForkP_wrong1 : ¬Law AfterForkPAt (fun a => ns "_manager" (afterForkP a)) := refutedBy afterForkP_iff me1 afW
theorem afterForkP_wrong2 : ¬Law AfterForkPAt (fun a => hear "_incref" ok (afterForkP a)) := refutedBy afterForkP_iff me1 (afW (err "OSError" ["Exception", "BaseException"]))
/-- A KeyboardInterrupt is kept quiet. -/
theorem afterForkP_wrong3 : ¬Law AfterForkPAt (fun a => passL "KeyboardInterrupt" (afterForkP a)) := refutedBy afterForkP_iff me1 (afW kbd)
def reW (p : A := ok) (a : V := .bool false) : World := slW [("_isauto", .ok a), ("_token", o 6), ("_authkey", o 7)] [("get_spawning_popen", [p]), ("type", [o 5])]
/-- The key goes along in every case. -/
theorem reduceP_wrong1 : ¬Law ReducePAt (fun a => hear "get_spawning_popen" (o 9) (reduceP a)) := refutedBy reduceP_iff me1 reW
theorem reduceP_wrong2 : ¬Law ReducePAt (fun a => seeA "_isauto" no (reduceP a)) := refutedBy reduceP_iff me1 (reW (a := .bool true))
theorem reduceP_wrong3 : ¬Law ReducePAt (fun a => seeA "_authkey" ok (reduceP a)) := refutedBy reduceP_iff me1 (reW (o 9))
/-- The class is always BaseProxy. -/
theorem reduceP_wrong4 : ¬Law ReducePAt (fun a => hear "type" (.ok baseP) (reduceP a)) := refutedBy reduceP_iff me1 reW
def dcA : V × V := (me1, .obj 2)
theorem deepcopyP_wrong1 : ¬Law DeepcopyPAt (fun a => return a.1) := refutedBy deepcopyP_iff dcA gvW
theorem deepcopyP_wrong2 : ¬Law DeepcopyPAt (fun a => argM "_getvalue" (fun _ => [a.2]) (deepcopyP a)) := refutedBy deepcopyP_iff dcA gvW
theorem deepcopyP_wrong3 : ¬Law DeepcopyPAt (fun a => passL "OSError" (deepcopyP a)) := refutedBy deepcopyP_iff dcA (gvW ose)
def rpW : World := slW [("__name__", txt "ListProxy"), ("typeid", txt "list"), ("_token", o 6)] [("type", [o 5]), ("id", [int 255])]
/-- The typeid without its quotes -/
theorem reprP_wrong1 : ¬Law ReprPAt (fun a => andV (st "<ListProxy object, typeid list at 0xff>") (reprP a)) := refutedBy reprP_iff me1 rpW
theorem reprP_wrong2 : ¬Law ReprPAt (fun a => andV (st "<ListProxy object, typeid 'list' at 255>") (reprP a)) := refutedBy reprP_iff me1 rpW
theorem reprP_wrong3 : ¬Law ReprPAt (fun a => seeA "__name__" (txt "BaseProxy") (reprP a)) := refutedBy reprP_iff me1 rpW
def soW (r : A) : World := slW [] [("_callmethod", [r]), ("repr", [txt "<P>"])]
theorem strP_wrong1 : ¬Law StrPAt (fun a => argM "_callmethod" (fun _ => [st "__str__"]) (strP a)) := refutedBy strP_iff me1 (soW (txt "[1]"))
/-- The last sign of repr(self) stays. -/
theorem strP_wrong2 : ¬Law StrPAt (fun a => andV (st "<P>; '__str__()' failed>") (strP a)) := refutedBy strP_iff me1 (soW (err "OSError" ["Exception", "BaseException"]))
theorem strP_wrong3 : ¬Law StrPAt getValueP := refutedBy strP_iff me1 (soW (err "OSError" ["Exception", "BaseException"]))
theorem strP_wrong4 : ¬Law StrPAt (fun a => passL "KeyboardInterrupt" (strP a)) := refutedBy strP_iff me1 (soW kbd)

/-! ### RebuildProxy, MakeProxyType, AutoProxy -/
def rbA (k : Names := []) : Rebuild := ⟨mth "Px", .obj 2, st "pickle", k⟩
def rbW (sv : A := o 41) (ih : A := no) (i : A := no) : World := slW [("_manager_server", sv), ("_inheriting", ih), ("address", txt "h"), ("id", txt "a1"), ("id_to_local_proxy_obj", o 43), ("id_to_obj", o 44)] [("in", [i]), ("Px", [o 31]), ("process.current_process", [o 5, o 5])]
theorem rebuildP_wrong1 : ¬Law RebuildPAt (fun a => sk "[]=" (rebuildP a)) := refutedBy rebuildP_iff rbA rbW
/-- A process that inherits the proxy counts it. -/
theorem rebuildP_wrong2 : ¬Law RebuildPAt (fun a => seeA "_inheriting" no (rebuildP a)) := refutedBy rebuildP_iff rbA (rbW (ih := yes))
theorem rebuildP_wrong3 : ¬Law RebuildPAt (fun a => rebuildP { a with kwds := a.kwds.filter fun p => p.1 ≠ cs "incref" }) := refutedBy rebuildP_iff (rbA [(cs "incref", .bool false)]) (rbW ok)
theorem rebuildP_wrong4 : ¬Law RebuildPAt (fun a => seeA "_manager_server" ok (rebuildP a)) := refutedBy rebuildP_iff rbA rbW
/-- An entry that is there is written again. -/
theorem rebuildP_wrong5 : ¬Law RebuildPAt (fun a => hear "in" no (rebuildP a)) := refutedBy rebuildP_iff rbA (rbW (i := yes))
/-- incref stays in kwds. -/
theorem rebuildP_wrong6 : ¬Law RebuildPAt (fun a => andV (V.list [.obj 31, .dict (V.list (a.kwds.map fun p => V.list [.str p.1, p.2]))]) (rebuildP a)) := refutedBy rebuildP_iff (rbA [(cs "incref", .bool false)]) (rbW ok)
def tmA (g : Option V := none) : V × V × Option V := (st "P", V.list [st "pop"], g)
def tmW (g : A := err "KeyError") : World := slW [] [("[]", [g]), ("type", [o 5])]
/-- Each call makes a new type. -/
theorem typeMake_wrong1 : ¬Law TypeMakeAt (fun a => hear "[]" (err "KeyError") (typeMake a)) := refutedBy typeMake_iff tmA (tmW (o 9))
theorem typeMake_wrong2 : ¬Law TypeMakeAt (fun a => sk "[]=" (typeMake a)) := refutedBy typeMake_iff tmA tmW
theorem typeMake_wrong3 : ¬Law TypeMakeAt (fun a => ns "_exposed_" (typeMake a)) := refutedBy typeMake_iff tmA tmW
theorem typeMake_wrong4 : ¬Law TypeMakeAt (fun a => typeMake (a.1, a.2.1, none)) := refutedBy typeMake_iff (tmA (some (.obj 9))) tmW
/-- The type has no base. -/
theorem typeMake_wrong5 : ¬Law TypeMakeAt (fun a => argF "type" (fun l => l.take 1 ++ [V.list []] ++ l.drop 2) (typeMake a)) := refutedBy typeMake_iff tmA tmW
/-- The method calls nothing but itself. -/
theorem typeMake_wrong6 : ¬Law TypeMakeAt (fun a => argF "exec" (fun l => st "def pop(self): pass" :: l.drop 1) (typeMake a)) := refutedBy typeMake_iff tmA tmW
def vmA : MakeArgs := ⟨me1, .none, [.int 7], [(cs "k", .int 8)]⟩
theorem viaMethod_wrong1 : ¬Law (ViaMethodAt (st "pop")) (fun a => viaMethod (st "pop") { a with args := [] }) := refutedBy viaMethod_iff vmA gvW
theorem viaMethod_wrong2 : ¬Law (ViaMethodAt (st "pop")) (fun a => viaMethod (st "pop") { a with kwds := [] }) := refutedBy viaMethod_iff vmA gvW
theorem viaMethod_wrong3 : ¬Law (ViaMethodAt (st "pop")) (viaMethod (st "append")) := refutedBy viaMethod_iff vmA gvW
def auA (m k x : Option V := none) : Auto := { token := .obj 2, serializer := st "pickle", manager := m, authkey := k, exposed := x }
def auW (d : A := tuple [st "pop"]) : World := slW [("typeid", txt "list"), ("_authkey", o 14), ("authkey", o 15)] [("[]", [tuple [mth "L", mth "Cl"]]), ("Cl", [o 20]), ("dispatch", [d]), ("MakeProxyType", [.ok (mth "Ty")]), ("Ty", [o 31]), ("process.current_process", [o 5])]
theorem autoP_wrong1 : ¬Law AutoPAt (fun a => autoP { a with incref := some (a.incref.getD (.bool false)) }) := refutedBy autoP_iff auA auW
theorem autoP_wrong2 : ¬Law AutoPAt (fun a => sk "close" (autoP a)) := refutedBy autoP_iff auA (auW (err "OSError" ["Exception", "BaseException"]))
/-- The server is asked though the names are given. -/
theorem autoP_wrong3 : ¬Law AutoPAt (fun a => autoP { a with exposed := none }) := refutedBy autoP_iff (auA (x := some (V.list [st "x"]))) auW
theorem autoP_wrong4 : ¬Law AutoPAt (fun a => ns "_isauto" (autoP a)) := refutedBy autoP_iff auA auW
/-- The key of the manager is not used. -/
theorem autoP_wrong5 : ¬Law AutoPAt (fun a => seeA "_authkey" (o 15) (autoP a)) := refutedBy autoP_iff (auA (some (.obj 9))) auW
theorem autoP_wrong6 : ¬Law AutoPAt (fun a => autoP { a with owned := none }) := refutedBy autoP_iff { auA with owned := some (.bool true) } auW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
