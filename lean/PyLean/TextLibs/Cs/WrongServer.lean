import PyLean.TextLibs.Cs.Server
import PyLean.TextLibs.Cp.Wrong

/-! Lib/multiprocessing/managers.py: wrong functions that the laws of Cs/Server.lean refuse. slW gives the answers of the attributes and of the functions, in the order of the calls. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-! ### __init__ -/
def siA (k : V := bytesV (cs "k")) : V × V × V × V × V := (me1, .obj 2, .obj 3, k, st "pickle")
def siW (p : A := tuple [mth "L", mth "C"]) (l : A := o 7) : World := slW [] [("[]", [p]), ("L", [l]), ("process.AuthenticationString", [o 9])]
theorem serverInit_wrong1 : ¬Law ServerInitAt (fun a => argK "L" (·.take 1) (serverInit a)) := refutedBy serverInit_iff siA siW
/-- A key that is no bytes is taken. -/
theorem serverInit_wrong2 : ¬Law ServerInitAt (fun a => serverInit (a.1, a.2.1, a.2.2.1, bytesV (cs "k"), a.2.2.2.2)) := refutedBy serverInit_iff (siA (st "k")) siW
theorem serverInit_wrong3 : ¬Law ServerInitAt (fun a => setTo "authkey" (bytesV (cs "k")) (serverInit a)) := refutedBy serverInit_iff siA siW
/-- The first entry of id_to_obj is not there. -/
theorem serverInit_wrong4 : ¬Law ServerInitAt (fun a => setTo "id_to_obj" (.dict .nil) (serverInit a)) := refutedBy serverInit_iff siA siW
theorem serverInit_wrong5 : ¬Law ServerInitAt (fun a => ns "id_to_local_proxy_obj" (serverInit a)) := refutedBy serverInit_iff siA siW
theorem serverInit_wrong6 : ¬Law ServerInitAt (fun a => passL "OSError" (serverInit a)) := refutedBy serverInit_iff siA (siW (l := ose))

/-! ### serve_forever and accepter -/
def sfW (set_ : List A := [no, yes]) (w : A := ok) (ne : A := yes) (st_ : A := ok) (ex : A := oops "SystemExit") : World := slW [] [("is_set", set_), ("wait", [w]), ("!=", [ne]), ("start", [st_]), ("sys.exit", [ex]), ("threading.Thread", [o 5]), ("threading.Event", [o 6]), ("process.current_process", [o 4])]
theorem serveForever_wrong1 : ¬Law ServeForeverAt (fun a => argM "wait" (fun _ => []) (serveForever a)) := refutedBy serveForever_iff me1 sfW
/-- The status is 1. -/
theorem serveForever_wrong2 : ¬Law ServeForeverAt (fun a => argF "sys.exit" (fun _ => [.int 1]) (serveForever a)) := refutedBy serveForever_iff me1 sfW
theorem serveForever_wrong3 : ¬Law ServeForeverAt (fun a => ns "stderr" (serveForever a)) := refutedBy serveForever_iff me1 (slW [("__stdout__", o 8)] [("is_set", [yes]), ("!=", [yes]), ("sys.exit", [oops "SystemExit"]), ("threading.Thread", [o 5]), ("process.current_process", [o 4])])
theorem serveForever_wrong4 : ¬Law ServeForeverAt (fun a => ns "daemon" (serveForever a)) := refutedBy serveForever_iff me1 sfW
/-- Without the finally part an exception of start() goes on as it is. -/
theorem serveForever_wrong5 : ¬Law ServeForeverAt (fun o => do let e ← fn "threading.Event"; let _ ← sets o "stop_event" e; let p ← fn "process.current_process"; let _ ← sets p "_manager_server" o; let _ ← serveBody o; serveEnd []) := refutedBy serveForever_iff me1 (sfW (st_ := err "RuntimeError"))
/-- A KeyboardInterrupt in the wait is another exception at the end. -/
theorem serveForever_wrong6 : ¬Law ServeForeverAt (fun a => hear "wait" (oops "RuntimeError") (serveForever a)) := refutedBy serveForever_iff me1 (sfW (w := brk) (ne := no))
def acW (l : List A) : World := slW [] [("accept", l), ("threading.Thread", [o 5])]
/-- An OSError ends the thread. -/
theorem accepter_wrong1 : ¬Law AccepterAt (fun a => loop (fun _ => do let c ← me (← rd a "listener") "accept"; let f ← rd a "handle_request"; let t ← fn "threading.Thread" [] [(cs "target", f), (cs "args", V.list [c])]; let _ ← sets t "daemon" (.bool true); let _ ← me t "start"; return .inl ()) ()) :=
  refutedBy accepter_iff me1 (acW [ose, brk])
theorem accepter_wrong2 : ¬Law AccepterAt (fun a => argK "threading.Thread" (·.take 1) (accepter a)) := refutedBy accepter_iff me1 (acW [o 7, brk])
theorem accepter_wrong3 : ¬Law AccepterAt (fun a => ns "daemon" (accepter a)) := refutedBy accepter_iff me1 (acW [o 7, brk])
/-- An exception that is no OSError ends the thread in silence. -/
theorem accepter_wrong4 : ¬Law AccepterAt (fun a => passL "ValueError" (accepter a)) := refutedBy accepter_iff me1 (acW [err "ValueError"])

/-! ### _handle_request and handle_request -/
def hiA : V × V := (me1, .obj 2)
def req (f : V) : A := tuple [.none, f, V.list [.int 7], .dict .nil]
def hiW (r : A := req (st "dummy")) (i : A := yes) (s : List A := [ok]) (f : A := int 5) (ch : A := ok) : World := slW [("public", o 40)] [("recv", [r]), ("in", [i]), ("send", s), ("dummy", [f]), ("connection.deliver_challenge", [ch]), ("format_exc", [txt "T"]), ("iter", [o 9]), ("next", [oops "StopIteration"])]
/-- deliver_challenge() is not called. -/
theorem handleInner_wrong1 : ¬Law HandleInnerAt (fun a => sk "connection.deliver_challenge" (handleInner a)) := refutedBy handleInner_iff hiA hiW
/-- Every function of the server can be called. -/
theorem handleInner_wrong2 : ¬Law HandleInnerAt (fun a => hear "in" yes (handleInner a)) := refutedBy handleInner_iff hiA (hiW (i := no))
theorem handleInner_wrong3 : ¬Law HandleInnerAt (fun a => argM "send" (fun _ => [V.list [st "#RETURN", .none]]) (handleInner a)) := refutedBy handleInner_iff hiA hiW
/-- An exception of the function goes on. -/
theorem handleInner_wrong4 : ¬Law HandleInnerAt (fun a => do let r ← askRequest a; let q ← findRequest a.1 r; let v ← starPre (q.getD 0 .none) [a.2] (q.getD 1 .none) (q.getD 2 .none) []; sendReply a.2 (V.list [st "#RETURN", v]) r) := refutedBy handleInner_iff hiA (hiW (f := err "ValueError"))
/-- A message that does not go out is not tried again. -/
theorem handleInner_wrong5 : ¬Law HandleInnerAt (fun a => hear "send" ok (handleInner a)) := refutedBy handleInner_iff hiA (hiW (s := [err "ValueError", ok]))
/-- The function does not get the connection. -/
theorem handleInner_wrong6 : ¬Law HandleInnerAt (fun a => argM "dummy" (·.drop 1) (handleInner a)) := refutedBy handleInner_iff hiA hiW
/-- The args of a request are not asked for their length. -/
theorem handleInner_wrong7 : ¬Law HandleInnerAt (fun a => sk "len" (handleInner a)) := refutedBy handleInner_iff hiA (hiW (r := tuple [.none, st "dummy", .obj 8, .dict .nil]))
def hoW (r : A) : World := slW [] [("_handle_request", [r])]
/-- Without finally -/
theorem handleOuter_wrong1 : ¬Law HandleOuterAt (fun a => do let _ ← me a.1 "_handle_request" [a.2]; let _ ← me a.2 "close"; return .none) := refutedBy handleOuter_iff hiA (hoW (err "RuntimeError"))
/-- SystemExit goes on. -/
theorem handleOuter_wrong2 : ¬Law HandleOuterAt (fun a => do match ← tryL (me a.1 "_handle_request" [a.2]) ["BaseException"] with | .inl e => do let _ ← me a.2 "close"; fail e | .inr _ => do let _ ← me a.2 "close"; return .none) := refutedBy handleOuter_iff hiA (hoW (oops "SystemExit" ["BaseException"]))
theorem handleOuter_wrong3 : ¬Law HandleOuterAt (fun a => sk "close" (handleOuter a)) := refutedBy handleOuter_iff hiA (hoW ok)
/-- Every exception is kept quiet. -/
theorem handleOuter_wrong4 : ¬Law HandleOuterAt (fun a => passL "RuntimeError" (handleOuter a)) := refutedBy handleOuter_iff hiA (hoW (err "RuntimeError" ["Exception", "BaseException"]))

/-! ### serve_client -/
/-- One request for `m` of the object `.obj 20`, which exposes what `i` says; then the end -/
def scW (m : V := st "pop") (i : A := yes) (f : A := int 5) (e : List A := [tuple [.obj 20, .obj 21, .none]]) (s : List A := [ok]) (r : Option A := none) (g : A := ok) : World :=
  slW [("name", txt "T1")] [("threading.current_thread", [o 5]), ("repr", [txt "r"]), ("is_set", [no, yes]), ("recv", [r.getD (tuple [st "a1", m, V.list [.int 7], .dict .nil])]), ("[]", e), ("in", [i]), ("pop", [f]), ("send", s), ("format_exc", [txt "T", txt "U"]), ("sys.exit", [oops "SystemExit" ["BaseException"]]), ("get", [g]), ("create", [tuple [st "b2", V.list []]]), ("Token", [o 30])]
theorem serveClient_wrong1 : ¬Law ServeClientAt (fun a => argM "send" (fun _ => [V.list [st "#RETURN", .none]]) (serveClient a)) := refutedBy serveClient_iff hiA scW
/-- What is not exposed can be called. -/
theorem serveClient_wrong2 : ¬Law ServeClientAt (fun a => hear "in" yes (serveClient a)) := refutedBy serveClient_iff hiA (scW (i := no))
/-- The end of the stream is an error that is told. -/
theorem serveClient_wrong3 : ¬Law ServeClientAt (fun a => hear "recv" (err "ValueError") (serveClient a)) := refutedBy serveClient_iff hiA (scW (r := err "EOFError"))
/-- The objects that only proxies of the server know are not found. -/
theorem serveClient_wrong4 : ¬Law ServeClientAt (fun a => hear "[]" (err "KeyError") (serveClient a)) := refutedBy serveClient_iff hiA (scW (e := [err "KeyError", tuple [.obj 20, .obj 21, .none]]))
/-- An exception of the method is told as a text. -/
theorem serveClient_wrong5 : ¬Law ServeClientAt (fun a => argM "send" (fun _ => [V.list [st "#TRACEBACK", st "T"]]) (serveClient a)) := refutedBy serveClient_iff hiA (scW (f := err "IndexError"))
/-- An answer that cannot be sent ends the thread. -/
theorem serveClient_wrong6 : ¬Law ServeClientAt (fun a => hear "format_exc" (err "TypeError") (serveClient a)) := refutedBy serveClient_iff hiA (scW (s := [err "TypeError", ok]))
/-- No proxy is made of the answer. -/
theorem serveClient_wrong7 : ¬Law ServeClientAt (fun a => hear "get" ok (serveClient a)) := refutedBy serveClient_iff hiA (scW (e := [tuple [.obj 20, .obj 21, .obj 22]]) (g := txt "Iterator"))
/-- The status after a message that cannot be sent is 0. -/
theorem serveClient_wrong8 : ¬Law ServeClientAt (fun a => argF "sys.exit" (fun _ => [.int 0]) (serveClient a)) := refutedBy serveClient_iff hiA (scW (s := [ose]))
/-- The fallback function gets no arguments. -/
theorem serveClient_wrong9 : ¬Law ServeClientAt (fun a => argM "fall" (fun _ => []) (serveClient a)) := refutedBy serveClient_iff hiA (scW (i := no) (e := [tuple [.obj 20, .obj 21, .none], .ok (mth "fall")]))
/-- One request, not all: the thread ends behind it. -/
theorem serveClient_wrong10 : ¬Law ServeClientAt (fun a => hear "is_set" yes (serveClient a)) := refutedBy serveClient_iff hiA scW

/-! ### The fallbacks, dummy, debug_info, number_of_objects, shutdown -/
def fbA (v : V) : V × V × V × V := (me1, .obj 2, st "a1", v)
def fbW : World := slW [] [("str", [txt "s"]), ("repr", [txt "r"])]
theorem fallbackValue_wrong1 : ¬Law FallbackValueAt (fun a => return a.2.2.1) := refutedBy fallbackValue_iff (fbA (.obj 5)) fbW
theorem fallbackValue_wrong2 : ¬Law FallbackValueAt (fun a => fn "copy" [a.2.2.2]) := refutedBy fallbackValue_iff (fbA (.obj 5)) fbW
theorem fallbackValue_wrong3 : ¬Law FallbackValueAt (fun _ => return .none) := refutedBy fallbackValue_iff (fbA (.obj 5)) fbW
theorem fallbackStr_wrong1 : ¬Law FallbackStrAt fallbackRepr := refutedBy fallbackStr_iff (fbA (.obj 5)) fbW
theorem fallbackStr_wrong2 : ¬Law FallbackStrAt fallbackValue := refutedBy fallbackStr_iff (fbA (.int 5)) fbW
theorem fallbackStr_wrong3 : ¬Law FallbackStrAt (fun a => passL "ValueError" (fallbackStr a)) := refutedBy fallbackStr_iff (fbA (.obj 5)) (slW [] [("str", [err "ValueError"])])
theorem fallbackRepr_wrong1 : ¬Law FallbackReprAt fallbackStr := refutedBy fallbackRepr_iff (fbA (st "a")) fbW
theorem fallbackRepr_wrong2 : ¬Law FallbackReprAt fallbackValue := refutedBy fallbackRepr_iff (fbA (.int 5)) fbW
theorem fallbackRepr_wrong3 : ¬Law FallbackReprAt (fun a => passL "ValueError" (fallbackRepr a)) := refutedBy fallbackRepr_iff (fbA (.obj 5)) (slW [] [("repr", [err "ValueError"])])
theorem dummyS_wrong1 : ¬Law DummySAt (fun a => return a.2) := refutedBy dummyS_iff hiA fbW
theorem dummyS_wrong2 : ¬Law DummySAt (fun a => fn "util.debug" [a.2]) := refutedBy dummyS_iff hiA fbW
theorem dummyS_wrong3 : ¬Law DummySAt (fun _ => return .bool true) := refutedBy dummyS_iff hiA fbW
def diW : World := slW [] [("keys", [tuple [st "b2", st "0", st "a1"]]), ("[]", [int 3, tuple [st (String.ofList (List.replicate 80 'x'))], int 1, tuple [st "w"]])]
/-- The names are not sorted. -/
theorem debugInfo_wrong1 : ¬Law DebugInfoAt (fun a => do let v ← withL (← rd a.1 "mutex") (do let k ← me (← rd a.1 "id_to_refcount") "keys"; let l ← listL k; let t ← forL (V.list l) [] (infoOf a.1); return .str (joinT (cs "\n") t)); return v) := refutedBy debugInfo_iff hiA diW
theorem debugInfo_wrong2 : ¬Law DebugInfoAt (fun a => sk "with" (debugInfo a)) := refutedBy debugInfo_iff hiA diW
/-- The entry '0' is told too. -/
theorem debugInfo_wrong3 : ¬Law DebugInfoAt (fun a => hear "keys" (tuple [st "b2", st "00", st "a1"]) (debugInfo a)) := refutedBy debugInfo_iff hiA diW
/-- Nothing is said of the objects. -/
theorem debugInfo_wrong4 : ¬Law DebugInfoAt (fun a => andV (.str []) (debugInfo a)) := refutedBy debugInfo_iff hiA diW
/-- A failing length of the keys is passed over. -/
theorem debugInfo_wrong5 : ¬Law DebugInfoAt (fun a => hear "len" (int 0) (debugInfo a)) := refutedBy debugInfo_iff hiA (slW [] [("keys", [o 8]), ("len", [err "ValueError"]), ("iter", [o 9]), ("next", [oops "StopIteration"])])
theorem numberOfObjects_wrong1 : ¬Law NumberOfObjectsAt (fun a => asA "id_to_refcount" "id_to_obj" (numberOfObjects a)) := refutedBy numberOfObjects_iff hiA (slW [] [("len", [int 3])])
/-- The entry '0' is taken off. -/
theorem numberOfObjects_wrong2 : ¬Law NumberOfObjectsAt (fun a => do let n ← lift (lenZ (← rd a.1 "id_to_refcount")); return .int (n - 1)) := refutedBy numberOfObjects_iff hiA (slW [] [("len", [int 3])])
theorem numberOfObjects_wrong3 : ¬Law NumberOfObjectsAt (fun a => passL "TypeError" (numberOfObjects a)) := refutedBy numberOfObjects_iff hiA (slW [("id_to_refcount", ok)] [])
def shW (s : A := ok) (t : A := ok) : World := slW [] [("send", [s]), ("traceback.print_exc", [t])]
theorem shutdownS_wrong1 : ¬Law ShutdownSAt (fun a => sk "set" (shutdownS a)) := refutedBy shutdownS_iff hiA shW
/-- stop_event is not set when print_exc() fails. -/
theorem shutdownS_wrong2 : ¬Law ShutdownSAt (fun a => do let _ ← tryL (do let _ ← fn "util.debug" [st "manager received shutdown message"]; me a.2 "send" [V.list [st "#RETURN", .none]]) ["BaseException"]; let _ ← me (← rd a.1 "stop_event") "set"; return .none) := refutedBy shutdownS_iff hiA (shW (err "OSError" ["Exception", "BaseException"]))
theorem shutdownS_wrong3 : ¬Law ShutdownSAt (fun a => argM "send" (fun _ => [V.list [st "#RETURN", .bool true]]) (shutdownS a)) := refutedBy shutdownS_iff hiA shW
theorem shutdownS_wrong4 : ¬Law ShutdownSAt (fun a => passL "OSError" (shutdownS a)) := refutedBy shutdownS_iff hiA (shW (err "OSError" ["Exception", "BaseException"]) (err "OSError" ["Exception", "BaseException"]))

/-! ### create, get_methods, accept_connection, incref, decref -/
def crW (f : V := mth "make") (x : V := .none) (t : V := .none) (i : A := no) : World :=
  slW [("id_to_refcount", o 41), ("id_to_local_proxy_obj", o 42)] [("[]", [tuple [f, x, t, .none]]), ("make", [o 20]), ("public_methods", [tuple [st "pop"]]), ("id", [int 161]), ("in", [i]), ("set", [o 25]), ("iter", [o 9]), ("next", [oops "StopIteration"])]
def crA (a : List V := []) (k : Names := []) : Create := ⟨me1, .obj 2, st "list", a, k⟩
theorem createS_wrong1 : ¬Law CreateSAt (fun a => createS { a with kwds := [] }) := refutedBy createS_iff (crA [.int 1] [(cs "k", .none)]) crW
/-- Two arguments are taken where one object is meant. -/
theorem createS_wrong2 : ¬Law CreateSAt (fun a => createS { a with args := a.args.take 1 }) := refutedBy createS_iff (crA [.int 1, .int 2]) (crW .none)
/-- The count of an object that is there is set to 0. -/
theorem createS_wrong3 : ¬Law CreateSAt (fun a => hear "in" no (createS a)) := refutedBy createS_iff crA (crW (i := yes))
theorem createS_wrong4 : ¬Law CreateSAt (fun a => sk "incref" (createS a)) := refutedBy createS_iff crA crW
/-- The number is written to the base 10. -/
theorem createS_wrong5 : ¬Law CreateSAt (fun a => argM "incref" (fun _ => [.obj 2, st "161"]) (createS a)) := refutedBy createS_iff crA crW
/-- The keys of method_to_typeid are not exposed. -/
theorem createS_wrong6 : ¬Law CreateSAt (fun a => andV (V.list [st "a1", V.list [st "pop"]]) (createS a)) := refutedBy createS_iff crA (crW (t := .dict (V.list [V.list [st "it", st "Iterator"]])))
theorem createS_wrong7 : ¬Law CreateSAt (fun a => sk "public_methods" (createS a)) := refutedBy createS_iff crA crW
/-- exposed is not asked for its length by list(exposed). -/
theorem createS_wrong8 : ¬Law CreateSAt (fun a => sk "len" (createS a)) := refutedBy createS_iff crA (crW (x := .obj 8) (t := .dict .nil))
def gmA : V × V × V := (me1, .obj 2, .obj 3)
def gmW (e : V := V.list [.obj 20, V.list [st "pop"], .none]) : World := slW [("id", txt "a1")] [("[]", [.ok e])]
theorem getMethods_wrong1 : ¬Law GetMethodsAt (fun a => andV (V.list []) (getMethods a)) := refutedBy getMethods_iff gmA gmW
/-- The first thing of the entry, not the second -/
theorem getMethods_wrong2 : ¬Law GetMethodsAt (fun a => do let d ← rd a.1 "id_to_obj"; let i ← rd a.2.2 "id"; let e ← lift (itemGet d i); let x ← lift (elemM e 0); let l ← listL x; return V.list l) := refutedBy getMethods_iff gmA (gmW (V.list [V.list [st "x"], V.list [st "pop"]]))
/-- The token itself is the key. -/
theorem getMethods_wrong3 : ¬Law GetMethodsAt (fun a => argF "[]" (fun l => l.take 1 ++ [.obj 3]) (getMethods a)) := refutedBy getMethods_iff gmA gmW
theorem getMethods_wrong4 : ¬Law GetMethodsAt (fun a => passL "IndexError" (getMethods a)) := refutedBy getMethods_iff gmA (gmW (V.list [.obj 20]))
theorem acceptConnection_wrong1 : ¬Law AcceptConnectionAt (fun a => ns "name" (acceptConnection a)) := refutedBy acceptConnection_iff gmA (slW [] [("threading.current_thread", [o 5])])
theorem acceptConnection_wrong2 : ¬Law AcceptConnectionAt (fun a => sk "send" (acceptConnection a)) := refutedBy acceptConnection_iff gmA (slW [] [("threading.current_thread", [o 5])])
theorem acceptConnection_wrong3 : ¬Law AcceptConnectionAt (fun a => sk "serve_client" (acceptConnection a)) := refutedBy acceptConnection_iff gmA (slW [] [("threading.current_thread", [o 5])])
/-- What serve_client() gives is given. -/
theorem acceptConnection_wrong4 : ¬Law AcceptConnectionAt (fun a => andV (.int 5) (acceptConnection a)) := refutedBy acceptConnection_iff gmA (slW [] [("threading.current_thread", [o 5])])
def irA : V × V × V := (me1, .obj 2, st "a1")
def irW (g : List A := [int 1]) (i : A := yes) : World := slW [("id_to_refcount", o 41), ("id_to_local_proxy_obj", o 42)] [("[]", g), ("in", [i])]
theorem increfS_wrong1 : ¬Law IncrefSAt (fun a => argF "[]=" (fun l => l.take 2 ++ [.int 1]) (increfS a)) := refutedBy increfS_iff irA irW
/-- An identifier that nobody knows is counted. -/
theorem increfS_wrong2 : ¬Law IncrefSAt (fun a => hear "in" yes (increfS a)) := refutedBy increfS_iff irA (irW [err "KeyError", o 9] no)
/-- An object that only proxies of the server know is not found. -/
theorem increfS_wrong3 : ¬Law IncrefSAt (fun a => hear "in" no (increfS a)) := refutedBy increfS_iff irA (irW [err "KeyError", o 9])
theorem increfS_wrong4 : ¬Law IncrefSAt (fun a => sk "with" (increfS a)) := refutedBy increfS_iff irA irW
theorem increfS_wrong5 : ¬Law IncrefSAt (fun a => passL "KeyError" (increfS a)) := refutedBy increfS_iff irA (irW [err "KeyError"] no)
def drW (i : List A := [yes, no]) (g : List A := [int 1, int 1, int 0]) : World := slW [("id_to_refcount", o 41), ("id_to_local_proxy_obj", o 42)] [("in", i), ("[]", g)]
theorem decrefS_wrong1 : ¬Law DecrefSAt (fun a => sk "del []" (decrefS a)) := refutedBy decrefS_iff irA drW
/-- A count of 0 goes down to -1. -/
theorem decrefS_wrong2 : ¬Law DecrefSAt (fun a => hear "[]" (int 1) (decrefS a)) := refutedBy decrefS_iff irA (drW (g := [int 0, o 9, int 0]))
/-- The object goes though others use it. -/
theorem decrefS_wrong3 : ¬Law DecrefSAt (fun a => do let _ ← withL (← rd a.1 "mutex") (dropOne a.1 a.2.2); let d ← rd a.1 "id_to_obj"; let _ ← lift (itemDel d a.2.2); return .none) := refutedBy decrefS_iff irA (drW [yes, yes] [int 2, int 2, int 1])
theorem decrefS_wrong4 : ¬Law DecrefSAt (fun a => sk "with" (decrefS a)) := refutedBy decrefS_iff irA drW
/-- An identifier without a count that only proxies of the server know gives a KeyError. -/
theorem decrefS_wrong5 : ¬Law DecrefSAt (fun a => hear "in" no (decrefS a)) := refutedBy decrefS_iff irA (drW [no, yes] [err "KeyError"])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
