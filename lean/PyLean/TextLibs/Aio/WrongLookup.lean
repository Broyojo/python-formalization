import PyLean.TextLibs.Aio.BeConn
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/base_events.py: wrong functions that the laws of Aio/BeConn.lean refuse, for names, addresses and sendfile() -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### _getaddrinfo_debug(), getaddrinfo(), getnameinfo() -/
def zcTime (x : Nat) : A := .ok (fltV (F64.ofBits x))
/-- The clock tells 1.0 and then 1.5; the limit is l. -/
def zcDbW (l : Nat := 0x3FB999999999999A) (e : A := ok) : World := mW [("time", [zcTime 0x3FF0000000000000, zcTime 0x3FF8000000000000])] [("slow_callback_duration", zcTime l)] [("socket.getaddrinfo", [e]), ("logger.debug", [ok]), ("logger.info", [ok])]
def zcAsk : AskBy := ⟨me1, st "h", .int 80, .int 2, .int 1, .int 6, .int 4⟩
def zcDone (n t : String) : L V := do let _ ← fn "logger.debug" [st "Get address info %s", st "h:80, family=2, type=1, proto=6, flags=4"] []; let _ ← me me1 "time" [] []; let r ← fn "socket.getaddrinfo" [st "h", .int 80, .int 2, .int 1, .int 6, .int 4] []; let _ ← me me1 "time" [] []; let _ ← rd me1 "slow_callback_duration"; let _ ← fn n [st t] []; return r
/-- The type is a member of SocketKind. -/
def zcMemW : World := mW [("time", [zcTime 0x3FF0000000000000, zcTime 0x3FF8000000000000])] [("slow_callback_duration", zcTime 0x3FB999999999999A)] [("bool", [yes]), ("repr", [.ok (st "<SocketKind.SOCK_STREAM: 1>")]), ("socket.getaddrinfo", [ok]), ("logger.debug", [ok]), ("logger.info", [ok])]
theorem cnDebug_wrong1 : ¬Law CnDebug (fun a => cnDebug { a with family := .int 0 }) := refutedBy cnDebug_iff zcAsk zcDbW
theorem cnDebug_wrong2 : ¬Law CnDebug (fun a => cnDebug { a with flags := .int 0 }) := refutedBy cnDebug_iff zcAsk zcDbW
/-- Seconds are shown as milliseconds. -/
theorem cnDebug_wrong3 : ¬Law CnDebug (fun a => zcDone "logger.info" "Getting address info h:80, family=2, type=1, proto=6, flags=4 took 0.500ms: None") := refutedBy cnDebug_iff zcAsk zcDbW
/-- One digit -/
theorem cnDebug_wrong4 : ¬Law CnDebug (fun a => zcDone "logger.info" "Getting address info h:80, family=2, type=1, proto=6, flags=4 took 500.0ms: None") := refutedBy cnDebug_iff zcAsk zcDbW
/-- A slow look-up is logged like a quick one. -/
theorem cnDebug_wrong5 : ¬Law CnDebug (fun a => zcDone "logger.debug" "Getting address info h:80, family=2, type=1, proto=6, flags=4 took 500.000ms: None") := refutedBy cnDebug_iff zcAsk zcDbW
/-- A quick look-up is logged like a slow one. -/
theorem cnDebug_wrong6 : ¬Law CnDebug (fun a => zcDone "logger.info" "Getting address info h:80, family=2, type=1, proto=6, flags=4 took 500.000ms: None") := refutedBy cnDebug_iff zcAsk (zcDbW 0x3FF0000000000000)
theorem cnDebug_wrong7 : ¬Law CnDebug (fun a => passL "OSError" (cnDebug a)) := refutedBy cnDebug_iff zcAsk (zcDbW 0x3FF0000000000000 ose)
theorem cnDebug_wrong8 : ¬Law CnDebug (fun a => sk "logger.debug" (cnDebug a)) := refutedBy cnDebug_iff zcAsk zcDbW
theorem cnDebug_wrong9 : ¬Law CnDebug (fun a => andV .none (cnDebug a)) := refutedBy cnDebug_iff zcAsk (zcDbW 0x3FB999999999999A yes)
/-- The member SOCK_STREAM is shown as its number. -/
theorem cnDebug_wrong10 : ¬Law CnDebug (fun a => cnDebug { a with type := .int 1 }) := refutedBy cnDebug_iff ({ zcAsk with type := .obj 8 }) zcMemW
def zcInW (d : A := no) (r : A := o 5) : World := mW [("run_in_executor", [o 4])] [("_debug", d), ("_getaddrinfo_debug", o 3)] [("await", [r])]
def zcInf : InfoBy := ⟨me1, st "h", .int 80, none, none, some (.int 6), none⟩
theorem cnInfo_wrong1 : ¬Law CnInfo (fun a => seeA "_debug" no (cnInfo a)) := refutedBy cnInfo_iff zcInf (zcInW yes)
theorem cnInfo_wrong2 : ¬Law CnInfo (fun a => cnInfo { a with proto := none }) := refutedBy cnInfo_iff zcInf zcInW
/-- SOCK_STREAM as the default -/
theorem cnInfo_wrong3 : ¬Law CnInfo (fun a => cnInfo { a with type := some (dflt a.type (.int 1)) }) := refutedBy cnInfo_iff zcInf zcInW
/-- AI_PASSIVE as the default -/
theorem cnInfo_wrong4 : ¬Law CnInfo (fun a => cnInfo { a with flags := some (dflt a.flags (.int 1)) }) := refutedBy cnInfo_iff zcInf zcInW
theorem cnInfo_wrong5 : ¬Law CnInfo (fun a => sk "await" (cnInfo a)) := refutedBy cnInfo_iff zcInf zcInW
theorem cnInfo_wrong6 : ¬Law CnInfo (fun a => passL "OSError" (cnInfo a)) := refutedBy cnInfo_iff zcInf (zcInW no ose)
/-- Another executor than the default one -/
theorem cnInfo_wrong7 : ¬Law CnInfo (fun a => argM "run_in_executor" (fun l => .obj 9 :: l.drop 1) (cnInfo a)) := refutedBy cnInfo_iff zcInf zcInW
theorem cnName_wrong1 : ¬Law CnName (fun a => cnName (a.1, a.2.1, none)) := refutedBy cnName_iff (me1, V.list [st "h", .int 80], some (.int 3)) zcInW
theorem cnName_wrong2 : ¬Law CnName (fun a => cnName (a.1, a.2.1, some (dflt a.2.2 (.int 1)))) := refutedBy cnName_iff (me1, V.list [st "h", .int 80], none) zcInW
theorem cnName_wrong3 : ¬Law CnName (fun a => argM "run_in_executor" (fun l => .obj 9 :: l.drop 1) (cnName a)) := refutedBy cnName_iff (me1, V.list [st "h", .int 80], some (.int 3)) zcInW
theorem cnName_wrong4 : ¬Law CnName (fun a => sk "await" (cnName a)) := refutedBy cnName_iff (me1, V.list [st "h", .int 80], some (.int 3)) zcInW
theorem cnName_wrong5 : ¬Law CnName (fun a => passL "OSError" (cnName a)) := refutedBy cnName_iff (me1, V.list [st "h", .int 80], some (.int 3)) (zcInW no ose)

/-! ### _ensure_resolved(), _create_server_getaddrinfo() -/
def zcRsW (i : A := nn) (r : A := o 5) : World := mW [("getaddrinfo", [o 4])] [] [("_ipaddr_info", [i]), ("await", [r])]
def zcRs : ResolveBy := ⟨me1, V.list [st "h", .int 80, .int 7, .int 9], some (.int 2), none, some (.int 6), some (.int 1), .obj 8⟩
theorem cnResolve_wrong1 : ¬Law CnResolve (fun a => cnResolve { a with type := some (dflt a.type (.int 0)) }) := refutedBy cnResolve_iff zcRs zcRsW
/-- The flow info and the scope id of an IPv6 address are lost. -/
theorem cnResolve_wrong2 : ¬Law CnResolve (fun a => cnResolve { a with address := V.list [st "h", .int 80] }) := refutedBy cnResolve_iff zcRs zcRsW
theorem cnResolve_wrong3 : ¬Law CnResolve (fun a => cnResolve { a with loop := a.o }) := refutedBy cnResolve_iff zcRs zcRsW
theorem cnResolve_wrong4 : ¬Law CnResolve (fun a => cnResolve { a with flags := none }) := refutedBy cnResolve_iff zcRs zcRsW
theorem cnResolve_wrong5 : ¬Law CnResolve (fun a => cnResolve { a with proto := none }) := refutedBy cnResolve_iff zcRs zcRsW
theorem cnResolve_wrong6 : ¬Law CnResolve (fun a => cnResolve { a with family := none }) := refutedBy cnResolve_iff zcRs zcRsW
/-- The tuple itself, and no list with it -/
theorem cnResolve_wrong7 : ¬Law CnResolve (fun a => do let x ← (cnResolve a); return nthV (x.members.getD []) 0) := refutedBy cnResolve_iff zcRs (zcRsW (o 5))
/-- A look-up for a host that is an address -/
theorem cnResolve_wrong8 : ¬Law CnResolve (fun a => hear "_ipaddr_info" nn (cnResolve a)) := refutedBy cnResolve_iff zcRs (zcRsW (o 6))
theorem cnResolve_wrong9 : ¬Law CnResolve (fun a => passL "OSError" (cnResolve a)) := refutedBy cnResolve_iff zcRs (zcRsW nn ose)
theorem cnResolve_wrong10 : ¬Law CnResolve (fun a => passL "ValueError" (cnResolve a)) := refutedBy cnResolve_iff ({ zcRs with address := V.list [st "h"] }) zcRsW
def zcSiW (r : A := yes) : World := mW [("_ensure_resolved", [o 4])] [] [("await", [r])]
theorem cnServeInfo_wrong1 : ¬Law CnServeInfo (fun a => cnServeInfo (a.1, a.2.1, a.2.2.1, .int 0, a.2.2.2.2)) := refutedBy cnServeInfo_iff (me1, st "h", .int 80, .int 2, .int 1) zcSiW
theorem cnServeInfo_wrong2 : ¬Law CnServeInfo (fun a => cnServeInfo (a.1, a.2.1, a.2.2.1, a.2.2.2.1, .int 0)) := refutedBy cnServeInfo_iff (me1, st "h", .int 80, .int 2, .int 1) zcSiW
/-- The type is left out: for this function it is the same, but it is another call. -/
theorem cnServeInfo_wrong3 : ¬Law CnServeInfo (fun a => argK "_ensure_resolved" (fun k => k.filter fun p => p.1 ≠ cs "type") (cnServeInfo a)) := refutedBy cnServeInfo_iff (me1, st "h", .int 80, .int 2, .int 1) zcSiW
theorem cnServeInfo_wrong4 : ¬Law CnServeInfo (fun a => passL "OSError" (cnServeInfo a)) := refutedBy cnServeInfo_iff (me1, st "h", .int 80, .int 2, .int 1) (zcSiW no)
/-- No address, and nobody is told. -/
theorem cnServeInfo_wrong5 : ¬Law CnServeInfo (fun a => hear "await" yes (cnServeInfo a)) := refutedBy cnServeInfo_iff (me1, st "h", .int 80, .int 2, .int 1) (zcSiW no)
theorem cnServeInfo_wrong6 : ¬Law CnServeInfo (fun a => fail (osErr (cs "getaddrinfo() returned empty list"))) := refutedBy cnServeInfo_iff (me1, st "h", .int 80, .int 2, .int 1) (zcSiW no)

/-! ### sendfile() -/
def zcNo : A := .error (noSend (cs "m"))
def zcSkW (d : A := no) (t : A := int 0) (r : List A := [o 5]) (c : A := ok) : World := mW [("gettimeout", [t]), ("_check_sendfile_params", [c]), ("_sock_sendfile_native", [o 6]), ("_sock_sendfile_fallback", [o 7])] [("_debug", d)] [("_check_ssl_socket", [ok]), ("await", r)]
def zcSnd : SendBy := ⟨me1, .obj 2, .obj 3, some (.int 5), some (.int 9), none⟩
theorem cnSockSend_wrong1 : ¬Law CnSockSend (fun a => cnSockSend { a with offset := none }) := refutedBy cnSockSend_iff zcSnd zcSkW
theorem cnSockSend_wrong2 : ¬Law CnSockSend (fun a => cnSockSend { a with count := none }) := refutedBy cnSockSend_iff zcSnd zcSkW
theorem cnSockSend_wrong3 : ¬Law CnSockSend (fun a => cnSockSend { a with offset := some (dflt a.offset (.int 1)) }) := refutedBy cnSockSend_iff ({ zcSnd with offset := none }) zcSkW
theorem cnSockSend_wrong4 : ¬Law CnSockSend (fun a => cnSockSend { a with fallback := some (dflt a.fallback (.bool false)) }) := refutedBy cnSockSend_iff zcSnd (zcSkW no (int 0) [zcNo, o 5])
theorem cnSockSend_wrong5 : ¬Law CnSockSend (fun a => cnSockSend { a with fallback := none }) := refutedBy cnSockSend_iff ({ zcSnd with fallback := some (.bool false) }) (zcSkW no (int 0) [zcNo, o 5])
/-- A blocking socket is taken in debug mode. -/
theorem cnSockSend_wrong6 : ¬Law CnSockSend (fun a => sk "gettimeout" (cnSockSend a)) := refutedBy cnSockSend_iff zcSnd (zcSkW yes (int 5))
theorem cnSockSend_wrong7 : ¬Law CnSockSend (fun a => hear "gettimeout" (int 1) (cnSockSend a)) := refutedBy cnSockSend_iff zcSnd (zcSkW yes)
theorem cnSockSend_wrong8 : ¬Law CnSockSend (fun a => sk "_check_ssl_socket" (cnSockSend a)) := refutedBy cnSockSend_iff zcSnd zcSkW
theorem cnSockSend_wrong9 : ¬Law CnSockSend (fun a => sk "_check_sendfile_params" (cnSockSend a)) := refutedBy cnSockSend_iff zcSnd zcSkW
theorem cnSockSend_wrong10 : ¬Law CnSockSend (fun a => passL "RuntimeError" (cnSockSend a)) := refutedBy cnSockSend_iff ({ zcSnd with fallback := some (.bool false) }) (zcSkW no (int 0) [zcNo])
theorem cnSockSend_wrong11 : ¬Law CnSockSend (fun a => passL "OSError" (cnSockSend a)) := refutedBy cnSockSend_iff zcSnd (zcSkW no (int 0) [ose])
theorem cnSockNative_wrong1 : ¬Law CnSockNative (fun a => return .none) := refutedBy cnSockNative_iff (me1, .obj 2, .obj 3, .int 0, .none) (slW [] [("repr", [.ok (st "S"), .ok (st "F")])])
theorem cnSockNative_wrong2 : ¬Law CnSockNative (fun a => fail (noSend (cs "sendfile syscall is not supported"))) := refutedBy cnSockNative_iff (me1, .obj 2, .obj 3, .int 0, .none) (slW [] [("repr", [.ok (st "S"), .ok (st "F")])])
theorem cnSockNative_wrong3 : ¬Law CnSockNative (fun a => fail (rtX (cs "syscall sendfile is not available for socket S and file F combination"))) := refutedBy cnSockNative_iff (me1, .obj 2, .obj 3, .int 0, .none) (slW [] [("repr", [.ok (st "S"), .ok (st "F")])])
theorem cnSockNative_wrong4 : ¬Law CnSockNative (fun a => cnSockNative (a.1, a.2.2.1, a.2.1, a.2.2.2)) := refutedBy cnSockNative_iff (me1, .obj 2, .obj 3, .int 0, .none) (slW [] [("repr", [.ok (st "S"), .ok (st "F")])])
theorem cnNative_wrong1 : ¬Law CnNative (fun a => return .none) := refutedBy cnNative_iff (me1, .obj 2, .obj 3, .int 0, .none) w0
theorem cnNative_wrong2 : ¬Law CnNative (fun a => fail (rtX (cs "sendfile syscall is not supported"))) := refutedBy cnNative_iff (me1, .obj 2, .obj 3, .int 0, .none) w0
theorem cnNative_wrong3 : ¬Law CnNative (fun a => cnSockNative a) := refutedBy cnNative_iff (me1, .obj 2, .obj 3, .int 0, .none) w0
def zcCkW (m : A := .ok (st "rb")) (t : A := int 1) (i : List A := [yes, yes]) : World := mW [] [("mode", m), ("type", t)] [("isinstance", i)]
theorem cnCheck_wrong1 : ¬Law CnCheck (fun a => passL "ValueError" (cnCheck a)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int 5, .int 9) (zcCkW (.ok (st "r")))
theorem cnCheck_wrong2 : ¬Law CnCheck (fun a => passL "ValueError" (cnCheck a)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int 5, .int 9) (zcCkW (.ok (st "rb")) (int 2))
/-- A count of 0 is taken. -/
theorem cnCheck_wrong3 : ¬Law CnCheck (fun a => passL "ValueError" (cnCheck a)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int 5, .int 0) zcCkW
theorem cnCheck_wrong4 : ¬Law CnCheck (fun a => passL "ValueError" (cnCheck a)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int (-1), .int 9) zcCkW
theorem cnCheck_wrong5 : ¬Law CnCheck (fun a => passL "TypeError" (cnCheck a)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int 5, .int 9) (zcCkW (.ok (st "rb")) (int 1) [no])
theorem cnCheck_wrong6 : ¬Law CnCheck (fun a => cnCheck (a.1, a.2.1, a.2.2.1, .int 1, a.2.2.2.2)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int (-1), .int 9) zcCkW
theorem cnCheck_wrong7 : ¬Law CnCheck (fun a => cnCheck (a.1, a.2.1, a.2.2.1, a.2.2.2.1, .none)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int 5, .int 9) zcCkW
/-- A file without a mode is refused. -/
theorem cnCheck_wrong8 : ¬Law CnCheck (fun a => seeA "mode" (.ok (st "r")) (cnCheck a)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int 5, .int 9) (zcCkW (err "AttributeError"))
theorem cnCheck_wrong9 : ¬Law CnCheck (fun a => hear "isinstance" yes (cnCheck a)) := refutedBy cnCheck_iff (me1, .obj 2, .obj 3, .int 5, .int 9) (zcCkW (.ok (st "rb")) (int 1) [yes, no])
def zcMode (n : String) : A := .ok (cls ("constants._SendfileMode." ++ n))
def zcSdW (m : A := zcMode "TRY_NATIVE") (r : List A := [o 5]) (c : A := no) : World := mW [("is_closing", [c]), ("_sendfile_native", [o 6]), ("_sendfile_fallback", [o 7])] [("_sendfile_compatible", m)] [("await", r), ("repr", [.ok (st "T")])]
theorem cnSend_wrong1 : ¬Law CnSend (fun a => cnSend { a with offset := none }) := refutedBy cnSend_iff zcSnd zcSdW
theorem cnSend_wrong2 : ¬Law CnSend (fun a => cnSend { a with count := none }) := refutedBy cnSend_iff zcSnd zcSdW
theorem cnSend_wrong3 : ¬Law CnSend (fun a => cnSend { a with fallback := some (dflt a.fallback (.bool false)) }) := refutedBy cnSend_iff zcSnd (zcSdW (zcMode "FALLBACK"))
theorem cnSend_wrong4 : ¬Law CnSend (fun a => hear "is_closing" no (cnSend a)) := refutedBy cnSend_iff zcSnd (zcSdW (zcMode "TRY_NATIVE") [o 5] yes)
theorem cnSend_wrong5 : ¬Law CnSend (fun a => seeA "_sendfile_compatible" (zcMode "FALLBACK") (cnSend a)) := refutedBy cnSend_iff zcSnd zcSdW
theorem cnSend_wrong6 : ¬Law CnSend (fun a => seeA "_sendfile_compatible" (zcMode "TRY_NATIVE") (cnSend a)) := refutedBy cnSend_iff zcSnd (zcSdW (zcMode "FALLBACK"))
/-- A transport that says nothing gets the file nevertheless. -/
theorem cnSend_wrong7 : ¬Law CnSend (fun a => seeA "_sendfile_compatible" (zcMode "FALLBACK") (cnSend a)) := refutedBy cnSend_iff zcSnd (zcSdW (err "AttributeError"))
theorem cnSend_wrong8 : ¬Law CnSend (fun a => passL "RuntimeError" (cnSend a)) := refutedBy cnSend_iff zcSnd (zcSdW (zcMode "UNSUPPORTED"))
theorem cnSend_wrong9 : ¬Law CnSend (fun a => passL "RuntimeError" (cnSend a)) := refutedBy cnSend_iff ({ zcSnd with fallback := some (.bool false) }) (zcSdW (zcMode "TRY_NATIVE") [zcNo])
theorem cnSend_wrong10 : ¬Law CnSend (fun a => passL "OSError" (cnSend a)) := refutedBy cnSend_iff zcSnd (zcSdW (zcMode "TRY_NATIVE") [ose])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
