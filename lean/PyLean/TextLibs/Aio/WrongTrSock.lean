import PyLean.TextLibs.Aio.TrSock
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/trsock.py: wrong functions that the laws of Aio/TrSock.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def tsV (t : String) : A := .ok (V.list [st t, .int 80])
def tsW (n : A := .ok (.int 5)) (a : A := tsV "l") (b : A := tsV "r") (e : A := ok) : World := mW [("fileno", [n]), ("getsockname", [a]), ("getpeername", [b]), ("shutdown", [e]), ("setsockopt", [e]), ("getsockopt", [e]), ("dup", [e])] [("family", .ok (.int 2)), ("type", .ok (.int 1)), ("proto", .ok (.int 6)), ("_sock", o 5)] []
theorem tsInit_wrong1 : ¬Law TsInit (fun a => ns "_sock" (tsInit a)) := refutedBy tsInit_iff (me1, V.obj 5) tsW
theorem tsInit_wrong2 : ¬Law TsInit (fun a => setTo "_sock" .none (tsInit a)) := refutedBy tsInit_iff (me1, V.obj 5) tsW
theorem tsInit_wrong3 : ¬Law TsInit (fun a => andV (.obj 5) (tsInit a)) := refutedBy tsInit_iff (me1, V.obj 5) tsW
theorem tsShut_wrong1 : ¬Law TsShut (fun a => sk "shutdown" (tsShut a)) := refutedBy tsShut_iff (me1, V.int 1) tsW
/-- Both ends are shut down. -/
theorem tsShut_wrong2 : ¬Law TsShut (fun a => argM "shutdown" (fun _ => [.int 2]) (tsShut a)) := refutedBy tsShut_iff (me1, V.int 1) tsW
theorem tsShut_wrong3 : ¬Law TsShut (fun a => passL "OSError" (tsShut a)) := refutedBy tsShut_iff (me1, V.int 1) (tsW (.ok (.int 5)) (tsV "l") (tsV "r") ose)
/-- The answer is given. -/
theorem tsShut_wrong4 : ¬Law TsShut (fun a => do let k ← rd a.1 "_sock"; me k "shutdown" [a.2] [] >>= fun r => return r) := refutedBy tsShut_iff (me1, V.int 1) (tsW (.ok (.int 5)) (tsV "l") (tsV "r") (o 6))
def tsO : SockOpt := ⟨me1, [.int 1, .int 2], [(cs "buflen", .int 4)]⟩
theorem tsGetOpt_wrong1 : ¬Law TsGetOpt (fun a => nk "getsockopt" (tsGetOpt a)) := refutedBy tsGetOpt_iff tsO tsW
theorem tsGetOpt_wrong2 : ¬Law TsGetOpt (fun a => argM "getsockopt" (fun l => l.take 1) (tsGetOpt a)) := refutedBy tsGetOpt_iff tsO tsW
/-- The answer is dropped. -/
theorem tsGetOpt_wrong3 : ¬Law TsGetOpt (fun a => andV .none (tsGetOpt a)) := refutedBy tsGetOpt_iff tsO (tsW (.ok (.int 5)) (tsV "l") (tsV "r") (o 6))
theorem tsGetOpt_wrong4 : ¬Law TsGetOpt (fun a => passL "OSError" (tsGetOpt a)) := refutedBy tsGetOpt_iff tsO (tsW (.ok (.int 5)) (tsV "l") (tsV "r") ose)
theorem tsSetOpt_wrong1 : ¬Law TsSetOpt (fun a => nk "setsockopt" (tsSetOpt a)) := refutedBy tsSetOpt_iff tsO tsW
theorem tsSetOpt_wrong2 : ¬Law TsSetOpt (fun a => argM "setsockopt" (fun l => l.take 1) (tsSetOpt a)) := refutedBy tsSetOpt_iff tsO tsW
theorem tsSetOpt_wrong3 : ¬Law TsSetOpt (fun a => passL "OSError" (tsSetOpt a)) := refutedBy tsSetOpt_iff tsO (tsW (.ok (.int 5)) (tsV "l") (tsV "r") ose)
theorem tsSetOpt_wrong4 : ¬Law TsSetOpt (fun a => do let k ← rd a.self "_sock"; me k "setsockopt" a.args a.kw >>= fun r => return r) := refutedBy tsSetOpt_iff tsO (tsW (.ok (.int 5)) (tsV "l") (tsV "r") (o 6))
theorem tsState_wrong1 : ¬Law TsState (fun a => passL "TypeError" (tsState a)) := refutedBy tsState_iff me1 tsW
/-- The text of object.__reduce_ex__() -/
theorem tsState_wrong2 : ¬Law TsState (fun a => fail (typeX (cs "cannot pickle 'TransportSocket' object"))) := refutedBy tsState_iff me1 tsW
/-- The socket is looked at. -/
theorem tsState_wrong3 : ¬Law TsState (fun a => do let _ ← rd a "_sock"; (tsState a)) := refutedBy tsState_iff me1 tsW
/-- A socket that blocks -/
theorem tsGetTime_wrong1 : ¬Law TsGetTime (fun a => return .none) := refutedBy tsGetTime_iff me1 tsW
/-- Another value that is equal to it -/
theorem tsGetTime_wrong2 : ¬Law TsGetTime (fun a => return .bool false) := refutedBy tsGetTime_iff me1 tsW
/-- The socket is asked. -/
theorem tsGetTime_wrong3 : ¬Law TsGetTime (fun a => do let k ← rd a "_sock"; me k "gettimeout" [] [] >>= fun r => return r) := refutedBy tsGetTime_iff me1 tsW
theorem tsSetTime_wrong1 : ¬Law TsSetTime (fun a => passL "ValueError" (tsSetTime a)) := refutedBy tsSetTime_iff (me1, V.int 1) tsW
/-- False is no 0. -/
theorem tsSetTime_wrong2 : ¬Law TsSetTime (fun a => do if a.2 = .int 0 then return .none else fail (valueE "settimeout(): only 0 timeout is allowed on transport sockets")) := refutedBy tsSetTime_iff (me1, V.bool false) tsW
/-- None is taken. -/
theorem tsSetTime_wrong3 : ¬Law TsSetTime (fun a => do if a.2 = .none then return .none else (tsSetTime a)) := refutedBy tsSetTime_iff (me1, V.none) tsW
/-- The other text -/
theorem tsSetTime_wrong4 : ¬Law TsSetTime (fun a => tsBlock a) := refutedBy tsSetTime_iff (me1, V.int 1) tsW
/-- The socket is told. -/
theorem tsSetTime_wrong5 : ¬Law TsSetTime (fun a => do let _ ← (tsSetTime a); let k ← rd a.1 "_sock"; me k "settimeout" [a.2] [] >>= fun r => return r) := refutedBy tsSetTime_iff (me1, V.int 0) tsW
theorem tsBlock_wrong1 : ¬Law TsBlock (fun a => passL "ValueError" (tsBlock a)) := refutedBy tsBlock_iff (me1, V.int 1) tsW
/-- 0 is no False. -/
theorem tsBlock_wrong2 : ¬Law TsBlock (fun a => do if a.2 = .bool false then return .none else fail (valueE "setblocking(): transport sockets cannot be blocking")) := refutedBy tsBlock_iff (me1, V.int 0) tsW
theorem tsBlock_wrong3 : ¬Law TsBlock (fun a => tsSetTime a) := refutedBy tsBlock_iff (me1, V.int 1) tsW
theorem tsBlock_wrong4 : ¬Law TsBlock (fun a => do let _ ← (tsBlock a); let k ← rd a.1 "_sock"; me k "setblocking" [a.2] [] >>= fun r => return r) := refutedBy tsBlock_iff (me1, V.int 0) tsW
theorem tsRepr_wrong1 : ¬Law TsRepr (fun a => andV (st "<asyncio.TransportSocket fd=5>") (tsRepr a)) := refutedBy tsRepr_iff me1 tsW
/-- The type is shown twice. -/
theorem tsRepr_wrong2 : ¬Law TsRepr (fun a => asA "family" "type" (tsRepr a)) := refutedBy tsRepr_iff me1 tsW
/-- The own address is shown twice. -/
theorem tsRepr_wrong3 : ¬Law TsRepr (fun a => asA "getpeername" "getsockname" (tsRepr a)) := refutedBy tsRepr_iff me1 tsW
theorem tsRepr_wrong4 : ¬Law TsRepr (fun a => sk "getsockname" (tsRepr a)) := refutedBy tsRepr_iff me1 tsW
/-- Any error of an address is dropped. -/
theorem tsRepr_wrong5 : ¬Law TsRepr (fun a => passL "RuntimeError" (tsRepr a)) := refutedBy tsRepr_iff me1 (tsW (.ok (.int 5)) (oops "RuntimeError"))
/-- No own address -/
theorem tsRepr_wrong6 : ¬Law TsRepr (fun a => hear "getsockname" ok (tsRepr a)) := refutedBy tsRepr_iff me1 (tsW (.ok (.int 5)) (.ok (st "l")))
/-- A closed socket is shown as an open one. -/
theorem tsRepr_wrong7 : ¬Law TsRepr (fun a => hear "fileno" (.ok (.int 5)) (tsRepr a)) := refutedBy tsRepr_iff me1 (tsW (.ok (.int (-1))))
/-- An OSError of fileno() is dropped. -/
theorem tsRepr_wrong8 : ¬Law TsRepr (fun a => do match ← tryL (tsRepr a) ["OSError"] with | .inl _ => return st "<asyncio.TransportSocket>" | .inr v => return v) := refutedBy tsRepr_iff me1 (tsW ose)
/-- Without an own address repr() fails. -/
theorem tsRepr_wrong9 : ¬Law TsRepr (fun a => do match ← tryL (me a "getsockname" [] []) ["OSError"] with | .inl e => fail e | .inr _ => (tsRepr a)) := refutedBy tsRepr_iff me1 (tsW (.ok (.int 5)) ose)
/-! ### What is asked of the socket: of another name, with the answer dropped, with an OSError dropped, and of self in its place -/
def rdA (v : Nat → A) : World := mW [("fileno", [v 20]), ("dup", [v 21]), ("get_inheritable", [v 22]), ("getpeername", [v 23]), ("getsockname", [v 24]), ("getsockbyname", [v 25])] (["family", "type", "proto"].mapIdx (fun i n => (n, v (30 + i))) ++ [("_sock", o 5)]) []
def rdW : World := rdA o
def rdE : World := rdA fun _ => ose
theorem tsRead_wrong1 : ¬Law (TsRead "family") (fun a => tsRead "type" a) := refutedBy tsRead_iff me1 rdW
theorem tsRead_wrong2 : ¬Law (TsRead "family") (fun a => andV .none (tsRead "family" a)) := refutedBy tsRead_iff me1 rdW
theorem tsRead_wrong3 : ¬Law (TsRead "family") (fun a => passL "OSError" (tsRead "family" a)) := refutedBy tsRead_iff me1 rdE
theorem tsRead_wrong4 : ¬Law (TsRead "family") (fun a => rd a "family" >>= fun r => return r) := refutedBy tsRead_iff me1 rdW
theorem tsRead_wrong5 : ¬Law (TsRead "type") (fun a => tsRead "proto" a) := refutedBy tsRead_iff me1 rdW
theorem tsRead_wrong6 : ¬Law (TsRead "type") (fun a => andV .none (tsRead "type" a)) := refutedBy tsRead_iff me1 rdW
theorem tsRead_wrong7 : ¬Law (TsRead "type") (fun a => passL "OSError" (tsRead "type" a)) := refutedBy tsRead_iff me1 rdE
theorem tsRead_wrong8 : ¬Law (TsRead "type") (fun a => rd a "type" >>= fun r => return r) := refutedBy tsRead_iff me1 rdW
theorem tsRead_wrong9 : ¬Law (TsRead "proto") (fun a => tsRead "family" a) := refutedBy tsRead_iff me1 rdW
theorem tsRead_wrong10 : ¬Law (TsRead "proto") (fun a => andV .none (tsRead "proto" a)) := refutedBy tsRead_iff me1 rdW
theorem tsRead_wrong11 : ¬Law (TsRead "proto") (fun a => passL "OSError" (tsRead "proto" a)) := refutedBy tsRead_iff me1 rdE
theorem tsRead_wrong12 : ¬Law (TsRead "proto") (fun a => rd a "proto" >>= fun r => return r) := refutedBy tsRead_iff me1 rdW
theorem tsAsk_wrong1 : ¬Law (TsAsk "fileno") (fun a => tsAsk "dup" a) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong2 : ¬Law (TsAsk "fileno") (fun a => andV .none (tsAsk "fileno" a)) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong3 : ¬Law (TsAsk "fileno") (fun a => passL "OSError" (tsAsk "fileno" a)) := refutedBy tsAsk_iff me1 rdE
theorem tsAsk_wrong4 : ¬Law (TsAsk "fileno") (fun a => me a "fileno" [] [] >>= fun r => return r) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong5 : ¬Law (TsAsk "dup") (fun a => tsAsk "get_inheritable" a) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong6 : ¬Law (TsAsk "dup") (fun a => andV .none (tsAsk "dup" a)) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong7 : ¬Law (TsAsk "dup") (fun a => passL "OSError" (tsAsk "dup" a)) := refutedBy tsAsk_iff me1 rdE
theorem tsAsk_wrong8 : ¬Law (TsAsk "dup") (fun a => me a "dup" [] [] >>= fun r => return r) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong9 : ¬Law (TsAsk "get_inheritable") (fun a => tsAsk "getpeername" a) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong10 : ¬Law (TsAsk "get_inheritable") (fun a => andV .none (tsAsk "get_inheritable" a)) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong11 : ¬Law (TsAsk "get_inheritable") (fun a => passL "OSError" (tsAsk "get_inheritable" a)) := refutedBy tsAsk_iff me1 rdE
theorem tsAsk_wrong12 : ¬Law (TsAsk "get_inheritable") (fun a => me a "get_inheritable" [] [] >>= fun r => return r) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong13 : ¬Law (TsAsk "getpeername") (fun a => tsAsk "getsockname" a) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong14 : ¬Law (TsAsk "getpeername") (fun a => andV .none (tsAsk "getpeername" a)) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong15 : ¬Law (TsAsk "getpeername") (fun a => passL "OSError" (tsAsk "getpeername" a)) := refutedBy tsAsk_iff me1 rdE
theorem tsAsk_wrong16 : ¬Law (TsAsk "getpeername") (fun a => me a "getpeername" [] [] >>= fun r => return r) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong17 : ¬Law (TsAsk "getsockname") (fun a => tsAsk "getsockbyname" a) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong18 : ¬Law (TsAsk "getsockname") (fun a => andV .none (tsAsk "getsockname" a)) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong19 : ¬Law (TsAsk "getsockname") (fun a => passL "OSError" (tsAsk "getsockname" a)) := refutedBy tsAsk_iff me1 rdE
theorem tsAsk_wrong20 : ¬Law (TsAsk "getsockname") (fun a => me a "getsockname" [] [] >>= fun r => return r) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong21 : ¬Law (TsAsk "getsockbyname") (fun a => tsAsk "fileno" a) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong22 : ¬Law (TsAsk "getsockbyname") (fun a => andV .none (tsAsk "getsockbyname" a)) := refutedBy tsAsk_iff me1 rdW
theorem tsAsk_wrong23 : ¬Law (TsAsk "getsockbyname") (fun a => passL "OSError" (tsAsk "getsockbyname" a)) := refutedBy tsAsk_iff me1 rdE
theorem tsAsk_wrong24 : ¬Law (TsAsk "getsockbyname") (fun a => me a "getsockbyname" [] [] >>= fun r => return r) := refutedBy tsAsk_iff me1 rdW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
