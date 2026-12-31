import PyLean.TextLibs.Aio.BeDial
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/base_events.py: wrong functions that the laws of Aio/BeDial.lean refuse: _connect_sock(), the functions for staggered_race() and create_connection() -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### _connect_sock() -/
def zvAddr (f : Int := 2) (h : String := "h") : V := V.list [.int f, .int 1, .int 6, st "", V.list [st h, .int 80]]
def zvCoW (c : A := ok) (b : A := ok) (l : A := ok) (k : A := o 3) : World := mW [("append", [ok]), ("setblocking", [ok]), ("bind", [b]), ("sock_connect", [o 4]), ("close", [l])] [] [("socket.socket", [k]), ("await", [c]), ("errno", [.ok (.int 98)]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "bind")))])]
def zvCo : DialBy := ⟨me1, .obj 9, zvAddr, none⟩
/-- With two local addresses, the first of another family -/
def zvLo : DialBy := { zvCo with locals := some (V.list [zvAddr 10, zvAddr 2 "l"]) }
/-- No local address is an empty list of them. -/
theorem cdConnect_wrong1 : ¬Law CdConnect (fun a => cdConnect { a with locals := some (dflt a.locals V.nil) }) := refutedBy cdConnect_iff zvCo zvCoW
theorem cdConnect_wrong2 : ¬Law CdConnect (fun a => sk "setblocking" (cdConnect a)) := refutedBy cdConnect_iff zvCo zvCoW
theorem cdConnect_wrong3 : ¬Law CdConnect (fun a => sk "append" (cdConnect a)) := refutedBy cdConnect_iff zvCo zvCoW
theorem cdConnect_wrong4 : ¬Law CdConnect (fun a => nk "socket.socket" (cdConnect a)) := refutedBy cdConnect_iff zvCo zvCoW
theorem cdConnect_wrong5 : ¬Law CdConnect (fun a => sk "close" (cdConnect a)) := refutedBy cdConnect_iff zvCo (zvCoW ose)
/-- A socket is left open when the task is cancelled. -/
theorem cdConnect_wrong6 : ¬Law CdConnect (fun a => sk "close" (cdConnect a)) := refutedBy cdConnect_iff zvCo (zvCoW (oops "CancelledError"))
theorem cdConnect_wrong7 : ¬Law CdConnect (fun a => passL "OSError" (cdConnect a)) := refutedBy cdConnect_iff zvCo (zvCoW ose)
/-- The local address is not used. -/
theorem cdConnect_wrong8 : ¬Law CdConnect (fun a => cdConnect { a with locals := none }) := refutedBy cdConnect_iff zvLo zvCoW
theorem cdConnect_wrong9 : ¬Law CdConnect (fun a => sk "bind" (cdConnect a)) := refutedBy cdConnect_iff zvLo zvCoW
/-- Where no local address can be bound, the socket is connected without one. -/
theorem cdConnect_wrong10 : ¬Law CdConnect (fun a => passL "OSError" (cdConnect a)) := refutedBy cdConnect_iff zvLo (zvCoW ok ose)
/-- The error of close() takes the place of that of the connection. -/
theorem cdConnect_wrong11 : ¬Law CdConnect (fun a => do match ← tryL (cdConnect a) ["OSError"] with | .inl _ => fail (builtinX "OSError" [] (cs "close")) | .inr v => return v) := refutedBy cdConnect_iff zvCo (zvCoW ose ok (oops "OSError" [] "close"))
/-- What went wrong is not kept for the caller. -/
theorem cdConnect_wrong12 : ¬Law CdConnect (fun a => do match ← tryL (cdConnect a) ["OSError"] with | .inl e => let _ ← lift (putCell "my_exceptions" []); fail e | .inr v => return v) := no_lawG cdConnect_iff ["my_exceptions"] 40 zvCo (zvCoW ose) s0 (by decide +kernel)
/-- The error of bind() is not kept. -/
theorem cdConnect_wrong13 : ¬Law CdConnect (fun a => do let r ← cdConnect a; let _ ← lift (putCell "my_exceptions" []); return r) := no_lawG cdConnect_iff ["my_exceptions"] 40 { zvCo with locals := some (V.list [zvAddr 2 "l", zvAddr 2 "m"]) } ⟨fun c s => if target c = cs "bind" ∧ (s.log.filter fun d => decide (target d = cs "bind")).length = 0 then (ose, s.attrs) else zvCoW.run c s, fun _ _ => ([], none)⟩ s0 (by decide +kernel)

/-! ### The function for one address that staggered_race() calls -/
def zvOnS : S := have_ [("exceptions", cell0)]
def zvOnW : World := mW [("_connect_sock", [o 4])]
/-- The address of the last turn, the known trap of a lambda in a loop -/
theorem cdOneOf_wrong1 : ¬Law CdOneOf (fun a => cdOneOf (a.1, zvAddr 10 "last", a.2.2)) := no_lawG cdOneOf_iff [] 40 (me1, zvAddr, V.list [zvAddr]) zvOnW zvOnS (by decide +kernel)
theorem cdOneOf_wrong2 : ¬Law CdOneOf (fun a => cdOneOf (a.1, a.2.1, .none)) := no_lawG cdOneOf_iff [] 40 (me1, zvAddr, V.list [zvAddr]) zvOnW zvOnS (by decide +kernel)
theorem cdOneOf_wrong3 : ¬Law CdOneOf (fun a => andV .none (cdOneOf a)) := no_lawG cdOneOf_iff [] 40 (me1, zvAddr, V.list [zvAddr]) zvOnW zvOnS (by decide +kernel)
/-- The connection has a list of its own for its exceptions. -/
theorem cdOneOf_wrong4 : ¬Law CdOneOf (fun a => argM "_connect_sock" (fun l => .nil :: l.drop 1) (cdOneOf a)) := no_lawG cdOneOf_iff [] 40 (me1, zvAddr, V.list [zvAddr]) zvOnW zvOnS (by decide +kernel)

/-! ### create_connection() -/
def zvPair : A := .ok (V.list [.obj 8, .obj 9])
def zvTwo : A := .ok (V.list [zvAddr, zvAddr 10 "h6"])
def zvOpW (r : List A := [zvTwo, o 5, zvPair]) (d : A := no) : World := mW [("_ensure_resolved", [o 4]), ("_connect_sock", [o 4]), ("_create_connection_transport", [o 4]), ("get_extra_info", [o 6])] [("_debug", d), ("type", .ok (.int 1))] [("await", r), ("_interleave_addrinfos", [zvTwo]), ("staggered.staggered_race", [o 4]), ("_check_ssl_socket", [ok]), ("logger.debug", [ok]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]
/-- Both addresses fail, and the calls of _connect_sock() leave l in the list exceptions. -/
def zvBadW (l : List V := []) : World := ⟨fun c s => let r := (zvOpW [zvTwo, ose, ose, zvPair]).run c s; if c.fn = cs "await" then (r.1, (S.put ⟨r.2, []⟩ [(cs "exceptions", .dict (V.list [.int 0, .int 1, V.list l]))]).attrs) else r, fun _ _ => ([], none)⟩
def zvEx (t : String) : V := excObj (builtinX "OSError" [] (cs t))
def zvOp : OpenBy := ⟨me1, .obj 7, some (st "h"), some (.int 80), none, none, none, none, none, none, none, none, none, none, none, none⟩
def zvTls : OpenBy := { zvOp with ssl := some (.bool true), hand := some (.int 5), shut := some (.int 6) }
def zvGiven : OpenBy := { zvOp with host := none, port := none, sock := some (.obj 3) }
theorem cdOpen_wrong1 : ¬Law CdOpen (fun a => cdOpen { a with port := none }) := refutedBy cdOpen_iff zvOp zvOpW
/-- Only IPv4 by default -/
theorem cdOpen_wrong2 : ¬Law CdOpen (fun a => cdOpen { a with family := some (dflt a.family (.int 2)) }) := refutedBy cdOpen_iff zvOp zvOpW
theorem cdOpen_wrong3 : ¬Law CdOpen (fun a => cdOpen { a with proto := some (dflt a.proto (.int 6)) }) := refutedBy cdOpen_iff zvOp zvOpW
theorem cdOpen_wrong4 : ¬Law CdOpen (fun a => cdOpen { a with flags := some (dflt a.flags (.int 1)) }) := refutedBy cdOpen_iff zvOp zvOpW
theorem cdOpen_wrong5 : ¬Law CdOpen (fun a => cdOpen { a with factory := .none }) := refutedBy cdOpen_iff zvOp zvOpW
theorem cdOpen_wrong6 : ¬Law CdOpen (fun a => cdOpen { a with ssl := none }) := refutedBy cdOpen_iff zvTls zvOpW
theorem cdOpen_wrong7 : ¬Law CdOpen (fun a => cdOpen { a with hand := none }) := refutedBy cdOpen_iff zvTls zvOpW
theorem cdOpen_wrong8 : ¬Law CdOpen (fun a => cdOpen { a with shut := none }) := refutedBy cdOpen_iff zvTls zvOpW
/-- The name of the server is not checked by default. -/
theorem cdOpen_wrong9 : ¬Law CdOpen (fun a => cdOpen { a with name := some (dflt a.name (st "")) }) := refutedBy cdOpen_iff zvTls zvOpW
theorem cdOpen_wrong10 : ¬Law CdOpen (fun a => passL "ValueError" (cdOpen a)) := refutedBy cdOpen_iff ({ zvTls with host := some (st "") }) zvOpW
/-- server_hostname without ssl is dropped in silence. -/
theorem cdOpen_wrong11 : ¬Law CdOpen (fun a => cdOpen { a with name := none }) := refutedBy cdOpen_iff ({ zvOp with name := some (st "n") }) zvOpW
theorem cdOpen_wrong12 : ¬Law CdOpen (fun a => cdOpen { a with hand := none }) := refutedBy cdOpen_iff ({ zvOp with hand := some (.int 5) }) zvOpW
theorem cdOpen_wrong13 : ¬Law CdOpen (fun a => sk "_check_ssl_socket" (cdOpen a)) := refutedBy cdOpen_iff zvGiven (zvOpW [zvPair])
/-- A socket is dropped in silence when there is a host, too. -/
theorem cdOpen_wrong14 : ¬Law CdOpen (fun a => cdOpen { a with sock := none }) := refutedBy cdOpen_iff ({ zvOp with sock := some (.obj 3) }) zvOpW
theorem cdOpen_wrong15 : ¬Law CdOpen (fun a => passL "ValueError" (cdOpen a)) := refutedBy cdOpen_iff ({ zvGiven with sock := none }) zvOpW
theorem cdOpen_wrong16 : ¬Law CdOpen (fun a => cdOpen { a with local_ := none }) := refutedBy cdOpen_iff ({ zvOp with local_ := some (V.list [st "l", .int 0]) }) (zvOpW [zvTwo, zvTwo, o 5, zvPair])
theorem cdOpen_wrong17 : ¬Law CdOpen (fun a => passL "OSError" (cdOpen a)) := refutedBy cdOpen_iff zvOp (zvOpW [.ok .nil])
/-- A delay of 0 is taken for none. -/
theorem cdOpen_wrong18 : ¬Law CdOpen (fun a => cdOpen { a with delay := none }) := refutedBy cdOpen_iff ({ zvOp with delay := some (.int 0) }) (zvOpW [zvTwo, .ok (V.list [.obj 5, .int 0, .nil]), zvPair])
/-- With happy eyeballs the families are not mixed. -/
theorem cdOpen_wrong19 : ¬Law CdOpen (fun a => cdOpen { a with interleave := some (dflt a.interleave (.int 0)) }) := refutedBy cdOpen_iff ({ zvOp with delay := some (.int 1) }) (zvOpW [zvTwo, .ok (V.list [.obj 5, .int 0, .nil]), zvPair])
theorem cdOpen_wrong20 : ¬Law CdOpen (fun a => passL "TimeoutError" (cdOpen a)) := refutedBy cdOpen_iff zvOp zvBadW
theorem cdOpen_wrong21 : ¬Law CdOpen (fun a => cdOpen { a with all := none }) := refutedBy cdOpen_iff ({ zvOp with all := some (.bool true) }) (zvBadW [V.list [zvEx "a"], V.list [zvEx "b"]])
/-- Only the first of two different errors is told. -/
theorem cdOpen_wrong22 : ¬Law CdOpen (fun a => do match ← tryL (cdOpen a) ["OSError"] with | .inl _ => fail (builtinX "OSError" [] (cs "a")) | .inr v => return v) := refutedBy cdOpen_iff zvOp (zvBadW [V.list [zvEx "a"], V.list [zvEx "b"]])
/-- Two errors with one text are told as two. -/
theorem cdOpen_wrong23 : ¬Law CdOpen (fun a => do match ← tryL (cdOpen a) ["OSError"] with | .inl _ => fail (builtinX "OSError" [] (cs "Multiple exceptions: a, a")) | .inr v => return v) := refutedBy cdOpen_iff zvOp (zvBadW [V.list [zvEx "a"], V.list [zvEx "a"]])
theorem cdOpen_wrong24 : ¬Law CdOpen (fun a => sk "logger.debug" (cdOpen a)) := refutedBy cdOpen_iff zvOp (zvOpW [zvTwo, o 5, zvPair] yes)
theorem cdOpen_wrong25 : ¬Law CdOpen (fun a => do let x ← (cdOpen a); return V.list ((x.members.getD []).reverse)) := refutedBy cdOpen_iff zvOp zvOpW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
