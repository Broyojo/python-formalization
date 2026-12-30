import PyLean.TextLibs.Sk.WrongFiles
import PyLean.TextLibs.Sk.Send

/-! Lib/socket.py: the laws of Sk/Net.lean and Sk/Send.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def P1 : Plat := fun n => if n = cs "SOL_SOCKET" ∨ n = cs "SCM_RIGHTS" ∨ n = cs "AF_UNIX" then some 1 else P0 n
/-- The answer to each call of the method n is v. -/
def heard (n : String) (v : A) (m : M V) : M V := faked (fun c => decide (target c = cs n)) v m

/-! ### recv_fds -/
def RecvFdsL (p : Plat × (V × V × V) × Option V → M V) : Prop := Obeys RecvFdsAt p
/-- The rest of an item is not cut off. -/
theorem recvFds_wrong1 : ¬RecvFdsL (fun a => giving "frombytes" (fun _ => [bytesV (cs "abcdefg")]) (recvFds a)) := wr recvFds_iff (P1, (me1, .int 100, .int 2), some (.int 64)) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [V.list [.int 1, .int 1, bytesV (cs "abcdefg")]], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)
/-- Each kind of message is taken for descriptors. -/
theorem recvFds_wrong2 : ¬RecvFdsL (fun a => recvFds (fun n => if n = cs "SCM_RIGHTS" then some 2 else a.1 n, a.2)) := wr recvFds_iff (P1, (me1, .int 100, .int 2), some (.int 64)) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [V.list [.int 1, .int 2, bytesV (cs "abcdefg")]], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)
/-- flags is handed on, as the documentation says. -/
theorem recvFds_wrong3 : ¬RecvFdsL (fun a => giving "recvmsg" (fun l => l ++ [dflt a.2.2 (.int 0)]) (recvFds a)) := wr recvFds_iff (P1, (me1, .int 100, .int 2), some (.int 64)) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [V.list [.int 1, .int 1, bytesV (cs "abcdefg")]], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)
/-- The number of descriptors is taken for a number of bytes. -/
theorem recvFds_wrong4 : ¬RecvFdsL (fun a => reArg "_socket.CMSG_LEN" (fun _ => [a.2.1.2.2]) (recvFds a)) := wr recvFds_iff (P1, (me1, .int 100, .int 2), some (.int 64)) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [V.list [.int 1, .int 1, bytesV (cs "abcdefg")]], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)
/-- The flags given are those of the call. -/
theorem recvFds_wrong5 : ¬RecvFdsL (fun a => onAnswer (fun v => match v with | .cons m (.cons l (.cons _ r)) => .cons m (.cons l (.cons (dflt a.2.2 (.int 0)) r)) | v => v) (recvFds a)) := wr recvFds_iff (P1, (me1, .int 100, .int 2), some (.int 64)) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [V.list [.int 1, .int 1, bytesV (cs "abcdefg")]], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)
/-- The array itself and no list -/
theorem recvFds_wrong6 : ¬RecvFdsL (fun a => onAnswer (fun v => match v with | .cons m (.cons _ r) => .cons m (.cons (.obj 5) r) | v => v) (recvFds a)) := wr recvFds_iff (P1, (me1, .int 100, .int 2), some (.int 64)) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [V.list [.int 1, .int 1, bytesV (cs "abcdefg")]], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)
/-- `int(maxfds) * fds.itemsize`: 1.5 is 1, and '2' is 2. -/
def asInt (v : V) (a : Plat × (V × V × V) × Option V) : M V := if a.2.1.2.2 = v then recvFds (a.1, (a.2.1.1, a.2.1.2.1, .int 2), a.2.2) else recvFds a
theorem recvFds_wrong7 : ¬RecvFdsL (asInt (fltV (.ofInt 2))) ∧ ¬RecvFdsL (asInt (st "2")) ∧ ¬RecvFdsL (asInt (bytesV (cs "2"))) := ⟨wr recvFds_iff (P1, (me1, .int 100, fltV (.ofInt 2)), none) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel), wr recvFds_iff (P1, (me1, .int 100, st "2"), none) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel), wr recvFds_iff (P1, (me1, .int 100, bytesV (cs "2")), none) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)⟩
/-- A list is not repeated, a dict is None for `*`, and a text is refused before CMSG_LEN() sees it. -/
theorem recvFds_wrong8 : ¬RecvFdsL (fun a => reArg "_socket.CMSG_LEN" (fun _ => [a.2.1.2.2]) (recvFds a)) := wr recvFds_iff (P1, (me1, .int 100, listV [.int 1]), none) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)
theorem recvFds_wrong9 : ¬RecvFdsL (fun a => passes "TypeError" (recvFds a)) := wr recvFds_iff (P1, (me1, .int 100, .dict .nil), none) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)
theorem recvFds_wrong10 : ¬RecvFdsL (fun a => if kdOf a.2.1.2.2 matches .str _ then raise (typeX (cs "maxfds")) else recvFds a) := wr recvFds_iff (P1, (me1, .int 100, st "ab"), none) (slW [("itemsize", int 4)] [("import", [o 6]), ("array", [o 5]), ("_socket.CMSG_LEN", [int 24]), ("recvmsg", [tuple [st "m", listV [], .int 8, .obj 9]]), ("iter", [.ok (V.list [.int 3])])]) (by decide +kernel)

/-! ### _fallback_socketpair -/
def FallbackL (p : Plat × Bool × PairArgs → M V) : Prop := Obeys FallbackAt p
/-- A peer that is another one passes. -/
theorem fallback_wrong1 : ¬FallbackL (fun a => fallback (a.1, true, a.2.2)) := wr fallback_iff (P0, false, {}) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 2], tuple [st "h", .int 2]]), ("accept", [tuple [.obj 8, .none]]), ("connect", [.ok .none])]) (by decide +kernel)
/-- The two are left open when the peer is another one. -/
theorem fallback_wrong2 : ¬FallbackL (fun a => tryX (fallback (a.1, true, a.2.2)) [] fun _ => return .none) := wr fallback_iff (P0, false, {}) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 2], tuple [st "h", .int 2]]), ("accept", [tuple [.obj 8, .none]]), ("connect", [.ok .none])]) (by decide +kernel)
/-- The listening socket is not closed. -/
theorem fallback_wrong3 : ¬FallbackL (fun a => skip "close" (fallback a)) := wr fallback_iff (P0, false, {}) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("accept", [tuple [.obj 8, .none]]), ("connect", [.ok .none])]) (by decide +kernel)
/-- The client stays without blocking. -/
theorem fallback_wrong4 : ¬FallbackL (fun a => giving "setblocking" (fun _ => [.bool false]) (fallback a)) := wr fallback_iff (P0, false, {}) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("accept", [tuple [.obj 8, .none]]), ("connect", [.ok .none])]) (by decide +kernel)
/-- An error of a connect() that is still under way goes on. -/
theorem fallback_wrong5 : ¬FallbackL (fun a => heard "connect" ose (fallback a)) := wr fallback_iff (P0, false, {}) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("accept", [tuple [.obj 8, .none]]), ("connect", [oops "BlockingIOError" ["OSError"]])]) (by decide +kernel)
/-- The client is not closed when accept() raises. -/
theorem fallback_wrong6 : ¬FallbackL (fun a => skip "close" (fallback a)) := wr fallback_iff (P0, false, {}) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("accept", [ose]), ("connect", [.ok .none])]) (by decide +kernel)
/-- The host of IPv4 for IPv6 too -/
theorem fallback_wrong7 : ¬FallbackL (fun a => giving "bind" (fun _ => [V.list [st "127.0.0.1", .int 0]]) (fallback a)) := wr fallback_iff (P0, false, { family := some (cls "AF_INET6") }) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("accept", [tuple [.obj 8, .none]]), ("connect", [.ok .none])]) (by decide +kernel)
/-- Each type passes. -/
theorem fallback_wrong8 : ¬FallbackL (fun a => fallback (a.1, a.2.1, { a.2.2 with type := none })) := wr fallback_iff (P0, false, { type := some (cls "SOCK_DGRAM") }) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("accept", [tuple [.obj 8, .none]]), ("connect", [.ok .none])]) (by decide +kernel)
/-- Each protocol passes. -/
theorem fallback_wrong9 : ¬FallbackL (fun a => fallback (a.1, a.2.1, { a.2.2 with proto := none })) := wr fallback_iff (P0, false, { proto := some (.int 6) }) (slW [] [("socket", [o 5, o 7]), ("getsockname", [tuple [st "h", .int 5], tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("getpeername", [tuple [st "h", .int 1], tuple [st "h", .int 2]]), ("accept", [tuple [.obj 8, .none]]), ("connect", [.ok .none])]) (by decide +kernel)

/-! ### socketpair -/
def SocketpairL (p : Plat × PairArgs → M V) : Prop := Obeys SocketpairAt p
/-- AF_INET as the default of family -/
theorem socketpair_wrong1 : ¬SocketpairL (fun a => socketpairM (a.1, { a.2 with family := some (dflt a.2.family (cls "AF_INET")) })) := wr socketpair_iff (P1, {}) (slW [] [("_socket.socketpair", [tuple [.obj 3, .obj 4]]), ("detach", [int 8, int 9]), ("socket", [o 5, o 6])]) (by decide +kernel)
/-- AF_UNIX also where it is not there -/
theorem socketpair_wrong2 : ¬SocketpairL (fun a => socketpairM (P1, a.2)) := wr socketpair_iff (P0, {}) (slW [] [("_socket.socketpair", [tuple [.obj 3, .obj 4]]), ("detach", [int 8, int 9]), ("socket", [o 5, o 6])]) (by decide +kernel)
/-- The descriptors stay with the first two sockets. -/
theorem socketpair_wrong3 : ¬SocketpairL (fun a => reArg "getattr" (fun l => match l with | [o, n] => if n = st "detach" then [o, st "fileno"] else l | l => l) (socketpairM a)) := wr socketpair_iff (P1, {}) (slW [] [("_socket.socketpair", [tuple [.obj 3, .obj 4]]), ("detach", [int 8, int 9]), ("socket", [o 5, o 6])]) (by decide +kernel)
/-- The sockets have the default type. -/
theorem socketpair_wrong4 : ¬SocketpairL (fun a => reArg "socket" (fun l => l.set 1 (cls "SOCK_STREAM")) (socketpairM a)) := wr socketpair_iff (P1, { type := some (cls "SOCK_DGRAM") }) (slW [] [("_socket.socketpair", [tuple [.obj 3, .obj 4]]), ("detach", [int 8, int 9]), ("socket", [o 5, o 6])]) (by decide +kernel)
/-- The two sockets of _socket are given. -/
theorem socketpair_wrong5 : ¬SocketpairL (fun a => onAnswer (fun _ => V.list [.obj 3, .obj 4]) (socketpairM a)) := wr socketpair_iff (P1, {}) (slW [] [("_socket.socketpair", [tuple [.obj 3, .obj 4]]), ("detach", [int 8, int 9]), ("socket", [o 5, o 6])]) (by decide +kernel)

/-! ### getfqdn -/
def FqdnL (p : Kinds × Option V → M V) : Prop := Obeys FqdnAt p
/-- The name is not stripped. -/
theorem fqdn_wrong1 : ¬FqdnL (fun a => reArg "gethostbyaddr" (fun _ => [dflt a.2 (st "")]) (fqdnM a)) := wr fqdn_iff (k0, some (st " x ")) (slW [] [("gethostname", [txt "me"]), ("gethostbyaddr", [tuple [st "a", listV [st "b", st "c.d", st "e.f"], .nil]])]) (by decide +kernel)
/-- '0.0.0.0' is a name like any other. -/
theorem fqdn_wrong2 : ¬FqdnL (fun a => if a.2 = some (st "0.0.0.0") then heard "gethostname" (txt "0.0.0.0") (fqdnM a) else fqdnM a) := wr fqdn_iff (k0, some (st "0.0.0.0")) (slW [] [("gethostname", [txt "me"]), ("gethostbyaddr", [tuple [st "a", listV [st "b", st "c.d", st "e.f"], .nil]])]) (by decide +kernel)
/-- The last name with a dot -/
theorem fqdn_wrong3 : ¬FqdnL (fun a => swap (st "c.d") (st "e.f") (fqdnM a)) := wr fqdn_iff (k0, some (st "x")) (slW [] [("gethostname", [txt "me"]), ("gethostbyaddr", [tuple [st "a", listV [st "b", st "c.d", st "e.f"], .nil]])]) (by decide +kernel)
/-- The hostname without a dot, though an alias has one -/
theorem fqdn_wrong4 : ¬FqdnL (fun a => swap (st "c.d") (st "a") (fqdnM a)) := wr fqdn_iff (k0, some (st "x")) (slW [] [("gethostname", [txt "me"]), ("gethostbyaddr", [tuple [st "a", listV [st "b", st "c.d", st "e.f"], .nil]])]) (by decide +kernel)
/-- An OSError goes on. -/
theorem fqdn_wrong5 : ¬FqdnL (fun a => do let r ← fqdnM a; if r = st "x" then raise (builtinX "OSError" [] []) else return r) := wr fqdn_iff (k0, some (st "x")) (slW [] [("gethostname", [txt "me"]), ("gethostbyaddr", [ose])]) (by decide +kernel)
/-- The name itself when no name has a dot -/
theorem fqdn_wrong6 : ¬FqdnL (fun a => swap (st "a") (st "x") (fqdnM a)) := wr fqdn_iff (k0, some (st "x")) (slW [] [("gethostname", [txt "me"]), ("gethostbyaddr", [tuple [st "a", listV [st "b"], .nil]])]) (by decide +kernel)
/-- The first name is not looked at. -/
theorem fqdn_wrong7 : ¬FqdnL (fun a => swap (st "a.b") (st "c.d") (fqdnM a)) := wr fqdn_iff (k0, some (st "x")) (slW [] [("gethostname", [txt "me"]), ("gethostbyaddr", [tuple [st "a.b", listV [st "c.d"], .nil]])]) (by decide +kernel)

/-! ### create_connection -/
def ConnectL (p : ConnArgs → M V) : Prop := Obeys ConnectAt p
/-- The first error is raised, not the last. -/
theorem connect_wrong1 : ¬ConnectL (fun a => tryX (connectM a) ["OSError"] fun _ => raise (builtinX "OSError" [] (cs "1"))) := wr connect_iff { address := V.list [st "h", .int 80] } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [oops "OSError" [] "1", oops "OSError" [] "2"]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- An ExceptionGroup also without all_errors -/
theorem connect_wrong2 : ¬ConnectL (fun a => connectM { a with all := some (.bool true) }) := wr connect_iff { address := V.list [st "h", .int 80] } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [oops "OSError" [] "1", oops "OSError" [] "2"]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- The group has the last error only. -/
theorem connect_wrong3 : ¬ConnectL (fun a => reArg "ExceptionGroup" (fun l => match l with | [m, .dict (.dict (.cons _ r))] => [m, .dict (.dict r)] | l => l) (connectM a)) := wr connect_iff { address := V.list [st "h", .int 80], all := some (.bool true) } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [oops "OSError" [] "1", oops "OSError" [] "2"]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- The timeout is not set. -/
theorem connect_wrong4 : ¬ConnectL (fun a => skip "settimeout" (connectM a)) := wr connect_iff { address := V.list [st "h", .int 80], timeout := some (.int 3) } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [.ok .none]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- A timeout of None is taken for none given. -/
theorem connect_wrong5 : ¬ConnectL (fun a => connectM { a with timeout := if a.timeout = some .none then none else a.timeout }) := wr connect_iff { address := V.list [st "h", .int 80], timeout := some .none } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [.ok .none]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- The source address is dropped. -/
theorem connect_wrong6 : ¬ConnectL (fun a => connectM { a with source := none }) := wr connect_iff { address := V.list [st "h", .int 80], source := some (V.list [st "", .int 9]) } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [.ok .none]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- A socket that did not connect stays open. -/
theorem connect_wrong7 : ¬ConnectL (fun a => skip "close" (connectM a)) := wr connect_iff { address := V.list [st "h", .int 80] } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [oops "OSError" [] "1", .ok .none]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- The first failure ends it. -/
theorem connect_wrong8 : ¬ConnectL (fun a => do let (h, p) ← unpackTwo a.address; let l ← iterM (← call "getaddrinfo" [h, p, .int 0, cls "SOCK_STREAM"]); match ← tries (dflt a.timeout defaultTime) (dflt a.source .none) (dflt a.all (.bool false)) (l.take 1) [] with | .inl v => return v | .inr l => groupM (dflt a.all (.bool false)) l) := wr connect_iff { address := V.list [st "h", .int 80] } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [oops "OSError" [] "1", .ok .none]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- None for an empty list -/
theorem connect_wrong9 : ¬ConnectL (fun a => passes "OSError" (connectM a)) := wr connect_iff { address := V.list [st "h", .int 80] } (slW [] [("getaddrinfo", [.ok (listV [])]), ("socket", [o 5, o 7]), ("connect", [.ok .none]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- Each type of socket is asked for. -/
theorem connect_wrong10 : ¬ConnectL (fun a => reArg "getaddrinfo" (fun l => l.take 3) (connectM a)) := wr connect_iff { address := V.list [st "h", .int 80] } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"], V.list [.int 30, .int 1, .int 6, st "", st "s2"]])]), ("socket", [o 5, o 7]), ("connect", [.ok .none]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "g")))])]) (by decide +kernel)
/-- settimeout() is called for each timeout that is given, the default object of the module among them. -/
theorem connect_wrong11 : ¬ConnectL (fun a => if a.timeout = some defaultTime then altered (fun c => if c.args = [mth "settimeout", .none] then { c with args := [mth "settimeout", defaultTime] } else c) (connectM { a with timeout := some .none }) else connectM a) := wr connect_iff { address := V.list [st "h", .int 80], timeout := some defaultTime } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"]])]), ("socket", [o 5]), ("connect", [.ok .none])]) (by decide +kernel)
/-- None as the default of timeout -/
theorem connect_wrong12 : ¬ConnectL (fun a => connectM { a with timeout := some (dflt a.timeout .none) }) := wr connect_iff { address := V.list [st "h", .int 80] } (slW [] [("getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "", st "s1"]])]), ("socket", [o 5]), ("connect", [.ok .none])]) (by decide +kernel)

/-! ### has_dualstack_ipv6 -/
def DualL (p : Plat × Has → M V) : Prop := Obeys DualAt p
/-- What the platform has is not looked at. -/
theorem dual_wrong1 : ¬DualL (fun a => dualM (a.1, {})) := wr dual_iff (P0, { only := false }) (slW [] [("socket", [o 5]), ("__enter__", [o 5]), ("getsockopt", [int 0]), ("__exit__", [no])]) (by decide +kernel)
/-- That the option was cleared is not checked. -/
theorem dual_wrong2 : ¬DualL (fun a => onAnswer (fun _ => .bool true) (dualM a)) := wr dual_iff (P0, {}) (slW [] [("socket", [o 5]), ("__enter__", [o 5]), ("getsockopt", [int 1]), ("__exit__", [no])]) (by decide +kernel)
/-- An OSError goes on. -/
theorem dual_wrong3 : ¬DualL (fun a => do let r ← dualM a; if r = .bool false then raise (builtinX "OSError" [] []) else return r) := wr dual_iff (P0, {}) (slW [] [("socket", [ose]), ("__enter__", [o 5]), ("getsockopt", [int 0]), ("__exit__", [no])]) (by decide +kernel)
/-- The option is set. -/
theorem dual_wrong4 : ¬DualL (fun a => giving "setsockopt" (fun l => l.set 2 (.int 1)) (dualM a)) := wr dual_iff (P0, {}) (slW [] [("socket", [o 5]), ("__enter__", [o 5]), ("getsockopt", [int 0]), ("__exit__", [no])]) (by decide +kernel)
/-- The socket is not closed. -/
theorem dual_wrong5 : ¬DualL (fun a => skip "__exit__" (dualM a)) := wr dual_iff (P0, {}) (slW [] [("socket", [o 5]), ("__enter__", [o 5]), ("getsockopt", [int 0]), ("__exit__", [no])]) (by decide +kernel)

/-! ### create_server -/
def ServerL (p : Plat × Has × ServArgs → M V) : Prop := Obeys ServerAt p
/-- SO_REUSEADDR on Windows too -/
theorem server_wrong1 : ¬ServerL (fun a => serverM (a.1, { a.2.1 with windows := false }, a.2.2)) := wr server_iff (P0, { windows := true }, { address := V.list [st "h", .int 80] }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- The socket stays open when bind() raises. -/
theorem server_wrong2 : ¬ServerL (fun a => skip "close" (serverM a)) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80] }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [ose]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- listen(0) without a backlog -/
theorem server_wrong3 : ¬ServerL (fun a => serverM (a.1, a.2.1, { a.2.2 with backlog := some (dflt a.2.2.backlog (.int 0)) })) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80] }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- The backlog is dropped. -/
theorem server_wrong4 : ¬ServerL (fun a => serverM (a.1, a.2.1, { a.2.2 with backlog := none })) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80], backlog := some (.int 5) }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- An IPv6 socket without dualstack_ipv6 keeps the default of the platform. -/
theorem server_wrong5 : ¬ServerL (fun a => giving "setsockopt" (fun l => if l.drop 1 = [cls "IPV6_V6ONLY", .int 1] then [] else l) (serverM a)) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80], family := some (cls "AF_INET6") }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- The option is set to 1 with dualstack_ipv6 too. -/
theorem server_wrong6 : ¬ServerL (fun a => giving "setsockopt" (fun l => if l.drop 1 = [cls "IPV6_V6ONLY", .int 0] then l.set 2 (.int 1) else l) (serverM a)) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80], family := some (cls "AF_INET6"), dual := some (.bool true) }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- dualstack_ipv6 passes with AF_INET. -/
theorem server_wrong7 : ¬ServerL (fun a => serverM (a.1, a.2.1, { a.2.2 with family := some (cls "AF_INET6") })) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80], dual := some (.bool true) }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- dualstack_ipv6 passes where it is not supported. -/
theorem server_wrong8 : ¬ServerL (fun a => heard "has_dualstack_ipv6" yes (serverM a)) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80], family := some (cls "AF_INET6"), dual := some (.bool true) }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [no]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- reuse_port is dropped where it is not supported. -/
theorem server_wrong9 : ¬ServerL (fun a => serverM (a.1, a.2.1, { a.2.2 with port := none })) := wr server_iff (P0, { reusePort := false }, { address := V.list [st "h", .int 80], port := some (.bool true) }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- SO_REUSEPORT is not set. -/
theorem server_wrong10 : ¬ServerL (fun a => serverM (a.1, a.2.1, { a.2.2 with port := none })) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80], port := some (.bool true) }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- An OSError of SO_REUSEADDR goes on. -/
theorem server_wrong11 : ¬ServerL (fun a => do let r ← serverM a; if r = .obj 5 then raise (builtinX "OSError" [] []) else return r) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80] }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [.ok .none]), ("setsockopt", [ose]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- The error of bind() without the address -/
theorem server_wrong12 : ¬ServerL (fun a => reArg "OSError" (fun l => [l.headD .none, st "no"]) (serverM a)) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80] }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [ose]), ("listen", [.ok .none]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)
/-- A failing listen() leaves the socket open. -/
theorem server_wrong13 : ¬ServerL (fun a => tryX (serverM a) ["OSError"] fun _ => return .obj 5) := wr server_iff (P0, {}, { address := V.list [st "h", .int 80] }) (slW [] [("socket", [o 5]), ("has_dualstack_ipv6", [yes]), ("bind", [.ok .none]), ("listen", [ose]), ("setsockopt", [.ok .none]), ("strerror", [txt "no"]), ("repr", [txt "(h)"]), ("errno", [int 98]), ("OSError", [.ok (excObj (builtinX "OSError" [] (cs "e")))])]) (by decide +kernel)

/-! ### The loops -/
def UseSendL (p : Plat × Kinds × SendArgs → Nat → World → S → Option (R V)) : Prop := ∀ a, LoopFrom (UseAt a.1 a.2.1 a.2.2) none (p a)
theorem useSend_law : UseSendL useSend := fun _ => loop_from useStep_iff _
theorem useSend_wrong {p : Plat × Kinds × SendArgs → Nat → World → S → Option (R V)} (a w) (d : (seen [] (p a 9 w s0)).isSome = true ∧ (seen [] (useSend a 9 w s0)).isSome = true ∧ seen [] (p a 9 w s0) ≠ seen [] (useSend a 9 w s0)) : ¬UseSendL p := fun L =>
  loop_wrong (p := fun n _ => p a n) useStep_iff [] 9 none w s0 d (L a)
def ZeroCopyL (p : Plat × Kinds × ZeroArgs → Nat → World → S → Option (R V)) : Prop := ∀ a, LoopFrom (ZeroAt a.1 a.2.1 a.2.2) none (p a)
theorem zeroCopy_law : ZeroCopyL zeroCopy := fun _ => loop_from zeroStep_iff _
theorem zeroCopy_wrong {p : Plat × Kinds × ZeroArgs → Nat → World → S → Option (R V)} (a w) (d : (seen [] (p a 9 w s0)).isSome = true ∧ (seen [] (zeroCopy a 9 w s0)).isSome = true ∧ seen [] (p a 9 w s0) ≠ seen [] (zeroCopy a 9 w s0)) : ¬ZeroCopyL p := fun L =>
  loop_wrong (p := fun n _ => p a n) zeroStep_iff [] 9 none w s0 d (L a)
/-- The method n gets other arguments. -/
def told (n : String) (g : List V → List V) (c : Call) : Call := if c.fn = cs "()" ∧ target c = cs n then { c with args := mth n :: g (c.args.drop 1) } else c
/-- The answer of the call n, or of the method n, is v. -/
def nth (n : String) (v : A) (p : Nat → World → S → Option (R V)) (k : Nat) (w : World) (s : S) : Option (R V) := p k { w with run := fun c s => if target c = cs n then (v, s.attrs) else w.run c s } s
def endsAs (g : R V → R V) (p : Nat → World → S → Option (R V)) (k : Nat) (w : World) (s : S) : Option (R V) := (p k w s).map g
/-- The calls of the method n are left out. -/
def dropped (n : String) (p : Nat → World → S → Option (R V)) (k : Nat) (w : World) (s : S) : Option (R V) := (p k w s).map fun r => (r.1, { r.2 with log := r.2.log.filter fun c => decide (target c ≠ cs n) })
def uW (send read : List A) (t : A := .ok .none) : World := slW [] [("gettimeout", [t]), ("read", read), ("send", send)]
def uA (c : SendArgs := { self := me1, file := .obj 3 }) : Plat × Kinds × SendArgs := (P0, k0, c)
def raw (t : String) : A := .ok (bytesV (cs t))
def blocked : A := oops "BlockingIOError" ["OSError"]
/-- Blocks of 4096 bytes -/
theorem useSend_wrong1 : ¬UseSendL (fun a => alteredN (told "read" fun _ => [.int 4096]) (useSend a)) := useSend_wrong uA (uW [int 1] [raw "a", raw ""]) (by decide +kernel)
/-- A send() that would block ends it. -/
theorem useSend_wrong2 : ¬UseSendL (fun a => nth "send" ose (useSend a)) := useSend_wrong uA (uW [blocked, int 1] [raw "a", raw ""]) (by decide +kernel)
/-- What send() did not take is lost. -/
theorem useSend_wrong3 : ¬UseSendL (fun a => alteredN (told "send" fun l => if l = [viewV (cs "bc")] then [viewV (cs "abc")] else l) (useSend a)) := useSend_wrong uA (uW [int 1, int 2] [raw "abc", raw ""]) (by decide +kernel)
/-- The file stays where the last read() left it. -/
theorem useSend_wrong4 : ¬UseSendL (fun a => dropped "seek" (useSend a)) := useSend_wrong uA (uW [int 1] [raw "a", raw ""]) (by decide +kernel)
/-- The offset is not counted at the end. -/
theorem useSend_wrong5 : ¬UseSendL (fun a => alteredN (told "seek" fun l => if l = [.int 11] then [.int 1] else l) (useSend a)) := useSend_wrong (uA { self := me1, file := .obj 3, offset := some (.int 10) }) (uW [int 1] [raw "a", raw ""]) (by decide +kernel)
/-- The file is not put at the offset before. -/
theorem useSend_wrong6 : ¬UseSendL (fun a => alteredN (told "seek" fun l => if l = [.int 10] then [.int 0] else l) (useSend a)) := useSend_wrong (uA { self := me1, file := .obj 3, offset := some (.int 10) }) (uW [int 1] [raw "a", raw ""]) (by decide +kernel)
/-- count is dropped. -/
theorem useSend_wrong7 : ¬UseSendL (fun a => useSend (a.1, a.2.1, { a.2.2 with count := none })) := useSend_wrong (uA { self := me1, file := .obj 3, count := some (.int 2) }) (uW [int 2] [raw "ab", raw ""]) (by decide +kernel)
/-- A socket that does not block passes. -/
theorem useSend_wrong8 : ¬UseSendL (fun a => nth "gettimeout" (.ok .none) (useSend a)) := useSend_wrong uA (uW [int 1] [raw "a", raw ""] (int 0)) (by decide +kernel)
/-- The number of the bytes is not given. -/
theorem useSend_wrong9 : ¬UseSendL (fun a => endsAs (fun r => match r with | (.ok _, s) => (.ok .none, s) | r => r) (useSend a)) := useSend_wrong uA (uW [int 1] [raw "a", raw ""]) (by decide +kernel)
/-- The parameters are not checked. -/
theorem useSend_wrong10 : ¬UseSendL (fun a => dropped "_check_sendfile_params" (useSend a)) := useSend_wrong uA (uW [int 1] [raw "a", raw ""]) (by decide +kernel)
def kLong : Kinds := { name := fun _ => List.replicate 230 110 }
/-- The name of the class of an answer that is no buffer is written in full. -/
theorem useSend_wrong11 : ¬UseSendL (fun a => endsAs (fun r => match r with | (.error e, s) => (.error { e with text := cs "memoryview: a bytes-like object is required, not '" ++ (a.2.1.of (.obj 8) ++ cs "'") }, s) | r => r) (useSend a)) := useSend_wrong (P0, kLong, { self := me1, file := .obj 3 }) (uW [int 1] [o 8]) (by decide +kernel)
/-- An offset that is a float takes each total, and a large one becomes inf. -/
theorem useSend_wrong12 : ¬UseSendL (fun a => endsAs (fun r => match r with | (.error _, s) => (.ok (.int (10 ^ 400)), s) | r => r) (useSend a)) := useSend_wrong (uA { self := me1, file := .obj 3, offset := some (fltV (.ofInt 1)) }) (uW [int (10 ^ 400)] [raw "a", raw ""]) (by decide +kernel)
def gave : A := .ok (excObj (builtinX "_GiveupOnSendfile" [] (cs "g")))
/-- Object 4 is a member of an IntEnum, 3. -/
def kE : Kinds := { name := fun _ => cs "C", base := fun n => if n = 12 then some (.int 3) else none }
/-- A count that is no int itself, as an IntEnum, is refused, or taken for no limit. -/
def strict (a : Plat × Kinds × SendArgs) : Nat → World → S → Option (R V) := if a.2.2.count = some (.obj 12) then fun _ _ s => some (.error (typeX (cs "count must be an int")), s) else useSend a
theorem useSend_wrong13 : ¬UseSendL strict := useSend_wrong (P0, kE, { self := me1, file := .obj 3, count := some (.obj 12) }) (uW [int 3] [raw "abc", raw ""]) (by decide +kernel)
theorem useSend_wrong14 : ¬UseSendL (fun a => alteredN (told "read" fun _ => [.int 8192]) (useSend a)) := useSend_wrong (P0, kE, { self := me1, file := .obj 3, count := some (.obj 12) }) (uW [int 3] [raw "abc", raw ""]) (by decide +kernel)
/-- The function is object 4 and the class to give up with object 5. -/
def zW (func : List A) (l : List (String × List A) := []) (size : A := int 100) (at_ : List (String × A) := []) : World := ⟨fun c s =>
  if c.fn = cs "()" ∧ c.args.head? = some (.obj 4) then (func.getD (s.log.filter fun d => decide (d.fn = cs "()" ∧ d.args.head? = some (.obj 4))).length (func.getLast?.getD ok), s.attrs)
  else if c.fn = cs "()" ∧ c.args.head? = some (.obj 5) then (gave, s.attrs)
  else (slW (at_ ++ [("st_size", size), ("EVENT_WRITE", int 2)]) (l ++ [("import", [o 6]), ("os.fstat", [o 7]), ("fileno", [int 9, int 8]), ("PollSelector", [o 10]), ("SelectSelector", [o 11]), ("select", [tuple [.int 1]])])).run c s, fun _ _ => ([], none)⟩
def zA (offset count : Option V := none) : Plat × Kinds × ZeroArgs := (P0, k0, { self := me1, file := .obj 3, offset := offset, count := count, func := .obj 4, giveUp := .obj 5 })
/-- The function that sends gets other arguments. -/
def sentBy (g : List V → List V) (c : Call) : Call := if c.fn = cs "()" ∧ c.args.head? = some (.obj 4) then { c with args := .obj 4 :: g (c.args.drop 1) } else c
/-- An OSError also gives up when bytes were sent before. -/
theorem zeroCopy_wrong1 : ¬ZeroCopyL (fun a => endsAs (fun r => match r with | (.error e, s) => (.error (if e.is "OSError" = true then builtinX "_GiveupOnSendfile" [] (cs "g") else e), s) | r => r) (zeroCopy a)) := zeroCopy_wrong zA (zW [int 5, ose]) (by decide +kernel)
/-- The OSError of the first call goes on. -/
theorem zeroCopy_wrong2 : ¬ZeroCopyL (fun a => endsAs (fun r => match r with | (.error _, s) => (.error (builtinX "OSError" [] (cs "x")), s) | r => r) (zeroCopy a)) := zeroCopy_wrong zA (zW [ose]) (by decide +kernel)
/-- The size is not cut at 1 GiB. -/
theorem zeroCopy_wrong3 : ¬ZeroCopyL (fun a => alteredN (sentBy fun l => if l.drop 2 = [.int 1073741824] then l.set 2 (.int 4294967296) else l) (zeroCopy a)) := zeroCopy_wrong zA (zW [int 0] [] (int 4294967296)) (by decide +kernel)
/-- The offset stays between two calls. -/
theorem zeroCopy_wrong4 : ¬ZeroCopyL (fun a => alteredN (sentBy fun l => l.set 1 (.int 0)) (zeroCopy a)) := zeroCopy_wrong zA (zW [int 5, int 0]) (by decide +kernel)
/-- The file is not put behind what was sent. -/
theorem zeroCopy_wrong5 : ¬ZeroCopyL (fun a => dropped "seek" (zeroCopy a)) := zeroCopy_wrong zA (zW [int 5, int 0]) (by decide +kernel)
/-- SelectSelector is taken though there is a PollSelector. -/
theorem zeroCopy_wrong6 : ¬ZeroCopyL (fun a => dropped "PollSelector" (zeroCopy a)) := zeroCopy_wrong zA (zW [int 5, int 0]) (by decide +kernel)
/-- The timeout passes. -/
theorem zeroCopy_wrong7 : ¬ZeroCopyL (fun a => nth "select" (tuple [.int 1]) (zeroCopy a)) := zeroCopy_wrong zA (zW [int 0] [("gettimeout", [int 5]), ("select", [tuple []])]) (by decide +kernel)
/-- count is dropped. -/
theorem zeroCopy_wrong8 : ¬ZeroCopyL (fun a => zeroCopy (a.1, a.2.1, { a.2.2 with count := none })) := zeroCopy_wrong (zA none (some (.int 7))) (zW [int 7, int 0]) (by decide +kernel)
/-- An empty file is sent. -/
theorem zeroCopy_wrong9 : ¬ZeroCopyL (fun a => endsAs (fun r => (r.1, { r.2 with log := r.2.log ++ [⟨cs "()", [.obj 4], []⟩] })) (zeroCopy a)) := zeroCopy_wrong zA (zW [int 0] [] (int 0)) (by decide +kernel)
/-- Without a timeout it is not waited until the socket is ready. -/
theorem zeroCopy_wrong10 : ¬ZeroCopyL (fun a => dropped "select" (zeroCopy a)) := zeroCopy_wrong zA (zW [blocked, int 0]) (by decide +kernel)
/-- A socket that does not block passes. -/
theorem zeroCopy_wrong11 : ¬ZeroCopyL (fun a => nth "gettimeout" (.ok .none) (zeroCopy a)) := zeroCopy_wrong zA (zW [int 0] [("gettimeout", [int 0])]) (by decide +kernel)
/-- A file without a descriptor raises its own error. -/
theorem zeroCopy_wrong12 : ¬ZeroCopyL (fun a => endsAs (fun r => match r with | (.error _, s) => (.error (builtinX "AttributeError" [] (cs "a")), s) | r => r) (zeroCopy a)) := zeroCopy_wrong zA (zW [int 0] [("fileno", [int 9, oops "AttributeError"])]) (by decide +kernel)
/-- An offset that is a float takes each answer, and a large one becomes inf. -/
theorem zeroCopy_wrong13 : ¬ZeroCopyL (fun a => endsAs (fun r => match r with | (.error _, s) => (.ok (.int (10 ^ 400)), s) | r => r) (zeroCopy a)) := zeroCopy_wrong (zA (some (fltV (.ofInt 1)))) (zW [int (10 ^ 400), int 0]) (by decide +kernel)
/-- What giveup_exc_type gives is no exception: the OSError goes on. -/
theorem zeroCopy_wrong14 : ¬ZeroCopyL (fun a => endsAs (fun r => match r with | (.error _, s) => (.error (builtinX "OSError" [] (cs "x")), s) | r => r) (zeroCopy a)) := zeroCopy_wrong zA ⟨fun c s => if c.fn = cs "()" ∧ c.args.head? = some (.obj 5) then (int 5, s.attrs) else (zW [ose]).run c s, fun _ _ => ([], none)⟩ (by decide +kernel)
/-- A text for an offset that is a tuple as for None -/
theorem zeroCopy_wrong15 : ¬ZeroCopyL (fun a => endsAs (fun r => match r with | (.error e, s) => (.error { e with text := cs "unsupported operand type(s) for +=: 'tuple' and 'int'" }, s) | r => r) (zeroCopy a)) := zeroCopy_wrong (zA (some (V.list [.int 1]))) (zW [int 5, int 0]) (by decide +kernel)
/-- A count that is a member of an IntEnum is refused, or no limit. -/
theorem zeroCopy_wrong16 : ¬ZeroCopyL (fun a => if a.2.2.count = some (.obj 12) then fun _ _ s => some (.error (typeX (cs "count must be an int")), s) else zeroCopy a) := zeroCopy_wrong (P0, kE, { self := me1, file := .obj 3, count := some (.obj 12), func := .obj 4, giveUp := .obj 5 }) (zW [int 3, int 0]) (by decide +kernel)
theorem zeroCopy_wrong17 : ¬ZeroCopyL (fun a => alteredN (sentBy fun l => l.set 2 (.int 100)) (zeroCopy a)) := zeroCopy_wrong (P0, kE, { self := me1, file := .obj 3, count := some (.obj 12), func := .obj 4, giveUp := .obj 5 }) (zW [int 3, int 0]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
