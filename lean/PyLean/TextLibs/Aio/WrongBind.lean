import PyLean.TextLibs.Aio.BeBind
import PyLean.TextLibs.Aio.WrongDial

/-! Lib/asyncio/base_events.py: wrong functions that the laws of Aio/BeBind.lean refuse: create_server(), create_datagram_endpoint() and the two loops that read a file -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### create_server() -/
def zuSvW (b : A := ok) (n : Int := 98) (d : A := no) (k : A := o 3) (i : List A := [no, yes]) : World := mW [("_create_server_getaddrinfo", [o 4]), ("setsockopt", [ok]), ("bind", [b]), ("close", [ok]), ("setblocking", [ok]), ("_start_serving", [ok])] [("_debug", d), ("type", .ok (.int 1))]
  [("isinstance", i), ("tasks.gather", [o 4]), ("tasks.sleep", [o 4]), ("await", [o 5]), ("itertools.chain.from_iterable", [o 6]), ("set", [.ok (V.list [zvAddr 10])]), ("socket.socket", [k]), ("hasattr", [yes]), ("_set_reuseport", [ok]), ("errno", [.ok (.int n)]), ("OSError", [.ok (zvEx "bind")]), ("Server", [o 8]), ("logger.warning", [ok]), ("logger.info", [ok]), ("_check_ssl_socket", [ok])]
def zuSv : ListenBy := ⟨me1, .obj 7, some (st "h"), some (.int 80), none, none, none, none, none, none, none, none, none, none, none, true, true⟩
def zuSvTls : ListenBy := { zuSv with ssl := some (.obj 2), hand := some (.int 5), shut := some (.int 6) }
theorem cbServe_wrong1 : ¬Law CbServe (fun a => cbServe { a with port := none }) := refutedBy cbServe_iff zuSv zuSvW
theorem cbServe_wrong2 : ¬Law CbServe (fun a => cbServe { a with family := some (dflt a.family (.int 2)) }) := refutedBy cbServe_iff zuSv zuSvW
/-- Without AI_PASSIVE -/
theorem cbServe_wrong3 : ¬Law CbServe (fun a => cbServe { a with flags := some (dflt a.flags (.int 0)) }) := refutedBy cbServe_iff zuSv zuSvW
theorem cbServe_wrong4 : ¬Law CbServe (fun a => cbServe { a with backlog := some (dflt a.backlog (.int 5)) }) := refutedBy cbServe_iff zuSv zuSvW
/-- SO_REUSEADDR is not set by default. -/
theorem cbServe_wrong5 : ¬Law CbServe (fun a => cbServe { a with address := some (dflt a.address (.bool false)) }) := refutedBy cbServe_iff zuSv zuSvW
/-- It is set by default on Cygwin, too. -/
theorem cbServe_wrong6 : ¬Law CbServe (fun a => cbServe { a with address := some (dflt a.address (.bool true)) }) := refutedBy cbServe_iff ({ zuSv with posix := false }) zuSvW
theorem cbServe_wrong7 : ¬Law CbServe (fun a => cbServe { a with reuse := none }) := refutedBy cbServe_iff ({ zuSv with reuse := some (.bool true) }) zuSvW
theorem cbServe_wrong8 : ¬Law CbServe (fun a => cbServe { a with keep := none }) := refutedBy cbServe_iff ({ zuSv with keep := some (.bool true) }) zuSvW
/-- A socket for IPv6 takes IPv4, too. -/
theorem cbServe_wrong9 : ¬Law CbServe (fun a => cbServe { a with six := false }) := refutedBy cbServe_iff zuSv zuSvW
theorem cbServe_wrong10 : ¬Law CbServe (fun a => cbServe { a with start := some (dflt a.start (.bool false)) }) := refutedBy cbServe_iff zuSv zuSvW
theorem cbServe_wrong11 : ¬Law CbServe (fun a => sk "setblocking" (cbServe a)) := refutedBy cbServe_iff zuSv zuSvW
theorem cbServe_wrong12 : ¬Law CbServe (fun a => sk "tasks.sleep" (cbServe a)) := refutedBy cbServe_iff zuSv zuSvW
/-- The sockets stay open after an error. -/
theorem cbServe_wrong13 : ¬Law CbServe (fun a => sk "close" (cbServe a)) := refutedBy cbServe_iff zuSv (zuSvW ose)
theorem cbServe_wrong14 : ¬Law CbServe (fun a => passL "OSError" (cbServe a)) := refutedBy cbServe_iff zuSv (zuSvW ose)
theorem cbServe_wrong15 : ¬Law CbServe (fun a => sk "logger.warning" (cbServe a)) := refutedBy cbServe_iff zuSv (zuSvW ose 99 yes)
/-- A server without a socket -/
theorem cbServe_wrong16 : ¬Law CbServe (fun a => passL "OSError" (cbServe a)) := refutedBy cbServe_iff zuSv (zuSvW ose 99)
theorem cbServe_wrong17 : ¬Law CbServe (fun a => passL "TypeError" (cbServe a)) := refutedBy cbServe_iff ({ zuSv with ssl := some (.bool true) }) (zuSvW ok 98 no (o 3) [yes])
theorem cbServe_wrong18 : ¬Law CbServe (fun a => cbServe { a with hand := none }) := refutedBy cbServe_iff zuSvTls zuSvW
theorem cbServe_wrong19 : ¬Law CbServe (fun a => cbServe { a with shut := none }) := refutedBy cbServe_iff zuSvTls zuSvW
theorem cbServe_wrong20 : ¬Law CbServe (fun a => cbServe { a with hand := none }) := refutedBy cbServe_iff ({ zuSv with hand := some (.int 5) }) zuSvW
theorem cbServe_wrong21 : ¬Law CbServe (fun a => passL "ValueError" (cbServe a)) := refutedBy cbServe_iff ({ zuSv with sock := some (.obj 3) }) zuSvW
theorem cbServe_wrong22 : ¬Law CbServe (fun a => passL "ValueError" (cbServe a)) := refutedBy cbServe_iff ({ zuSv with host := none, port := none }) zuSvW
theorem cbServe_wrong23 : ¬Law CbServe (fun a => sk "_check_ssl_socket" (cbServe a)) := refutedBy cbServe_iff ({ zuSv with host := none, port := none, sock := some (.obj 3) }) zuSvW
/-- No host and '' are looked at in one way. -/
theorem cbServe_wrong24 : ¬Law CbServe (fun a => cbServe { a with host := some (.str []) }) := refutedBy cbServe_iff ({ zuSv with host := none }) zuSvW
theorem cbServe_wrong25 : ¬Law CbServe (fun a => sk "logger.info" (cbServe a)) := refutedBy cbServe_iff zuSv (zuSvW ok 98 yes)

/-! ### create_datagram_endpoint() -/
def zuDgW (r : List A := [.ok (V.list [zvAddr 2 "l"]), .ok (V.list [zvAddr 2 "r"]), ok, ok]) (b : A := ok) (d : A := no) (i : A := yes) : World := mW [("_ensure_resolved", [o 4]), ("setsockopt", [ok]), ("bind", [b]), ("close", [ok]), ("setblocking", [ok]), ("sock_connect", [o 4]), ("create_future", [o 5]), ("_make_datagram_transport", [o 6])] [("_debug", d), ("type", .ok (.int 2))]
  [("isinstance", [i]), ("await", r), ("socket.socket", [o 3]), ("hasattr", [yes]), ("_set_reuseport", [ok]), ("stat.S_ISSOCK", [yes]), ("os.stat", [o 9]), ("os.remove", [ok]), ("", [o 8]), ("logger.info", [ok]), ("logger.debug", [ok]), ("logger.error", [ok])]
def zuDg : DgramBy := ⟨me1, .obj 7, some (V.list [st "l", .int 80]), some (V.list [st "r", .int 81]), none, none, none, none, none, none⟩
def zuUx : DgramBy := { zuDg with local_ := some (st "/l"), remote := some (st "/r"), family := some (.int 1) }
theorem cgOpen_wrong1 : ¬Law CgOpen (fun a => cgOpen { a with local_ := none }) := refutedBy cgOpen_iff zuDg zuDgW
theorem cgOpen_wrong2 : ¬Law CgOpen (fun a => cgOpen { a with remote := none }) := refutedBy cgOpen_iff zuDg zuDgW
theorem cgOpen_wrong3 : ¬Law CgOpen (fun a => cgOpen { a with family := some (dflt a.family (.int 2)) }) := refutedBy cgOpen_iff zuDg zuDgW
theorem cgOpen_wrong4 : ¬Law CgOpen (fun a => cgOpen { a with proto := some (dflt a.proto (.int 17)) }) := refutedBy cgOpen_iff zuDg zuDgW
theorem cgOpen_wrong5 : ¬Law CgOpen (fun a => cgOpen { a with flags := some (dflt a.flags (.int 1)) }) := refutedBy cgOpen_iff zuDg zuDgW
theorem cgOpen_wrong6 : ¬Law CgOpen (fun a => cgOpen { a with reuse := none }) := refutedBy cgOpen_iff ({ zuDg with reuse := some (.bool true) }) zuDgW
/-- A socket for broadcast is connected. -/
theorem cgOpen_wrong7 : ¬Law CgOpen (fun a => cgOpen { a with broad := none }) := refutedBy cgOpen_iff ({ zuDg with broad := some (.bool true) }) zuDgW
theorem cgOpen_wrong8 : ¬Law CgOpen (fun a => sk "bind" (cgOpen a)) := refutedBy cgOpen_iff zuDg zuDgW
theorem cgOpen_wrong9 : ¬Law CgOpen (fun a => sk "setblocking" (cgOpen a)) := refutedBy cgOpen_iff zuDg zuDgW
theorem cgOpen_wrong10 : ¬Law CgOpen (fun a => sk "close" (cgOpen a)) := refutedBy cgOpen_iff zuDg (zuDgW [.ok (V.list [zvAddr 2 "l"]), .ok (V.list [zvAddr 2 "r"]), ok, ok] ose)
theorem cgOpen_wrong11 : ¬Law CgOpen (fun a => passL "OSError" (cgOpen a)) := refutedBy cgOpen_iff zuDg (zuDgW [.ok (V.list [zvAddr 2 "l"]), .ok (V.list [zvAddr 2 "r"]), ok, ok] ose)
/-- The socket is left open when the task is cancelled. -/
theorem cgOpen_wrong12 : ¬Law CgOpen (fun a => sk "close" (cgOpen a)) := refutedBy cgOpen_iff zuDg (zuDgW [.ok (V.list [zvAddr 2 "l"]), .ok (V.list [zvAddr 2 "r"]), oops "CancelledError"])
/-- A local and a remote address of two families -/
theorem cgOpen_wrong13 : ¬Law CgOpen (fun a => passL "ValueError" (cgOpen a)) := refutedBy cgOpen_iff zuDg (zuDgW [.ok (V.list [zvAddr 2 "l"]), .ok (V.list [zvAddr 10 "r"]), ok, ok])
theorem cgOpen_wrong14 : ¬Law CgOpen (fun a => passL "ValueError" (cgOpen a)) := refutedBy cgOpen_iff ({ zuDg with local_ := none, remote := none }) zuDgW
theorem cgOpen_wrong15 : ¬Law CgOpen (fun a => passL "TypeError" (cgOpen a)) := refutedBy cgOpen_iff zuDg (zuDgW [] ok no no)
theorem cgOpen_wrong16 : ¬Law CgOpen (fun a => sk "os.remove" (cgOpen a)) := refutedBy cgOpen_iff zuUx (zuDgW [ok])
/-- The transport stays open when it cannot be made ready. -/
theorem cgOpen_wrong17 : ¬Law CgOpen (fun a => sk "close" (cgOpen a)) := refutedBy cgOpen_iff zuDg (zuDgW [.ok (V.list [zvAddr 2 "l"]), .ok (V.list [zvAddr 2 "r"]), ok, ose])
theorem cgOpen_wrong18 : ¬Law CgOpen (fun a => passL "ValueError" (cgOpen a)) := refutedBy cgOpen_iff ({ zuDg with sock := some (.obj 3) }) zuDgW
theorem cgOpen_wrong19 : ¬Law CgOpen (fun a => cgOpen { a with sock := none }) := refutedBy cgOpen_iff ({ zuDg with local_ := none, remote := none, family := none, sock := some (.obj 3) }) (zuDgW [ok])
theorem cgOpen_wrong20 : ¬Law CgOpen (fun a => sk "logger.info" (cgOpen a)) := refutedBy cgOpen_iff zuDg (zuDgW [.ok (V.list [zvAddr 2 "l"]), .ok (V.list [zvAddr 2 "r"]), ok, ok] ok yes)

/-! ### The two loops that read a file -/
/-- Two blocks, of 10 and of 3 bytes, and the end; e is what the sending of the second one gives. -/
def zuRdW (e : A := ok) : World := mW [("seek", [ok]), ("run_in_executor", [o 4]), ("sock_sendall", [o 5]), ("write", [ok]), ("drain", [o 5]), ("restore", [o 6])] [] [("bytearray", [o 7]), ("memoryview", [o 8]), ("[]", [o 9]), ("_SendfileFallbackProtocol", [o 2]), ("await", [.ok (.int 10), ok, .ok (.int 3), e, .ok (.int 0), ok])]
def zuRd : ReadBy := ⟨me1, .obj 11, .obj 12, .int 5, .none⟩
theorem ckSock_wrong1 : ¬Law CkSock (fun a => ckSock { a with offset := .int 0 }) := refutedBy ckSock_iff zuRd zuRdW
/-- All of the file is sent. -/
theorem ckSock_wrong2 : ¬Law CkSock (fun a => ckSock { a with count := .none }) := refutedBy ckSock_iff ({ zuRd with count := .int 13 }) zuRdW
theorem ckSock_wrong3 : ¬Law CkSock (fun a => sk "seek" (ckSock a)) := refutedBy ckSock_iff zuRd zuRdW
theorem ckSock_wrong4 : ¬Law CkSock (fun a => sk "sock_sendall" (ckSock a)) := refutedBy ckSock_iff zuRd zuRdW
/-- A smaller block -/
theorem ckSock_wrong5 : ¬Law CkSock (fun a => argF "bytearray" (fun _ => [.int 16384]) (ckSock a)) := refutedBy ckSock_iff zuRd zuRdW
theorem ckSock_wrong6 : ¬Law CkSock (fun a => andV .none (ckSock a)) := refutedBy ckSock_iff zuRd zuRdW
theorem ckSock_wrong7 : ¬Law CkSock (fun a => passL "OSError" (ckSock a)) := refutedBy ckSock_iff zuRd (zuRdW ose)
theorem ckSock_wrong8 : ¬Law CkSock (fun a => ckWire a) := refutedBy ckSock_iff zuRd zuRdW
/-- The file is not put behind what was sent. -/
theorem ckSock_wrong9 : ¬Law CkSock (fun a => do match ← tryL (sk "seek" (ckSock a)) ["OSError"] with | .inl e => fail e | .inr v => return v) := refutedBy ckSock_iff zuRd (zuRdW ose)
theorem ckWire_wrong1 : ¬Law CkWire (fun a => ckWire { a with offset := .int 0 }) := refutedBy ckWire_iff zuRd zuRdW
theorem ckWire_wrong2 : ¬Law CkWire (fun a => ckWire { a with count := .none }) := refutedBy ckWire_iff ({ zuRd with count := .int 13 }) zuRdW
theorem ckWire_wrong3 : ¬Law CkWire (fun a => sk "seek" (ckWire a)) := refutedBy ckWire_iff zuRd zuRdW
theorem ckWire_wrong4 : ¬Law CkWire (fun a => sk "write" (ckWire a)) := refutedBy ckWire_iff zuRd zuRdW
/-- Nobody waits for the transport. -/
theorem ckWire_wrong5 : ¬Law CkWire (fun a => sk "drain" (ckWire a)) := refutedBy ckWire_iff zuRd zuRdW
theorem ckWire_wrong6 : ¬Law CkWire (fun a => sk "restore" (ckWire a)) := refutedBy ckWire_iff zuRd zuRdW
/-- The block of the other loop -/
theorem ckWire_wrong7 : ¬Law CkWire (fun a => argF "bytearray" (fun _ => [.int 262144]) (ckWire a)) := refutedBy ckWire_iff zuRd zuRdW
theorem ckWire_wrong8 : ¬Law CkWire (fun a => andV .none (ckWire a)) := refutedBy ckWire_iff zuRd zuRdW
theorem ckWire_wrong9 : ¬Law CkWire (fun a => passL "OSError" (ckWire a)) := refutedBy ckWire_iff zuRd (zuRdW ose)
theorem ckWire_wrong10 : ¬Law CkWire (fun a => ckSock a) := refutedBy ckWire_iff zuRd zuRdW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
