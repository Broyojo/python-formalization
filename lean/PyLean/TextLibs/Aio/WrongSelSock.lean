import PyLean.TextLibs.Aio.SelSock
import PyLean.TextLibs.Aio.WrongSelLoop

/-! Lib/asyncio/selector_events.py, the sock_ methods: wrong functions that the laws of Aio/SelSock.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The socket is the object 60 and the future 61, whose await gives 7. -/
def eqW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := elW (ms ++ [("create_future", [o 61]), ("done", [no]), ("cancelled", [no]), ("gettimeout", [.ok (.int 0)]), ("_sock_connect", [nn]), ("_sock_accept", [nn]), ("_ensure_resolved", [o 62]), ("is_reading", [yes]), ("_make_empty_waiter", [o 63]), ("sock_sendfile", [o 64])])
  (x ++ [("family", .ok (.int 2)), ("type", .ok (.int 1)), ("proto", .ok (.int 6)), ("_sock_read_done", o 44), ("_sock_write_done", o 45), ("_sock_fd", .ok (.int 5)), ("_sock", o 60)]) (fs ++ [("await", [.ok (.int 7)]), ("functools.partial", [o 46]), ("memoryview", [o 47])])
def peer : V := V.list [st "h", .int 80]
theorem ssFrom_wrong1 : ¬Law SsFrom (fun a => ssFrom (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (.int 1)))) := refutedBy ssFrom_iff (me1, V.obj 60, bytesV [0, 0], none) (eqW [("recvfrom_into", [.ok (V.list [.int 2, peer])])])
theorem ssFrom_wrong2 : ¬Law SsFrom (fun a => andV .none (ssFrom a)) := refutedBy ssFrom_iff (me1, V.obj 60, bytesV [0, 0], none) (eqW [("recvfrom_into", [.ok (V.list [.int 2, peer])])])
theorem ssFrom_wrong3 : ¬Law SsFrom (fun a => ssFrom (a.1, a.2.1, a.2.2.1, none)) := refutedBy ssFrom_iff (me1, V.obj 60, bytesV [0, 0], some (V.int 1)) (eqW [("recvfrom_into", [.ok (V.list [.int 2, peer])])])
theorem ssFrom_wrong4 : ¬Law SsFrom (fun a => argM "recvfrom_into" (fun l => l.take 1) (ssFrom a)) := refutedBy ssFrom_iff (me1, V.obj 60, bytesV [0, 0], none) (eqW [("recvfrom_into", [.ok (V.list [.int 2, peer])])])
theorem ssFrom_wrong5 : ¬Law SsFrom (fun a => passL "ValueError" (ssFrom a)) := refutedBy ssFrom_iff (me1, V.obj 60, bytesV [0, 0], none) (eqW [("gettimeout", [.ok (.int 5)])])
theorem ssSendTo_wrong1 : ¬Law SsSendTo (fun a => sk "set_result" (ssSendTo a)) := refutedBy ssSendTo_iff (V.obj 61, V.obj 60, bytesV [1], peer) (eqW [("sendto", [.ok (.int 1)])])
theorem ssSendTo_wrong2 : ¬Law SsSendTo (fun a => argM "sendto" (fun l => l.take 1) (ssSendTo a)) := refutedBy ssSendTo_iff (V.obj 61, V.obj 60, bytesV [1], peer) (eqW [("sendto", [.ok (.int 1)])])
theorem ssSendTo_wrong3 : ¬Law SsSendTo (fun a => argM "set_result" (fun _ => [.none]) (ssSendTo a)) := refutedBy ssSendTo_iff (V.obj 61, V.obj 60, bytesV [1], peer) (eqW [("sendto", [.ok (.int 1)])])
theorem ssSendTo_wrong4 : ¬Law SsSendTo (fun a => hear "done" no (ssSendTo a)) := refutedBy ssSendTo_iff (V.obj 61, V.obj 60, bytesV [1], peer) (eqW [("done", [yes]), ("sendto", [.ok (.int 1)])])
theorem ssSendTo_wrong5 : ¬Law SsSendTo (fun a => sk "set_exception" (ssSendTo a)) := refutedBy ssSendTo_iff (V.obj 61, V.obj 60, bytesV [1], peer) (eqW [("sendto", [ose])])
theorem ssSendTo_wrong6 : ¬Law SsSendTo (fun a => passL "KeyboardInterrupt" (ssSendTo a)) := refutedBy ssSendTo_iff (V.obj 61, V.obj 60, bytesV [1], peer) (eqW [("sendto", [brk])])
theorem ssSendAll_wrong1 : ¬Law SsSendAll (fun a => return .none) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [.ok (.int 1)])])
theorem ssSendAll_wrong2 : ¬Law SsSendAll (fun a => sk "_add_writer" (ssSendAll a)) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [.ok (.int 1)])])
theorem ssSendAll_wrong3 : ¬Law SsSendAll (fun a => argF "memoryview" (fun _ => [bytesV []]) (ssSendAll a)) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [.ok (.int 1)])])
theorem ssSendAll_wrong4 : ¬Law SsSendAll (fun a => sk "_ensure_fd_no_transport" (ssSendAll a)) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [.ok (.int 1)])])
/-- The writer stays after a cancellation. -/
theorem ssSendAll_wrong5 : ¬Law SsSendAll (fun a => sk "add_done_callback" (ssSendAll a)) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [.ok (.int 1)])])
/-- The first byte is sent twice. -/
theorem ssSendAll_wrong6 : ¬Law SsSendAll (fun a => argM "_add_writer" (fun l => l.take 5 ++ [V.list [.int 0]]) (ssSendAll a)) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [.ok (.int 1)])])
theorem ssSendAll_wrong7 : ¬Law SsSendAll (fun a => do let n ← ssTry "send" a.2.1 [a.2.2]; optL n (fun _ => ssSendAll a) (fail (builtinX "BlockingIOError" ["OSError"] (cs "x")))) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [blk])])
theorem ssSendAll_wrong8 : ¬Law SsSendAll (fun a => passL "CancelledError" (ssSendAll a)) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [.ok (.int 1)])] [] [("await", [canc])])
theorem ssSendAll_wrong9 : ¬Law SsSendAll (fun a => do let _ ← (ssSendAll a); return .int 2) := refutedBy ssSendAll_iff (me1, V.obj 60, bytesV [1, 2]) (eqW [("send", [.ok (.int 2)])])
theorem ssSendMore_wrong1 : ¬Law SsSendMore (fun a => sk "send" (ssSendMore a)) := refutedBy ssSendMore_iff ⟨me1, V.obj 61, V.obj 60, V.obj 69, V.obj 65⟩ (eqW [("send", [.ok (.int 1)])] [] [("[]", [.ok (.int 1), o 66]), ("len", [.ok (.int 3)])])
theorem ssSendMore_wrong2 : ¬Law SsSendMore (fun a => sk "[]=" (ssSendMore a)) := refutedBy ssSendMore_iff ⟨me1, V.obj 61, V.obj 60, V.obj 69, V.obj 65⟩ (eqW [("send", [.ok (.int 1)])] [] [("[]", [.ok (.int 1), o 66]), ("len", [.ok (.int 3)])])
/-- It is done too soon. -/
theorem ssSendMore_wrong3 : ¬Law SsSendMore (fun a => hear "send" (.ok (.int 2)) (ssSendMore a)) := refutedBy ssSendMore_iff ⟨me1, V.obj 61, V.obj 60, V.obj 69, V.obj 65⟩ (eqW [("send", [.ok (.int 1)])] [] [("[]", [.ok (.int 1), o 66]), ("len", [.ok (.int 3)])])
theorem ssSendMore_wrong4 : ¬Law SsSendMore (fun a => ssSendMore { a with view := .none }) := refutedBy ssSendMore_iff ⟨me1, V.obj 61, V.obj 60, V.obj 69, V.obj 65⟩ (eqW [("send", [.ok (.int 1)])] [] [("[]", [.ok (.int 1), o 66]), ("len", [.ok (.int 3)])])
theorem ssSendMore_wrong5 : ¬Law SsSendMore (fun a => sk "set_exception" (ssSendMore a)) := refutedBy ssSendMore_iff ⟨me1, V.obj 61, V.obj 60, V.obj 69, V.obj 65⟩ (eqW [("send", [ose])] [] [("[]", [.ok (.int 1), o 66]), ("len", [.ok (.int 3)])])
theorem ssSendMore_wrong6 : ¬Law SsSendMore (fun a => hear "done" no (ssSendMore a)) := refutedBy ssSendMore_iff ⟨me1, V.obj 61, V.obj 60, V.obj 69, V.obj 65⟩ (eqW [("done", [yes]), ("send", [.ok (.int 1)])] [] [("[]", [.ok (.int 1), o 66]), ("len", [.ok (.int 3)])])
theorem ssSendMore_wrong7 : ¬Law SsSendMore (fun a => passL "KeyboardInterrupt" (ssSendMore a)) := refutedBy ssSendMore_iff ⟨me1, V.obj 61, V.obj 60, V.obj 69, V.obj 65⟩ (eqW [("send", [brk])] [] [("[]", [.ok (.int 1), o 66]), ("len", [.ok (.int 3)])])
theorem ssConnect_wrong1 : ¬Law SsConnect (fun a => andV .none (ssConnect a)) := refutedBy ssConnect_iff (me1, V.obj 60, peer) (eqW [] [("family", .ok (.int 1))])
theorem ssConnect_wrong2 : ¬Law SsConnect (fun a => sk "_sock_connect" (ssConnect a)) := refutedBy ssConnect_iff (me1, V.obj 60, peer) (eqW [] [("family", .ok (.int 1))])
theorem ssConnect_wrong3 : ¬Law SsConnect (fun a => ssConnect (a.1, a.2.1, .none)) := refutedBy ssConnect_iff (me1, V.obj 60, peer) (eqW [] [("family", .ok (.int 1))])
/-- The name is not looked up. -/
theorem ssConnect_wrong4 : ¬Law SsConnect (fun a => seeA "family" (.ok (.int 1)) (ssConnect a)) := refutedBy ssConnect_iff (me1, V.obj 60, peer) eqW
theorem ssConnect_wrong5 : ¬Law SsConnect (fun a => passL "CancelledError" (ssConnect a)) := refutedBy ssConnect_iff (me1, V.obj 60, peer) (eqW [] [("family", .ok (.int 1))] [("await", [canc])])
theorem ssConnectNow_wrong1 : ¬Law SsConnectNow (fun a => sk "set_result" (ssConnectNow a)) := refutedBy ssConnectNow_iff (me1, V.obj 61, V.obj 60, peer) eqW
theorem ssConnectNow_wrong2 : ¬Law SsConnectNow (fun a => sk "connect" (ssConnectNow a)) := refutedBy ssConnectNow_iff (me1, V.obj 61, V.obj 60, peer) eqW
theorem ssConnectNow_wrong3 : ¬Law SsConnectNow (fun a => sk "_add_writer" (ssConnectNow a)) := refutedBy ssConnectNow_iff (me1, V.obj 61, V.obj 60, peer) (eqW [("connect", [blk])])
theorem ssConnectNow_wrong4 : ¬Law SsConnectNow (fun a => sk "add_done_callback" (ssConnectNow a)) := refutedBy ssConnectNow_iff (me1, V.obj 61, V.obj 60, peer) (eqW [("connect", [blk])])
theorem ssConnectNow_wrong5 : ¬Law SsConnectNow (fun a => asA "_add_writer" "_add_reader" (ssConnectNow a)) := refutedBy ssConnectNow_iff (me1, V.obj 61, V.obj 60, peer) (eqW [("connect", [blk])])
theorem ssConnectNow_wrong6 : ¬Law SsConnectNow (fun a => sk "set_exception" (ssConnectNow a)) := refutedBy ssConnectNow_iff (me1, V.obj 61, V.obj 60, peer) (eqW [("connect", [ose])])
theorem ssConnectNow_wrong7 : ¬Law SsConnectNow (fun a => passL "KeyboardInterrupt" (ssConnectNow a)) := refutedBy ssConnectNow_iff (me1, V.obj 61, V.obj 60, peer) (eqW [("connect", [brk])])
theorem ssConnected_wrong1 : ¬Law SsConnected (fun a => sk "set_result" (ssConnected a)) := refutedBy ssConnected_iff (V.obj 61, V.obj 60, peer) (eqW [("getsockopt", [.ok (.int 0)])])
/-- A refused connection is there. -/
theorem ssConnected_wrong2 : ¬Law SsConnected (fun a => hear "getsockopt" (.ok (.int 0)) (ssConnected a)) := refutedBy ssConnected_iff (V.obj 61, V.obj 60, peer) (eqW [("getsockopt", [.ok (.int 111)])])
theorem ssConnected_wrong3 : ¬Law SsConnected (fun a => argM "set_exception" (fun _ => [oseV]) (ssConnected a)) := refutedBy ssConnected_iff (V.obj 61, V.obj 60, peer) (eqW [("getsockopt", [.ok (.int 111)])])
theorem ssConnected_wrong4 : ¬Law SsConnected (fun a => argM "getsockopt" (fun _ => [.int 1, .int 3]) (ssConnected a)) := refutedBy ssConnected_iff (V.obj 61, V.obj 60, peer) (eqW [("getsockopt", [.ok (.int 0)])])
/-- The number of EAGAIN ends the waiting. -/
theorem ssConnected_wrong5 : ¬Law SsConnected (fun a => do let r ← (ssConnected a); let _ ← me a.1 "set_exception" [oseV] []; return r) := refutedBy ssConnected_iff (V.obj 61, V.obj 60, peer) (eqW [("getsockopt", [.ok (.int 11)])])
theorem ssConnected_wrong6 : ¬Law SsConnected (fun a => hear "done" no (ssConnected a)) := refutedBy ssConnected_iff (V.obj 61, V.obj 60, peer) (eqW [("done", [yes]), ("getsockopt", [.ok (.int 0)])])
theorem ssAccept_wrong1 : ¬Law SsAccept (fun a => andV .none (ssAccept a)) := refutedBy ssAccept_iff (me1, V.obj 60) eqW
theorem ssAccept_wrong2 : ¬Law SsAccept (fun a => sk "_sock_accept" (ssAccept a)) := refutedBy ssAccept_iff (me1, V.obj 60) eqW
theorem ssAccept_wrong3 : ¬Law SsAccept (fun a => argM "_sock_accept" (fun l => l.reverse) (ssAccept a)) := refutedBy ssAccept_iff (me1, V.obj 60) eqW
theorem ssAccept_wrong4 : ¬Law SsAccept (fun a => passL "ValueError" (ssAccept a)) := refutedBy ssAccept_iff (me1, V.obj 60) (eqW [("gettimeout", [nn])])
/-- The new socket blocks. -/
theorem ssAcceptNow_wrong1 : ¬Law SsAcceptNow (fun a => sk "setblocking" (ssAcceptNow a)) := refutedBy ssAcceptNow_iff (me1, V.obj 61, V.obj 60) (eqW [("accept", [.ok (V.list [.obj 67, peer])])])
/-- The address is lost. -/
theorem ssAcceptNow_wrong2 : ¬Law SsAcceptNow (fun a => argM "set_result" (fun _ => [.obj 67]) (ssAcceptNow a)) := refutedBy ssAcceptNow_iff (me1, V.obj 61, V.obj 60) (eqW [("accept", [.ok (V.list [.obj 67, peer])])])
/-- A connection is taken for a future that is cancelled, and lost. -/
theorem ssAcceptNow_wrong3 : ¬Law SsAcceptNow (fun a => hear "done" no (ssAcceptNow a)) := refutedBy ssAcceptNow_iff (me1, V.obj 61, V.obj 60) (eqW [("done", [yes]), ("accept", [.ok (V.list [.obj 67, peer])])])
theorem ssAcceptNow_wrong4 : ¬Law SsAcceptNow (fun a => sk "_add_reader" (ssAcceptNow a)) := refutedBy ssAcceptNow_iff (me1, V.obj 61, V.obj 60) (eqW [("accept", [blk])])
theorem ssAcceptNow_wrong5 : ¬Law SsAcceptNow (fun a => sk "add_done_callback" (ssAcceptNow a)) := refutedBy ssAcceptNow_iff (me1, V.obj 61, V.obj 60) (eqW [("accept", [blk])])
theorem ssAcceptNow_wrong6 : ¬Law SsAcceptNow (fun a => sk "set_exception" (ssAcceptNow a)) := refutedBy ssAcceptNow_iff (me1, V.obj 61, V.obj 60) (eqW [("accept", [ose])])
theorem ssAcceptNow_wrong7 : ¬Law SsAcceptNow (fun a => passL "KeyboardInterrupt" (ssAcceptNow a)) := refutedBy ssAcceptNow_iff (me1, V.obj 61, V.obj 60) (eqW [("accept", [brk])])
theorem ssNative_wrong1 : ¬Law SsNative (fun a => andV .none (ssNative a)) := refutedBy ssNative_iff ⟨me1, V.obj 70, V.obj 71, V.int 0, V.none⟩ eqW
theorem ssNative_wrong2 : ¬Law SsNative (fun a => sk "resume_reading" (ssNative a)) := refutedBy ssNative_iff ⟨me1, V.obj 70, V.obj 71, V.int 0, V.none⟩ eqW
theorem ssNative_wrong3 : ¬Law SsNative (fun a => sk "_reset_empty_waiter" (ssNative a)) := refutedBy ssNative_iff ⟨me1, V.obj 70, V.obj 71, V.int 0, V.none⟩ eqW
/-- The transport is forgotten. -/
theorem ssNative_wrong4 : ¬Law SsNative (fun a => sk "[]=" (ssNative a)) := refutedBy ssNative_iff ⟨me1, V.obj 70, V.obj 71, V.int 0, V.none⟩ eqW
theorem ssNative_wrong5 : ¬Law SsNative (fun a => nk "sock_sendfile" (ssNative a)) := refutedBy ssNative_iff ⟨me1, V.obj 70, V.obj 71, V.int 0, V.none⟩ eqW
/-- A cancellation leaves the reading paused. -/
theorem ssNative_wrong6 : ¬Law SsNative (fun a => sk "resume_reading" (ssNative a)) := refutedBy ssNative_iff ⟨me1, V.obj 70, V.obj 71, V.int 0, V.none⟩ (eqW [] [] [("await", [ok, canc])])
/-- A transport whose reading was paused before goes on. -/
theorem ssNative_wrong7 : ¬Law SsNative (fun a => hear "is_reading" yes (ssNative a)) := refutedBy ssNative_iff ⟨me1, V.obj 70, V.obj 71, V.int 0, V.none⟩ (eqW [("is_reading", [no])] [] [("bool", [no])])
/-! Shared bodies: the four methods that ask the socket and then wait, their callbacks, and the functions that take the callback away -/
theorem ssOne_wrong1 : ¬Law (SsOne true "recv" "_sock_recv") (fun a => andV .none (ssOne true "recv" "_sock_recv" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv", [.ok (.int 3)])])
theorem ssOne_wrong2 : ¬Law (SsOne true "recv" "_sock_recv") (fun a => ssOne true "recv" "_sock_recv" (a.1, a.2.1, [])) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv", [.ok (.int 3)])])
theorem ssOne_wrong3 : ¬Law (SsOne true "recv" "_sock_recv") (fun a => passL "ValueError" (ssOne true "recv" "_sock_recv" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("gettimeout", [nn])])
theorem ssOne_wrong4 : ¬Law (SsOne true "recv" "_sock_recv") (fun a => sk "add_done_callback" (ssOne true "recv" "_sock_recv" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv", [blk])])
theorem ssOne_wrong5 : ¬Law (SsOne true "recv" "_sock_recv") (fun a => ssOne false "recv" "_sock_recv" a) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv", [blk])])
theorem ssOne_wrong6 : ¬Law (SsOne true "recv" "_sock_recv") (fun a => ssOne true "recv" "_sock_recv_into" a) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv", [blk])])
theorem ssOne_wrong7 : ¬Law (SsOne true "recv" "_sock_recv") (fun a => sk "await" (ssOne true "recv" "_sock_recv" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv", [blk])])
theorem ssOne_wrong8 : ¬Law (SsOne true "recv_into" "_sock_recv_into") (fun a => andV .none (ssOne true "recv_into" "_sock_recv_into" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv_into", [.ok (.int 3)])])
theorem ssOne_wrong9 : ¬Law (SsOne true "recv_into" "_sock_recv_into") (fun a => ssOne true "recv_into" "_sock_recv_into" (a.1, a.2.1, [])) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv_into", [.ok (.int 3)])])
theorem ssOne_wrong10 : ¬Law (SsOne true "recv_into" "_sock_recv_into") (fun a => passL "ValueError" (ssOne true "recv_into" "_sock_recv_into" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("gettimeout", [nn])])
theorem ssOne_wrong11 : ¬Law (SsOne true "recv_into" "_sock_recv_into") (fun a => sk "add_done_callback" (ssOne true "recv_into" "_sock_recv_into" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv_into", [blk])])
theorem ssOne_wrong12 : ¬Law (SsOne true "recv_into" "_sock_recv_into") (fun a => ssOne false "recv_into" "_sock_recv_into" a) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv_into", [blk])])
theorem ssOne_wrong13 : ¬Law (SsOne true "recv_into" "_sock_recv_into") (fun a => ssOne true "recv_into" "_sock_recvfrom" a) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv_into", [blk])])
theorem ssOne_wrong14 : ¬Law (SsOne true "recv_into" "_sock_recv_into") (fun a => sk "await" (ssOne true "recv_into" "_sock_recv_into" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recv_into", [blk])])
theorem ssOne_wrong15 : ¬Law (SsOne true "recvfrom" "_sock_recvfrom") (fun a => andV .none (ssOne true "recvfrom" "_sock_recvfrom" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recvfrom", [.ok (.int 3)])])
theorem ssOne_wrong16 : ¬Law (SsOne true "recvfrom" "_sock_recvfrom") (fun a => ssOne true "recvfrom" "_sock_recvfrom" (a.1, a.2.1, [])) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recvfrom", [.ok (.int 3)])])
theorem ssOne_wrong17 : ¬Law (SsOne true "recvfrom" "_sock_recvfrom") (fun a => passL "ValueError" (ssOne true "recvfrom" "_sock_recvfrom" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("gettimeout", [nn])])
theorem ssOne_wrong18 : ¬Law (SsOne true "recvfrom" "_sock_recvfrom") (fun a => sk "add_done_callback" (ssOne true "recvfrom" "_sock_recvfrom" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recvfrom", [blk])])
theorem ssOne_wrong19 : ¬Law (SsOne true "recvfrom" "_sock_recvfrom") (fun a => ssOne false "recvfrom" "_sock_recvfrom" a) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recvfrom", [blk])])
theorem ssOne_wrong20 : ¬Law (SsOne true "recvfrom" "_sock_recvfrom") (fun a => ssOne true "recvfrom" "_sock_sendto" a) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recvfrom", [blk])])
theorem ssOne_wrong21 : ¬Law (SsOne true "recvfrom" "_sock_recvfrom") (fun a => sk "await" (ssOne true "recvfrom" "_sock_recvfrom" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("recvfrom", [blk])])
theorem ssOne_wrong22 : ¬Law (SsOne false "sendto" "_sock_sendto") (fun a => andV .none (ssOne false "sendto" "_sock_sendto" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("sendto", [.ok (.int 3)])])
theorem ssOne_wrong23 : ¬Law (SsOne false "sendto" "_sock_sendto") (fun a => ssOne false "sendto" "_sock_sendto" (a.1, a.2.1, [])) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("sendto", [.ok (.int 3)])])
theorem ssOne_wrong24 : ¬Law (SsOne false "sendto" "_sock_sendto") (fun a => passL "ValueError" (ssOne false "sendto" "_sock_sendto" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("gettimeout", [nn])])
theorem ssOne_wrong25 : ¬Law (SsOne false "sendto" "_sock_sendto") (fun a => sk "add_done_callback" (ssOne false "sendto" "_sock_sendto" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("sendto", [blk])])
theorem ssOne_wrong26 : ¬Law (SsOne false "sendto" "_sock_sendto") (fun a => ssOne true "sendto" "_sock_sendto" a) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("sendto", [blk])])
theorem ssOne_wrong27 : ¬Law (SsOne false "sendto" "_sock_sendto") (fun a => ssOne false "sendto" "_sock_recv" a) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("sendto", [blk])])
theorem ssOne_wrong28 : ¬Law (SsOne false "sendto" "_sock_sendto") (fun a => sk "await" (ssOne false "sendto" "_sock_sendto" a)) := refutedBy ssOne_iff (me1, V.obj 60, [V.int 5]) (eqW [("sendto", [blk])])
theorem ssStep_wrong29 : ¬Law (SsStep "recv") (fun a => sk "set_result" (ssStep "recv" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv", [.ok (.int 3)])])
theorem ssStep_wrong30 : ¬Law (SsStep "recv") (fun a => argM "set_result" (fun _ => [.none]) (ssStep "recv" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv", [.ok (.int 3)])])
theorem ssStep_wrong31 : ¬Law (SsStep "recv") (fun a => hear "done" no (ssStep "recv" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("done", [yes]), ("recv", [.ok (.int 3)])])
theorem ssStep_wrong32 : ¬Law (SsStep "recv") (fun a => sk "set_exception" (ssStep "recv" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv", [ose])])
theorem ssStep_wrong33 : ¬Law (SsStep "recv") (fun a => passL "KeyboardInterrupt" (ssStep "recv" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv", [brk])])
theorem ssStep_wrong34 : ¬Law (SsStep "recv") (fun a => do let r ← (ssStep "recv" a); let _ ← me a.1 "set_result" [bytesV []] []; return r) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv", [blk])])
theorem ssStep_wrong35 : ¬Law (SsStep "recv_into") (fun a => sk "set_result" (ssStep "recv_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv_into", [.ok (.int 3)])])
theorem ssStep_wrong36 : ¬Law (SsStep "recv_into") (fun a => argM "set_result" (fun _ => [.none]) (ssStep "recv_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv_into", [.ok (.int 3)])])
theorem ssStep_wrong37 : ¬Law (SsStep "recv_into") (fun a => hear "done" no (ssStep "recv_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("done", [yes]), ("recv_into", [.ok (.int 3)])])
theorem ssStep_wrong38 : ¬Law (SsStep "recv_into") (fun a => sk "set_exception" (ssStep "recv_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv_into", [ose])])
theorem ssStep_wrong39 : ¬Law (SsStep "recv_into") (fun a => passL "KeyboardInterrupt" (ssStep "recv_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv_into", [brk])])
theorem ssStep_wrong40 : ¬Law (SsStep "recv_into") (fun a => do let r ← (ssStep "recv_into" a); let _ ← me a.1 "set_result" [bytesV []] []; return r) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recv_into", [blk])])
theorem ssStep_wrong41 : ¬Law (SsStep "recvfrom") (fun a => sk "set_result" (ssStep "recvfrom" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom", [.ok (.int 3)])])
theorem ssStep_wrong42 : ¬Law (SsStep "recvfrom") (fun a => argM "set_result" (fun _ => [.none]) (ssStep "recvfrom" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom", [.ok (.int 3)])])
theorem ssStep_wrong43 : ¬Law (SsStep "recvfrom") (fun a => hear "done" no (ssStep "recvfrom" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("done", [yes]), ("recvfrom", [.ok (.int 3)])])
theorem ssStep_wrong44 : ¬Law (SsStep "recvfrom") (fun a => sk "set_exception" (ssStep "recvfrom" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom", [ose])])
theorem ssStep_wrong45 : ¬Law (SsStep "recvfrom") (fun a => passL "KeyboardInterrupt" (ssStep "recvfrom" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom", [brk])])
theorem ssStep_wrong46 : ¬Law (SsStep "recvfrom") (fun a => do let r ← (ssStep "recvfrom" a); let _ ← me a.1 "set_result" [bytesV []] []; return r) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom", [blk])])
theorem ssStep_wrong47 : ¬Law (SsStep "recvfrom_into") (fun a => sk "set_result" (ssStep "recvfrom_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom_into", [.ok (.int 3)])])
theorem ssStep_wrong48 : ¬Law (SsStep "recvfrom_into") (fun a => argM "set_result" (fun _ => [.none]) (ssStep "recvfrom_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom_into", [.ok (.int 3)])])
theorem ssStep_wrong49 : ¬Law (SsStep "recvfrom_into") (fun a => hear "done" no (ssStep "recvfrom_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("done", [yes]), ("recvfrom_into", [.ok (.int 3)])])
theorem ssStep_wrong50 : ¬Law (SsStep "recvfrom_into") (fun a => sk "set_exception" (ssStep "recvfrom_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom_into", [ose])])
theorem ssStep_wrong51 : ¬Law (SsStep "recvfrom_into") (fun a => passL "KeyboardInterrupt" (ssStep "recvfrom_into" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom_into", [brk])])
theorem ssStep_wrong52 : ¬Law (SsStep "recvfrom_into") (fun a => do let r ← (ssStep "recvfrom_into" a); let _ ← me a.1 "set_result" [bytesV []] []; return r) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("recvfrom_into", [blk])])
theorem ssStep_wrong53 : ¬Law (SsStep "sendto") (fun a => sk "set_result" (ssStep "sendto" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("sendto", [.ok (.int 3)])])
theorem ssStep_wrong54 : ¬Law (SsStep "sendto") (fun a => argM "set_result" (fun _ => [.none]) (ssStep "sendto" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("sendto", [.ok (.int 3)])])
theorem ssStep_wrong55 : ¬Law (SsStep "sendto") (fun a => hear "done" no (ssStep "sendto" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("done", [yes]), ("sendto", [.ok (.int 3)])])
theorem ssStep_wrong56 : ¬Law (SsStep "sendto") (fun a => sk "set_exception" (ssStep "sendto" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("sendto", [ose])])
theorem ssStep_wrong57 : ¬Law (SsStep "sendto") (fun a => passL "KeyboardInterrupt" (ssStep "sendto" a)) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("sendto", [brk])])
theorem ssStep_wrong58 : ¬Law (SsStep "sendto") (fun a => do let r ← (ssStep "sendto" a); let _ ← me a.1 "set_result" [bytesV []] []; return r) := refutedBy ssStep_iff (V.obj 61, V.obj 60, [V.int 5]) (eqW [("sendto", [blk])])
theorem ssDone_wrong59 : ¬Law (SsDone true) (fun a => sk "remove_reader" (ssDone true a)) := refutedBy ssDone_iff (me1, V.int 5, V.obj 61, some (V.obj 68)) eqW
theorem ssDone_wrong60 : ¬Law (SsDone true) (fun a => asA "remove_reader" "remove_writer" (ssDone true a)) := refutedBy ssDone_iff (me1, V.int 5, V.obj 61, some (V.obj 68)) eqW
theorem ssDone_wrong61 : ¬Law (SsDone true) (fun a => hear "cancelled" no (ssDone true a)) := refutedBy ssDone_iff (me1, V.int 5, V.obj 61, some (V.obj 68)) (eqW [("cancelled", [yes])])
theorem ssDone_wrong62 : ¬Law (SsDone true) (fun a => whenL a.2.2.2.isSome (do let _ ← (ssDone true a); return ()) >>= fun _ => return .none) := refutedBy ssDone_iff (me1, V.int 5, V.obj 61, none) eqW
theorem ssDone_wrong63 : ¬Law (SsDone false) (fun a => sk "remove_writer" (ssDone false a)) := refutedBy ssDone_iff (me1, V.int 5, V.obj 61, some (V.obj 68)) eqW
theorem ssDone_wrong64 : ¬Law (SsDone false) (fun a => asA "remove_writer" "remove_reader" (ssDone false a)) := refutedBy ssDone_iff (me1, V.int 5, V.obj 61, some (V.obj 68)) eqW
theorem ssDone_wrong65 : ¬Law (SsDone false) (fun a => hear "cancelled" no (ssDone false a)) := refutedBy ssDone_iff (me1, V.int 5, V.obj 61, some (V.obj 68)) (eqW [("cancelled", [yes])])
theorem ssDone_wrong66 : ¬Law (SsDone false) (fun a => whenL a.2.2.2.isSome (do let _ ← (ssDone false a); return ()) >>= fun _ => return .none) := refutedBy ssDone_iff (me1, V.int 5, V.obj 61, none) eqW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
