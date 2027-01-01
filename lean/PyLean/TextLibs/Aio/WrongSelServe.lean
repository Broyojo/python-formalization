import PyLean.TextLibs.Aio.SelServe
import PyLean.TextLibs.Aio.WrongSelTrans

/-! Lib/asyncio/selector_events.py, the connections that are accepted: wrong functions that the laws of Aio/SelServe.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- accept() gives the connection 70 with an address and then would block; the protocol is 71, the future 61 and the transport 72. -/
def svW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := wtW (ms ++ [("accept", [.ok (V.list [.obj 70, peer]), blk]), ("copy", [o 75]), ("_accept_connection2", [o 76]), ("_make_ssl_transport", [o 72]), ("_make_socket_transport", [o 72])]) x
  (fs ++ [("errno", [.ok (.int 24)]), ("sslproto.SSLProtocol", [o 73]), ("_SelectorSocketTransport", [o 72]), ("_SelectorDatagramTransport", [o 74]), ("()", [o 71])])
theorem svSock_wrong1 : ¬Law SvSock (fun a => sk "_ensure_fd_no_transport" (svSock a)) := refutedBy svSock_iff ⟨me1, V.obj 70, V.obj 71, none, none, none, none⟩ svW
theorem svSock_wrong2 : ¬Law SvSock (fun a => nk "_SelectorSocketTransport" (svSock a)) := refutedBy svSock_iff ⟨me1, V.obj 70, V.obj 71, none, none, none, none⟩ svW
theorem svSock_wrong3 : ¬Law SvSock (fun a => svSock { a with waiter := some (dflt a.waiter (.obj 9)) }) := refutedBy svSock_iff ⟨me1, V.obj 70, V.obj 71, none, none, none, none⟩ svW
theorem svSock_wrong4 : ¬Law SvSock (fun a => argF "_SelectorSocketTransport" (fun l => l.take 4) (svSock a)) := refutedBy svSock_iff ⟨me1, V.obj 70, V.obj 71, none, none, none, none⟩ svW
theorem svSock_wrong5 : ¬Law SvSock (fun a => andV .none (svSock a)) := refutedBy svSock_iff ⟨me1, V.obj 70, V.obj 71, none, none, none, none⟩ svW
theorem svTls_wrong1 : ¬Law SvTls (fun a => sk "_ensure_fd_no_transport" (svTls a)) := refutedBy svTls_iff ⟨me1, V.obj 70, V.obj 71, V.obj 77, none, none, none, none, none, none, none, none⟩ svW
/-- No limit of time for the handshake when none is given -/
theorem svTls_wrong2 : ¬Law SvTls (fun a => svTls { a with shake := some (dflt a.shake .none) }) := refutedBy svTls_iff ⟨me1, V.obj 70, V.obj 71, V.obj 77, none, none, none, none, none, none, none, none⟩ svW
theorem svTls_wrong3 : ¬Law SvTls (fun a => svTls { a with shut := some (dflt a.shut shakeV) }) := refutedBy svTls_iff ⟨me1, V.obj 70, V.obj 71, V.obj 77, none, none, none, none, none, none, none, none⟩ svW
theorem svTls_wrong4 : ¬Law SvTls (fun a => svTls { a with side := some (dflt a.side (.bool true)) }) := refutedBy svTls_iff ⟨me1, V.obj 70, V.obj 71, V.obj 77, none, none, none, none, none, none, none, none⟩ svW
/-- The protocol in the place of the transport of the user -/
theorem svTls_wrong5 : ¬Law SvTls (fun a => andV (.obj 73) (svTls a)) := refutedBy svTls_iff ⟨me1, V.obj 70, V.obj 71, V.obj 77, none, none, none, none, none, none, none, none⟩ svW
theorem svTls_wrong6 : ¬Law SvTls (fun a => nk "_SelectorSocketTransport" (svTls a)) := refutedBy svTls_iff ⟨me1, V.obj 70, V.obj 71, V.obj 77, none, none, none, none, none, none, none, none⟩ svW
/-- The bytes go to the user without TLS. -/
theorem svTls_wrong7 : ¬Law SvTls (fun a => argF "_SelectorSocketTransport" (fun _ => [me1, .obj 70, .obj 71]) (svTls a)) := refutedBy svTls_iff ⟨me1, V.obj 70, V.obj 71, V.obj 77, none, none, none, none, none, none, none, none⟩ svW
theorem svGram_wrong1 : ¬Law SvGram (fun a => sk "_ensure_fd_no_transport" (svGram a)) := refutedBy svGram_iff ⟨me1, V.obj 70, V.obj 71, none, none, none⟩ svW
theorem svGram_wrong2 : ¬Law SvGram (fun a => svGram { a with address := some (dflt a.address peer) }) := refutedBy svGram_iff ⟨me1, V.obj 70, V.obj 71, none, none, none⟩ svW
theorem svGram_wrong3 : ¬Law SvGram (fun a => argF "_SelectorDatagramTransport" (fun l => l.take 3) (svGram a)) := refutedBy svGram_iff ⟨me1, V.obj 70, V.obj 71, none, none, none⟩ svW
theorem svGram_wrong4 : ¬Law SvGram (fun a => andV .none (svGram a)) := refutedBy svGram_iff ⟨me1, V.obj 70, V.obj 71, none, none, none⟩ svW
theorem svHear_wrong1 : ¬Law SvHear (fun a => sk "_add_reader" (svHear a)) := refutedBy svHear_iff ⟨me1, V.obj 77, V.obj 60, none, none, none, none, none, none⟩ svW
theorem svHear_wrong2 : ¬Law SvHear (fun a => svHear { a with backlog := some (dflt a.backlog (.int 0)) }) := refutedBy svHear_iff ⟨me1, V.obj 77, V.obj 60, none, none, none, none, none, none⟩ svW
theorem svHear_wrong3 : ¬Law SvHear (fun a => svHear { a with shake := some (dflt a.shake .none) }) := refutedBy svHear_iff ⟨me1, V.obj 77, V.obj 60, none, none, none, none, none, none⟩ svW
/-- The context is lost. -/
theorem svHear_wrong4 : ¬Law SvHear (fun a => argM "_add_reader" (fun l => l.take 9) (svHear a)) := refutedBy svHear_iff ⟨me1, V.obj 77, V.obj 60, none, none, none, none, none, none⟩ svW
theorem svHear_wrong5 : ¬Law SvHear (fun a => andV (.int 1) (svHear a)) := refutedBy svHear_iff ⟨me1, V.obj 77, V.obj 60, none, none, none, none, none, none⟩ svW
/-- One connection for each call -/
theorem svAccept_wrong1 : ¬Law SvAccept (fun a => svAccept { a with backlog := some (.int 0) }) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ (svW [("accept", [.ok (V.list [.obj 70, peer])])])
/-- One more than backlog + 1 -/
theorem svAccept_wrong2 : ¬Law SvAccept (fun a => svAccept { a with backlog := some (.int 2) }) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ (svW [("accept", [.ok (V.list [.obj 70, peer])])])
theorem svAccept_wrong3 : ¬Law SvAccept (fun a => svAccept { a with backlog := some (dflt a.backlog (.int 0)) }) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, none, none, none, none⟩ svW
theorem svAccept_wrong4 : ¬Law SvAccept (fun a => sk "setblocking" (svAccept a)) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ svW
theorem svAccept_wrong5 : ¬Law SvAccept (fun a => sk "create_task" (svAccept a)) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ svW
/-- The task has no context of its own. -/
theorem svAccept_wrong6 : ¬Law SvAccept (fun a => nk "create_task" (svAccept a)) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ svW
/-- The server does not listen again. -/
theorem svAccept_wrong7 : ¬Law SvAccept (fun a => sk "call_later" (svAccept a)) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ (svW [("accept", [ose, blk])])
theorem svAccept_wrong8 : ¬Law SvAccept (fun a => sk "_remove_reader" (svAccept a)) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ (svW [("accept", [ose, blk])])
theorem svAccept_wrong9 : ¬Law SvAccept (fun a => passL "OSError" (svAccept a)) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ (svW [("accept", [ose])] [] [("errno", [.ok (.int 22)])])
theorem svAccept_wrong10 : ¬Law SvAccept (fun a => hear "accept" blk (svAccept a)) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 1), none, none, none⟩ (svW [("accept", [oops "ConnectionAbortedError" ["ConnectionError", "OSError"], .ok (V.list [.obj 70, peer])])] [] [("errno", [.ok (.int 22)])])
theorem svAccept_wrong11 : ¬Law SvAccept (fun a => sk "copy" (svAccept a)) := refutedBy svAccept_iff ⟨me1, V.obj 77, V.obj 60, none, none, some (.int 0), none, none, some (V.obj 78)⟩ svW
theorem svTwo_wrong1 : ¬Law SvTwo (fun a => sk "create_future" (svTwo a)) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, none, none, none, none, none⟩ svW
/-- TLS without being asked for it -/
theorem svTwo_wrong2 : ¬Law SvTwo (fun a => svTwo { a with ssl := some (.obj 5) }) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, none, none, none, none, none⟩ svW
theorem svTwo_wrong3 : ¬Law SvTwo (fun a => svTwo { a with ssl := none }) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, some (V.obj 5), none, none, none, none⟩ svW
/-- The socket stays open when the handshake fails. -/
theorem svTwo_wrong4 : ¬Law SvTwo (fun a => sk "close" (svTwo a)) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, none, none, none, none, none⟩ (svW [] [] [("await", [ose])])
theorem svTwo_wrong5 : ¬Law SvTwo (fun a => sk "call_exception_handler" (svTwo a)) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, none, none, none, none, none⟩ (svW [] [] [("await", [ose])])
/-- The handler is told without the debug mode. -/
theorem svTwo_wrong6 : ¬Law SvTwo (fun a => seeA "_debug" yes (svTwo a)) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, none, none, none, none, none⟩ (svW [] [("_debug", no)] [("await", [ose])])
theorem svTwo_wrong7 : ¬Law SvTwo (fun a => do let _ ← (svTwo a); fail (builtinX "CancelledError" [] [])) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, none, none, none, none, none⟩ (svW [] [] [("await", [canc])])
theorem svTwo_wrong8 : ¬Law SvTwo (fun a => passL "KeyboardInterrupt" (svTwo a)) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, none, none, none, none, none⟩ (svW [] [] [("await", [brk])])
theorem svTwo_wrong9 : ¬Law SvTwo (fun a => svTwo { a with shake := some (dflt a.shake .none) }) := refutedBy svTwo_iff ⟨me1, V.obj 77, V.obj 70, V.obj 79, some (V.obj 5), none, none, none, none⟩ svW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
