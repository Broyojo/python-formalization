import PyLean.TextLibs.Aio.ProLoop
import PyLean.TextLibs.Aio.WrongProGram

/-! Lib/asyncio/proactor_events.py, BaseProactorEventLoop: wrong functions that the laws of Aio/ProLoop.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The proactor is the object 75, the two ends of the self-pipe are 21 and 22, the dict of the accepting futures is 65; the thread 66 is the main one. -/
def qlW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := pqW (ms ++ [("recv", [o 70]), ("accept", [o 67]), ("values", [.ok (V.list [.obj 68, .obj 69])]), ("pop", [o 68]), ("sendfile", [o 64]), ("st_size", [.ok (.int 10)]), ("connect", [o 64]), ("recvfrom_into", [o 64]), ("call_exception_handler", [nn])])
  (x ++ [("_accept_futures", o 65), ("_self_reading_future", o 70), ("_loop_self_reading", o 76), ("st_size", .ok (.int 10)), ("_app_transport", o 96)]) (fs ++ [("threading.current_thread", [o 66]), ("threading.main_thread", [o 66]), ("os.fstat", [o 63]), ("_ProactorSocketTransport", [o 50]), ("_ProactorDatagramTransport", [o 51]), ("sslproto.SSLProtocol", [o 52]), ("_ProactorDuplexPipeTransport", [o 53]), ("_ProactorReadPipeTransport", [o 54]), ("_ProactorWritePipeTransport", [o 55])])
/-- Not in debug mode -/
def qlQ (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := qlW ms (x ++ [("_debug", no)]) fs
def plA : ProMakeBy := ⟨me1, .obj 60, .obj 16, none, none, none, none⟩
def plT : SvTlsBy := ⟨me1, .obj 60, .obj 16, .obj 85, none, none, none, none, none, none, none, none⟩
def plG : SvGramBy := ⟨me1, .obj 60, .obj 16, none, none, none⟩
def plP : ProPipeBy := ⟨me1, .obj 60, .obj 16, none, none⟩
def plF : ProFileBy := ⟨me1, .obj 60, .obj 62, 2, none⟩
def plN : ProNativeBy := ⟨me1, .obj 50, .obj 62, .int 2, .none⟩
def plS : ProServeBy := ⟨me1, .obj 15, .obj 60, none, none, none, none, none, none⟩
def plL : ProLoopBy := ⟨me1, .obj 15, .obj 60, .none, .obj 17, .int 5, .int 6⟩
def conA : A := .ok (V.list [.obj 61, peer])
theorem qlInit_wrong1 : ¬Law QlInit (fun a => sk "set_loop" (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
theorem qlInit_wrong2 : ¬Law QlInit (fun a => ns "_proactor" (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
theorem qlInit_wrong3 : ¬Law QlInit (fun a => ns "_selector" (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
theorem qlInit_wrong4 : ¬Law QlInit (fun a => ns "_self_reading_future" (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
theorem qlInit_wrong5 : ¬Law QlInit (fun a => ns "_accept_futures" (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
theorem qlInit_wrong6 : ¬Law QlInit (fun a => sk "_make_self_pipe" (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
/-- A signal does not wake the loop. -/
theorem qlInit_wrong7 : ¬Law QlInit (fun a => sk "signal.set_wakeup_fd" (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
theorem qlInit_wrong8 : ¬Law QlInit (fun a => argF "signal.set_wakeup_fd" (fun _ => [.int (-1)]) (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
/-- In another thread set_wakeup_fd() raises. -/
theorem qlInit_wrong9 : ¬Law QlInit (fun a => hear "threading.current_thread" (o 66) (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) (qlW [] [] [("threading.current_thread", [o 67])])
theorem qlInit_wrong10 : ¬Law QlInit (fun a => sk "logger.debug" (qlInit a)) := refutedBy qlInit_iff (me1, V.obj 75) qlW
theorem qlClose_wrong1 : ¬Law QlClose (fun a => sk "signal.set_wakeup_fd" (qlClose a)) := refutedBy qlClose_iff me1 qlW
theorem qlClose_wrong2 : ¬Law QlClose (fun a => sk "_stop_accept_futures" (qlClose a)) := refutedBy qlClose_iff me1 qlW
theorem qlClose_wrong3 : ¬Law QlClose (fun a => sk "_close_self_pipe" (qlClose a)) := refutedBy qlClose_iff me1 qlW
/-- The proactor stays open. -/
theorem qlClose_wrong4 : ¬Law QlClose (fun a => sk "close" (qlClose a)) := refutedBy qlClose_iff me1 qlW
theorem qlClose_wrong5 : ¬Law QlClose (fun a => ns "_proactor" (qlClose a)) := refutedBy qlClose_iff me1 qlW
theorem qlClose_wrong6 : ¬Law QlClose (fun a => ns "_selector" (qlClose a)) := refutedBy qlClose_iff me1 qlW
theorem qlClose_wrong7 : ¬Law QlClose (fun a => ns "_closed" (qlClose a)) := refutedBy qlClose_iff me1 qlW
theorem qlClose_wrong8 : ¬Law QlClose (fun a => hear "is_running" no (qlClose a)) := refutedBy qlClose_iff me1 (qlW [("is_running", [yes])])
theorem qlClose_wrong9 : ¬Law QlClose (fun a => hear "is_closed" no (qlClose a)) := refutedBy qlClose_iff me1 (qlW [("is_closed", [yes])])
theorem qlPipeEnd_wrong1 : ¬Law QlPipeEnd (fun a => sk "cancel" (qlPipeEnd a)) := refutedBy qlPipeEnd_iff me1 qlW
theorem qlPipeEnd_wrong2 : ¬Law QlPipeEnd (fun a => ns "_self_reading_future" (qlPipeEnd a)) := refutedBy qlPipeEnd_iff me1 qlW
theorem qlPipeEnd_wrong3 : ¬Law QlPipeEnd (fun a => sk "close" (qlPipeEnd a)) := refutedBy qlPipeEnd_iff me1 qlW
theorem qlPipeEnd_wrong4 : ¬Law QlPipeEnd (fun a => ns "_ssock" (qlPipeEnd a)) := refutedBy qlPipeEnd_iff me1 qlW
theorem qlPipeEnd_wrong5 : ¬Law QlPipeEnd (fun a => ns "_csock" (qlPipeEnd a)) := refutedBy qlPipeEnd_iff me1 qlW
theorem qlPipeEnd_wrong6 : ¬Law QlPipeEnd (fun a => ns "_internal_fds" (qlPipeEnd a)) := refutedBy qlPipeEnd_iff me1 qlW
theorem qlPipeEnd_wrong7 : ¬Law QlPipeEnd (fun a => seeA "_self_reading_future" nn (qlPipeEnd a)) := refutedBy qlPipeEnd_iff me1 qlW
theorem qlPipe_wrong1 : ¬Law QlPipe (fun a => sk "setblocking" (qlPipe a)) := refutedBy qlPipe_iff me1 qlW
theorem qlPipe_wrong2 : ¬Law QlPipe (fun a => argM "setblocking" (fun _ => [.bool true]) (qlPipe a)) := refutedBy qlPipe_iff me1 qlW
theorem qlPipe_wrong3 : ¬Law QlPipe (fun a => ns "_csock" (qlPipe a)) := refutedBy qlPipe_iff me1 qlW
theorem qlPipe_wrong4 : ¬Law QlPipe (fun a => ns "_internal_fds" (qlPipe a)) := refutedBy qlPipe_iff me1 qlW
theorem qlPipe_wrong5 : ¬Law QlPipe (fun a => setTo "_ssock" (.obj 22) (qlPipe a)) := refutedBy qlPipe_iff me1 qlW
/-- The loop is woken once only. -/
theorem qlSelf_wrong1 : ¬Law QlSelf (fun a => sk "recv" (qlSelf a)) := refutedBy qlSelf_iff (me1, some (V.obj 70)) qlW
theorem qlSelf_wrong2 : ¬Law QlSelf (fun a => argM "recv" (fun l => [l.headD .none, .int 1]) (qlSelf a)) := refutedBy qlSelf_iff (me1, some (V.obj 70)) qlW
theorem qlSelf_wrong3 : ¬Law QlSelf (fun a => ns "_self_reading_future" (qlSelf a)) := refutedBy qlSelf_iff (me1, some (V.obj 70)) qlW
theorem qlSelf_wrong4 : ¬Law QlSelf (fun a => sk "add_done_callback" (qlSelf a)) := refutedBy qlSelf_iff (me1, some (V.obj 70)) qlW
theorem qlSelf_wrong5 : ¬Law QlSelf (fun a => sk "result" (qlSelf a)) := refutedBy qlSelf_iff (me1, some (V.obj 70)) qlW
/-- A second reader beside the first -/
theorem qlSelf_wrong6 : ¬Law QlSelf (fun a => seeA "_self_reading_future" (o 70) (qlSelf a)) := refutedBy qlSelf_iff (me1, some (V.obj 70)) (qlW [] [("_self_reading_future", o 71)])
theorem qlSelf_wrong7 : ¬Law QlSelf (fun a => sk "call_exception_handler" (qlSelf a)) := refutedBy qlSelf_iff (me1, some (V.obj 70)) (qlW [("result", [ose])])
theorem qlSelf_wrong8 : ¬Law QlSelf (fun a => passL "SystemExit" (qlSelf a)) := refutedBy qlSelf_iff (me1, some (V.obj 70)) (qlW [("result", [oops "SystemExit"])])
theorem qlWake_wrong1 : ¬Law QlWake (fun a => sk "send" (qlWake a)) := refutedBy qlWake_iff me1 qlW
theorem qlWake_wrong2 : ¬Law QlWake (fun a => argM "send" (fun _ => [bytesV [1]]) (qlWake a)) := refutedBy qlWake_iff me1 qlW
theorem qlWake_wrong3 : ¬Law QlWake (fun a => argM "send" (fun _ => [bytesV []]) (qlWake a)) := refutedBy qlWake_iff me1 qlW
theorem qlWake_wrong4 : ¬Law QlWake (fun a => sk "logger.debug" (qlWake a)) := refutedBy qlWake_iff me1 (qlW [("send", [ose])])
theorem qlWake_wrong5 : ¬Law QlWake (fun a => passL "ValueError" (qlWake a)) := refutedBy qlWake_iff me1 (qlW [("send", [oops "ValueError"])])
theorem qlWake_wrong6 : ¬Law QlWake (fun a => nk "logger.debug" (qlWake a)) := refutedBy qlWake_iff me1 (qlW [("send", [ose])])
theorem qlEvents_wrong1 : ¬Law QlEvents (fun a => return a.2) := refutedBy qlEvents_iff (me1, V.obj 5) qlW
theorem qlEvents_wrong2 : ¬Law QlEvents (fun a => fail notImplX) := refutedBy qlEvents_iff (me1, V.obj 5) qlW
theorem qlEvents_wrong3 : ¬Law QlEvents (fun a => do let r ← (qlEvents a); let _ ← rd a.1 "_ready"; return r) := refutedBy qlEvents_iff (me1, V.obj 5) qlW
theorem qlSocket_wrong1 : ¬Law QlSocket (fun a => qlSocket { a with server := none }) := refutedBy qlSocket_iff ({ plA with server := some (.obj 17) }) qlW
theorem qlSocket_wrong2 : ¬Law QlSocket (fun a => qlSocket { a with extra := none }) := refutedBy qlSocket_iff ({ plA with extra := some (.obj 19) }) qlW
theorem qlSocket_wrong3 : ¬Law QlSocket (fun a => qlSocket { a with waiter := none }) := refutedBy qlSocket_iff ({ plA with waiter := some (.obj 20) }) qlW
theorem qlSocket_wrong4 : ¬Law QlSocket (fun a => argF "_ProactorSocketTransport" (fun l => l.take 3) (qlSocket a)) := refutedBy qlSocket_iff plA qlW
/-- The context is handed on. -/
theorem qlSocket_wrong5 : ¬Law QlSocket (fun a => argF "_ProactorSocketTransport" (fun l => l ++ [dflt a.context .none]) (qlSocket a)) := refutedBy qlSocket_iff plA qlW
theorem qlSocket_wrong6 : ¬Law QlSocket (fun a => andV .none (qlSocket a)) := refutedBy qlSocket_iff plA qlW
theorem qlTls_wrong1 : ¬Law QlTls (fun a => qlTls { a with side := some (dflt a.side (.bool true)) }) := refutedBy qlTls_iff plT qlW
theorem qlTls_wrong2 : ¬Law QlTls (fun a => qlTls { a with shake := none }) := refutedBy qlTls_iff ({ plT with shake := some (.int 5) }) qlW
theorem qlTls_wrong3 : ¬Law QlTls (fun a => qlTls { a with shut := none }) := refutedBy qlTls_iff ({ plT with shut := some (.int 5) }) qlW
theorem qlTls_wrong4 : ¬Law QlTls (fun a => qlTls { a with host := none }) := refutedBy qlTls_iff ({ plT with host := some (st "h") }) qlW
theorem qlTls_wrong5 : ¬Law QlTls (fun a => sk "_ProactorSocketTransport" (qlTls a)) := refutedBy qlTls_iff plT qlW
/-- The transport below the TLS connection -/
theorem qlTls_wrong6 : ¬Law QlTls (fun a => do let _ ← (qlTls a); return .obj 50) := refutedBy qlTls_iff plT qlW
theorem qlTls_wrong7 : ¬Law QlTls (fun a => nk "_ProactorSocketTransport" (qlTls a)) := refutedBy qlTls_iff plT qlW
theorem qlGram_wrong1 : ¬Law QlGram (fun a => qlGram { a with address := none }) := refutedBy qlGram_iff ({ plG with address := some peer }) qlW
theorem qlGram_wrong2 : ¬Law QlGram (fun a => qlGram { a with waiter := none }) := refutedBy qlGram_iff ({ plG with waiter := some (.obj 20) }) qlW
theorem qlGram_wrong3 : ¬Law QlGram (fun a => qlGram { a with extra := none }) := refutedBy qlGram_iff ({ plG with extra := some (.obj 19) }) qlW
theorem qlGram_wrong4 : ¬Law QlGram (fun a => andV .none (qlGram a)) := refutedBy qlGram_iff plG qlW
theorem qlPipeOf_wrong1 : ¬Law (QlPipeOf "_ProactorDuplexPipeTransport") (fun a => qlPipeOf "_ProactorSocketTransport" a) := refutedBy (qlPipeOf_iff (n := "_ProactorDuplexPipeTransport")) plP qlW
theorem qlPipeOf_wrong2 : ¬Law (QlPipeOf "_ProactorDuplexPipeTransport") (fun a => qlPipeOf "_ProactorDuplexPipeTransport" { a with waiter := none }) := refutedBy (qlPipeOf_iff (n := "_ProactorDuplexPipeTransport")) ({ plP with waiter := some (.obj 20) }) qlW
theorem qlPipeOf_wrong3 : ¬Law (QlPipeOf "_ProactorDuplexPipeTransport") (fun a => qlPipeOf "_ProactorDuplexPipeTransport" { a with extra := none }) := refutedBy (qlPipeOf_iff (n := "_ProactorDuplexPipeTransport")) ({ plP with extra := some (.obj 19) }) qlW
theorem qlPipeOf_wrong4 : ¬Law (QlPipeOf "_ProactorDuplexPipeTransport") (fun a => andV .none (qlPipeOf "_ProactorDuplexPipeTransport" a)) := refutedBy (qlPipeOf_iff (n := "_ProactorDuplexPipeTransport")) plP qlW
theorem qlPipeOf_wrong5 : ¬Law (QlPipeOf "_ProactorReadPipeTransport") (fun a => qlPipeOf "_ProactorDuplexPipeTransport" a) := refutedBy (qlPipeOf_iff (n := "_ProactorReadPipeTransport")) plP qlW
theorem qlPipeOf_wrong6 : ¬Law (QlPipeOf "_ProactorReadPipeTransport") (fun a => qlPipeOf "_ProactorReadPipeTransport" { a with waiter := none }) := refutedBy (qlPipeOf_iff (n := "_ProactorReadPipeTransport")) ({ plP with waiter := some (.obj 20) }) qlW
theorem qlPipeOf_wrong7 : ¬Law (QlPipeOf "_ProactorReadPipeTransport") (fun a => andV .none (qlPipeOf "_ProactorReadPipeTransport" a)) := refutedBy (qlPipeOf_iff (n := "_ProactorReadPipeTransport")) plP qlW
theorem qlPipeOf_wrong8 : ¬Law (QlPipeOf "_ProactorWritePipeTransport") (fun a => qlPipeOf "_ProactorBaseWritePipeTransport" a) := refutedBy (qlPipeOf_iff (n := "_ProactorWritePipeTransport")) plP qlW
theorem qlPipeOf_wrong9 : ¬Law (QlPipeOf "_ProactorWritePipeTransport") (fun a => qlPipeOf "_ProactorWritePipeTransport" { a with extra := none }) := refutedBy (qlPipeOf_iff (n := "_ProactorWritePipeTransport")) ({ plP with extra := some (.obj 19) }) qlW
theorem qlPipeOf_wrong10 : ¬Law (QlPipeOf "_ProactorWritePipeTransport") (fun a => andV .none (qlPipeOf "_ProactorWritePipeTransport" a)) := refutedBy (qlPipeOf_iff (n := "_ProactorWritePipeTransport")) plP qlW
theorem qlRecv_wrong1 : ¬Law QlRecv (fun a => qlInto a) := refutedBy qlRecv_iff (me1, V.obj 60, V.int 5) qlW
theorem qlRecv_wrong2 : ¬Law QlRecv (fun a => sk "await" (qlRecv a)) := refutedBy qlRecv_iff (me1, V.obj 60, V.int 5) qlW
/-- The future is given, not what it gives. -/
theorem qlRecv_wrong3 : ¬Law QlRecv (fun a => do let p ← rd a.1 "_proactor"; me p "recv" [a.2.1, a.2.2]) := refutedBy qlRecv_iff (me1, V.obj 60, V.int 5) qlW
theorem qlRecv_wrong4 : ¬Law QlRecv (fun a => argM "recv" (fun l => l.take 1) (qlRecv a)) := refutedBy qlRecv_iff (me1, V.obj 60, V.int 5) qlW
theorem qlInto_wrong1 : ¬Law QlInto (fun a => qlRecv a) := refutedBy qlInto_iff (me1, V.obj 60, V.obj 62) qlW
theorem qlInto_wrong2 : ¬Law QlInto (fun a => sk "await" (qlInto a)) := refutedBy qlInto_iff (me1, V.obj 60, V.obj 62) qlW
theorem qlInto_wrong3 : ¬Law QlInto (fun a => andV .none (qlInto a)) := refutedBy qlInto_iff (me1, V.obj 60, V.obj 62) qlW
theorem qlFrom_wrong1 : ¬Law QlFrom (fun a => qlRecv a) := refutedBy qlFrom_iff (me1, V.obj 60, V.int 5) qlW
theorem qlFrom_wrong2 : ¬Law QlFrom (fun a => sk "await" (qlFrom a)) := refutedBy qlFrom_iff (me1, V.obj 60, V.int 5) qlW
theorem qlFrom_wrong3 : ¬Law QlFrom (fun a => andV .none (qlFrom a)) := refutedBy qlFrom_iff (me1, V.obj 60, V.int 5) qlW
theorem qlFromInto_wrong1 : ¬Law QlFromInto (fun a => qlFromInto { a with nbytes := some (dflt a.nbytes (.int 1)) }) := refutedBy qlFromInto_iff (⟨me1, .obj 60, bytesV [1, 2], none⟩ : ProRoomBy) qlW
/-- Nothing is read. -/
theorem qlFromInto_wrong2 : ¬Law QlFromInto (fun a => argM "recvfrom_into" (fun l => l.take 2 ++ [.int 0]) (qlFromInto a)) := refutedBy qlFromInto_iff (⟨me1, .obj 60, bytesV [1, 2], none⟩ : ProRoomBy) qlW
theorem qlFromInto_wrong3 : ¬Law QlFromInto (fun a => qlFromInto { a with nbytes := none }) := refutedBy qlFromInto_iff (⟨me1, .obj 60, bytesV [1, 2], some (.int 1)⟩ : ProRoomBy) qlW
theorem qlFromInto_wrong4 : ¬Law QlFromInto (fun a => sk "await" (qlFromInto a)) := refutedBy qlFromInto_iff (⟨me1, .obj 60, bytesV [1, 2], none⟩ : ProRoomBy) qlW
theorem qlSend_wrong1 : ¬Law QlSend (fun a => andV .none (qlSend a)) := refutedBy qlSend_iff (me1, V.obj 60, bytesV [1]) qlW
theorem qlSend_wrong2 : ¬Law QlSend (fun a => sk "await" (qlSend a)) := refutedBy qlSend_iff (me1, V.obj 60, bytesV [1]) qlW
theorem qlSend_wrong3 : ¬Law QlSend (fun a => asA "send" "sendall" (qlSend a)) := refutedBy qlSend_iff (me1, V.obj 60, bytesV [1]) qlW
/-- The flags are left out. -/
theorem qlSendTo_wrong1 : ¬Law QlSendTo (fun a => argM "sendto" (fun l => l.take 2 ++ l.drop 3) (qlSendTo a)) := refutedBy qlSendTo_iff (me1, V.obj 60, bytesV [1], peer) qlW
theorem qlSendTo_wrong2 : ¬Law QlSendTo (fun a => sk "await" (qlSendTo a)) := refutedBy qlSendTo_iff (me1, V.obj 60, bytesV [1], peer) qlW
theorem qlSendTo_wrong3 : ¬Law QlSendTo (fun a => andV .none (qlSendTo a)) := refutedBy qlSendTo_iff (me1, V.obj 60, bytesV [1], peer) qlW
/-- A blocking socket is taken. -/
theorem qlConnect_wrong1 : ¬Law QlConnect (fun a => hear "gettimeout" (.ok (.int 0)) (qlConnect a)) := refutedBy qlConnect_iff (me1, V.obj 60, peer) (qlW [("gettimeout", [.ok (.int 5)])])
theorem qlConnect_wrong2 : ¬Law QlConnect (fun a => do let q ← me a.2.1 "gettimeout"; let _ := q; qlAsk "connect" a.1 [a.2.1, a.2.2]) := refutedBy qlConnect_iff (me1, V.obj 60, peer) qlQ
theorem qlConnect_wrong3 : ¬Law QlConnect (fun a => sk "await" (qlConnect a)) := refutedBy qlConnect_iff (me1, V.obj 60, peer) qlW
theorem qlConnect_wrong4 : ¬Law QlConnect (fun a => andV a.2.1 (qlConnect a)) := refutedBy qlConnect_iff (me1, V.obj 60, peer) qlW
theorem qlAccept_wrong1 : ¬Law QlAccept (fun a => sk "await" (qlAccept a)) := refutedBy qlAccept_iff (me1, V.obj 60) qlW
theorem qlAccept_wrong2 : ¬Law QlAccept (fun a => andV .none (qlAccept a)) := refutedBy qlAccept_iff (me1, V.obj 60) qlW
theorem qlAccept_wrong3 : ¬Law QlAccept (fun a => argM "accept" (fun _ => []) (qlAccept a)) := refutedBy qlAccept_iff (me1, V.obj 60) qlW
/-- The position in the file stays where it was. -/
theorem qlFile_wrong1 : ¬Law QlFile (fun a => sk "seek" (qlFile a)) := refutedBy qlFile_iff plF qlW
theorem qlFile_wrong2 : ¬Law QlFile (fun a => argM "seek" (fun _ => [.int 2]) (qlFile a)) := refutedBy qlFile_iff plF qlW
theorem qlFile_wrong3 : ¬Law QlFile (fun a => argM "seek" (fun _ => [.int 0]) (qlFile a)) := refutedBy qlFile_iff plF qlW
theorem qlFile_wrong4 : ¬Law QlFile (fun a => qlFile { a with offset := 0 }) := refutedBy qlFile_iff plF qlW
/-- The number of bytes is not given. -/
theorem qlFile_wrong5 : ¬Law QlFile (fun a => andV .none (qlFile a)) := refutedBy qlFile_iff plF qlW
theorem qlFile_wrong6 : ¬Law QlFile (fun a => qlFile { a with count := none }) := refutedBy qlFile_iff ({ plF with count := some 3 }) qlW
theorem qlFile_wrong7 : ¬Law QlFile (fun a => sk "seek" (qlFile a)) := refutedBy qlFile_iff plF (qlW [("sendfile", [ose])])
theorem qlFile_wrong8 : ¬Law QlFile (fun a => passL "OSError" (qlFile a)) := refutedBy qlFile_iff plF (qlW [("sendfile", [ose])])
/-- None for an empty file -/
theorem qlFile_wrong9 : ¬Law QlFile (fun a => andV .none (qlFile a)) := refutedBy qlFile_iff plF (qlW [] [("st_size", .ok (.int 0))])
theorem qlNative_wrong1 : ¬Law QlNative (fun a => sk "pause_reading" (qlNative a)) := refutedBy qlNative_iff plN qlW
theorem qlNative_wrong2 : ¬Law QlNative (fun a => sk "_reset_empty_waiter" (qlNative a)) := refutedBy qlNative_iff plN qlW
theorem qlNative_wrong3 : ¬Law QlNative (fun a => sk "resume_reading" (qlNative a)) := refutedBy qlNative_iff plN qlW
/-- A transport that was paused reads afterwards. -/
theorem qlNative_wrong4 : ¬Law QlNative (fun a => hear "is_reading" yes (qlNative a)) := refutedBy qlNative_iff plN (qlW [("is_reading", [no])])
/-- It falls back to read() and send() by itself. -/
theorem qlNative_wrong5 : ¬Law QlNative (fun a => argK "sock_sendfile" (fun _ => []) (qlNative a)) := refutedBy qlNative_iff plN qlW
theorem qlNative_wrong6 : ¬Law QlNative (fun a => sk "_reset_empty_waiter" (qlNative a)) := refutedBy qlNative_iff plN (qlW [("sock_sendfile", [ose])])
theorem qlNative_wrong7 : ¬Law QlNative (fun a => sk "resume_reading" (qlNative a)) := refutedBy qlNative_iff plN (qlW [("sock_sendfile", [ose])])
theorem qlNative_wrong8 : ¬Law QlNative (fun a => andV .none (qlNative a)) := refutedBy qlNative_iff plN qlW
theorem qlServe_wrong1 : ¬Law QlServe (fun a => return .none) := refutedBy qlServe_iff plS qlW
theorem qlServe_wrong2 : ¬Law QlServe (fun a => qlServe { a with server := none }) := refutedBy qlServe_iff ({ plS with server := some (.obj 17) }) qlW
theorem qlServe_wrong3 : ¬Law QlServe (fun a => qlServe { a with ssl := none }) := refutedBy qlServe_iff ({ plS with ssl := some (.obj 85) }) qlW
theorem qlServe_wrong4 : ¬Law QlServe (fun a => qlServe { a with shake := a.shut, shut := a.shake }) := refutedBy qlServe_iff ({ plS with shake := some (.int 5) }) qlW
theorem qlServe_wrong5 : ¬Law QlServe (fun a => argM "call_soon" (fun l => l ++ [dflt a.context .none]) (qlServe a)) := refutedBy qlServe_iff plS qlW
/-- One connection is accepted only. -/
theorem qlLoop_wrong1 : ¬Law ((fun q => QlLoop plL q)) (fun a => sk "accept" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA])])
theorem qlLoop_wrong2 : ¬Law ((fun q => QlLoop plL q)) (fun a => sk "add_done_callback" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA])])
theorem qlLoop_wrong3 : ¬Law ((fun q => QlLoop plL q)) (fun a => sk "_make_socket_transport" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA])])
theorem qlLoop_wrong4 : ¬Law ((fun q => QlLoop plL q)) (fun a => nk "_make_socket_transport" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA])])
/-- The server does not know of the connection. -/
theorem qlLoop_wrong5 : ¬Law ((fun q => QlLoop plL q)) (fun a => argK "_make_socket_transport" (fun l => l.take 1) (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA])])
theorem qlLoop_wrong6 : ¬Law ((fun q => QlLoop plL q)) (fun a => sk "logger.debug" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA])])
theorem qlLoop_wrong7 : ¬Law ((fun q => QlLoop plL q)) (fun a => hear "is_closed" no (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA]), ("is_closed", [yes])])
theorem qlLoop_wrong8 : ¬Law ((fun q => QlLoop plL q)) (fun a => sk "call_exception_handler" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [ose])])
theorem qlLoop_wrong9 : ¬Law ((fun q => QlLoop plL q)) (fun a => sk "close" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [ose])])
theorem qlLoop_wrong10 : ¬Law ((fun q => QlLoop plL q)) (fun a => sk "logger.debug" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [ose]), ("fileno", [.ok (.int (-1))])])
theorem qlLoop_wrong11 : ¬Law ((fun q => QlLoop plL q)) (fun a => sk "close" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [oops "CancelledError"])])
theorem qlLoop_wrong12 : ¬Law ((fun q => QlLoop plL q)) (fun a => passL "RuntimeError" (qlLoop plL a)) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [oops "RuntimeError"])])
theorem qlLoop_wrong13 : ¬Law ((fun q => QlLoop plL q)) (fun a => qlLoop { plL with ssl := .obj 85 } a) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA])])
theorem qlLoop_wrong14 : ¬Law ((fun q => QlLoop plL q)) (fun a => return .none) := refutedBy (qlLoop_iff (a := plL)) (some (V.obj 67)) (qlW [("result", [conA])])
theorem qlStopAll_wrong1 : ¬Law QlStopAll (fun a => sk "cancel" (qlStopAll a)) := refutedBy qlStopAll_iff me1 qlW
theorem qlStopAll_wrong2 : ¬Law QlStopAll (fun a => sk "clear" (qlStopAll a)) := refutedBy qlStopAll_iff me1 qlW
theorem qlStopAll_wrong3 : ¬Law QlStopAll (fun a => return .none) := refutedBy qlStopAll_iff me1 qlW
theorem qlStopAll_wrong4 : ¬Law QlStopAll (fun a => do let d ← rd a "_accept_futures"; let _ ← me d "clear"; return .none) := refutedBy qlStopAll_iff me1 qlW
/-- A connection is accepted still. -/
theorem qlStop_wrong1 : ¬Law QlStop (fun a => sk "cancel" (qlStop a)) := refutedBy qlStop_iff (me1, V.obj 60) qlW
theorem qlStop_wrong2 : ¬Law QlStop (fun a => sk "_stop_serving" (qlStop a)) := refutedBy qlStop_iff (me1, V.obj 60) qlW
theorem qlStop_wrong3 : ¬Law QlStop (fun a => sk "close" (qlStop a)) := refutedBy qlStop_iff (me1, V.obj 60) qlW
/-- A socket that does not accept is an error. -/
theorem qlStop_wrong4 : ¬Law QlStop (fun a => argM "pop" (fun l => l.take 1) (qlStop a)) := refutedBy qlStop_iff (me1, V.obj 60) qlW
theorem qlStop_wrong5 : ¬Law QlStop (fun a => sk "pop" (qlStop a)) := refutedBy qlStop_iff (me1, V.obj 60) qlW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
