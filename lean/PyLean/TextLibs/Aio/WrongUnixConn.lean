import PyLean.TextLibs.Aio.UnixSend
import PyLean.TextLibs.Aio.WrongUnixSig

/-! Lib/asyncio/unix_events.py, sockets of AF_UNIX and os.sendfile(): wrong functions that the laws of Aio/UnixConn.lean and Aio/UnixSend.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The path is /s, a file with the number 77 that is a socket; the new socket is the object 60 and the server 70. -/
def ucW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := usW (ms ++ [("create_future", [o 61]), ("sock_connect", [o 61]), ("_create_connection_transport", [o 62]), ("getsockname", [.ok (st "/s")]), ("fileno", [.ok (.int 5)]), ("is_closed", [no]), ("cancelled", [no])])
  (x ++ [("family", .ok (.int 1)), ("type", .ok (.int 1)), ("st_mode", .ok (.int 49663)), ("st_ino", .ok (.int 77)), ("st_size", .ok (.int 1000)), ("_unix_server_sockets", o 63), ("sendfile", o 64)]) (fs ++ [("os.fspath", [.ok (st "/s")]), ("socket.socket", [o 60]), ("stat.S_ISSOCK", [yes]), ("os.stat", [o 65]), ("os.fstat", [o 65]), ("base_events.Server", [o 70]), ("tasks.sleep", [o 66]),
  ("await", [.ok (V.list [.obj 71, .obj 72])]), ("[]", [.ok (.int 77)]), ("os.sendfile", [.ok (.int 100)])])
def ucA : UxDialBy := ⟨me1, .obj 20, some (st "/s"), none, none, none, none, none⟩
/-- With a socket in the place of the path -/
def ucQ : UxDialBy := { ucA with path := none, sock := some (.obj 21) }
def uhA : UxHostBy := ⟨me1, .obj 20, some (st "/s"), none, none, none, none, none, none, none⟩
def uhQ : UxHostBy := { uhA with path := none, sock := some (.obj 21) }
theorem ucDial_wrong1 : ¬Law UcDial (fun a => ucDial { a with sock := some (.obj 21) }) := refutedBy ucDial_iff ucA ucW
/-- The path is dropped when there is a socket. -/
theorem ucDial_wrong2 : ¬Law UcDial (fun a => ucDial { a with path := none }) := refutedBy ucDial_iff ({ ucQ with path := some (st "/s") }) ucW
theorem ucDial_wrong3 : ¬Law UcDial (fun a => ucDial { a with host := none }) := refutedBy ucDial_iff ({ ucA with ssl := some (.obj 30), host := some (st "h") }) ucW
/-- A missing server_hostname is let through. -/
theorem ucDial_wrong4 : ¬Law UcDial (fun a => do match ← tryL (ucDial a) ["ValueError"] with | .inl _ => return .none | .inr v => return v) := refutedBy ucDial_iff ({ ucA with ssl := some (.obj 30) }) ucW
theorem ucDial_wrong5 : ¬Law UcDial (fun a => do match ← tryL (ucDial a) ["ValueError"] with | .inl _ => return .none | .inr v => return v) := refutedBy ucDial_iff ({ ucA with host := some (st "h") }) ucW
theorem ucDial_wrong6 : ¬Law UcDial (fun a => do match ← tryL (ucDial a) ["ValueError"] with | .inl _ => return .none | .inr v => return v) := refutedBy ucDial_iff ({ ucA with shut := some (.int 5) }) ucW
theorem ucDial_wrong7 : ¬Law UcDial (fun a => passL "AssertionError" (ucDial a)) := refutedBy ucDial_iff ({ ucA with host := some (.int 5) }) ucW
theorem ucDial_wrong8 : ¬Law UcDial (fun a => sk "setblocking" (ucDial a)) := refutedBy ucDial_iff ucA ucW
theorem ucDial_wrong9 : ¬Law UcDial (fun a => sk "setblocking" (ucDial a)) := refutedBy ucDial_iff ucQ ucW
theorem ucDial_wrong10 : ¬Law UcDial (fun a => sk "sock_connect" (ucDial a)) := refutedBy ucDial_iff ucA ucW
/-- The new socket stays open after a cancellation. -/
theorem ucDial_wrong11 : ¬Law UcDial (fun a => sk "close" (ucDial a)) := refutedBy ucDial_iff ucA (ucW [("sock_connect", [oops "CancelledError"])])
theorem ucDial_wrong12 : ¬Law UcDial (fun a => argF "socket.socket" (fun _ => [.int 2, .int 1, .int 0]) (ucDial a)) := refutedBy ucDial_iff ucA ucW
/-- A datagram socket is taken. -/
theorem ucDial_wrong13 : ¬Law UcDial (fun a => seeA "type" (.ok (.int 1)) (ucDial a)) := refutedBy ucDial_iff ucQ (ucW [] [("type", .ok (.int 2))])
theorem ucDial_wrong14 : ¬Law UcDial (fun a => andV .none (ucDial a)) := refutedBy ucDial_iff ucA ucW
theorem ucDial_wrong15 : ¬Law UcDial (fun a => argK "_create_connection_transport" (fun _ => []) (ucDial a)) := refutedBy ucDial_iff ({ ucA with ssl := some (.obj 30), host := some (st "h"), shake := some (.int 5) }) ucW
/-- The old file stays, and bind() fails. -/
theorem ucHear_wrong1 : ¬Law UcHear (fun a => sk "os.remove" (ucHear a)) := refutedBy ucHear_iff uhA ucW
/-- A file that is no socket is removed. -/
theorem ucHear_wrong2 : ¬Law UcHear (fun a => hear "stat.S_ISSOCK" yes (ucHear a)) := refutedBy ucHear_iff uhA (ucW [] [] [("stat.S_ISSOCK", [no])])
/-- An abstract name is looked up as a file. -/
theorem ucHear_wrong3 : ¬Law UcHear (fun a => do let _ ← fn "os.stat" [st "/s"] []; (ucHear a)) := refutedBy ucHear_iff uhA (ucW [("getsockname", [.ok (.str [0, 97])])] [] [("os.fspath", [.ok (.str [0, 97])])])
theorem ucHear_wrong4 : ¬Law UcHear (fun a => sk "logger.error" (ucHear a)) := refutedBy ucHear_iff uhA (ucW [] [] [("os.stat", [oops "PermissionError" ["OSError"], o 65])])
theorem ucHear_wrong5 : ¬Law UcHear (fun a => passL "OSError" (ucHear a)) := refutedBy ucHear_iff uhA (ucW [("bind", [ose])])
theorem ucHear_wrong6 : ¬Law UcHear (fun a => sk "close" (ucHear a)) := refutedBy ucHear_iff uhA (ucW [("bind", [ose])])
/-- The text of EADDRINUSE does not name the path. -/
theorem ucHear_wrong7 : ¬Law UcHear (fun a => hear "errno" (.ok (.int 13)) (ucHear a)) := refutedBy ucHear_iff uhA (ucW [("bind", [ose])] [] [("errno", [.ok (.int 98)])])
theorem ucHear_wrong8 : ¬Law UcHear (fun a => sk "close" (ucHear a)) := refutedBy ucHear_iff uhA (ucW [("bind", [brk])])
/-- The file is not removed at the end. -/
theorem ucHear_wrong9 : ¬Law UcHear (fun a => sk "[]=" (ucHear a)) := refutedBy ucHear_iff uhA ucW
theorem ucHear_wrong10 : ¬Law UcHear (fun a => ucHear { a with clean := some (.bool true) }) := refutedBy ucHear_iff ({ uhA with clean := some (.bool false) }) ucW
theorem ucHear_wrong11 : ¬Law UcHear (fun a => ucHear { a with start := some (.bool false) }) := refutedBy ucHear_iff uhA ucW
theorem ucHear_wrong12 : ¬Law UcHear (fun a => ucHear { a with backlog := some (.int 5) }) := refutedBy ucHear_iff uhA ucW
theorem ucHear_wrong13 : ¬Law UcHear (fun a => sk "tasks.sleep" (ucHear a)) := refutedBy ucHear_iff uhA ucW
theorem ucHear_wrong14 : ¬Law UcHear (fun a => ucHear { a with ssl := none }) := refutedBy ucHear_iff ({ uhA with ssl := some (.bool true) }) ucW
theorem ucHear_wrong15 : ¬Law UcHear (fun a => ucHear { a with shake := none }) := refutedBy ucHear_iff ({ uhA with shake := some (.int 5) }) ucW
theorem ucHear_wrong16 : ¬Law UcHear (fun a => ucHear { a with shut := none }) := refutedBy ucHear_iff ({ uhA with shut := some (.int 5) }) ucW
theorem ucHear_wrong17 : ¬Law UcHear (fun a => andV .none (ucHear a)) := refutedBy ucHear_iff uhA ucW
theorem ucHear_wrong18 : ¬Law UcHear (fun a => ucHear { a with path := none }) := refutedBy ucHear_iff ({ uhQ with path := some (st "/s") }) ucW
theorem ucHear_wrong19 : ¬Law UcHear (fun a => seeA "family" (.ok (.int 1)) (ucHear a)) := refutedBy ucHear_iff uhQ (ucW [] [("family", .ok (.int 2))])
/-- An empty path is let through. -/
theorem ucHear_wrong20 : ¬Law UcHear (fun a => do match ← tryL (ucHear a) ["IndexError"] with | .inl _ => return .none | .inr v => return v) := refutedBy ucHear_iff uhA (ucW [] [] [("os.fspath", [.ok (st "")])])
/-- The traceback shows the OSError of bind() too. -/
theorem ucHear_wrong21 : ¬Law UcHear (fun a => ns "__suppress_context__" (ucHear a)) := refutedBy ucHear_iff uhA (ucW [("bind", [ose])] [] [("errno", [.ok (.int 98)])])
theorem ucStop_wrong1 : ¬Law UcStop (fun a => sk "os.unlink" (ucStop a)) := refutedBy ucStop_iff (me1, V.obj 21) ucW
/-- The file of another server is removed. -/
theorem ucStop_wrong2 : ¬Law UcStop (fun a => hear "[]" (.ok (.int 77)) (ucStop a)) := refutedBy ucStop_iff (me1, V.obj 21) (ucW [] [] [("[]", [.ok (.int 78)])])
theorem ucStop_wrong3 : ¬Law UcStop (fun a => hear "in" yes (ucStop a)) := refutedBy ucStop_iff (me1, V.obj 21) (ucW [] [] [("in", [no])])
theorem ucStop_wrong4 : ¬Law UcStop (fun a => sk "del []" (ucStop a)) := refutedBy ucStop_iff (me1, V.obj 21) ucW
theorem ucStop_wrong5 : ¬Law UcStop (fun a => sk "logger.error" (ucStop a)) := refutedBy ucStop_iff (me1, V.obj 21) (ucW [] [] [("os.unlink", [ose])])
theorem ucStop_wrong6 : ¬Law UcStop (fun a => sk "close" (ucStop a)) := refutedBy ucStop_iff (me1, V.obj 21) ucW
theorem ucStop_wrong7 : ¬Law UcStop (fun a => do let _ ← (ucStop a); fail (builtinX "FileNotFoundError" ["OSError"] (cs "x"))) := refutedBy ucStop_iff (me1, V.obj 21) (ucW [] [] [("os.stat", [oops "FileNotFoundError" ["OSError"]])])
def ufA : FileBy := ⟨me1, .obj 21, .obj 22, .int 5, .none⟩
theorem ufSend_wrong1 : ¬Law UfSend (fun a => ufSend { a with count := .int 10 }) := refutedBy ufSend_iff ufA ucW
theorem ufSend_wrong2 : ¬Law UfSend (fun a => ufSend { a with offset := .int 0 }) := refutedBy ufSend_iff ufA ucW
theorem ufSend_wrong3 : ¬Law UfSend (fun a => andV (.int 0) (ufSend a)) := refutedBy ufSend_iff ufA ucW
theorem ufSend_wrong4 : ¬Law UfSend (fun a => sk "_sock_sendfile_native_impl" (ufSend a)) := refutedBy ufSend_iff ufA ucW
theorem ufSend_wrong5 : ¬Law UfSend (fun a => do match ← tryL (ufSend a) ["RuntimeError"] with | .inl _ => return .int 0 | .inr v => return v) := refutedBy ufSend_iff ufA (ucW [] [("sendfile", oops "AttributeError")])
theorem ufSend_wrong6 : ¬Law UfSend (fun a => do match ← tryL (ufSend a) ["RuntimeError"] with | .inl _ => fail (builtinX "AttributeError" [] (cs "x")) | .inr v => return v) := refutedBy ufSend_iff ufA (ucW [("fileno", [oops "AttributeError"])])
theorem ufSend_wrong7 : ¬Law UfSend (fun a => do match ← tryL (ufSend a) ["RuntimeError"] with | .inl _ => fail (builtinX "OSError" [] (cs "x")) | .inr v => return v) := refutedBy ufSend_iff ufA (ucW [] [] [("os.fstat", [ose])])
/-- None for an empty file -/
theorem ufSend_wrong8 : ¬Law UfSend (fun a => do let _ ← (ufSend a); return .none) := refutedBy ufSend_iff ufA (ucW [] [("st_size", .ok (.int 0))])
/-- The second call: 10 bytes are sent, and there is no count. -/
def ugA : SendfileBy := ⟨me1, .obj 31, .int 5, .obj 21, .int 9, .int 10, .none, .int 1000, .int 10⟩
theorem ufStep_wrong1 : ¬Law UfStep (fun a => sk "remove_writer" (ufStep a)) := refutedBy ufStep_iff ugA ucW
/-- The future waits for ever. -/
theorem ufStep_wrong2 : ¬Law UfStep (fun a => sk "set_result" (ufStep a)) := refutedBy ufStep_iff ugA (ucW [] [] [("os.sendfile", [.ok (.int 0)])])
theorem ufStep_wrong3 : ¬Law UfStep (fun a => argM "set_result" (fun _ => [.int 0]) (ufStep a)) := refutedBy ufStep_iff ugA (ucW [] [] [("os.sendfile", [.ok (.int 0)])])
/-- The position of the file stays where it was. -/
theorem ufStep_wrong4 : ¬Law UfStep (fun a => sk "_sock_sendfile_update_filepos" (ufStep a)) := refutedBy ufStep_iff ugA (ucW [] [] [("os.sendfile", [.ok (.int 0)])])
theorem ufStep_wrong5 : ¬Law UfStep (fun a => ufStep { a with offset := .int 0 }) := refutedBy ufStep_iff ugA ucW
theorem ufStep_wrong6 : ¬Law UfStep (fun a => ufStep { a with sent := .int 0 }) := refutedBy ufStep_iff ugA ucW
/-- A number that os.sendfile() cannot take -/
theorem ufStep_wrong7 : ¬Law UfStep (fun a => ufStep { a with block := .int 4611686018427387905 }) := refutedBy ufStep_iff ugA ucW
theorem ufStep_wrong8 : ¬Law UfStep (fun a => hear "cancelled" no (ufStep a)) := refutedBy ufStep_iff ugA (ucW [("cancelled", [yes])])
/-- More is sent than the count says. -/
theorem ufStep_wrong9 : ¬Law UfStep (fun a => ufStep { a with count := .none }) := refutedBy ufStep_iff ({ ugA with count := .int 10 }) ucW
theorem ufStep_wrong10 : ¬Law UfStep (fun a => ufStep { a with old := .none }) := refutedBy ufStep_iff ugA ucW
theorem ufStep_wrong11 : ¬Law UfStep (fun a => sk "add_writer" (ufStep a)) := refutedBy ufStep_iff ugA (ucW [] [] [("os.sendfile", [oops "BlockingIOError" ["OSError"]])])
theorem ufStep_wrong12 : ¬Law UfStep (fun a => passL "SystemExit" (ufStep a)) := refutedBy ufStep_iff ugA (ucW [] [] [("os.sendfile", [oops "SystemExit"])])
/-- The OSError goes on as it is. -/
theorem ufStep_wrong13 : ¬Law UfStep (fun a => hear "errno" (.ok (.int 32)) (ufStep a)) := refutedBy ufStep_iff ugA (ucW [] [] [("os.sendfile", [ose]), ("errno", [.ok (.int 107)])])
theorem ufStep_wrong14 : ¬Law UfStep (fun a => sk "_sock_add_cancellation_callback" (ufStep a)) := refutedBy ufStep_iff ({ ugA with old := .none, sent := .int 0 }) ucW
/-- There is no way back to send(). -/
theorem ufStep_wrong15 : ¬Law UfStep (fun a => argM "set_exception" (fun _ => [oseV]) (ufStep a)) := refutedBy ufStep_iff ({ ugA with sent := .int 0 }) (ucW [] [] [("os.sendfile", [ose])])
/-- The first error is not told. -/
theorem ufStep_wrong16 : ¬Law UfStep (fun a => ns "__cause__" (ufStep a)) := refutedBy ufStep_iff ugA (ucW [] [] [("os.sendfile", [ose]), ("errno", [.ok (.int 107)])])
/-- The offset is counted from where the file stands. -/
theorem ufPlace_wrong1 : ¬Law UfPlace (fun a => argF "os.lseek" (fun l => l.take 2 ++ [.int 1]) (ufPlace a)) := refutedBy ufPlace_iff (me1, V.int 9, V.int 5) ucW
theorem ufPlace_wrong2 : ¬Law UfPlace (fun a => ufPlace (a.1, a.2.2, a.2.1)) := refutedBy ufPlace_iff (me1, V.int 9, V.int 5) ucW
theorem ufPlace_wrong3 : ¬Law UfPlace (fun a => andV a.2.2 (ufPlace a)) := refutedBy ufPlace_iff (me1, V.int 9, V.int 5) ucW
theorem ufWatch_wrong1 : ¬Law UfWatch (fun a => sk "add_done_callback" (ufWatch a)) := refutedBy ufWatch_iff (me1, V.obj 31, V.obj 21) ucW
theorem ufWatch_wrong2 : ¬Law UfWatch (fun a => argM "add_done_callback" (fun _ => [ufCbV (.obj 21) me1]) (ufWatch a)) := refutedBy ufWatch_iff (me1, V.obj 31, V.obj 21) ucW
theorem ufWatch_wrong3 : ¬Law UfWatch (fun a => andV (.obj 1) (ufWatch a)) := refutedBy ufWatch_iff (me1, V.obj 31, V.obj 21) ucW
theorem ufCb_wrong1 : ¬Law UfCb (fun a => sk "remove_writer" (ufCb a)) := refutedBy ufCb_iff (me1, V.obj 21, V.obj 31) (ucW [("cancelled", [yes])])
/-- The writer goes away after each result. -/
theorem ufCb_wrong2 : ¬Law UfCb (fun a => hear "cancelled" yes (ufCb a)) := refutedBy ufCb_iff (me1, V.obj 21, V.obj 31) ucW
theorem ufCb_wrong3 : ¬Law UfCb (fun a => hear "fileno" (.ok (.int 5)) (ufCb a)) := refutedBy ufCb_iff (me1, V.obj 21, V.obj 31) (ucW [("cancelled", [yes]), ("fileno", [.ok (.int (-1))])])
theorem ufCb_wrong4 : ¬Law UfCb (fun a => andV (.bool true) (ufCb a)) := refutedBy ufCb_iff (me1, V.obj 21, V.obj 31) (ucW [("cancelled", [yes])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
