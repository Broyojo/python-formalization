import PyLean.TextLibs.Aio.BeConn
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/base_events.py: wrong functions that the laws of Aio/BeConn.lean refuse, for transports, pipes and sub-processes -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### _create_connection_transport() -/
def zwCxW (r : A := ok) (m : A := o 5) (i : A := no) (b : A := ok) : World := mW [("setblocking", [b]), ("create_future", [o 4]), ("_make_ssl_transport", [m]), ("_make_socket_transport", [m]), ("close", [ok])] [] [("contextvars.copy_context", [o 9]), ("", [o 3]), ("await", [r]), ("isinstance", [i])]
def zwCx : WireBy := ⟨me1, .obj 2, .obj 7, .bool true, st "h", some (.bool true), some (.int 5), some (.int 6), none⟩
/-- TLS is asked for, and the connection is in the clear. -/
theorem cnWire_wrong1 : ¬Law CnWire (fun a => cnWire { a with ssl := .bool false }) := refutedBy cnWire_iff zwCx (zwCxW ok (o 5) yes)
theorem cnWire_wrong2 : ¬Law CnWire (fun a => cnWire { a with ssl := .none }) := refutedBy cnWire_iff ({ zwCx with ssl := .obj 6 }) zwCxW
/-- True goes on as the SSL context. -/
theorem cnWire_wrong3 : ¬Law CnWire (fun a => hear "isinstance" no (cnWire a)) := refutedBy cnWire_iff zwCx (zwCxW ok (o 5) yes)
theorem cnWire_wrong4 : ¬Law CnWire (fun a => cnWire { a with side := none }) := refutedBy cnWire_iff zwCx (zwCxW ok (o 5) yes)
theorem cnWire_wrong5 : ¬Law CnWire (fun a => cnWire { a with hand := none }) := refutedBy cnWire_iff zwCx (zwCxW ok (o 5) yes)
theorem cnWire_wrong6 : ¬Law CnWire (fun a => cnWire { a with shut := none }) := refutedBy cnWire_iff zwCx (zwCxW ok (o 5) yes)
theorem cnWire_wrong7 : ¬Law CnWire (fun a => cnWire { a with side := some (dflt a.side (.bool true)) }) := refutedBy cnWire_iff ({ zwCx with side := none }) zwCxW
theorem cnWire_wrong8 : ¬Law CnWire (fun a => cnWire { a with host := .none }) := refutedBy cnWire_iff zwCx (zwCxW ok (o 5) yes)
theorem cnWire_wrong9 : ¬Law CnWire (fun a => cnWire { a with context := none }) := refutedBy cnWire_iff ({ zwCx with ssl := .none, context := some (.obj 8) }) zwCxW
theorem cnWire_wrong10 : ¬Law CnWire (fun a => argM "setblocking" (fun _ => [.bool true]) (cnWire a)) := refutedBy cnWire_iff zwCx (zwCxW ok (o 5) yes)
/-- The socket stays open when no transport is made (gh-153133). -/
theorem cnWire_wrong11 : ¬Law CnWire (fun a => sk "close" (cnWire a)) := refutedBy cnWire_iff zwCx (zwCxW ok ose)
/-- and also when setblocking() fails -/
theorem cnWire_wrong12 : ¬Law CnWire (fun a => sk "close" (cnWire a)) := refutedBy cnWire_iff zwCx (zwCxW ok (o 5) yes ose)
/-- The transport stays open behind a cancellation. -/
theorem cnWire_wrong13 : ¬Law CnWire (fun a => sk "close" (cnWire a)) := refutedBy cnWire_iff zwCx (zwCxW (oops "CancelledError"))
theorem cnWire_wrong14 : ¬Law CnWire (fun a => passL "OSError" (cnWire a)) := refutedBy cnWire_iff zwCx (zwCxW ose)

/-! ### start_tls() -/
def zwTlW (r : A := ok) (g : A := yes) (i : List A := [yes, yes]) (b : A := o 12) : World := mW [("create_future", [o 4]), ("pause_reading", [ok]), ("write", [ok]), ("clear", [ok]), ("set_protocol", [ok]), ("close", [ok]), ("cancel", [ok, ok])] [("_start_tls_compatible", g), ("_stream_reader", o 11), ("_buffer", b), ("_incoming", o 13), ("connection_made", o 14), ("resume_reading", o 15), ("_app_transport", o 16), ("call_soon", o 17)]
  [("isinstance", i), ("sslproto.SSLProtocol", [o 5]), ("", [o 18, o 19]), ("await", [r]), ("bool", [yes]), ("repr", [.ok (st "T")])]
def zwTl : TlsBy := ⟨me1, .obj 2, .obj 3, .obj 7, some (.bool true), some (st "h"), some (.int 5), some (.int 6)⟩
theorem cnTls_wrong1 : ¬Law CnTls (fun a => cnTls (a.1, false)) := refutedBy cnTls_iff (zwTl, true) zwTlW
theorem cnTls_wrong2 : ¬Law CnTls (fun a => cnTls ({ a.1 with side := none }, a.2)) := refutedBy cnTls_iff (zwTl, true) zwTlW
theorem cnTls_wrong3 : ¬Law CnTls (fun a => cnTls ({ a.1 with side := some (dflt a.1.side (.bool true)) }, a.2)) := refutedBy cnTls_iff ({ zwTl with side := none }, true) zwTlW
theorem cnTls_wrong4 : ¬Law CnTls (fun a => cnTls ({ a.1 with host := none }, a.2)) := refutedBy cnTls_iff (zwTl, true) zwTlW
theorem cnTls_wrong5 : ¬Law CnTls (fun a => cnTls ({ a.1 with hand := none }, a.2)) := refutedBy cnTls_iff (zwTl, true) zwTlW
theorem cnTls_wrong6 : ¬Law CnTls (fun a => cnTls ({ a.1 with shut := none }, a.2)) := refutedBy cnTls_iff (zwTl, true) zwTlW
/-- What the reader holds already is lost (gh-142352). -/
theorem cnTls_wrong7 : ¬Law CnTls (fun a => sk "write" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) zwTlW
/-- The bytes stay in the reader, which reads them once more in the clear. -/
theorem cnTls_wrong8 : ¬Law CnTls (fun a => sk "clear" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) zwTlW
theorem cnTls_wrong9 : ¬Law CnTls (fun a => sk "pause_reading" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) zwTlW
theorem cnTls_wrong10 : ¬Law CnTls (fun a => sk "set_protocol" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) zwTlW
/-- Any object is taken for a context. -/
theorem cnTls_wrong11 : ¬Law CnTls (fun a => hear "isinstance" yes (cnTls a)) := refutedBy cnTls_iff (zwTl, true) (zwTlW ok yes [no])
theorem cnTls_wrong12 : ¬Law CnTls (fun a => passL "TypeError" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) (zwTlW ok no)
theorem cnTls_wrong13 : ¬Law CnTls (fun a => sk "cancel" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) (zwTlW (oops "CancelledError"))
theorem cnTls_wrong14 : ¬Law CnTls (fun a => sk "close" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) (zwTlW ose)
theorem cnTls_wrong15 : ¬Law CnTls (fun a => passL "OSError" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) (zwTlW ose)
theorem cnTls_wrong16 : ¬Law CnTls (fun a => nk "sslproto.SSLProtocol" (cnTls a)) := refutedBy cnTls_iff (zwTl, true) zwTlW
/-- The old transport is given back. -/
theorem cnTls_wrong17 : ¬Law CnTls (fun a => seeA "_app_transport" (o 2) (cnTls a)) := refutedBy cnTls_iff (zwTl, true) zwTlW

/-! ### connect_accepted_socket(), connect_read_pipe(), connect_write_pipe() -/
def zwAcW (t : A := int 1) (d : A := no) (r : A := tuple [.obj 5, .obj 6]) : World := mW [("_create_connection_transport", [o 4]), ("get_extra_info", [o 8])] [("type", t), ("_debug", d)] [("_check_ssl_socket", [ok]), ("await", [r]), ("logger.debug", [ok]), ("repr", [.ok (st "K")])]
def zwAc : AcceptBy := ⟨me1, .obj 7, .obj 2, some (.bool true), some (.int 5), some (.int 6)⟩
theorem cnAccept_wrong1 : ¬Law CnAccept (fun a => cnAccept { a with ssl := none, hand := none, shut := none }) := refutedBy cnAccept_iff zwAc zwAcW
theorem cnAccept_wrong2 : ¬Law CnAccept (fun a => cnAccept { a with hand := none }) := refutedBy cnAccept_iff zwAc zwAcW
theorem cnAccept_wrong3 : ¬Law CnAccept (fun a => cnAccept { a with shut := none }) := refutedBy cnAccept_iff zwAc zwAcW
theorem cnAccept_wrong4 : ¬Law CnAccept (fun a => passL "ValueError" (cnAccept a)) := refutedBy cnAccept_iff zwAc (zwAcW (int 2))
/-- A time limit without ssl is taken. -/
theorem cnAccept_wrong5 : ¬Law CnAccept (fun a => passL "ValueError" (cnAccept a)) := refutedBy cnAccept_iff ({ zwAc with ssl := none }) zwAcW
theorem cnAccept_wrong6 : ¬Law CnAccept (fun a => passL "ValueError" (cnAccept a)) := refutedBy cnAccept_iff ({ zwAc with ssl := none, hand := none }) zwAcW
theorem cnAccept_wrong7 : ¬Law CnAccept (fun a => sk "_check_ssl_socket" (cnAccept a)) := refutedBy cnAccept_iff zwAc zwAcW
/-- The client side of TLS -/
theorem cnAccept_wrong8 : ¬Law CnAccept (fun a => argK "_create_connection_transport" (fun k => (cs "server_side", .bool false) :: k.drop 1) (cnAccept a)) := refutedBy cnAccept_iff zwAc zwAcW
theorem cnAccept_wrong9 : ¬Law CnAccept (fun a => argM "_create_connection_transport" (fun l => l.take 3 ++ [.none]) (cnAccept a)) := refutedBy cnAccept_iff zwAc zwAcW
theorem cnAccept_wrong10 : ¬Law CnAccept (fun a => sk "logger.debug" (cnAccept a)) := refutedBy cnAccept_iff zwAc (zwAcW (int 1) yes)
theorem cnAccept_wrong11 : ¬Law CnAccept (fun a => do let x ← (cnAccept a); return V.list ((x.members.getD []).reverse)) := refutedBy cnAccept_iff zwAc zwAcW
def zwPpW (r : A := ok) (d : A := no) : World := mW [("create_future", [o 4]), ("_make_read_pipe_transport", [o 5]), ("_make_write_pipe_transport", [o 5]), ("close", [ok]), ("fileno", [int 7])] [("_debug", d)] [("", [o 3]), ("await", [r]), ("logger.debug", [ok])]
abbrev zwRead := cnPipe "_make_read_pipe_transport" "Read pipe %r connected: (%r, %r)"
abbrev zwWrite := cnPipe "_make_write_pipe_transport" "Write pipe %r connected: (%r, %r)"
abbrev ZwRead := CnPipe "_make_read_pipe_transport" "Read pipe %r connected: (%r, %r)"
abbrev ZwWrite := CnPipe "_make_write_pipe_transport" "Write pipe %r connected: (%r, %r)"
theorem cnPipe_wrong1 : ¬Law ZwRead (fun a => zwWrite a) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) zwPpW
theorem cnPipe_wrong2 : ¬Law ZwRead (fun a => zwWrite a) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) (zwPpW ok yes)
theorem cnPipe_wrong3 : ¬Law ZwRead (fun a => sk "close" (zwRead a)) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) (zwPpW (oops "CancelledError"))
theorem cnPipe_wrong4 : ¬Law ZwRead (fun a => sk "await" (zwRead a)) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) zwPpW
theorem cnPipe_wrong5 : ¬Law ZwRead (fun a => passL "OSError" (zwRead a)) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) (zwPpW ose)
theorem cnPipe_wrong6 : ¬Law ZwRead (fun a => do let x ← (zwRead a); return V.list ((x.members.getD []).reverse)) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) zwPpW
theorem cnPipe_wrong7 : ¬Law ZwWrite (fun a => zwRead a) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) zwPpW
theorem cnPipe_wrong8 : ¬Law ZwWrite (fun a => sk "close" (zwWrite a)) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) (zwPpW (oops "CancelledError"))
theorem cnPipe_wrong9 : ¬Law ZwWrite (fun a => sk "logger.debug" (zwWrite a)) := refutedBy cnPipe_iff (me1, .obj 7, .obj 2) (zwPpW ok yes)

/-! ### _log_subprocess(), subprocess_shell(), subprocess_exec() -/
def zwLgW : World := slW [] [("_format_pipe", [.ok (st "<pipe>"), .ok (st "<stdout>"), .ok (st "5")]), ("logger.debug", [ok])]
theorem cnLog_wrong1 : ¬Law CnLog (fun a => cnLog (a.1, a.2.1, .none, a.2.2.2)) := refutedBy cnLog_iff (me1, st "run", .int (-1), .int (-2), .int 5) zwLgW
theorem cnLog_wrong2 : ¬Law CnLog (fun a => cnLog (a.1, a.2.1, a.2.2.1, .none, a.2.2.2.2)) := refutedBy cnLog_iff (me1, st "run", .int (-1), .int (-2), .int 5) zwLgW
theorem cnLog_wrong3 : ¬Law CnLog (fun a => cnLog (a.1, a.2.1, a.2.2.1, a.2.2.2.1, .none)) := refutedBy cnLog_iff (me1, st "run", .int (-1), .int (-2), .int 5) zwLgW
theorem cnLog_wrong4 : ¬Law CnLog (fun a => sk "logger.debug" (cnLog a)) := refutedBy cnLog_iff (me1, st "run", .int (-1), .int (-2), .int 5) zwLgW
/-- stdout and stderr are shown one by one when both go to one pipe. -/
theorem cnLog_wrong5 : ¬Law CnLog (fun a => cnLog (a.1, a.2.1, a.2.2.1, a.2.2.2.1, if a.2.2.2.2 = .int (-2) then .int (-1) else a.2.2.2.2)) := refutedBy cnLog_iff (me1, st "run", .int (-1), .int (-1), .int (-2)) zwLgW
theorem cnLog_wrong6 : ¬Law CnLog (fun a => do let _ ← fn "logger.debug" [st "run, stdin=<pipe>, stdout=<stdout>, stderr=5"] []; return .none) := refutedBy cnLog_iff (me1, st "run", .int (-1), .int (-2), .int 5) zwLgW
def zwShW (d : A := no) (r : A := o 5) (i : A := yes) : World := mW [("_make_subprocess_transport", [o 4]), ("_log_subprocess", [ok])] [("_debug", d)] [("isinstance", [i]), ("", [o 3]), ("await", [r]), ("repr", [.ok (st "'ls'")]), ("logger.info", [ok])]
def zwSh : SpawnBy := ⟨me1, .obj 7, st "ls", [], some (.int 5), none, some (.int (-2)), none, none, none, none, none, none, [(cs "cwd", st "/")]⟩
theorem cnShell_wrong1 : ¬Law CnShell (fun a => cnShell { a with stdin := none }) := refutedBy cnShell_iff zwSh zwShW
/-- The output is not caught by default. -/
theorem cnShell_wrong2 : ¬Law CnShell (fun a => cnShell { a with stdout := some (dflt a.stdout .none) }) := refutedBy cnShell_iff zwSh zwShW
theorem cnShell_wrong3 : ¬Law CnShell (fun a => cnShell { a with stderr := none }) := refutedBy cnShell_iff zwSh zwShW
theorem cnShell_wrong4 : ¬Law CnShell (fun a => cnShell { a with kw := [] }) := refutedBy cnShell_iff zwSh zwShW
theorem cnShell_wrong5 : ¬Law CnShell (fun a => cnShell { a with shell := some (dflt a.shell (.bool false)) }) := refutedBy cnShell_iff zwSh zwShW
theorem cnShell_wrong6 : ¬Law CnShell (fun a => passL "ValueError" (cnShell a)) := refutedBy cnShell_iff zwSh (zwShW no (o 5) no)
theorem cnShell_wrong7 : ¬Law CnShell (fun a => passL "ValueError" (cnShell a)) := refutedBy cnShell_iff ({ zwSh with newlines := some (.bool true) }) zwShW
theorem cnShell_wrong8 : ¬Law CnShell (fun a => passL "ValueError" (cnShell a)) := refutedBy cnShell_iff ({ zwSh with shell := some (.bool false) }) zwShW
theorem cnShell_wrong9 : ¬Law CnShell (fun a => passL "ValueError" (cnShell a)) := refutedBy cnShell_iff ({ zwSh with bufsize := some (.int 1) }) zwShW
theorem cnShell_wrong10 : ¬Law CnShell (fun a => passL "ValueError" (cnShell a)) := refutedBy cnShell_iff ({ zwSh with text := some (.bool true) }) zwShW
theorem cnShell_wrong11 : ¬Law CnShell (fun a => cnShell { a with encoding := none }) := refutedBy cnShell_iff ({ zwSh with encoding := some (st "utf-8") }) zwShW
theorem cnShell_wrong12 : ¬Law CnShell (fun a => cnShell { a with errors := none }) := refutedBy cnShell_iff ({ zwSh with errors := some (st "strict") }) zwShW
theorem cnShell_wrong13 : ¬Law CnShell (fun a => sk "_log_subprocess" (cnShell a)) := refutedBy cnShell_iff zwSh (zwShW yes)
theorem cnShell_wrong14 : ¬Law CnShell (fun a => sk "logger.info" (cnShell a)) := refutedBy cnShell_iff zwSh (zwShW yes)
theorem cnShell_wrong15 : ¬Law CnShell (fun a => passL "OSError" (cnShell a)) := refutedBy cnShell_iff zwSh (zwShW no ose)
theorem cnShell_wrong16 : ¬Law CnShell (fun a => argM "_make_subprocess_transport" (fun l => l.take 2 ++ .bool false :: l.drop 3) (cnShell a)) := refutedBy cnShell_iff zwSh zwShW
def zwEx : SpawnBy := { zwSh with args := [st "-l", .obj 9] }
theorem cnExec_wrong1 : ¬Law CnExec (fun a => cnExec { a with args := [] }) := refutedBy cnExec_iff zwEx zwShW
theorem cnExec_wrong2 : ¬Law CnExec (fun a => cnExec { a with stdin := none }) := refutedBy cnExec_iff zwEx zwShW
theorem cnExec_wrong3 : ¬Law CnExec (fun a => cnExec { a with stdout := some (dflt a.stdout .none) }) := refutedBy cnExec_iff zwEx zwShW
theorem cnExec_wrong4 : ¬Law CnExec (fun a => cnExec { a with stderr := none }) := refutedBy cnExec_iff zwEx zwShW
theorem cnExec_wrong5 : ¬Law CnExec (fun a => cnExec { a with kw := [] }) := refutedBy cnExec_iff zwEx zwShW
theorem cnExec_wrong6 : ¬Law CnExec (fun a => cnExec { a with shell := some (dflt a.shell (.bool true)) }) := refutedBy cnExec_iff zwEx zwShW
/-- shell=True is dropped in silence. -/
theorem cnExec_wrong7 : ¬Law CnExec (fun a => cnExec { a with shell := none }) := refutedBy cnExec_iff ({ zwEx with shell := some (.bool true) }) zwShW
theorem cnExec_wrong8 : ¬Law CnExec (fun a => passL "ValueError" (cnExec a)) := refutedBy cnExec_iff ({ zwEx with newlines := some (.bool true) }) zwShW
theorem cnExec_wrong9 : ¬Law CnExec (fun a => cnExec { a with bufsize := none }) := refutedBy cnExec_iff ({ zwEx with bufsize := some (.int 1) }) zwShW
theorem cnExec_wrong10 : ¬Law CnExec (fun a => cnExec { a with text := none }) := refutedBy cnExec_iff ({ zwEx with text := some (.bool true) }) zwShW
theorem cnExec_wrong11 : ¬Law CnExec (fun a => cnExec { a with encoding := none }) := refutedBy cnExec_iff ({ zwEx with encoding := some (st "utf-8") }) zwShW
theorem cnExec_wrong12 : ¬Law CnExec (fun a => cnExec { a with errors := none }) := refutedBy cnExec_iff ({ zwEx with errors := some (st "strict") }) zwShW
theorem cnExec_wrong13 : ¬Law CnExec (fun a => sk "logger.info" (cnExec a)) := refutedBy cnExec_iff zwEx (zwShW yes)
/-- Other text than that of the program alone -/
theorem cnExec_wrong14 : ¬Law CnExec (fun a => argM "_log_subprocess" (fun l => st "execute program with secrets" :: l.drop 1) (cnExec a)) := refutedBy cnExec_iff zwEx (zwShW yes)
theorem cnExec_wrong15 : ¬Law CnExec (fun a => argM "_make_subprocess_transport" (fun l => l.take 2 ++ .bool true :: l.drop 3) (cnExec a)) := refutedBy cnExec_iff zwEx zwShW
theorem cnExec_wrong16 : ¬Law CnExec (fun a => passL "OSError" (cnExec a)) := refutedBy cnExec_iff zwEx (zwShW no ose)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
