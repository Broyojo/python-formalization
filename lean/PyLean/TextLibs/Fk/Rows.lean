import PyLean.TextLibs.Fk.Main
import PyLean.TextLibs.Sn.Rows

/-! The statements of the entries for Lib/multiprocessing/forkserver.py, and wrong functions for each row -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd Pf Sn
open PyLean.TextLibs.Bd (T)

def ServerObjectLaws : Prop := Law ServerStartAt serverStart ∧ Law ServerStopAt serverStop ∧ Law StopUnlockedAt stopUnlocked ∧ Law SetPreloadAt setPreload ∧ Law InheritedFdsAt inheritedFds
theorem serverObjectLaws : ServerObjectLaws := ⟨fun _ _ _ _ => serverStart_iff, fun _ _ _ _ => serverStop_iff, fun _ _ _ _ => stopUnlocked_iff, fun _ _ _ _ => setPreload_iff, fun _ _ _ _ => inheritedFds_iff⟩
def ConnectLaw : Prop := Law ConnectNewAt connectNew
theorem connectLaw : ConnectLaw := fun _ _ _ _ => connectNew_iff
def EnsureLaw : Prop := Law EnsureRunningAt ensureRunning
theorem ensureLaw : EnsureLaw := fun _ _ _ _ => ensureRunning_iff
/-- _handle_import_error; a is on_error, modinfo, warn_stacklevel, exc, and the exception that is handled when it is called. -/
def importErrF (a : V × V × V × X × Option X) : L V := importErr a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
def ImportErrF (a : V × V × V × X × Option X) (w : World) (s : S) (y : R V) : Prop := ImportErrAt a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 w s y
theorem importErrF_iff {a w s y} : ImportErrF a w s y ↔ Gives (importErrF a) w s y := importErr_iff
def PreloadLaws : Prop := Law ImportErrF importErrF ∧ Law PreloadAllAt preloadAll
theorem preloadLaws : PreloadLaws := ⟨fun _ _ _ _ => importErrF_iff, fun _ _ _ _ => preloadAll_iff⟩
def MainLaws : Prop := Law ServerMainAt serverMain ∧ Law (fun (_ : List V) _ s y => y = (.ok .none, s)) sigchldHandler
theorem mainLaws : MainLaws := ⟨fun _ _ _ _ => serverMain_iff, fun _ _ _ _ => gives_pure⟩
/-- _serve_one; a is child_r, fds, unused_fds and handlers. -/
def serveOneF (a : V × List V × List V × List (V × V)) : L V := serveOne a.1 a.2.1 a.2.2.1 a.2.2.2
def ServeOneF (a : V × List V × List V × List (V × V)) (w : World) (s : S) (y : R V) : Prop := ServeOneAt a.1 a.2.1 a.2.2.1 a.2.2.2 w s y
theorem serveOneF_iff {a w s y} : ServeOneF a w s y ↔ Gives (serveOneF a) w s y := serveOne_iff
def ServeOneLaw : Prop := Law ServeOneF serveOneF
theorem serveOneLaw : ServeOneLaw := fun _ _ _ _ => serveOneF_iff
/-- write_signed; a is fd and n, and the answer is None. -/
def writeSignedF (a : V × V) : L V := do let _ ← writeSigned a.1 a.2; return .none
def WriteSignedF (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (WriteSignedAt a.1 a.2 w s) y fun _ s => y = (.ok .none, s)
theorem writeSignedF_iff {a w s y} : WriteSignedF a w s y ↔ Gives (writeSignedF a) w s y := behind_iff (fun _ => writeSigned_iff) fun _ _ => gives_pure
/-- Both functions, and that the number which is read from the bytes that are written is the one that was sent -/
def SignedLaws : Prop := Law ReadSignedAt readSigned ∧ Law WriteSignedF writeSignedF ∧ ∀ i : Int, -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 → (packQ i).length = 8 ∧ unpackQ (packQ i) = i
theorem signedLaws : SignedLaws := ⟨fun _ _ _ _ => readSigned_iff, fun _ _ _ _ => writeSignedF_iff, fun _ h => ⟨packQ_length, unpackQ_packQ h⟩⟩

/-! ### The object -/
def k32 : A := .ok (bytesV (List.replicate 32 107))
theorem serverStart_wrong1 : ¬Law ServerStartAt (fun a => ns "_inherited_fds" (serverStart a)) := refutedBy serverStart_iff me1 (slW [])
theorem serverStart_wrong2 : ¬Law ServerStartAt (fun a => setTo "_preload_on_error" (st "warn") (serverStart a)) := refutedBy serverStart_iff me1 (slW [])
theorem serverStart_wrong3 : ¬Law ServerStartAt (fun a => setTo "_preload_modules" (V.list []) (serverStart a)) := refutedBy serverStart_iff me1 (slW [])
theorem serverStop_wrong1 : ¬Law ServerStopAt (fun o => do let _ ← me o "_stop_unlocked"; return .none) := refutedBy serverStop_iff me1 (slW [("_lock", o 5)])
theorem serverStop_wrong2 : ¬Law ServerStopAt (fun a => sk "_stop_unlocked" (serverStop a)) := refutedBy serverStop_iff me1 (slW [("_lock", o 5)])
theorem serverStop_wrong3 : ¬Law ServerStopAt (fun a => passL "OSError" (serverStop a)) := refutedBy serverStop_iff me1 (slW [("_lock", o 5)] [("_stop_unlocked", [ose])])
def suW (p : A := int 77) (b : A := no) (c : A := ok) : World := slW [("_forkserver_pid", p), ("_forkserver_alive_fd", int 5), ("_forkserver_address", txt "/s")] [("util.is_abstract_socket_namespace", [b]), ("os.close", [c])]
/-- The server is not waited for. -/
theorem stopUnlocked_wrong1 : ¬Law StopUnlockedAt (fun a => sk "os.waitpid" (stopUnlocked a)) := refutedBy stopUnlocked_iff me1 suW
theorem stopUnlocked_wrong2 : ¬Law StopUnlockedAt (fun a => sk "os.unlink" (stopUnlocked a)) := refutedBy stopUnlocked_iff me1 suW
/-- An abstract address is taken for a file. -/
theorem stopUnlocked_wrong3 : ¬Law StopUnlockedAt (fun a => hear "util.is_abstract_socket_namespace" no (stopUnlocked a)) := refutedBy stopUnlocked_iff me1 (suW (b := yes))
theorem stopUnlocked_wrong4 : ¬Law StopUnlockedAt (fun a => ns "_forkserver_authkey" (stopUnlocked a)) := refutedBy stopUnlocked_iff me1 suW
theorem stopUnlocked_wrong5 : ¬Law StopUnlockedAt (fun a => passL "OSError" (stopUnlocked a)) := refutedBy stopUnlocked_iff me1 (suW (c := ose))
def spA (e : Option V := none) (l : V := V.list [st "a"]) : V × V × Option V := (.obj 1, l, e)
theorem setPreload_wrong1 : ¬Law SetPreloadAt (fun a => setPreload (a.1, a.2.1, some (a.2.2.getD (st "warn")))) := refutedBy setPreload_iff spA (slW [])
theorem setPreload_wrong2 : ¬Law SetPreloadAt (fun a => setPreload (a.1, a.2.1, none)) := refutedBy setPreload_iff (spA (some (st "fail"))) (slW [])
/-- A member that is no text is taken. -/
theorem setPreload_wrong3 : ¬Law SetPreloadAt (fun a => do let _ ← sets a.1 "_preload_modules" a.2.1; let _ ← sets a.1 "_preload_on_error" (st "ignore"); return .none) := refutedBy setPreload_iff (spA (l := V.list [st "a", .int 5])) (slW [])
theorem setPreload_wrong4 : ¬Law SetPreloadAt (fun a => setPreload (a.1, a.2.1, some (st "ignore"))) := refutedBy setPreload_iff (spA (some (st "x"))) (slW [])
/-- The members before the first wrong one are kept. -/
theorem setPreload_wrong5 : ¬Law SetPreloadAt (fun a => passL "TypeError" (setPreload a)) := refutedBy setPreload_iff (spA (l := V.list [.int 5])) (slW [])
theorem inheritedFds_wrong1 : ¬Law InheritedFdsAt (fun a => asA "_inherited_fds" "_fds" (inheritedFds a)) := refutedBy inheritedFds_iff me1 (slW [("_inherited_fds", o 5), ("_fds", o 6)])
theorem inheritedFds_wrong2 : ¬Law InheritedFdsAt (fun a => andV .none (inheritedFds a)) := refutedBy inheritedFds_iff me1 (slW [("_inherited_fds", o 5)])
/-- A process that no server started gets an empty list, not None. -/
theorem inheritedFds_wrong3 : ¬Law InheritedFdsAt (fun a => do let v ← inheritedFds a; if v = .none then return V.list [] else return v) := refutedBy inheritedFds_iff me1 (slW [("_inherited_fds", .ok .none)])

/-! ### connect_to_new_process -/
def lisV (l : List V) : V := V.dict (V.dict (V.list l))
/-- h: what answer_challenge() does; m, e: the modules and the rule for errors; d: what sendfds() does -/
def cnW (h : A := ok) (e : A := txt "fail") (d : A := ok) (k : A := k32) (c : A := ok) : World := slW [("_forkserver_authkey", k), ("_forkserver_address", txt "/s"), ("_forkserver_alive_fd", int 5), ("_preload_modules", .ok (lisV [st "a"])), ("_preload_on_error", e)]
  [("socket.socket", [o 11]), ("with", [o 11]), ("os.pipe", [tuple [.int 3, .int 4], tuple [.int 6, .int 7]]), ("resource_tracker.getfd", [int 8]), ("fileno", [int 9]), ("connection.Connection", [o 12]), ("connection.answer_challenge", [h]), ("reduction.sendfds", [d]), ("os.close", [c])]
def cnA (l : List V := [.int 1]) : V × V := (.obj 1, lisV l)
/-- The key is not checked. -/
theorem connect_wrong1 : ¬Law ConnectNewAt (fun a => sk "connection.answer_challenge" (connectNew a)) := refutedBy connectNew_iff cnA cnW
/-- Only the server shows that it has the key. -/
theorem connect_wrong2 : ¬Law ConnectNewAt (fun a => sk "connection.deliver_challenge" (connectNew a)) := refutedBy connectNew_iff cnA cnW
/-- A server without a key is taken. -/
theorem connect_wrong3 : ¬Law ConnectNewAt (fun a => seeA "_forkserver_authkey" k32 (connectNew a)) := refutedBy connectNew_iff cnA (cnW (k := .ok .none))
/-- One descriptor more is let through. -/
theorem connect_wrong4 : ¬Law ConnectNewAt (fun a => passL "ValueError" (connectNew a)) := refutedBy connectNew_iff (cnA (List.replicate 252 (.int 1))) cnW
/-- The connection object keeps the descriptor of the socket. -/
theorem connect_wrong5 : ¬Law ConnectNewAt (fun a => sk "_detach" (connectNew a)) := refutedBy connectNew_iff cnA cnW
/-- The note is given for every rule. -/
theorem connect_wrong6 : ¬Law ConnectNewAt (fun a => seeA "_preload_on_error" (txt "fail") (connectNew a)) := refutedBy connectNew_iff cnA (cnW (err "EOFError") (txt "warn"))
/-- The descriptors stay open when the sending fails. -/
theorem connect_wrong7 : ¬Law ConnectNewAt (fun a => sk "os.close" (connectNew a)) := refutedBy connectNew_iff cnA (cnW (d := ose))
theorem connect_wrong8 : ¬Law ConnectNewAt (fun a => do let v ← connectNew a; match v with | .cons x (.cons y .nil) => return V.list [y, x] | v => return v) := refutedBy connectNew_iff cnA cnW
/-- There may be no server. -/
theorem connect_wrong9 : ¬Law ConnectNewAt (fun a => sk "ensure_running" (connectNew a)) := refutedBy connectNew_iff cnA cnW

/-! ### ensure_running -/
/-- p: the pid of the server; q: what waitpid() gives; m: the modules; x: what spawnv_passfds() does; r: what os.write() does -/
def erW (p : A := .ok .none) (q : A := tuple [.int 0, .int 0]) (m : A := .ok (lisV [])) (x : A := int 90) (r : A := int 32) (b : A := no) (e : A := txt "warn") : World :=
  slW [("_lock", o 10), ("_forkserver_pid", p), ("_forkserver_alive_fd", int 5), ("_preload_modules", m), ("_preload_on_error", e), ("_forkserver_authkey", k32)]
    [("os.waitpid", [q]), ("socket.socket", [o 11]), ("with", [o 10, o 11]), ("connection.arbitrary_address", [txt "/s"]), ("util.is_abstract_socket_namespace", [b]), ("os.pipe", [tuple [.int 3, .int 4], tuple [.int 6, .int 7]]), ("fileno", [int 9]), ("spawn.get_executable", [txt "py"]), ("util._args_from_interpreter_flags", [.ok (lisV [st "-I"])]),
      ("util.spawnv_passfds", [x]), ("os.urandom", [k32]), ("os.write", [r]), ("spawn.get_preparation_data", [o 13]), ("in", [yes]), ("[]", [.ok (lisV [st "p"])])]
/-- A server that has ended is taken for one that runs. -/
theorem ensure_wrong1 : ¬Law EnsureRunningAt (fun a => hear "os.waitpid" (tuple [.int 0, .int 0]) (ensureRunning a)) := refutedBy ensureRunning_iff me1 (erW (int 77) (tuple [.int 77, .int 9]))
/-- A second server is started. -/
theorem ensure_wrong2 : ¬Law EnsureRunningAt (fun a => seeA "_forkserver_pid" (.ok .none) (ensureRunning a)) := refutedBy ensureRunning_iff me1 (erW (int 77))
/-- Others may use the socket. -/
theorem ensure_wrong3 : ¬Law EnsureRunningAt (fun a => sk "os.chmod" (ensureRunning a)) := refutedBy ensureRunning_iff me1 erW
/-- The ends of the server stay open here. -/
theorem ensure_wrong4 : ¬Law EnsureRunningAt (fun a => sk "os.close" (ensureRunning a)) := refutedBy ensureRunning_iff me1 erW
/-- The key is not told to the server. -/
theorem ensure_wrong5 : ¬Law EnsureRunningAt (fun a => sk "os.write" (ensureRunning a)) := refutedBy ensureRunning_iff me1 erW
theorem ensure_wrong6 : ¬Law EnsureRunningAt (fun a => argF "os.urandom" (fun _ => [.int 16]) (ensureRunning a)) := refutedBy ensureRunning_iff me1 erW
/-- The server is known although it was not started. -/
theorem ensure_wrong7 : ¬Law EnsureRunningAt (fun a => passL "OSError" (ensureRunning a)) := refutedBy ensureRunning_iff me1 (erW (x := ose))
theorem ensure_wrong8 : ¬Law EnsureRunningAt (fun a => ns "_forkserver_alive_fd" (ensureRunning a)) := refutedBy ensureRunning_iff me1 erW
/-- The rule for errors is not passed on. -/
theorem ensure_wrong9 : ¬Law EnsureRunningAt (fun a => seeA "_preload_on_error" (txt "ignore") (ensureRunning a)) := refutedBy ensureRunning_iff me1 (erW (m := .ok (lisV [st "a"])))

/-! ### The modules that are loaded before -/
def ieX : X := builtinX "ImportError" [] (cs "m")
def ieA (p : String) (c : Option X := some ieX) : V × V × V × X × Option X := (st p, st "i", .int 2, ieX, c)
/-- A rule "fail" is only warned about. -/
theorem importErr_wrong1 : ¬Law ImportErrF (fun a => importErrF (st "warn", a.2)) := refutedBy importErrF_iff (ieA "fail") (slW [])
theorem importErr_wrong2 : ¬Law ImportErrF (fun a => importErrF (st "ignore", a.2)) := refutedBy importErrF_iff (ieA "warn") (slW [])
/-- The line that is shown is the one of this function. -/
theorem importErr_wrong3 : ¬Law ImportErrF (fun a => importErrF (a.1, a.2.1, .int 1, a.2.2.2)) := refutedBy importErrF_iff (ieA "warn") (slW [])
/-- `raise exc` in the place of `raise` -/
theorem importErr_wrong4 : ¬Law ImportErrF (fun a => importErrF (a.1, a.2.1, a.2.2.1, a.2.2.2.1, some a.2.2.2.1)) := refutedBy importErrF_iff (ieA "fail" none) (slW [])
/-- A rule that is not known is an error. -/
theorem importErr_wrong5 : ¬Law ImportErrF (fun a => if a.1 = st "x" then fail (builtinX "ValueError" [] (cs "x")) else importErrF a) := refutedBy importErrF_iff (ieA "x") (slW [])
/-- The truth of the last answer is not asked, so that its error is lost. -/
theorem importErr_wrong6 : ¬Law ImportErrF (fun a => passL "ValueError" (importErrF a)) := refutedBy importErrF_iff (.obj 1, st "i", .int 2, ieX, some ieX) (slW [] [("==", [no, no, o 5]), ("bool", [err "ValueError"])])
/-- m: what import_main_path() does; i: what __import__() does -/
def pwW (m : A := ok) (i : A := ok) : World := slW [("argv", o 11), ("path", o 12)] [("process.current_process", [o 20]), ("spawn.import_main_path", [m]), ("__import__", [i])]
def pwA (e : Option V := none) (l : List V := [st "__main__", st "a"]) (m : Option V := some (st "/m.py")) : Pre := ⟨lisV l, m, some (.obj 3), some (.obj 4), e⟩
theorem preload_wrong1 : ¬Law PreloadAllAt (fun a => preloadAll { a with onError := none }) := refutedBy preloadAll_iff (pwA (some (st "fail"))) (pwW (i := err "ImportError"))
/-- An error of the main module goes on. -/
theorem preload_wrong2 : ¬Law PreloadAllAt (fun a => preloadAll { a with onError := some (a.onError.getD (st "fail")) }) := refutedBy preloadAll_iff pwA (pwW (err "ValueError"))
/-- The main module is loaded although it is not in the list. -/
theorem preload_wrong3 : ¬Law PreloadAllAt (fun a => preloadAll { a with main := none }) := refutedBy preloadAll_iff pwA pwW
theorem preload_wrong4 : ¬Law PreloadAllAt (fun a => preloadAll { a with path := none }) := refutedBy preloadAll_iff pwA pwW
theorem preload_wrong5 : ¬Law PreloadAllAt (fun a => preloadAll { a with argv := none }) := refutedBy preloadAll_iff pwA pwW
/-- What the modules wrote stays in the buffers. -/
theorem preload_wrong6 : ¬Law PreloadAllAt (fun a => sk "util._flush_std_streams" (preloadAll a)) := refutedBy preloadAll_iff pwA pwW
/-- The mark stays when the main module raises. -/
theorem preload_wrong7 : ¬Law PreloadAllAt (fun a => sk "delattr" (preloadAll a)) := refutedBy preloadAll_iff pwA (pwW (err "KeyboardInterrupt" ["BaseException"]))
/-- Every exception of a module is passed over. -/
theorem preload_wrong8 : ¬Law PreloadAllAt (fun a => passL "ValueError" (preloadAll a)) := refutedBy preloadAll_iff pwA (pwW (i := err "ValueError"))

/-! ### The server -/
/-- f: the thing that is ready each time; n: how often; p: what fork() gives; q: what waitpid() gives; c: what a challenge does; k: the key; e: the errno; a: what accept() gives -/
def fmW (f : A) (n : List A := [.ok (V.list [V.list [.obj 30, .int 1]]), brk]) (p : A := int 77) (q : List A := [tuple [.int 0, .int 0]]) (c : A := ok) (k : A := k32) (e : A := int 103) (a : A := tuple [.obj 15, st ""]) (r : A := .ok (lisV [.int 41, .int 42, .int 43, .int 44, .int 45])) : World :=
  slW [("fileobj", f), ("stderr", o 16)] [("os.read", [k]), ("os.pipe", [tuple [.int 20, .int 21]]), ("socket.socket", [o 11]), ("with", [o 11, o 12, o 15]), ("selectors.DefaultSelector", [o 12]), ("getsockname", [txt "/s"]), ("select", n), ("accept", [a]), ("os.fork", [p]), ("os.waitpid", q), ("os.waitstatus_to_exitcode", [int 1]), ("connection.deliver_challenge", [c]), ("exc.errno", [e]), ("reduction.recvfds", [r]), ("connection.Connection", [o 17]), ("os.write", [int 8]), ("spawn._main", [int 5]), ("os.dup", [int 46]), ("fileno", [int 9])]
def fmA (k : Option V := none) : Job := { listener := .int 3, alive := .int 4, preload := lisV [], authkey := k }
def kk : Option V := some (.int 5)
/-- The server goes on when no client is left. -/
theorem main_wrong1 : ¬Law ServerMainAt (fun a => passL "SystemExit" (serverMain a)) := refutedBy serverMain_iff fmA (fmW (int 4) (k := .ok (bytesV [])))
/-- The end of the alive pipe is not looked at. -/
theorem main_wrong2 : ¬Law ServerMainAt (fun a => hear "os.read" (.ok (bytesV [])) (serverMain a)) := refutedBy serverMain_iff fmA (fmW (int 4) (k := .ok (bytesV [120])))
/-- The two ends for SIGCHLD can block. -/
theorem main_wrong3 : ¬Law ServerMainAt (fun a => sk "os.set_blocking" (serverMain a)) := refutedBy serverMain_iff fmA (fmW (int 4) (k := .ok (bytesV [])))
/-- The client's descriptors stay open in the server. -/
theorem main_wrong4 : ¬Law ServerMainAt (fun a => sk "os.close" (serverMain a)) := refutedBy serverMain_iff fmA (fmW (o 11))
/-- A request is served without the key. -/
theorem main_wrong5 : ¬Law ServerMainAt (fun a => sk "connection.deliver_challenge" (serverMain a)) := refutedBy serverMain_iff (fmA kk) (fmW (o 11))
theorem main_wrong6 : ¬Law ServerMainAt (fun a => sk "connection.answer_challenge" (serverMain a)) := refutedBy serverMain_iff (fmA kk) (fmW (o 11))
/-- A client with another key ends the server. -/
theorem main_wrong7 : ¬Law ServerMainAt (fun a => hear "connection.deliver_challenge" (err "OSError") (serverMain a)) := refutedBy serverMain_iff (fmA kk) (fmW (o 11) (c := err "AuthenticationError") (e := int 9))
/-- The client does not get the pid. -/
theorem main_wrong8 : ¬Law ServerMainAt (fun a => sk "os.write" (serverMain a)) := refutedBy serverMain_iff fmA (fmW (o 11))
/-- A short key is taken. -/
theorem main_wrong9 : ¬Law ServerMainAt (fun a => hear "os.read" k32 (serverMain a)) := refutedBy serverMain_iff (fmA kk) (fmW (int 4) (k := .ok (bytesV [107])))
/-- An OSError with another errno is passed over. -/
theorem main_wrong10 : ¬Law ServerMainAt (fun a => hear "exc.errno" (int 103) (serverMain a)) := refutedBy serverMain_iff fmA (fmW (o 11) (a := ose) (e := int 9))
/-- The new process goes on as a second server. -/
theorem main_wrong11 : ¬Law ServerMainAt (fun a => sk "os._exit" (serverMain a)) := refutedBy serverMain_iff fmA (fmW (o 11) (p := int 0))
/-- The new process keeps the handlers of the server. -/
theorem main_wrong12 : ¬Law ServerMainAt (fun a => sk "atexit._clear" (serverMain a)) := refutedBy serverMain_iff fmA (fmW (o 11) (p := int 0))
/-- One child is taken for each SIGCHLD, although a signal can stand for more than one. -/
theorem main_wrong13 : ¬Law ServerMainAt (fun a => hear "os.waitpid" (tuple [.int 0, .int 0]) (serverMain a)) := refutedBy serverMain_iff fmA (fmW (int 20) (q := [tuple [.int 8, .int 0], tuple [.int 0, .int 0]]))
/-- A child that is not known is not warned about. -/
theorem main_wrong14 : ¬Law ServerMainAt (fun a => sk "warnings.warn" (serverMain a)) := refutedBy serverMain_iff fmA (fmW (int 20) (q := [tuple [.int 8, .int 0], tuple [.int 0, .int 0]]))
def soA (l : List V := [.int 1, .int 2, .int 3]) : V × List V × List V × List (V × V) := (.int 9, l, [.int 7], [(cls "signal.SIGINT", .obj 8)])
theorem serveOne_wrong1 : ¬Law ServeOneF (fun a => sk "signal.signal" (serveOneF a)) := refutedBy serveOneF_iff soA (slW [])
theorem serveOne_wrong2 : ¬Law ServeOneF (fun a => sk "os.close" (serveOneF a)) := refutedBy serveOneF_iff soA (slW [])
/-- The first two descriptors change places. -/
theorem serveOne_wrong3 : ¬Law ServeOneF (fun a => match a.2.1 with | x :: y :: r => serveOneF (a.1, y :: x :: r, a.2.2) | _ => serveOneF a) := refutedBy serveOneF_iff soA (slW [])
theorem serveOne_wrong4 : ¬Law ServeOneF (fun a => ns "_inherited_fds" (serveOneF a)) := refutedBy serveOneF_iff soA (slW [])
/-- The code of the process is dropped. -/
theorem serveOne_wrong5 : ¬Law ServeOneF (fun a => andV .none (serveOneF a)) := refutedBy serveOneF_iff soA (slW [] [("spawn._main", [int 5])])

/-! ### The signed numbers -/
def rsW (l : List T) : World := slW [] [("os.readinto", l.map fun t => .ok (bytesV t))]
/-- Fewer bytes are taken for the whole number. -/
theorem readSigned_wrong1 : ¬Law ReadSignedAt (fun f => do let v ← fn "os.readinto" [f, .int 8]; let t ← lift (Rd.bytesM v); return .int (unpackQ t)) := refutedBy readSigned_iff (.int 5) (rsW [[1, 2, 3], [4, 5, 6, 7, 8]])
/-- The highest byte first -/
theorem readSigned_wrong2 : ¬Law ReadSignedAt (fun f => do let v ← fn "os.readinto" [f, .int 8]; let t ← lift (Rd.bytesM v); return .int (unpackQ t.reverse)) := refutedBy readSigned_iff (.int 5) (rsW [[1, 0, 0, 0, 0, 0, 0, 0]])
/-- Without a sign -/
theorem readSigned_wrong3 : ¬Law ReadSignedAt (fun f => do let v ← fn "os.readinto" [f, .int 8]; let t ← lift (Rd.bytesM v); return .int (up8 t)) := refutedBy readSigned_iff (.int 5) (rsW [[255, 255, 255, 255, 255, 255, 255, 255]])
/-- The end of the stream is the number 0. -/
theorem readSigned_wrong4 : ¬Law ReadSignedAt (fun f => do match ← tryL (readSigned f) ["EOFError"] with | .inl _ => return .int 0 | .inr v => return v) := refutedBy readSigned_iff (.int 5) (rsW [[]])
def wsW (l : List A := [int 8]) : World := slW [] [("os.write", l)]
/-- What was not written is left out. -/
theorem writeSigned_wrong1 : ¬Law WriteSignedF (fun a => do let _ ← fn "os.write" [a.1, bytesV (packQ ((numOf a.2).getD 0))]; return .none) := refutedBy writeSignedF_iff (.int 5, .int (-2)) (wsW [int 3, int 5])
/-- Nothing written is no error. -/
theorem writeSigned_wrong2 : ¬Law WriteSignedF (fun a => passL "RuntimeError" (writeSignedF a)) := refutedBy writeSignedF_iff (.int 5, .int 1) (wsW [int 0])
/-- A number that is too large is cut. -/
theorem writeSigned_wrong3 : ¬Law WriteSignedF (fun a => do let _ ← sendAll a.1 (packQ ((numOf a.2).getD 0)); return .none) := refutedBy writeSignedF_iff (.int 5, .int 9223372036854775808) wsW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk
