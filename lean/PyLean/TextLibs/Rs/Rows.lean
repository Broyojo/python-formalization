import PyLean.TextLibs.Rs.Main
import PyLean.TextLibs.Ct.Rows

/-! The statements of the entries for Lib/multiprocessing/resource_tracker.py, and wrong functions for each row -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs

open PyLean PyLean.CoreLibs.Cli Cn Ct
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

def SmallLaws : Prop := Law CleanupNoopAt cleanupNoop ∧ Law TrackerInitAt trackerInit ∧ Law ReentrantErrorAt reentrantError ∧ Law TrackerDelAt trackerDel ∧ Law GetfdAt getfd ∧ Law EnsureRunningAt ensureRunning ∧ Law RegisterAt register ∧ Law UnregisterAt unregister
theorem smallLaws : SmallLaws := ⟨fun _ _ _ _ => cleanupNoop_iff, fun _ _ _ _ => trackerInit_iff, fun _ _ _ _ => reentrantError_iff, fun _ _ _ _ => trackerDel_iff, fun _ _ _ _ => getfd_iff, fun _ _ _ _ => ensureRunning_iff, fun _ _ _ _ => register_iff, fun _ _ _ _ => unregister_iff⟩
def StopLaws : Prop := Law StopPAt stopP ∧ Law StopLockedAt stopLocked ∧ Law AfterForkAt afterFork ∧ Law TeardownAt teardown
theorem stopLaws : StopLaws := ⟨fun _ _ _ _ => stopP_iff, fun _ _ _ _ => stopLocked_iff, fun _ _ _ _ => afterFork_iff, fun _ _ _ _ => teardown_iff⟩
def LaunchLaw : Prop := Law LaunchAt launch
theorem launchLaw : LaunchLaw := fun _ _ _ _ => launch_iff
def WriteLaws : Prop := Law EnsureWriteAt ensureWrite ∧ Law ProbeAt probe ∧ Law CheckAliveAt checkAlive ∧ Law WritePAt writeP
theorem writeLaws : WriteLaws := ⟨fun _ _ _ _ => ensureWrite_iff, fun _ _ _ _ => probe_iff, fun _ _ _ _ => checkAlive_iff, fun _ _ _ _ => writeP_iff⟩

/-- A line of the simple format gives back what is in it when neither the command nor the type has a colon and no white space stands at the two ends of the line. -/
theorem simple_back {c n r : T} {w s} (hc : 58 ∉ c) (hr : 58 ∉ r) (a : ∀ x ∈ c ++ (n ++ r), x < 128) (h1 : ∀ x, c.head? = some x → isWs x = false) (h2 : ∀ x, r.getLast? = some x → isWs x = false) :
    Gives (decodeSimple (c ++ (58 :: (n ++ (58 :: (r ++ [10])))))) w s (.ok (c, r, n), s) := by
  have e : stripB (c ++ (58 :: (n ++ (58 :: (r ++ [10]))))) = c ++ (58 :: (n ++ 58 :: r)) := by
    refine (stripB_iff.1 ⟨[], [10], by simp, by simp, by decide, fun x h => ?_, fun x h => ?_⟩).symm
    · cases c with | nil => cases h; decide | cons d c => exact h1 x h
    · rw [show c ++ (58 :: (n ++ 58 :: r)) = (c ++ 58 :: n) ++ (58 :: r) by simp, List.getLast?_append] at h
      cases r with | nil => cases h; decide | cons d r => rw [List.getLast?_cons_cons] at h; cases q : (d :: r).getLast? with
                                                                                        | none => simp at q
                                                                                        | some z => rw [q] at h; exact h2 x (by rw [q]; exact h)
  refine decodeSimple_iff.1 ?_; unfold DecodeSimpleAt; rw [e]
  intro x hx; rw [hx.1 (by intro x hx; simp only [List.mem_append, List.mem_cons] at hx a; have := a x; rcases hx with h | rfl | h | rfl | h <;> first | decide | exact this (by simp [h]))]
  refine ⟨nofun, fun _ _ q => ?_⟩; cases q
  intro x hx; rw [hx.1 c _ rfl hc]; refine ⟨nofun, fun _ _ q => ?_⟩; cases q
  intro x hx; rw [hx.1 n r rfl hr]; refine ⟨nofun, fun _ _ q => ?_⟩; cases q; rfl
/-- The JSON line of register() and unregister() has at most 512 bytes when the name has at most 255 and the type, as JSON with its quotes, at most 125. -/
theorem json_short {c r b : T} (hc : c.length ≤ 12) (hr : r.length ≤ 125) (hb : b.length ≤ 255) : (cs "{\"cmd\":" ++ (c ++ (cs ",\"rtype\":" ++ (r ++ (cs ",\"base64_name\":\"" ++ (b64u b ++ cs "\"}\n")))))).length ≤ 512 := by
  have e1 : (cs "{\"cmd\":").length = 7 := by decide
  have e2 : (cs ",\"rtype\":").length = 9 := by decide
  have e3 : (cs ",\"base64_name\":\"").length = 16 := by decide
  have e4 : (cs "\"}\n").length = 3 := by decide
  simp only [List.length_append, e1, e2, e3, e4, b64u_length]; omega
def MessageLaws : Prop := Law SendPAt sendP ∧ Law DecodeMessageAt decodeMessage ∧
  (∀ t : T, (∀ c ∈ t, c < 256) → unb64 (b64u t) = t) ∧ (∀ b x, StripB b x ↔ x = stripB b) ∧ (∀ (o v : V) l, pairsIn o = some l → (NameFieldAt o v ↔ v = nameField o)) ∧
  (∀ c r b : T, c.length ≤ 12 → r.length ≤ 125 → b.length ≤ 255 → (cs "{\"cmd\":" ++ (c ++ (cs ",\"rtype\":" ++ (r ++ (cs ",\"base64_name\":\"" ++ (b64u b ++ cs "\"}\n")))))).length ≤ 512) ∧
  ∀ (c n r : T) w s, 58 ∉ c → 58 ∉ r → (∀ x ∈ c ++ (n ++ r), x < 128) → (∀ x, c.head? = some x → isWs x = false) → (∀ x, r.getLast? = some x → isWs x = false) → Gives (decodeSimple (c ++ (58 :: (n ++ (58 :: (r ++ [10])))))) w s (.ok (c, r, n), s)
theorem messageLaws : MessageLaws := ⟨fun _ _ _ _ => sendP_iff, fun _ _ _ _ => decodeMessage_iff, b64u_back, fun _ _ => stripB_iff, fun _ _ _ h => nameField_is h, fun _ _ _ => json_short, fun _ _ _ _ _ => simple_back⟩
def MainLaw : Prop := Law MainPAt mainP
theorem mainLaw : MainLaw := fun _ _ _ _ => mainP_iff

/-! ### Small bodies -/
theorem cleanupNoop_wrong1 : ¬Law CleanupNoopAt (fun _ => return .none) := refutedBy cleanupNoop_iff me1 (slW [])
theorem cleanupNoop_wrong2 : ¬Law CleanupNoopAt (fun a => do let t ← lift (strA a); fail (builtinX "RuntimeError" [] t)) := refutedBy cleanupNoop_iff (st "x") (slW [])
theorem cleanupNoop_wrong3 : ¬Law CleanupNoopAt (fun _ => fail (builtinX "ValueError" [] (cs "noop should never be registered or cleaned up"))) := refutedBy cleanupNoop_iff me1 (slW [])
/-- `return ReentrantCallError(...)` -/
theorem reentrantError_wrong1 : ¬Law ReentrantErrorAt (fun _ => return excObj (builtinX "ReentrantCallError" ["RuntimeError"] (cs "Reentrant call into the multiprocessing resource tracker"))) := refutedBy reentrantError_iff me1 (slW [])
theorem reentrantError_wrong2 : ¬Law ReentrantErrorAt (fun _ => fail (builtinX "RuntimeError" [] (cs "Reentrant call into the multiprocessing resource tracker"))) := refutedBy reentrantError_iff me1 (slW [])
theorem reentrantError_wrong3 : ¬Law ReentrantErrorAt (fun _ => fail (builtinX "ReentrantCallError" ["RuntimeError"] [])) := refutedBy reentrantError_iff me1 (slW [])
theorem trackerInit_wrong1 : ¬Law TrackerInitAt (fun a => hear "threading.RLock" (o 5) (do let _ ← fn "threading.Lock"; trackerInit a)) := refutedBy trackerInit_iff me1 (slW [])
theorem trackerInit_wrong2 : ¬Law TrackerInitAt (fun a => ns "_waitpid_timed_out" (trackerInit a)) := refutedBy trackerInit_iff me1 (slW [])
theorem trackerInit_wrong3 : ¬Law TrackerInitAt (fun a => setTo "_use_simple_format" (.bool true) (trackerInit a)) := refutedBy trackerInit_iff me1 (slW [])
theorem trackerInit_wrong4 : ¬Law TrackerInitAt (fun a => setTo "_fd" (.int 0) (trackerInit a)) := refutedBy trackerInit_iff me1 (slW [])
/-- With the lock, as _stop() does by default -/
theorem trackerDel_wrong1 : ¬Law TrackerDelAt (fun a => nk "_stop" (trackerDel a)) := refutedBy trackerDel_iff me1 (slW [])
/-- Without a limit for the wait -/
theorem trackerDel_wrong2 : ¬Law TrackerDelAt (fun a => argK "_stop" (·.take 1) (trackerDel a)) := refutedBy trackerDel_iff me1 (slW [])
theorem trackerDel_wrong3 : ¬Law TrackerDelAt (fun a => passL "OSError" (trackerDel a)) := refutedBy trackerDel_iff me1 (slW [] [("_stop", [ose])])
theorem getfd_wrong1 : ¬Law GetfdAt (fun a => sk "ensure_running" (getfd a)) := refutedBy getfd_iff me1 (slW [("_fd", int 5)])
theorem getfd_wrong2 : ¬Law GetfdAt (fun a => me a "ensure_running") := refutedBy getfd_iff me1 (slW [("_fd", int 5)])
theorem getfd_wrong3 : ¬Law GetfdAt (fun a => asA "_fd" "_pid" (getfd a)) := refutedBy getfd_iff me1 (slW [("_fd", int 5)])
theorem ensureRunning_wrong1 : ¬Law EnsureRunningAt (fun a => andV .none (ensureRunning a)) := refutedBy ensureRunning_iff me1 (slW [] [("_ensure_running_and_write", [int 3])])
theorem ensureRunning_wrong2 : ¬Law EnsureRunningAt (fun a => me a "_launch") := refutedBy ensureRunning_iff me1 (slW [])
theorem ensureRunning_wrong3 : ¬Law EnsureRunningAt (fun a => me a "_ensure_running_and_write" [bytesV []]) := refutedBy ensureRunning_iff me1 (slW [])
def rgA : V × V × V := (.obj 1, st "/a", st "semaphore")
theorem register_wrong1 : ¬Law RegisterAt (fun a => register (a.1, a.2.2, a.2.1)) := refutedBy register_iff rgA (slW [])
theorem register_wrong2 : ¬Law RegisterAt unregister := refutedBy register_iff rgA (slW [])
theorem register_wrong3 : ¬Law RegisterAt (fun a => me a.1 "_send" [st "REGISTER", a.2.1, a.2.2]) := refutedBy register_iff rgA (slW [] [("_send", [int 3])])
theorem unregister_wrong1 : ¬Law UnregisterAt (fun a => unregister (a.1, a.2.2, a.2.1)) := refutedBy unregister_iff rgA (slW [])
theorem unregister_wrong2 : ¬Law UnregisterAt register := refutedBy unregister_iff rgA (slW [])
theorem unregister_wrong3 : ¬Law UnregisterAt (fun a => passL "ValueError" (unregister a)) := refutedBy unregister_iff rgA (slW [] [("_send", [err "ValueError"])])

/-! ### _after_fork_in_child, _stop, _stop_locked, _teardown_dead_process -/
def afW (k : A := no) (c : A := ok) : World := slW [("_fd", int 5), ("preserve_fd", k)] [("os.close", [c])]
/-- The descriptor stays open. -/
theorem afterFork_wrong1 : ¬Law AfterForkAt (fun a => seeA "preserve_fd" yes (afterFork a)) := refutedBy afterFork_iff me1 afW
theorem afterFork_wrong2 : ¬Law AfterForkAt (fun a => ns "_pid" (afterFork a)) := refutedBy afterFork_iff me1 afW
theorem afterFork_wrong3 : ¬Law AfterForkAt (fun a => sk "_at_fork_reinit" (afterFork a)) := refutedBy afterFork_iff me1 afW
/-- The OSError of a close() goes on. -/
theorem afterFork_wrong4 : ¬Law AfterForkAt (fun a => do let _ ← hear "os.close" ok (afterFork a); fail (builtinX "OSError" [] (cs "x"))) := refutedBy afterFork_iff me1 (afW no ose)
/-- The descriptor is closed for a child that is to keep it. -/
theorem afterFork_wrong5 : ¬Law AfterForkAt (fun a => seeA "preserve_fd" no (afterFork a)) := refutedBy afterFork_iff me1 (afW yes)
def stW (q : A := yes) (r : A := ok) (x : A := ok) : World := slW [] [("acquire", [q]), ("_stop_locked", [r]), ("with end", [x])]
/-- The wait has no limit. -/
theorem stopP_wrong1 : ¬Law StopPAt (fun a => stopP (a.1, a.2.1, none)) := refutedBy stopP_iff (.obj 1, none, some (.int 1)) stW
/-- Without the lock by default -/
theorem stopP_wrong2 : ¬Law StopPAt (fun a => stopP (a.1, some (a.2.1.getD (.bool false)), a.2.2)) := refutedBy stopP_iff (.obj 1, none, none) stW
/-- A lock that was not taken is released. -/
theorem stopP_wrong3 : ¬Law StopPAt (fun a => do let _ ← hear "acquire" yes (stopP a); return .none) := refutedBy stopP_iff (.obj 1, some (.bool false), none) (stW no)
/-- The lock is kept when _stop_locked() raises. -/
theorem stopP_wrong4 : ¬Law StopPAt (fun a => sk "release" (stopP a)) := refutedBy stopP_iff (.obj 1, some (.bool false), none) (stW yes ose)
/-- Nothing is done without the lock. -/
theorem stopP_wrong5 : ¬Law StopPAt (fun a => sk "_stop_locked" (stopP a)) := refutedBy stopP_iff (.obj 1, some (.bool false), none) (stW no)
/-- What __exit__() answers is not looked at. -/
theorem stopP_wrong6 : ¬Law StopPAt (fun a => do let l ← rd a.1 "_lock"; withL l (do let _ ← me a.1 "_stop_locked" [] [(cs "wait_timeout", .none)]; return .none)) := refutedBy stopP_iff (.obj 1, none, none) (stW yes ose yes)
def fl (x : F64) : A := .ok (fltV x)
def slA (t : Option V := none) : StopArgs := { self := .obj 1, timeout := t }
def lkW (n : Int := 1) (p : List A := [tuple [.int 77, .int 256]]) (c : A := int 1) (f : A := int 5) (m : List A := [fl F64.one, fl F64.one, fl (F64.ofInt 9)]) : World :=
  let g : Call → Call := fun d => if d.fn = cs "()" then (match d.args with | .meth n :: a => { d with fn := n, args := a } | _ => d) else d
  ⟨fun d s => (slW [("_fd", f), ("_pid", int 77)] [("_recursion_count", [int n]), ("os.waitpid", p), ("time.monotonic", m), ("os.waitstatus_to_exitcode", [c])]).run (g d) { s with log := s.log.map g }, fun _ _ => ([], none)⟩
/-- The body with a worse world: the functions among the defaults are asked by their names. -/
def hearD (n : String) (v : A) : L V → L V := fake (fun c => decide (c.fn = cs "()" ∧ c.args.head? = some (cls n))) v
/-- A second level of the lock is allowed. -/
theorem stopLocked_wrong1 : ¬Law StopLockedAt (fun a => hear "_recursion_count" (int 1) (stopLocked a)) := refutedBy stopLocked_iff slA (lkW 2 (m := []))
/-- The descriptor stays in self. -/
theorem stopLocked_wrong2 : ¬Law StopLockedAt (fun a => ns "_fd" (stopLocked a)) := refutedBy stopLocked_iff slA lkW
/-- The status itself is the exit code. -/
theorem stopLocked_wrong3 : ¬Law StopLockedAt (fun a => hearD "os.waitstatus_to_exitcode" (int 256) (stopLocked a)) := refutedBy stopLocked_iff slA lkW
/-- The ValueError of a bad status goes on. -/
theorem stopLocked_wrong4 : ¬Law StopLockedAt (fun a => do let _ ← stopLocked a; fail (builtinX "ValueError" ["Exception"] (cs "x"))) := refutedBy stopLocked_iff slA (lkW (c := err "ValueError"))
/-- The limit of the wait is not looked at. -/
theorem stopLocked_wrong5 : ¬Law StopLockedAt (fun a => stopLocked { a with timeout := none }) := refutedBy stopLocked_iff (slA (some (.int 1))) lkW
/-- The end by the limit is not marked. -/
theorem stopLocked_wrong6 : ¬Law StopLockedAt (fun a => ns "_waitpid_timed_out" (stopLocked a)) := refutedBy stopLocked_iff (slA (some (.int 1))) (lkW (p := [tuple [.int 0, .int 0]]) (m := [int 0, int 1]))
/-- Without WNOHANG the poll blocks. -/
theorem stopLocked_wrong7 : ¬Law StopLockedAt (fun a => stopLocked { a with nohang := some (.int 0) }) := refutedBy stopLocked_iff (slA (some (.int 1))) lkW
/-- The first pause is 1 ms and not 2. -/
theorem stopLocked_wrong8 : ¬Law StopLockedAt (fun a => post (reArg "()" fun l => if l.head? = some (cls "time.sleep") then [cls "time.sleep", fltV milli] else l) (stopLocked a)) := refutedBy stopLocked_iff (slA (some (.int 1))) (lkW (p := [tuple [.int 0, .int 0], tuple [.int 77, .int 0]]) (m := [int 0, int 0, int 9]))
/-- A child of another process is an error. -/
theorem stopLocked_wrong9 : ¬Law StopLockedAt (fun a => do let _ ← stopLocked a; fail (builtinX "ChildProcessError" ["OSError"] (cs "x"))) := refutedBy stopLocked_iff slA (lkW (p := [oops "ChildProcessError" ["OSError"]]))
def tdW (p : A := int 77) (q : A := ok) : World := slW [("_fd", int 5), ("_pid", p)] [("os.waitpid", [q])]
theorem teardown_wrong1 : ¬Law TeardownAt (fun a => ns "_fd" (teardown a)) := refutedBy teardown_iff me1 tdW
/-- waitpid(None, 0) -/
theorem teardown_wrong2 : ¬Law TeardownAt (fun a => do let _ ← fn "os.waitpid" [.none, .int 0]; teardown a) := refutedBy teardown_iff me1 (tdW (.ok .none))
theorem teardown_wrong3 : ¬Law TeardownAt (fun a => sk "warnings.warn" (teardown a)) := refutedBy teardown_iff me1 tdW
theorem teardown_wrong4 : ¬Law TeardownAt (fun a => do let r ← hear "os.waitpid" ok (teardown a); let _ ← fail (α := V) (builtinX "ChildProcessError" ["OSError"] (cs "x")); return r) := refutedBy teardown_iff me1 (tdW (int 77) (oops "ChildProcessError" ["OSError"]))

/-! ### _launch -/
def laA : Bool × V := (true, .obj 1)
def laW (p : A := int 77) (f : A := int 2) (k : A := o 8) : World := slW [] [("fileno", [f]), ("os.pipe", [tuple [.int 3, .int 4]]), ("spawn.get_executable", [txt "py"]), ("util._args_from_interpreter_flags", [tuple [st "-I"]]), ("signal.pthread_sigmask", [k, o 9]), ("util.spawnv_passfds", [p])]
/-- The reading end stays open. -/
theorem launch_wrong1 : ¬Law LaunchAt (fun a => sk "os.close" (launch a)) := refutedBy launch_iff laA laW
/-- The two ends change places. -/
theorem launch_wrong2 : ¬Law LaunchAt (fun a => hear "os.pipe" (tuple [.int 4, .int 3]) (launch a)) := refutedBy launch_iff laA laW
/-- The signal mask is not put back when the process cannot be started. -/
theorem launch_wrong3 : ¬Law LaunchAt (fun a => launch (false, a.2)) := refutedBy launch_iff laA (laW ose)
/-- The tracker does not get stderr. -/
theorem launch_wrong4 : ¬Law LaunchAt (fun a => argF "util.spawnv_passfds" (fun l => l.take 2 ++ [V.list [.int 3]]) (launch a)) := refutedBy launch_iff laA laW
/-- A stderr without a descriptor is an error. -/
theorem launch_wrong5 : ¬Law LaunchAt (fun a => do let e ← rd sysV "stderr"; let _ ← me e "fileno"; launch a) := refutedBy launch_iff laA (laW (f := err "ValueError"))
theorem launch_wrong6 : ¬Law LaunchAt (fun a => ns "_pid" (launch a)) := refutedBy launch_iff laA laW
/-- The flags of the interpreter are left out. -/
theorem launch_wrong7 : ¬Law LaunchAt (fun a => hear "util._args_from_interpreter_flags" (tuple []) (launch a)) := refutedBy launch_iff laA laW
/-- The flags are not asked for their length. -/
theorem launch_wrong9 : ¬Law LaunchAt (fun a => sk "len" (launch a)) := refutedBy launch_iff laA (slW [] [("fileno", [int 2]), ("os.pipe", [tuple [.int 3, .int 4]]), ("spawn.get_executable", [txt "py"]), ("util._args_from_interpreter_flags", [o 8]), ("iter", [o 9]), ("next", [oops "StopIteration"]), ("signal.pthread_sigmask", [o 8, o 9]), ("util.spawnv_passfds", [int 77])])
/-- The writing end stays open behind an error. -/
theorem launch_wrong8 : ¬Law LaunchAt (fun a => argF "os.close" (fun _ => [.int 3]) (launch a)) := refutedBy launch_iff laA (laW ose)

/-! ### _ensure_running_and_write, _make_probe_message, _check_alive, _write -/
def ewW (n : Int := 1) (f : A := int 5) (r : A := ok) (q : List A := [err "IndexError"]) (x : A := ok) : World := slW [("_fd", f)] [("_recursion_count", [int n]), ("_write", [r, ok]), ("popleft", q), ("append", [int 0]), ("with end", [x]), ("_make_probe_message", [txt "p"])]
def ewA : V × Option V := (.obj 1, some (st "m"))
/-- The message is sent twice. -/
theorem ensureWrite_wrong1 : ¬Law EnsureWriteAt (fun a => andV .none (do let _ ← ensureWrite a; me a.1 "_write" [a.2.getD .none])) := refutedBy ensureWrite_iff ewA ewW
/-- A reentrant call writes at once. -/
theorem ensureWrite_wrong2 : ¬Law EnsureWriteAt (fun a => hear "_recursion_count" (int 1) (ensureWrite a)) := refutedBy ensureWrite_iff ewA (ewW 2)
/-- The new tracker is not told the message. -/
theorem ensureWrite_wrong3 : ¬Law EnsureWriteAt (fun a => ensureWrite (a.1, none)) := refutedBy ensureWrite_iff ewA (ewW (f := .ok .none))
/-- A dead tracker is not started again. -/
theorem ensureWrite_wrong4 : ¬Law EnsureWriteAt (fun a => sk "_launch" (ensureWrite a)) := refutedBy ensureWrite_iff ewA (ewW (r := ose))
/-- The messages that came in between are left where they are. -/
theorem ensureWrite_wrong5 : ¬Law EnsureWriteAt (fun a => hear "popleft" (err "IndexError") (ensureWrite a)) := refutedBy ensureWrite_iff ewA (ewW (q := [txt "k", err "IndexError"]))
/-- Without a message there is no probe. -/
theorem ensureWrite_wrong6 : ¬Law EnsureWriteAt (fun a => sk "_make_probe_message" (ensureWrite a)) := refutedBy ensureWrite_iff (.obj 1, none) ewW
/-- A true answer of __exit__() ends the function. -/
theorem ensureWrite_wrong7 : ¬Law EnsureWriteAt (fun a => sk "popleft" (ensureWrite a)) := refutedBy ensureWrite_iff ewA (ewW (n := 1) (r := err "ValueError") (x := yes))
def prW (b : A := no) : World := slW [("_use_simple_format", b)]
theorem probe_wrong1 : ¬Law ProbeAt (fun a => seeA "_use_simple_format" yes (probe a)) := refutedBy probe_iff me1 prW
theorem probe_wrong2 : ¬Law ProbeAt (fun a => seeA "_use_simple_format" no (probe a)) := refutedBy probe_iff me1 (prW yes)
/-- Without the end of the line -/
theorem probe_wrong3 : ¬Law ProbeAt (fun a => andV (bytesV (cs "{\"cmd\":\"PROBE\",\"rtype\":\"noop\"}")) (probe a)) := refutedBy probe_iff me1 prW
def caW (r : A := int 3) : World := slW [("_fd", int 5)] [("os.write", [r])]
theorem checkAlive_wrong1 : ¬Law CheckAliveAt (fun a => andV (.bool true) (passL "OSError" (checkAlive a))) := refutedBy checkAlive_iff me1 (caW ose)
/-- What os.write() gives -/
theorem checkAlive_wrong2 : ¬Law CheckAliveAt (fun a => andV (.int 3) (checkAlive a)) := refutedBy checkAlive_iff me1 caW
/-- Any exception means that it is dead. -/
theorem checkAlive_wrong3 : ¬Law CheckAliveAt (fun a => do match ← tryL (checkAlive a) ["Exception"] with | .inl _ => return .bool false | .inr v => return v) := refutedBy checkAlive_iff me1 (caW (err "ValueError"))
def wrA : V × V := (.obj 1, bytesV (cs "abc"))
/-- A short write is not seen. -/
theorem writeP_wrong1 : ¬Law WritePAt (fun a => do let f ← rd a.1 "_fd"; let _ ← fn "os.write" [f, a.2]; return .none) := refutedBy writeP_iff wrA (caW (int 2))
theorem writeP_wrong2 : ¬Law WritePAt (fun a => do let f ← rd a.1 "_fd"; fn "os.write" [f, a.2]) := refutedBy writeP_iff wrA caW
theorem writeP_wrong3 : ¬Law WritePAt (fun a => passL "OSError" (writeP a)) := refutedBy writeP_iff wrA (caW ose)

/-! ### _send -/
def seA (n : V := st "/a") (r : V := st "semaphore") : V × V × V × V := (.obj 1, st "REGISTER", n, r)
/-- The JSON format with the name as it is -/
theorem sendP_wrong1 : ¬Law SendPAt (fun a => argM "_ensure_running_and_write" (fun _ => [bytesV (cs "{\"cmd\":\"REGISTER\",\"rtype\":\"semaphore\",\"base64_name\":\"/a\"}\n")]) (sendP a)) := refutedBy sendP_iff seA prW
/-- The simple format for a name with a line end too -/
theorem sendP_wrong2 : ¬Law SendPAt (fun a => do let b ← rd a.1 "_use_simple_format"; if (← is b) = true then sendSimple a else sendJson a) := refutedBy sendP_iff (seA (st "/a\nb")) (prW yes)
/-- The name and the type change places. -/
theorem sendP_wrong3 : ¬Law SendPAt (fun a => sendP (a.1, a.2.1, a.2.2.2, a.2.2.1)) := refutedBy sendP_iff seA (prW yes)
/-- A name of 256 bytes is sent. -/
theorem sendP_wrong4 : ¬Law SendPAt (fun a => andV .none (passL "ValueError" (sendP a))) := refutedBy sendP_iff (seA (.str (List.replicate 256 97))) prW
/-- A byte that is no text is refused. -/
theorem sendP_wrong5 : ¬Law SendPAt (fun a => do let _ ← lift (Sl.asciiM (match a.2.2.1 with | .str t => t | _ => [])); sendP a) := refutedBy sendP_iff (seA (.str [47, 0xdcff])) prW
theorem sendP_wrong6 : ¬Law SendPAt (fun a => do let _ ← sendP a; return .bool true) := refutedBy sendP_iff seA prW

/-! ### _decode_message -/
def jsV (l : List V) : A := .ok (.dict (.dict (V.list l)))
def dcW (b : A := .ok (bytesV (cs "/a"))) (c : V := st "REGISTER") : World := slW [] [("json.loads", [.ok (.dict (V.list [V.list [st "cmd", c], V.list [st "rtype", st "noop"], V.list [st "base64_name", st "L2E="]]))]), ("base64.urlsafe_b64decode", [b])]
def jsL : V := bytesV (cs "{}")
/-- The name in Base64 as it is -/
theorem decodeMessage_wrong1 : ¬Law DecodeMessageAt (fun a => hear "base64.urlsafe_b64decode" (.ok (bytesV (cs "L2E="))) (decodeMessage a)) := refutedBy decodeMessage_iff jsL dcW
/-- The order cmd, name, rtype -/
theorem decodeMessage_wrong2 : ¬Law DecodeMessageAt (fun a => do let v ← decodeMessage a; match v with | .cons x (.cons z (.cons t .nil)) => return V.list [x, t, z] | v => return v) := refutedBy decodeMessage_iff (bytesV (cs "PROBE:0:noop\n")) dcW
/-- The first colon behind the command ends the name. -/
theorem decodeMessage_wrong3 : ¬Law DecodeMessageAt (fun a => do let b ← lift (lineM a); let t ← lift (out (plainB (stripB b))); let p ← lift (out (cutL 58 t)); let q ← lift (out (cutL 58 p.2)); return V.list [.str p.1, .str q.2, .str q.1]) := refutedBy decodeMessage_iff (bytesV (cs "a:/x:y:noop\n")) dcW
/-- The error of the Base64 as it is -/
theorem decodeMessage_wrong4 : ¬Law DecodeMessageAt (fun a => sk "raise from" (decodeMessage a)) := refutedBy decodeMessage_iff jsL (dcW (err "ValueError"))
/-- The command need not be a text. -/
theorem decodeMessage_wrong5 : ¬Law DecodeMessageAt (fun a => passL "ValueError" (decodeMessage a)) := refutedBy decodeMessage_iff jsL (dcW (c := .int 5))
/-- The line end stays with the type. -/
theorem decodeMessage_wrong6 : ¬Law DecodeMessageAt (fun a => do let b ← lift (lineM a); let t ← lift (out (plainB b)); let p ← lift (out (cutL 58 t)); let q ← lift (out (cutR 58 p.2)); return V.list [.str p.1, .str q.2, .str q.1]) := refutedBy decodeMessage_iff (bytesV (cs "PROBE:0:noop\n")) dcW

/-! ### main -/
def lines (l : List String) : V := V.list (l.map fun t => bytesV (cs t))
def maA : Job := ⟨true, [(cs "noop", mth "n"), (cs "dummy", mth "d"), (cs "semaphore", mth "u")], .int 3⟩
/-- The outside of main(): the file is the object 5, and its lines are l. -/
def maW (l : List String) (u : A := ok) (g : A := ok) : World := slW [] [("open", [o 5]), ("with", [.ok (lines l)]), ("u", [u]), ("sys.exit", [oops "SystemExit"]), ("warnings.warn", [g]), ("the order of a set", [tuple [st "/a"]])]
theorem mainP_wrong1 : ¬Law MainPAt (fun a => sk "signal.signal" (mainP a)) := refutedBy mainP_iff maA (maW [])
/-- The names that are left are not cleaned up. -/
theorem mainP_wrong2 : ¬Law MainPAt (fun a => sk "u" (mainP a)) := refutedBy mainP_iff maA (maW ["REGISTER:/a:semaphore\n"])
/-- UNREGISTER is not looked at. -/
theorem mainP_wrong9 : ¬Law MainPAt (fun a => hear "with" (.ok (lines ["REGISTER:/a:semaphore\n"])) (mainP a)) := refutedBy mainP_iff maA (maW ["REGISTER:/a:semaphore\n", "UNREGISTER:/a:semaphore\n"])
/-- The exit code is 1 always. -/
theorem mainP_wrong3 : ¬Law MainPAt (fun a => post (altered fun c => if c.fn = cs "sys.exit" then { c with args := [.int 1] } else c) (mainP a)) := refutedBy mainP_iff maA (maW ["REGISTER:/a:semaphore\n", "UNREGISTER:/a:semaphore\n"])
/-- There is always exit code 0. -/
theorem mainP_wrong4 : ¬Law MainPAt (fun a => argF "sys.exit" (fun _ => [.int 0]) (mainP a)) := refutedBy mainP_iff maA (maW ["x\n"])
/-- A failure of the clean-up goes on. -/
theorem mainP_wrong5 : ¬Law MainPAt (fun a => hear "u" ok (mainP a)) := refutedBy mainP_iff maA (maW ["REGISTER:/a:semaphore\n"] ose)
/-- There is a warning at the start, whether a name is left or not. -/
theorem mainP_wrong6 : ¬Law MainPAt (fun a => do let _ ← fn "warnings.warn"; mainP a) := refutedBy mainP_iff maA (maW ["REGISTER:/a:dummy\n"])
/-- A bad line is not reported. -/
theorem mainP_wrong7 : ¬Law MainPAt (fun a => sk "sys.excepthook" (mainP a)) := refutedBy mainP_iff maA (maW ["UNREGISTER:/a:semaphore\n"])
/-- The signals stay blocked. -/
theorem mainP_wrong8 : ¬Law MainPAt (fun a => mainP { a with mask := false }) := refutedBy mainP_iff maA (maW [])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs
