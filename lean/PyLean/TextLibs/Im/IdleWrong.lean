import PyLean.TextLibs.Im.CallsWrong
import PyLean.TextLibs.Im.Idle

/-! The laws of Idler (Lib/imaplib.py:1555-1745) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

def attrsI : List String := ["self.state", "self._idle_capture", "self._idle_responses", "self.tagged_commands", "idler._duration", "idler._deadline", "idler._imap", "idler._tag", "idler._saved_state"]
/-- A left out duration is None. -/
def IdlerInitLaw (p : O → M V) : Prop := ∀ d v, Arg d .none v → ∀ w s, IdlerInitAt v w s (p d w s)
def initA (d : O) : M V := idlerInit (dflt d .none)
/-- The Idler itself, and nothing else happens -/
def IdlerIterLaw (p : M V) : Prop := ∀ w s, p w s = (.ok (cls "idler"), s)
/-- The law for each bound n of the turns, and that a greater one changes nothing when n is enough -/
def IdlerEnterLaw (p : Nat → M V) : Prop := (∀ n w s, IdlerEnterAt n w s (p n w s)) ∧ Settled p
def IdlerExitLaw (p : Nat → V → V → V → M V) : Prop := (∀ n t v b w s, IdlerExitAt n t w s (p n t v b w s)) ∧ ∀ t v b, Settled fun n => p n t v b
def exitA (n : Nat) (t _v _tb : V) : M V := idlerExit n t
/-- A left out default is ('', None). -/
def IdlerPopLaw (p : V → O → M V) : Prop := ∀ t d v, Arg d (Dt.tupleV [st "", .none]) v → ∀ w s, IdlerPopAt t v w s (p t d w s)
def popA (t : V) (d : O) : M V := idlerPop t (dflt d noResp)
/-- A left out interval is 0.1. -/
def BurstLaw (p : O → At → Option X → M Turn) : Prop := ∀ i v, Arg i (cls "0.1") v → ∀ a t w s, BurstAt v a t w s (p i a t w s)
def burstA (i : O) : At → Option X → M Turn := burst (dflt i (cls "0.1"))
def IdleHere : Prop := IdlerInitLaw initA ∧ IdlerEnterLaw idlerEnter ∧ IdlerExitLaw exitA ∧ IdlerIterLaw idlerIter ∧ IdlerPopLaw popA ∧ L0 IdlerNextAt idlerNext ∧ BurstLaw burstA
theorem idleHere : IdleHere := ⟨fun _ _ h _ _ => by rw [arg_iff.1 h]; exact idlerInit_iff.2 rfl, ⟨fun _ _ _ => idlerEnter_iff.2 rfl, settled enter_le⟩, ⟨fun _ _ _ _ _ _ => idlerExit_iff.2 rfl, fun t _ _ => settled (exit_le t)⟩, fun _ _ => rfl,
  fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact idlerPop_iff.2 rfl, fun _ _ => idlerNext_iff.2 rfl, fun _ _ h _ _ _ _ => by rw [arg_iff.1 h]; exact burst_iff.2 rfl⟩

def own (d : V) (l : List (String × V)) : S := quiet ([("idler._duration", d), ("idler._deadline", .none), ("idler._imap", cls "self"), ("idler._tag", b8 "A1"), ("idler._saved_state", .none)] ++ l)

theorem initI_wrong {p} (d l s) (h : look attrsI (p d (tell l) s) ≠ look attrsI (initA d (tell l) s)) : ¬IdlerInitLaw p := fun L => law_wrong (fun _ _ _ => idlerInit_iff) attrsI _ _ h (L d _ (arg_iff.2 rfl) _ _)
/-- The capabilities are not looked at. -/
theorem initI_wrong1 : ¬IdlerInitLaw (fun d => seen "self.capabilities" (Dt.tupleV [st "IDLE"]) (startIdler (dflt d .none))) := initI_wrong none [] (quiet [("self.capabilities", Dt.tupleV [])]) (by decide +kernel)
/-- Without a duration it is 29 minutes. -/
theorem initI_wrong2 : ¬IdlerInitLaw (fun d => initA (some (dflt d (.int 1740)))) := initI_wrong none [] (quiet [("self.capabilities", Dt.tupleV [st "IDLE"]), ("self.sock", .bool true)]) (by decide +kernel)
/-- A duration without a socket is taken. -/
theorem initI_wrong3 : ¬IdlerInitLaw (fun d => startIdler (dflt d .none)) := initI_wrong (some (.int 5)) [] (quiet [("self.capabilities", Dt.tupleV [st "IDLE"]), ("self.sock", .none)]) (by decide +kernel)
/-- The duration 0 is as good as None. -/
theorem initI_wrong4 : ¬IdlerInitLaw (fun d => ifV (dflt d .none) (initA d) (initA none)) := initI_wrong (some (.int 0)) [] (quiet [("self.capabilities", Dt.tupleV [st "IDLE"]), ("self.sock", .none)]) (by decide +kernel)
/-- A socket is always needed. -/
theorem initI_wrong5 : ¬IdlerInitLaw (fun d => do ifV (← im "sock") (initA d) (raise (errX (cs "duration requires a socket connection")))) := initI_wrong none [] (quiet [("self.capabilities", Dt.tupleV [st "IDLE"]), ("self.sock", .none)]) (by decide +kernel)
theorem enterI_wrong {p : Nat → M V} (l s) (h : look attrsI (p 9 (tell l) s) ≠ look attrsI (idlerEnter 9 (tell l) s)) : ¬IdlerEnterLaw p := fun L => law_wrong (fun _ _ _ => idlerEnter_iff) attrsI _ _ h (L.1 9 _ _)
/-- After an error the capture stays on. -/
theorem enterI_wrong1 : ¬IdlerEnterLaw (fun n => tryX (idlerEnter n) ["BaseException"] fun e => do set "self._idle_capture" (.bool true); raise e) := enterI_wrong [boom] (own (.int 5) [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [("A1", .none)]), ("self.continuation_response", b8 "go")]) (by decide +kernel)
/-- The deadline is the duration itself. -/
theorem enterI_wrong2 : ¬IdlerEnterLaw (fun n => do let r ← idlerEnter n; set "idler._deadline" (← idl "_duration"); return r) := enterI_wrong [.ok (b8 "A1"), okN, .ok (.int 100)] (own (.int 5) [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [("A1", .none)]), ("self.continuation_response", b8 "go")]) (by decide +kernel)
/-- The state that was is not kept. -/
theorem enterI_wrong3 : ¬IdlerEnterLaw (fun n => do let r ← idlerEnter n; set "idler._saved_state" (st "IDLING"); return r) := enterI_wrong [.ok (b8 "A1"), okN, .ok (.int 100)] (own (.int 5) [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [("A1", .none)]), ("self.continuation_response", b8 "go")]) (by decide +kernel)
/-- The capture begins after the command. -/
theorem enterI_wrong4 : ¬IdlerEnterLaw (fun n => do let _ ← idlerEnter n; set "self._idle_capture" (.bool false); return cls "idler") := enterI_wrong [.ok (b8 "A1"), okN, .ok (.int 100)] (own (.int 5) [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [("A1", .none)]), ("self.continuation_response", b8 "go")]) (by decide +kernel)
/-- The IMAP4 object is given. -/
theorem enterI_wrong5 : ¬IdlerEnterLaw (fun n => do let _ ← idlerEnter n; return cls "self") := enterI_wrong [.ok (b8 "A1"), okN, .ok (.int 100)] (own (.int 5) [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [("A1", .none)]), ("self.continuation_response", b8 "go")]) (by decide +kernel)
/-- A refused IDLE is no error. -/
theorem enterI_wrong6 : ¬IdlerEnterLaw (fun n => tryX (idlerEnter n) ["error"] fun _ => return cls "idler") := enterI_wrong [.ok (b8 "A1"), .ok (b8 "A1 NO")] (own (.none) [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [("A1", Dt.tupleV [st "NO", V.list [b8 "x"]])]), ("self.continuation_response", b8 "go")]) (by decide +kernel)
/-- Every end of the command is told as denied. -/
theorem enterI_wrong7 : ¬IdlerEnterLaw (fun n => tryX (idlerEnter n) ["abort"] fun _ => raise (errX (cs "idle denied: [b'x']"))) := enterI_wrong [.ok (b8 "A1"), .ok (b8 "A1 BAD")] (own (.none) [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [("A1", Dt.tupleV [st "BAD", V.list [b8 "x"]])]), ("self.continuation_response", b8 "go")]) (by decide +kernel)
/-- One response is read, and no more. -/
theorem enterI_wrong8 : ¬IdlerEnterLaw (fun n => do let r ← idlerEnter 1; let _ := n; return r) := enterI_wrong [.ok (b8 "A1"), .ok (b8 "* 1"), okN, .ok (.int 100)] (own (.int 5) [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [("A1", .none)]), ("self.continuation_response", b8 "go")]) (by decide +kernel)
/-- A world where a response takes both attributes away -/
def losing : World := ⟨fun c s => if c.fn = cs "self._get_response" then (.ok (b8 "x"), fun n => if n = cs "self.tagged_commands" ∨ n = cs "idler._tag" then none else s.attrs n) else (.ok (b8 "A1"), s.attrs), fun _ _ => ([], none)⟩
/-- The tag is read before the dict. -/
theorem enterI_wrong9 : ¬IdlerEnterLaw (fun n => tryX (idlerEnter n) ["AttributeError"] fun e => do let _ ← idl "_tag"; raise e) := fun L => law_wrong (fun _ _ _ => idlerEnter_iff) attrsI losing (own .none [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", tags [])]) (by decide +kernel) (L.1 9 _ _)
/-- A world where the second hash of the tag 1 empties the dict and changes the tag -/
def turning : World := ⟨fun c s => if c.fn = cs "hash" then (.ok (.int 1), if s.log.length = 2 then s.attrs else (s.put [(cs "self.tagged_commands", dictV []), (cs "idler._tag", .int 9)]).attrs) else if c.fn = cs "self._command" then (.ok (.obj 1), s.attrs) else (.ok (b8 "x"), s.attrs), fun _ _ => ([], none)⟩
/-- The KeyError has the tag that is there after the look into the dict. -/
theorem enterI_wrong10 : ¬IdlerEnterLaw (fun n => tryX (idlerEnter n) ["KeyError"] fun _ => do noKey (← idl "_tag")) := fun L => law_wrong (fun _ _ _ => idlerEnter_iff) ("the missing key" :: attrsI) turning (own .none [("self._idle_responses", V.list []), ("self._idle_capture", .bool false), ("self.state", st "SELECTED"), ("self.tagged_commands", dictV [(.obj 1, .bool true)])]) (by decide +kernel) (L.1 9 _ _)
theorem exitI_wrong {p : Nat → V → V → V → M V} (t l s) (h : look attrsI (p 9 t .none .none (tell l) s) ≠ look attrsI (exitA 9 t .none .none (tell l) s)) : ¬IdlerExitLaw p := fun L => law_wrong (fun _ _ _ => idlerExit_iff) attrsI _ _ h (L.1 9 t .none .none _ _)
/-- What nobody read is lost. -/
theorem exitI_wrong1 : ¬IdlerExitLaw (fun n t v b => do set "self._idle_responses" (V.list []); exitA n t v b) := exitI_wrong .none [okN, okN, okN, .ok (Dt.tupleV [st "OK", V.list [b8 "x"]])] (own .none [("self._idle_responses", V.list [Dt.tupleV [st "FETCH", V.list [b8 "a", b8 "b"]]]), ("self._idle_capture", .bool true), ("self.state", st "IDLING")]) (by decide +kernel)
/-- The pieces of a response are put back as one. -/
theorem exitI_wrong2 : ¬IdlerExitLaw (fun n t v b w s => match exitA n t v b w s with | (r, u) => (r, { u with log := u.log.filter fun c => !(c.fn == cs "self._append_untagged" && c.args == [st "FETCH", b8 "b"]) })) := exitI_wrong .none [okN, okN, okN, .ok (Dt.tupleV [st "OK", V.list [b8 "x"]])] (own .none [("self._idle_responses", V.list [Dt.tupleV [st "FETCH", V.list [b8 "a", b8 "b"]]]), ("self._idle_capture", .bool true), ("self.state", st "IDLING")]) (by decide +kernel)
/-- An OSError is always passed over. -/
theorem exitI_wrong3 : ¬IdlerExitLaw (fun n _ v b => exitA n (.bool true) v b) := exitI_wrong .none [.error (builtinX "OSError" [] (cs "m"))] (own .none [("self._idle_responses", V.list []), ("self._idle_capture", .bool true), ("self.state", st "IDLING")]) (by decide +kernel)
/-- An OSError always goes on. -/
theorem exitI_wrong4 : ¬IdlerExitLaw (fun n _ v b => exitA n .none v b) := exitI_wrong (.obj 1) [.error (builtinX "OSError" [] (cs "m"))] (own .none [("self._idle_responses", V.list []), ("self._idle_capture", .bool true), ("self.state", st "IDLING")]) (by decide +kernel)
/-- An exception of the body is swallowed. -/
theorem exitI_wrong5 : ¬IdlerExitLaw (fun n t v b => do let _ ← exitA n t v b; return .bool true) := exitI_wrong (.obj 1) [okN, .ok (Dt.tupleV [st "OK", V.list [b8 "x"]])] (own .none [("self._idle_responses", V.list []), ("self._idle_capture", .bool true), ("self.state", st "IDLING")]) (by decide +kernel)
/-- The state is SELECTED, whatever it was. -/
theorem exitI_wrong6 : ¬IdlerExitLaw (fun n t v b => do let r ← exitA n t v b; set "self.state" (st "SELECTED"); return r) := exitI_wrong .none [okN, .ok (Dt.tupleV [st "OK", V.list [b8 "x"]])] (own .none [("self._idle_responses", V.list []), ("self._idle_capture", .bool true), ("self.state", st "IDLING")]) (by decide +kernel)
/-- The capture stays on. -/
theorem exitI_wrong7 : ¬IdlerExitLaw (fun n t v b => do let r ← exitA n t v b; set "self._idle_capture" (.bool true); return r) := exitI_wrong .none [okN, .ok (Dt.tupleV [st "OK", V.list [b8 "x"]])] (own .none [("self._idle_responses", V.list []), ("self._idle_capture", .bool true), ("self.state", st "IDLING")]) (by decide +kernel)
/-- DONE has no end of the line. -/
theorem exitI_wrong8 : ¬IdlerExitLaw (fun n t v b => relog "self.send" (fun c => { c with args := [b8 "DONE"] }) (exitA n t v b)) := exitI_wrong .none [okN, .ok (Dt.tupleV [st "OK", V.list [b8 "x"]])] (own .none [("self._idle_responses", V.list []), ("self._idle_capture", .bool true), ("self.state", st "IDLING")]) (by decide +kernel)
theorem iterI_wrong {p : M V} (h : look attrsI (p (tell []) (own .none [])) ≠ look attrsI (idlerIter (tell []) (own .none []))) : ¬IdlerIterLaw p := fun L => off attrsI (L _ _) h
/-- The IMAP4 object -/
theorem iterI_wrong1 : ¬IdlerIterLaw (return cls "self") := iterI_wrong  (by decide +kernel)
/-- An iteration begins the command. -/
theorem iterI_wrong2 : ¬IdlerIterLaw (do let _ ← call "self._command" [st "IDLE"]; return cls "idler") := iterI_wrong  (by decide +kernel)
/-- Only an Idler that was entered -/
theorem iterI_wrong3 : ¬IdlerIterLaw (do ifV (← idl "_saved_state") (return cls "idler") (raise stopX)) := iterI_wrong  (by decide +kernel)
theorem popI_wrong {p} (t d l s) (h : look attrsI (p t d (tell l) s) ≠ look attrsI (popA t d (tell l) s)) : ¬IdlerPopLaw p := fun L => law_wrong (fun _ _ _ => idlerPop_iff) attrsI _ _ h (L t d _ (arg_iff.2 rfl) _ _)
/-- It works outside of IDLE too. -/
theorem popI_wrong1 : ¬IdlerPopLaw (fun t d => seen "self.state" (st "IDLING") (popA t d)) := popI_wrong .none none [] (own .none [("self._idle_responses", V.list [Dt.tupleV [st "OK", V.list [b8 "a"]], Dt.tupleV [st "NO", V.list [b8 "b"]]]), ("self.state", st "SELECTED")]) (by decide +kernel)
/-- The newest response comes first. -/
theorem popI_wrong2 : ¬IdlerPopLaw (fun _ _ => do let q ← queueA; set "self._idle_responses" (V.list q.dropLast); return q.getLast?.getD .none) := popI_wrong .none none [] (own .none [("self._idle_responses", V.list [Dt.tupleV [st "OK", V.list [b8 "a"]], Dt.tupleV [st "NO", V.list [b8 "b"]]]), ("self.state", st "IDLING")]) (by decide +kernel)
/-- The response stays in the queue. -/
theorem popI_wrong3 : ¬IdlerPopLaw (fun t d => do let q ← queueA; let r ← popA t d; set "self._idle_responses" (V.list q); return r) := popI_wrong .none none [] (own .none [("self._idle_responses", V.list [Dt.tupleV [st "OK", V.list [b8 "a"]], Dt.tupleV [st "NO", V.list [b8 "b"]]]), ("self.state", st "IDLING")]) (by decide +kernel)
/-- A timeout of 0 waits. -/
theorem popI_wrong4 : ¬IdlerPopLaw (fun t d => readPop t (dflt d noResp)) := popI_wrong (.int 0) none [] (own .none [("self._idle_responses", V.list []), ("self.state", st "IDLING")]) (by decide +kernel)
/-- The default is None. -/
theorem popI_wrong5 : ¬IdlerPopLaw (fun t d => popA t (some (dflt d .none))) := popI_wrong (.int 0) none [] (own .none [("self._idle_responses", V.list []), ("self.state", st "IDLING")]) (by decide +kernel)
/-- The end of the time is an error. -/
theorem popI_wrong6 : ¬IdlerPopLaw (fun t d => do let r ← popA t d; if r = noResp then raise stopX else return r) := popI_wrong (.int 5) none [.ok (.obj 3), .error (builtinX "_responsetimeout" ["TimeoutError", "OSError"])] (own .none [("self._idle_responses", V.list []), ("self.state", st "IDLING")]) (by decide +kernel)
/-- The timeout is not made a float. -/
theorem popI_wrong7 : ¬IdlerPopLaw (fun t d => readPop t (dflt d noResp)) := popI_wrong (.int 5) none [.ok (.obj 3), .error (builtinX "_responsetimeout" ["TimeoutError", "OSError"])] (own .none [("self._idle_responses", V.list []), ("self.state", st "IDLING")]) (by decide +kernel)
/-- A reading without a response is the default. -/
theorem popI_wrong8 : ¬IdlerPopLaw (fun t d => tryX (popA t d) ["IndexError"] fun _ => return dflt d noResp) := popI_wrong .none none [okN] (own .none [("self._idle_responses", V.list []), ("self.state", st "IDLING")]) (by decide +kernel)
theorem nextI_wrong {p : M V} (l s) (h : look attrsI (p (tell l) s) ≠ look attrsI (idlerNext (tell l) s)) : ¬L0 IdlerNextAt p := no0 idlerNext_iff attrsI _ _ h
/-- The whole duration is waited for each response. -/
theorem nextI_wrong1 : ¬L0 IdlerNextAt (do let (t, d) ← unpack2 (← call "idler._pop" [← idl "_duration"]); ifV t (return Dt.tupleV [t, d]) (raise stopX)) := nextI_wrong [ok2 "OK"] (have_ [("self.debug", .int 0), ("idler._imap", cls "self"), ("idler._duration", .int 5), ("idler._deadline", .int 9)]) (by decide +kernel)
/-- The time that is left is negative before the deadline. -/
theorem nextI_wrong2 : ¬L0 IdlerNextAt (do let t ← subM (← call "time.monotonic") (← idl "_deadline"); let (t, d) ← unpack2 (← call "idler._pop" [t]); ifV t (return Dt.tupleV [t, d]) (raise stopX)) := nextI_wrong [.ok (.int 7), ok2 "OK"] (have_ [("self.debug", .int 0), ("idler._imap", cls "self"), ("idler._duration", .int 5), ("idler._deadline", .int 9)]) (by decide +kernel)
/-- The end is given as a response. -/
theorem nextI_wrong3 : ¬L0 IdlerNextAt (tryX idlerNext ["StopIteration"] fun _ => return noResp) := nextI_wrong [.ok noResp] (own .none []) (by decide +kernel)
/-- Only the data are given. -/
theorem nextI_wrong4 : ¬L0 IdlerNextAt (do let (_, d) ← unpack2 (← idlerNext); return d) := nextI_wrong [ok2 "OK"] (own .none []) (by decide +kernel)
/-- An answer without two members is the end. -/
theorem nextI_wrong5 : ¬L0 IdlerNextAt (tryX idlerNext ["TypeError"] fun _ => raise stopX) := nextI_wrong [okN] (own .none []) (by decide +kernel)
theorem burstI_wrong {p : O → At → Option X → M Turn} (i a t l s) (h : look attrsI (p i a t (tell l) s) ≠ look attrsI (burstA i a t (tell l) s)) : ¬BurstLaw p := fun L => off attrsI ((burst_iff).1 (L i _ (arg_iff.2 rfl) a t _ _)) h
/-- Without an interval it waits a second. -/
theorem burstI_wrong1 : ¬BurstLaw (fun i => burstA (some (dflt i (.int 1)))) := burstI_wrong none .first none [ok2 "OK"] (own .none [("self.sock", .bool true)]) (by decide +kernel)
/-- It works without a socket. -/
theorem burstI_wrong2 : ¬BurstLaw (fun i a t => if a = .start then (do let r ← call "next" [cls "idler"]; return some (r, .first)) else burstA i a t) := burstI_wrong none .start none [ok2 "OK"] (own .none [("self.sock", .none)]) (by decide +kernel)
/-- The first response is waited for only as long as the others. -/
theorem burstI_wrong3 : ¬BurstLaw (fun i a t => if a = .start then burstA i .first t else burstA i a t) := burstI_wrong none .start none [ok2 "OK"] (own .none [("self.sock", .bool true)]) (by decide +kernel)
/-- The end of the iterator is an error. -/
theorem burstI_wrong4 : ¬BurstLaw (fun i a t => if a = .start then (do let r ← call "next" [cls "idler"]; return some (r, .first)) else burstA i a t) := burstI_wrong none .start none [.error stopX] (own .none [("self.sock", .bool true)]) (by decide +kernel)
/-- The pause ends with the default of _pop. -/
theorem burstI_wrong5 : ¬BurstLaw (fun i a t => if a = .more then (do let r ← call "idler._pop" [dflt i (cls "0.1")]; ifV r (return some (r, .more)) (return none)) else burstA i a t) := burstI_wrong none .more none [okN] (own .none [("self.sock", .bool true)]) (by decide +kernel)
/-- A StopIteration that _pop raises is the end. -/
theorem burstI_wrong6 : ¬BurstLaw (fun i a t => tryX (burstA i a t) ["RuntimeError"] fun _ => return none) := burstI_wrong none .more none [.error stopX] (own .none [("self.sock", .bool true)]) (by decide +kernel)
/-- It ends after the second response. -/
theorem burstI_wrong7 : ¬BurstLaw (fun i a t => if a = .more then return none else burstA i a t) := burstI_wrong none .more none [ok2 "OK"] (own .none [("self.sock", .bool true)]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
