import PyLean.TextLibs.Im.HelpWrong
import PyLean.TextLibs.Im.Reads

/-! The laws of the exchange of IMAP4 with the server (Lib/imaplib.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-- The law for each bound n of the turns, and that a greater one changes nothing when n is enough -/
def CommandLaw (p : Nat → V → List V → M V) : Prop := (∀ n name args w s, CommandAt n name args w s (p n name args w s)) ∧ ∀ name args, Settled fun n => p n name args
def SimpleLaw (p : V → List V → M V) : Prop := ∀ name args w s, SimpleAt name args w s (p name args w s)
/-- A left out consume is False. -/
def RefreshLaw (p : O → M V) : Prop := ∀ c v, Arg c (.bool false) v → ∀ w s, RefreshAt v w s (p c w s)
/-- A left out start_timeout is False, for no timeout of its own. The last part is what comes of the bytes that the server sends (Im/Reads.lean). -/
def ResponseLaw (p : Nat → O → M V) : Prop := (∀ n t v, Arg t (.bool false) v → ∀ w s, ResponseAt n v w s (p n t w s)) ∧ (∀ t, Settled fun n => p n t) ∧ ReadsLaw p
/-- A left out expect_bye is False. -/
def TaggedLaw (p : Nat → V → O → M V) : Prop := (∀ n tag e v, Arg e (.bool false) v → ∀ w s, TaggedAt tag v w (p n tag e w s) n s) ∧ ∀ tag e, Settled fun n => p n tag e
def UntaggedLaw (p : V → V → V → M V) : Prop := ∀ t d n w s, UntaggedAt t d n w s (p t d n w s)
def refreshA (c : O) : M V := refreshCapabilities (dflt c (.bool false))
def responseA (n : Nat) (t : O) : M V := getResponse n (dflt t (.bool false))
def taggedA (n : Nat) (tag : V) (e : O) : M V := getTagged tag (dflt e (.bool false)) n
def WireHere : Prop := L2 MatchAt matchS ∧ L0 NewTagAt newTag ∧ L0 GetLineAt getLine ∧ L2 AppendAt appendUntagged ∧ L0 CheckByeAt checkBye ∧ CommandLaw command ∧ SimpleLaw simpleCommand
theorem wireHere : WireHere := ⟨fun _ _ _ _ => matchS_iff.2 rfl, fun _ _ => newTag_iff.2 rfl, fun _ _ => getLine_iff.2 rfl, fun _ _ _ _ => append_iff.2 rfl, fun _ _ => checkBye_iff.2 rfl, ⟨fun _ _ _ _ _ => command_iff.2 rfl, command_settled⟩, fun _ _ _ _ => simple_iff.2 rfl⟩
def AnswerHere : Prop := L2 CompleteAt commandComplete ∧ L0 GetCapsAt getCapabilities ∧ RefreshLaw refreshA ∧ ResponseLaw responseA ∧ TaggedLaw taggedA ∧ UntaggedLaw untaggedResponse
theorem answerHere : AnswerHere := ⟨fun _ _ _ _ => complete_iff.2 rfl, fun _ _ => getCaps_iff.2 rfl, fun _ _ h _ _ => by rw [arg_iff.1 h]; exact refresh_iff.2 rfl, ⟨fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact response_iff.2 rfl, fun _ => response_settled _, reads⟩,
  ⟨fun _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact (tagged_iff _ _).2 rfl, fun tag e => settled fun n => tagged_le tag _ n⟩, fun _ _ _ _ _ => untagged_iff.2 rfl⟩

def attrsN : List String := ["self.untagged_responses", "self.tagged_commands", "self._idle_responses", "self.mo", "self.literal", "self.tagnum", "self.capabilities", "self.continuation_response"]
def dictS (l : List (String × List V)) : V := dictV (l.map fun p => (st p.1, V.list p.2))
def tags (l : List (String × V)) : V := dictV (l.map fun p => (b8 p.1, p.2))
/-- A state with debug 0 and ascii -/
def quiet (l : List (String × V)) : S := have_ ([("self.debug", .int 0), ("self._encoding", st "ascii")] ++ l)
def loud (n : Int) (l : List (String × V)) : S := have_ ([("self.debug", .int n), ("self._encoding", st "ascii")] ++ l)
/-- Each call of f puts the dict l in the place of the one under p. -/
def swapW (f p : String) (l : List (V × V)) : World := ⟨fun c s => (.ok (.int 1), if c.fn = cs f then (s.put [(cs p, dictV l), (cs ("the dict " ++ p), .int 1), (cs ("the former " ++ (p ++ " ")), (s.attrs (cs p)).getD .none)]).attrs else s.attrs), fun _ _ => ([], none)⟩
/-- m, when the state has v under the name n -/
def seen (n : String) (v : V) (m : M V) : M V := fun w s => m w { s with attrs := fun k => if k = cs n then some v else s.attrs k }

/-! ### _match and _new_tag -/
theorem match_wrong {p : V → V → M V} (l s) (d : look attrsN (p (.obj 1) (b8 "x") (tell l) s) ≠ look attrsN (matchS (.obj 1) (b8 "x") (tell l) s)) : ¬L2 MatchAt p := no2 matchS_iff _ _ attrsN _ _ d
/-- The match itself is the answer. -/
theorem match_wrong1 : ¬L2 MatchAt (fun c x => do let _ ← matchS c x; im "mo") := match_wrong [ok (.obj 2)] (quiet []) (by decide +kernel)
/-- An old match stays when there is none now. -/
theorem match_wrong2 : ¬L2 MatchAt (fun c x => do let m ← method "match" c [x]; if m = .none then return .bool false else do set "self.mo" m; return .bool true) := match_wrong [ok .none] (quiet [("self.mo", .obj 9)]) (by decide +kernel)
/-- The pattern may stand anywhere. -/
theorem match_wrong3 : ¬L2 MatchAt (fun c x => relog "match" (fun c => { c with fn := cs "search" }) (matchS c x)) := match_wrong [ok .none] (quiet []) (by decide +kernel)
/-- Debug tells a match from 4 on. -/
theorem match_wrong4 : ¬L2 MatchAt (fun c x => seen "self.debug" (.int 5) (matchS c x)) := match_wrong [ok (.obj 2)] (loud 4 []) (by decide +kernel)
def tagS : S := quiet [("self.tagpre", b8 "AA"), ("self.tagnum", .int 7), ("self.tagged_commands", tags [])]
theorem newTag_wrong {p : M V} (s) (d : look attrsN (p (tell []) s) ≠ look attrsN (newTag (tell []) s)) : ¬L0 NewTagAt p := no0 newTag_iff attrsN _ _ d
/-- The number goes up first. -/
theorem newTag_wrong1 : ¬L0 NewTagAt (do set "self.tagnum" (← addM (← im "tagnum") (.int 1)); let t ← newTag; set "self.tagnum" (.int 8); return t) := newTag_wrong tagS (by decide +kernel)
/-- The tag does not wait. -/
theorem newTag_wrong2 : ¬L0 NewTagAt (do let t ← newTag; let _ ← delK "tagged_commands" t; return t) := newTag_wrong tagS (by decide +kernel)
/-- The number stays. -/
theorem newTag_wrong3 : ¬L0 NewTagAt (do let n ← im "tagnum"; let t ← newTag; set "self.tagnum" n; return t) := newTag_wrong tagS (by decide +kernel)
/-- The tag waits with an empty list. -/
theorem newTag_wrong4 : ¬L0 NewTagAt (do let t ← newTag; let _ ← putK "tagged_commands" t .nil; return t) := newTag_wrong tagS (by decide +kernel)

/-! ### _get_line -/
theorem line_wrong {p : M V} (l s) (d : look attrsN (p (tell l) s) ≠ look attrsN (getLine (tell l) s)) : ¬L0 GetLineAt p := no0 getLine_iff attrsN _ _ d
/-- A line without its end is taken as it is. -/
theorem line_wrong1 : ¬L0 GetLineAt (do let line ← call "self.readline"; ifV line (do sliceOf line "[:-2]" lastTwo) (raise (abortX (cs "socket error: EOF")))) := line_wrong [ok (b8 "abc")] (quiet []) (by decide +kernel)
/-- The end of the stream is an empty line. -/
theorem line_wrong2 : ¬L0 GetLineAt (tryX getLine ["abort"] fun _ => return bytesV []) := line_wrong [ok (b8 "")] (quiet []) (by decide +kernel)
/-- The CR stays. -/
theorem line_wrong3 : ¬L0 GetLineAt (do let l ← getLine; addM l (bytesV [13])) := line_wrong [ok (b8 "a\r\n")] (quiet []) (by decide +kernel)
/-- The line is only told by debug, not kept in the log. -/
theorem line_wrong4 : ¬L0 GetLineAt (fun w s => match getLine w s with | (r, t) => (r, { t with log := t.log.filter fun c => !(c.fn == cs "self._log") })) := line_wrong [ok (b8 "a\r\n")] (quiet []) (by decide +kernel)

/-! ### _append_untagged and _check_bye -/
def urS (idle : Bool) (q : List V) (l : List (String × List V)) : S := quiet [("self._idle_capture", .bool idle), ("self._idle_responses", V.list q), ("self.untagged_responses", dictS l)]
theorem append_wrong {p : V → V → M V} (d s) (h : look attrsN (p (st "OK") d (tell []) s) ≠ look attrsN (appendUntagged (st "OK") d (tell []) s)) : ¬L2 AppendAt p := no2 append_iff _ _ attrsN _ _ h
/-- None is kept as None. -/
theorem append_wrong1 : ¬L2 AppendAt (fun t d => do let i ← loaded "untagged_responses"; addTo i t d) := append_wrong .none (urS false [] []) (by decide +kernel)
/-- The new data take the place of the old ones. -/
theorem append_wrong2 : ¬L2 AppendAt (fun t d => putK "untagged_responses" t (V.list [noneToEmpty d])) := append_wrong (b8 "b") (urS false [] [("OK", [b8 "a"])]) (by decide +kernel)
/-- The dict is loaded after the message of debug, so that the data go into the one that this call has put there. -/
theorem append_wrong6 : ¬L2 AppendAt (fun t d => do let i ← loaded "untagged_responses"; let _ ← say 5 (appendText i t d); let i ← loaded "untagged_responses"; addTo i t d) :=
  no2 append_iff (st "OK") (b8 "b") ["self.untagged_responses", "the former self.untagged_responses "] (swapW "self._mesg" "self.untagged_responses" []) (loud 5 [("self._idle_capture", .bool false), ("self.untagged_responses", dictS [("OK", [b8 "a"])])]) (by decide +kernel)
/-- During IDLE each piece is a response of its own. -/
theorem append_wrong3 : ¬L2 AppendAt (fun t d => newEntry t (noneToEmpty d)) := append_wrong (b8 "b") (urS true [Dt.tupleV [st "OK", V.list [Dt.tupleV [b8 "a", b8 "x"]]]] []) (by decide +kernel)
/-- During IDLE the responses go to the dict too. -/
theorem append_wrong4 : ¬L2 AppendAt (fun t d => do let _ ← appendUntagged t d; seen "self._idle_capture" (.bool false) (appendUntagged t d)) := append_wrong (b8 "b") (urS true [] []) (by decide +kernel)
/-- Two whole responses of one type become one. -/
theorem append_wrong5 : ¬L2 AppendAt (fun t d => do let q ← queueA; onSome (lastPair q) (fun p => goOn q p.1 p.2 t (noneToEmpty d)) (appendUntagged t d)) := append_wrong (b8 "b") (urS true [Dt.tupleV [st "OK", V.list [b8 "a"]]] []) (by decide +kernel)
theorem bye_wrong {p : M V} (s) (h : look attrsN (p (tell []) s) ≠ look attrsN (checkBye (tell []) s)) : ¬L0 CheckByeAt p := no0 checkBye_iff attrsN _ _ h
/-- The first BYE is told. -/
theorem bye_wrong1 : ¬L0 CheckByeAt (do let v ← atK "untagged_responses" (st "BYE"); let x ← itemOf v (.int 0); let t ← lastText x; raise (abortX t)) := bye_wrong (urS false [] [("BYE", [b8 "a", b8 "b"])]) (by decide +kernel)
/-- An empty list of BYE is a BYE too. -/
theorem bye_wrong2 : ¬L0 CheckByeAt (do onSome (← getK "untagged_responses" (st "BYE")) (fun _ => raise (abortX [])) (return .none)) := bye_wrong (urS false [] [("BYE", [])]) (by decide +kernel)
/-- An error, not an abort -/
theorem bye_wrong3 : ¬L0 CheckByeAt (tryX checkBye ["abort"] fun e => raise (errX e.text)) := bye_wrong (urS false [] [("BYE", [b8 "a"])]) (by decide +kernel)
/-- Bytes that are not ascii are an error of their own. -/
theorem bye_wrong4 : ¬L0 CheckByeAt (do let v ← atK "untagged_responses" (st "BYE"); match textOf (← strIn (← lastItem v) (← im "_encoding")) with | some t => raise (abortX t) | none => return .none) := bye_wrong (urS false [] [("BYE", [bytesV [233]])]) (by decide +kernel)

/-! ### _command and _simple_command -/
def cmdS (more : List (String × V)) : S := quiet (more ++ [("self.state", st "AUTH"), ("Commands", dictV [(st "NOOP", Dt.tupleV [st "AUTH"]), (st "CHECK", Dt.tupleV [st "SELECTED"])]), ("self.untagged_responses", dictS [("OK", [b8 "a"]), ("FETCH", [b8 "f"])]),
  ("self.tagged_commands", tags [("T1", .none)]), ("self.literal", .none), ("self.is_readonly", .bool false), ("self.utf8_enabled", .bool false), ("self.continuation_response", b8 "go")])
theorem command_wrong {p : Nat → V → List V → M V} (name args l s) (d : look attrsN (p 9 name args (tell l) s) ≠ look attrsN (command 9 name args (tell l) s)) : ¬CommandLaw p :=
  fun L => law_wrong (At := fun w s y => CommandAt 9 name args w s y) (fun _ _ _ => command_iff) attrsN _ _ d (L.1 9 name args _ _)
def T1 : A := ok (b8 "T1")
/-- The state is not looked at. -/
theorem command_wrong1 : ¬CommandLaw (fun n name args => do let _ ← forget ["OK", "NO", "BAD"]; commandGo n name args) := command_wrong (st "CHECK") [] [T1] (cmdS []) (by decide +kernel)
/-- The old OK stays. -/
theorem command_wrong2 : ¬CommandLaw commandGo := command_wrong (st "NOOP") [] [T1] (cmdS []) (by decide +kernel)
/-- CR and LF in an argument are sent. -/
theorem command_wrong3 : ¬CommandLaw (fun n name args => tryX (command n name args) ["ValueError"] fun _ => return .none) := command_wrong (st "NOOP") [st "a\r\nb"] [T1] (cmdS []) (by decide +kernel)
/-- An argument None ends the arguments. -/
theorem command_wrong4 : ¬CommandLaw (fun n name args => command n name (args.takeWhile fun a => decide (a ≠ .none))) := command_wrong (st "NOOP") [.none, st "a"] [T1] (cmdS []) (by decide +kernel)
/-- An OSError goes on. -/
theorem command_wrong5 : ¬CommandLaw (fun n name args => tryX (command n name args) ["abort"] fun _ => raise (builtinX "OSError" [] (cs "x"))) := command_wrong (st "NOOP") [] [T1, ok .none, .error (builtinX "OSError" [] (cs "x"))] (cmdS []) (by decide +kernel)
/-- The literal is sent at once, without waiting for the continuation. -/
theorem command_wrong6 : ¬CommandLaw (fun n name args => fun w s => match command n name args w s with | (r, t) => (r, { t with log := t.log.filter fun c => !(c.fn == cs "self._get_response") })) := command_wrong (st "NOOP") [] [T1, ok .none, ok .none, ok .none] (cmdS [("self.literal", b8 "abc")]) (by decide +kernel)
/-- The literal is kept for the next command. -/
theorem command_wrong7 : ¬CommandLaw (fun n name args => do let l ← im "literal"; let r ← command n name args; set "self.literal" l; return r) := command_wrong (st "NOOP") [] [T1, ok .none, ok .none, ok .none] (cmdS [("self.literal", b8 "abc")]) (by decide +kernel)
/-- A mailbox that became read-only is no error. -/
theorem command_wrong8 : ¬CommandLaw (fun n name args => seen "self.is_readonly" (.bool true) (command n name args)) := command_wrong (st "NOOP") [] [T1] (cmdS [("self.untagged_responses", dictS [("READ-ONLY", [b8 ""])])]) (by decide +kernel)
theorem simple_wrong {p : V → List V → M V} (l) (d : look [] (p (st "UID") [st "a", .none] (tell l) e0) ≠ look [] (simpleCommand (st "UID") [st "a", .none] (tell l) e0)) : ¬SimpleLaw p :=
  fun L => law_wrong (At := fun w s y => SimpleAt (st "UID") [st "a", .none] w s y) (fun _ _ _ => simple_iff) [] _ _ d (L _ _ _ _)
theorem simple_wrong1 : ¬SimpleLaw (fun n _ => simpleCommand n []) := simple_wrong [T1] (by decide +kernel)
theorem simple_wrong2 : ¬SimpleLaw (fun n a => call "self._command" (n :: a)) := simple_wrong [T1, okS "r"] (by decide +kernel)
theorem simple_wrong3 : ¬SimpleLaw (fun n a => do let t ← call "self._command" (n :: a); call "self._command_complete" [t, n]) := simple_wrong [T1] (by decide +kernel)
theorem simple_wrong4 : ¬SimpleLaw (fun n a => tryX (simpleCommand n a) ["Exception"] fun _ => return .none) := simple_wrong [boom] (by decide +kernel)

/-! ### _command_complete -/
theorem complete_wrong {p : V → V → M V} (name l) (d : look [] (p (st name) (b8 "T1") (tell l) e0) ≠ look [] (commandComplete (st name) (b8 "T1") (tell l) e0)) : ¬L2 CompleteAt p := no2 complete_iff _ _ [] _ _ d
def pairA (t : String) : A := ok (Dt.tupleV [st t, V.list [b8 "x"]])
/-- NO is an error as well. -/
theorem complete_wrong1 : ¬L2 CompleteAt (fun n t => do let r ← commandComplete n t; match tupleOf r with | some [a, _] => if a = st "NO" then raise (errX []) else return r | _ => return r) := complete_wrong "NOOP" [ok .none, pairA "NO"] (by decide +kernel)
/-- BAD is given back. -/
theorem complete_wrong2 : ¬L2 CompleteAt (fun n t => do let l ← cmpM .eq n (st "LOGOUT"); let _ ← byeCheck l; let r ← call "self._get_tagged_response" [t] [(cs "expect_bye", l)]; let _ ← byeCheck l; return r) := complete_wrong "NOOP" [ok .none, pairA "BAD"] (by decide +kernel)
/-- LOGOUT looks for a BYE too. -/
theorem complete_wrong3 : ¬L2 CompleteAt (fun n t => do let _ ← call "self._check_bye"; commandComplete n t) := complete_wrong "LOGOUT" [pairA "OK"] (by decide +kernel)
/-- An abort becomes an error. -/
theorem complete_wrong4 : ¬L2 CompleteAt (fun n t => tryX (commandComplete n t) ["abort"] fun e => raise (errX e.text)) := complete_wrong "NOOP" [ok .none, .error (abortX (cs "gone"))] (by decide +kernel)
/-- expect_bye is left out. -/
theorem complete_wrong5 : ¬L2 CompleteAt (fun n t => relog "self._get_tagged_response" (fun c => { c with kw := [] }) (commandComplete n t)) := complete_wrong "LOGOUT" [pairA "OK"] (by decide +kernel)

/-! ### _get_capabilities and _refresh_capabilities -/
theorem caps_wrong {p : M V} (l) (d : look attrsN (p (tell l) (quiet [])) ≠ look attrsN (getCapabilities (tell l) (quiet []))) : ¬L0 GetCapsAt p := no0 getCaps_iff attrsN _ _ d
def capA (l : List V) : A := ok (Dt.tupleV [st "OK", V.list l])
/-- No response means no capabilities. -/
theorem caps_wrong1 : ¬L0 GetCapsAt (tryX getCapabilities ["error"] fun _ => return .none) := caps_wrong [capA [.none]] (by decide +kernel)
/-- The first response is taken. -/
theorem caps_wrong2 : ¬L0 GetCapsAt (do let (_, d) ← unpack2 (← call "self.capability"); keepCaps (← itemOf d (.int 0))) := caps_wrong [capA [b8 "a", b8 "b"]] (by decide +kernel)
/-- The words stay as they are written. -/
theorem caps_wrong3 : ¬L0 GetCapsAt (do let _ ← getCapabilities; set "self.capabilities" (Dt.tupleV [st "a"]); return .none) := caps_wrong [capA [b8 "a"]] (by decide +kernel)
/-- A list, not a tuple -/
theorem caps_wrong4 : ¬L0 GetCapsAt (do let _ ← getCapabilities; set "self.capabilities" (V.list [st "A"]); return .none) := caps_wrong [capA [b8 "a"]] (by decide +kernel)
theorem refresh_wrong {p : O → M V} (c) (s) (d : look attrsN (p c (tell []) s) ≠ look attrsN (refreshA c (tell []) s)) : ¬RefreshLaw p := fun L => law_wrong (fun _ _ _ => refresh_iff) attrsN _ _ d (L c _ (arg_iff.2 rfl) _ _)
def capS : S := quiet [("self.untagged_responses", dictS [("CAPABILITY", [b8 "a", b8 "b"])])]
/-- The response is taken away by default. -/
theorem refresh_wrong1 : ¬RefreshLaw (fun c => refreshCapabilities (dflt c (.bool true))) := refresh_wrong none capS (by decide +kernel)
/-- consume is dropped. -/
theorem refresh_wrong2 : ¬RefreshLaw (fun _ => refreshA none) := refresh_wrong (some (.bool true)) capS (by decide +kernel)
/-- The server is always asked. -/
theorem refresh_wrong3 : ¬RefreshLaw (fun _ => do let _ ← call "self._get_capabilities"; return .none) := refresh_wrong none capS (by decide +kernel)
/-- Without a response nothing happens. -/
theorem refresh_wrong4 : ¬RefreshLaw (fun c => do onSome (← getK "untagged_responses" (st "CAPABILITY")) (fun _ => refreshA c) (return .none)) := refresh_wrong none (quiet [("self.untagged_responses", dictS [])]) (by decide +kernel)

/-! ### _get_tagged_response and _untagged_response -/
theorem tagged_wrong {p : Nat → V → O → M V} (e l s) (d : look attrsN (p 5 (b8 "T1") e (tell l) s) ≠ look attrsN (taggedA 5 (b8 "T1") e (tell l) s)) : ¬TaggedLaw p :=
  fun L => law_wrong (At := fun w s y => TaggedAt (b8 "T1") (dflt e (.bool false)) w y 5 s) (fun _ _ _ => tagged_iff _ _) attrsN _ _ d (L.1 5 _ e _ (arg_iff.2 rfl) _ _)
def okPair : V := Dt.tupleV [st "OK", V.list [b8 "x"]]
def tagS1 (v : V) (l : List (String × List V)) (n : Int := 0) : S := loud n [("self.tagged_commands", tags [("T1", v)]), ("self.untagged_responses", dictS l)]
/-- The result stays. -/
theorem tagged_wrong1 : ¬TaggedLaw (fun _ t _ => atK "tagged_commands" t) := tagged_wrong none [] (tagS1 okPair []) (by decide +kernel)
/-- A BYE is a result by default. -/
theorem tagged_wrong2 : ¬TaggedLaw (fun n t e => getTagged t (dflt e (.bool true)) n) := tagged_wrong none [boom] (tagS1 .none [("BYE", [b8 "x"])]) (by decide +kernel)
/-- expect_bye is dropped. -/
theorem tagged_wrong3 : ¬TaggedLaw (fun n t _ => taggedA n t none) := tagged_wrong (some (.bool true)) [boom] (tagS1 .none [("BYE", [b8 "x"])]) (by decide +kernel)
/-- After an abort the reading goes on. -/
theorem tagged_wrong4 : ¬TaggedLaw (fun n t e => tryX (taggedA n t e) ["abort"] fun _ => return .none) := tagged_wrong none [ok .none, .error (abortX [])] (tagS1 .none []) (by decide +kernel)
/-- The log is not shown for an abort. -/
theorem tagged_wrong5 : ¬TaggedLaw (fun n t e => seen "self.debug" (.int 0) (taggedA n t e)) := tagged_wrong none [ok .none, .error (abortX [])] (tagS1 .none [] 1) (by decide +kernel)
theorem untagged_wrong {p : V → V → V → M V} (t : String) (s) (d : look attrsN (p (st t) (b8 "d") (st "FETCH") (tell []) s) ≠ look attrsN (untaggedResponse (st t) (b8 "d") (st "FETCH") (tell []) s)) : ¬UntaggedLaw p :=
  fun L => law_wrong (At := fun w s y => UntaggedAt (st t) (b8 "d") (st "FETCH") w s y) (fun _ _ _ => untagged_iff) attrsN _ _ d (L _ _ _ _ _)
def fetchS : S := quiet [("self.untagged_responses", dictS [("FETCH", [b8 "x"])])]
/-- NO is treated as OK. -/
theorem untagged_wrong1 : ¬UntaggedLaw (fun t d n => do let r ← untaggedResponse (st "OK") d n; match tupleOf r with | some [_, x] => return Dt.tupleV [t, x] | _ => return r) := untagged_wrong "NO" fetchS (by decide +kernel)
/-- The responses stay. -/
theorem untagged_wrong2 : ¬UntaggedLaw (fun t _ n => do return Dt.tupleV [t, ← atK "untagged_responses" n]) := untagged_wrong "OK" fetchS (by decide +kernel)
/-- Without a response the given data -/
theorem untagged_wrong3 : ¬UntaggedLaw (fun t d n => do onSome (← getK "untagged_responses" n) (fun _ => untaggedResponse t d n) (return Dt.tupleV [t, d])) := untagged_wrong "OK" (quiet [("self.untagged_responses", dictS [])]) (by decide +kernel)
/-- Without a response an empty list -/
theorem untagged_wrong4 : ¬UntaggedLaw (fun t d n => do onSome (← getK "untagged_responses" n) (fun _ => untaggedResponse t d n) (return Dt.tupleV [t, .nil])) := untagged_wrong "OK" (quiet [("self.untagged_responses", dictS [])]) (by decide +kernel)

/-- The key is hashed for pop() even when the hash that `in` has asked for has left an empty dict. -/
theorem untagged_wrong5 : ¬UntaggedLaw (fun t _ n => do
    onSome (← getK "untagged_responses" n) (fun _ => do let v ← atK "untagged_responses" n; return Dt.tupleV [t, v]) (return Dt.tupleV [t, V.list [.none]])) := fun L =>
  law_wrong (At := fun w s y => UntaggedAt (st "OK") (b8 "d") (.obj 3) w s y) (fun _ _ _ => untagged_iff) ["the missing key"] (swapW "hash" "self.untagged_responses" []) (quiet [("self.untagged_responses", dictV [(.obj 3, V.list [b8 "x"])])]) (by decide +kernel) (L _ _ _ _ _)

/-! ### _get_response -/
def respS (more : List (String × V)) : S := quiet (more ++ [("self.tagre", .obj 1), ("self.Untagged_status", .obj 2), ("self.Literal", .obj 3), ("self.sock", .obj 4), ("self.mo", .obj 5), ("self.tagged_commands", tags [("T1", .none)])])
theorem response_wrong {p : Nat → O → M V} (t l s) (d : look attrsN (p 5 t (tell l) s) ≠ look attrsN (responseA 5 t (tell l) s)) : ¬ResponseLaw p :=
  fun L => law_wrong (At := fun w s y => ResponseAt 5 (dflt t (.bool false)) w s y) (fun _ _ _ => response_iff) attrsN _ _ d (L.1 5 t _ (arg_iff.2 rfl) _ _)
def yes : A := ok (.bool true)
def no : A := ok (.bool false)
/-- A status response with data behind it, and no literal -/
def existsA : List A := [ok (b8 "* 1 FETCH 7"), no, no, yes, ok (b8 "7"), ok (b8 "FETCH"), ok (b8 "1"), no]
/-- A blank line is an answer. -/
theorem response_wrong1 : ¬ResponseLaw (fun n t => do let r ← firstLine (dflt t (.bool false)); if r = bytesV [] then return r else responseA n t) := response_wrong none [ok (b8 ""), ok (b8 "x"), boom] (respS []) (by decide +kernel)
/-- A tag that does not wait is taken as well. -/
theorem response_wrong2 : ¬ResponseLaw (fun n t => tryX (responseA n t) ["abort"] fun _ => return .none) := response_wrong none [ok (b8 "T9 OK"), yes, ok (b8 "T9")] (respS []) (by decide +kernel)
/-- The data behind the type of a status response are dropped. -/
theorem response_wrong3 : ¬ResponseLaw (fun n t => relog "self._append_untagged" (fun c => { c with args := [st "FETCH", b8 "1"] }) (responseA n t)) := response_wrong none existsA (respS []) (by decide +kernel)
/-- None as the timeout is no timeout of its own. -/
theorem response_wrong4 : ¬ResponseLaw (fun n t => responseA n (if t = some .none then none else t)) := response_wrong (some .none) [yes, ok .none, ok .none, boom] (respS []) (by decide +kernel)
/-- After an error the old timeout is not set again. -/
theorem response_wrong5 : ¬ResponseLaw (fun n t w s => match responseA n t w s with | (r, z) => (r, { z with log := z.log.take 4 })) := response_wrong (some (.int 5)) [yes, ok .none, ok .none, boom] (respS []) (by decide +kernel)
/-- A TimeoutError goes on as it is. -/
theorem response_wrong6 : ¬ResponseLaw (fun n t => tryX (responseA n t) ["_responsetimeout"] fun _ => raise (builtinX "TimeoutError" ["OSError"])) := response_wrong (some (.int 5)) [yes, ok .none, ok .none, .error (builtinX "TimeoutError" ["OSError"])] (respS []) (by decide +kernel)
def literalA : List A := [ok (b8 "* 1 FETCH ({2}"), no, yes, ok (b8 "FETCH"), ok (b8 "({2}"), yes, ok (b8 "2"), ok (b8 "hi"), ok .none, ok (.int 1), ok (b8 ""), ok (b8 ")"), no]
/-- A blank line behind a literal ends the response, also inside a parenthesis. -/
theorem response_wrong7 : ¬ResponseLaw (fun n t w s => responseA n t ⟨fun c s => if c.fn = cs "_paren_depth" then (.ok (.int 0), s.attrs) else w.run c s, w.lines⟩ s) := response_wrong none literalA (respS []) (by decide +kernel)
/-- The bracketed information is no response of its own. -/
theorem response_wrong8 : ¬ResponseLaw (fun n t w s => match responseA n t w s with | (r, z) => (r, { z with log := z.log.take 8 })) := response_wrong none [ok (b8 "* OK [ALERT x]"), no, yes, ok (b8 "OK"), ok (b8 "[ALERT x]"), no, ok .none, yes, ok (b8 "ALERT"), ok (b8 "x")] (respS []) (by decide +kernel)
/-- The body with other answers of the outside -/
def bent (f : Call → S → Call) (n : Nat) (t : O) : M V := fun w s => responseA n t ⟨fun c s => w.run (f c s) s, w.lines⟩ s
def netS (stream : String) : S := { attrs := upd (have_ [("the answers", V.nil), ("self.debug", .int 0), ("self._encoding", st "ascii"), ("self.tagre", tagreV (cs "AB")), ("self.Literal", literalV), ("self.Untagged_status", statusV), ("self.tagged_commands", dictV [])]).attrs (cs "the stream") (b8 stream) }
theorem netS_wired (t : String) : Wired (cs "AB") [] (cs t) [] (netS t) := ⟨(upd_off rfl (by decide +kernel)).trans rfl, (upd_off rfl (by decide +kernel)).trans rfl, (upd_off rfl (by decide +kernel)).trans rfl, (upd_off rfl (by decide +kernel)).trans rfl, (upd_off rfl (by decide +kernel)).trans rfl, (upd_off rfl (by decide +kernel)).trans rfl, upd_at rfl, (upd_off rfl (by decide +kernel)).trans rfl⟩
/-- An untagged line without a literal, and its data -/
theorem reads_wrong {p : Nat → O → M V} (whole line : String) (ty : T) (d : Option T) (l : List V) (e0 : cs whole = cs line ++ [13, 10]) (e1 : line ≠ "" ∧ cs line ≠ [] ∧ 10 ∉ cs line) (e2 : taggedR (cs "AB") (cs line) = none)
    (e3 : untaggedR (cs line) = some [("type", some ty), ("data", d)]) (e4 : literalR (d.getD []) = none) (e5 : Codes ty (d.getD []) l)
    (h : (p 9 none (wire (cs "AB")) (netS whole)).2.attrs (cs "the answers") ≠ some (V.list ([toldAs ty (bytesV (d.getD []))] ++ l))) : ¬ResponseLaw p := fun L => by
  have w := netS_wired whole
  rw [e0] at w
  obtain ⟨s', q, k⟩ := ((L.2.2 (cs "AB") [] [] (netS whole) 0 (cs line) [] 9 (by decide) e1.2.1 e1.2.2 w (by decide) _ rfl).2 (tagged_is.2 e2.symm)).1 ty d [] _ [] l (untagged_is.2 e3.symm) (.stop (literal_is.2 (by rw [e4]; rfl))) e5
  apply h; rw [q]; simpa using k.8
/-- What the pattern src is given, changed by f -/
def onMatch (src : V) (f : T → T) (c : Call) (_ : S) : Call := match c.args with | [p, d] => if c.fn = cs "self._match" ∧ p = src then { c with args := [p, bytesV (f ((rawOf d).getD []))] } else c | _ => c
/-- The code in brackets ends at the first bracket that closes, not the last. -/
theorem response_wrong9 : ¬ResponseLaw (bent (onMatch responsecodeP fun t => upTo (· ≠ 93) t ++ [93])) :=
  reads_wrong "* OK [ALERT a]b] c\r\n" "* OK [ALERT a]b] c" (cs "OK") (some (cs "[ALERT a]b] c")) [toldAs (cs "ALERT") (b8 "a]b")] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun _ => ⟨fun t d h => (by have h := (code_is.1 h).symm; rw [show codeR ((some (cs "[ALERT a]b] c")).getD []) = some [("type", some (cs "ALERT")), ("data", some (cs "a]b"))] from by decide +kernel] at h; cases h; rfl), fun h => absurd (code_is.1 h) (by decide +kernel)⟩, fun h => absurd (.inl rfl) h⟩ (by decide +kernel)
/-- The type of a response has no hyphen. -/
theorem response_wrong10 : ¬ResponseLaw (bent (onMatch untaggedresponseP fun t => upTo (· ≠ 45) t)) :=
  reads_wrong "* READ-ONLY x\r\n" "* READ-ONLY x" (cs "READ-ONLY") (some (cs "x")) [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun h => absurd h (by decide +kernel), fun _ => rfl⟩ (by decide +kernel)
/-- A length in braces counts in the middle of the line too. -/
theorem response_wrong11 : ¬ResponseLaw (bent (onMatch literalV fun t => upTo (· ≠ 125) t ++ [125])) :=
  reads_wrong "* FETCH {0} x\r\n" "* FETCH {0} x" (cs "FETCH") (some (cs "{0} x")) [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun h => absurd h (by decide +kernel), fun _ => rfl⟩ (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
