import PyLean.TextLibs.Pdb.ServerLaw
import PyLean.TextLibs.Pdb.TargetWrong

/-! Wrong functions for the laws of _PdbServer, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ServerInitLaw (p : V → V → V → V → Names → M V) : Prop := ∀ a b c d k w s, ServerInitAt a b c d k w s (p a b c d k w s)
def EnsureLaw (p : Names → M V) : Prop := ∀ l w s, EnsureAt l w s (p l w s)
def SendLaw (p : Names → M V) : Prop := ∀ l w s, SendAt l w s (p l w s)
def ServerMessageLaw (p : V → T → M V) : Prop := ∀ m e w s, ToldAt m e "info" w s (p m e w s)
def ServerErrorLaw (p : V → M V) : Prop := ∀ m w s, ToldAt m [] "error" w s (p m w s)
def GetInputLaw (p : V → V → M V) : Prop := ∀ a b w s, InputAt a b w s (p a b w s)
def AnyLaw (p : V → V → V → V → M V) : Prop := ∀ a b c d w s, AnyAt a b c d w s (p a b c d w s)
def DetachLaw (p : M V) : Prop := ∀ w s, DetachAt w s (p w s)
def PostloopLaw (p : M V) : Prop := ∀ w s, PostloopAt w s (p w s)
def StdinLaw (p : M V → M V) : Prop := ∀ body w s, p body w s = body w s
def ClearLaw (n : String) (p : V → M V) : Prop := ∀ a w s, ClearAt n a w s (p a w s)
def ServerHelpLaw (p : V → M V) : Prop := ∀ a w s, ServerHelpAt a w s (p a w s)
def HookLaw (p : V → M V) : Prop := ∀ a w s, HookAt a w s (p a w s)
def ReplLaw (p : T → M V) : Prop := ∀ a w s, ReplAt a w s (p a w s)
def StartLaw (p : V → M V) : Prop := ∀ a w s, StartAt w s (p a w s)
def NewServerLaw (p : M V) : Prop := ∀ w s, NewServerAt w s (p w s)
def ConfirmLaw (p : V → V → M V) : Prop := ∀ a b w s, ConfirmAt a b w s (p a b w s)
def NoRunLaw (p : V → M V) : Prop := ∀ a w s, NoRunAt w s (p a w s)
def ExcLaw (p : M V) : Prop := ∀ w s, ExcAt w s (p w s)
def ServerDefaultLaw (p : T → M V) : Prop := ∀ a w s, ServerDefaultAt a w s (p a w s)
def ListenerLaw (p : V → M V) : Prop := ∀ a w s, ListenerAt a w s (p a w s)
def StopLaw (p : V → V → M V) : Prop := ∀ a b w s, StopAt a b w s (p a b w s)

/-! ### __init__, protocol_version and the messages -/
def serverNs : List String := ["self._owns_sockfile", "self._interact_state", "self._sockfile", "self._command_name_cache", "self._write_failed", "self.colorize"]
/-- colorize goes to the __init__ of Pdb. -/
theorem serverInit_wrong1 : ¬ServerInitLaw (fun a b c d k => altered (renamed "super().__init__" fun x => { x with kw := (cs "colorize", d) :: k }) (serverInit a b c d k)) := fun L => off serverNs (serverInit_iff.1 (L .none .none .none (.bool true) [] (tell []) ab)) (by decide +kernel)
/-- colorize is what the __init__ of Pdb leaves. -/
theorem serverInit_wrong2 : ¬ServerInitLaw (fun a b c _ k => serverInit a b c (.bool false) k) := fun L => off serverNs (serverInit_iff.1 (L .none .none .none (.bool true) [] (tell []) ab)) (by decide +kernel)
/-- There is a listener without an address too. -/
theorem serverInit_wrong3 : ¬ServerInitLaw (fun a b c d k => do let _ ← call "self._start_signal_listener" [b]; serverInit a .none c d k) := fun L => off serverNs (serverInit_iff.1 (L .none .none .none .none [] (tell []) ab)) (by decide +kernel)
/-- The other keyword arguments are dropped. -/
theorem serverInit_wrong4 : ¬ServerInitLaw (fun a b c d _ => serverInit a b c d []) := fun L => off serverNs (serverInit_iff.1 (L .none .none .none .none [(cs "mode", .none)] (tell []) ab)) (by decide +kernel)
theorem protocol_wrong {p : Nat → Nat → Nat} (h : p 3 15 ≠ 0x030F00F0) : ¬ProtocolLaw p := fun L => by
  obtain ⟨d, h1, h2, h3, h4⟩ := L 3 15
  have : d = 2 := by
    rcases h3 with q | q
    · exact q
    · exfalso
      have : 16 ^ 1 ≤ 16 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  subst this; exact h (h4.trans (by decide))
/-- major and minor are exchanged. -/
theorem protocol_wrong1 : ¬ProtocolLaw (fun a b => protocolVersion b a) := protocol_wrong (by simp [protocolVersion, ofHex, hex2, hexOf])
/-- The release level is that of an alpha. -/
theorem protocol_wrong2 : ¬ProtocolLaw (fun a b => protocolVersion a b - 0x50) := protocol_wrong (by simp [protocolVersion, ofHex, hex2, hexOf])
/-- A digit of minor alone has no 0 before it. -/
theorem protocol_wrong3 : ¬ProtocolLaw (fun a b => ofHex (hexOf a ++ hexOf b ++ [0, 0, 15, 0])) := protocol_wrong (by simp [ofHex, hexOf])
def msgL (l : List (String × V)) : Names := l.map fun x => (cs x.1, x.2)
def ensureW (ok : Names → Bool) (l : Names) : M V := if ok l = true then return .none else do
  raise (builtinX "AssertionError" [] (cs "PDB message doesn't follow the schema! " ++ (← text (← call "format" [dictV l]))))
/-- A message needs no type. -/
theorem ensure_wrong1 : ¬EnsureLaw (ensureW fun l => strOf l "message" || strOf l "help" || (strOf l "prompt" && strOf l "state") || strsOf l "completions" || strsOf l "command_list") :=
  fun L => off [] (ensure_iff.1 (L (msgL [("message", st "x")]) (tell [.ok (st "m")]) ab)) (by decide +kernel)
/-- The members of a list are not looked at. -/
theorem ensure_wrong2 : ¬EnsureLaw (ensureW fun l => (strOf l "message" && strOf l "type") || strOf l "help" || (strOf l "prompt" && strOf l "state") || (l.lookup (cs "completions")).isSome || strsOf l "command_list") :=
  fun L => off [] (ensure_iff.1 (L (msgL [("completions", V.list [.int 1])]) (tell [.ok (st "m")]) ab)) (by decide +kernel)
/-- Another key next to these is an error. -/
theorem ensure_wrong3 : ¬EnsureLaw (fun l => if l.length > 2 then ensureW (fun _ => false) l else ensureValid l) := fun L => off [] (ensure_iff.1 (L (msgL [("help", st "x"), ("a", .none), ("b", .none)]) (tell [.ok (st "m")]) ab)) (by decide +kernel)
def sockS : S := have_ [("self._sockfile", .obj 1), ("self._write_failed", .bool false), ("self.colorize", .bool true)]
def sendW (tail : T) (caught : List String) (l : Names) : M V := do
  let _ ← call "self._ensure_valid_message" [dictV l]
  let p ← text (← call "json.dumps" [dictV l])
  tryX (do let _ ← call "write" [← sv "self._sockfile", bytesV (p ++ tail)]; let _ ← call "flush" [← sv "self._sockfile"]; return .none) caught fun _ => do set "self._write_failed" (.bool true); return .none
/-- There is no line end. -/
theorem send_wrong1 : ¬SendLaw (sendW [] ["OSError", "ValueError"]) := fun L => off [] (send_iff.1 (L [] (tell [ok, .ok (st "{}")]) sockS)) (by decide +kernel)
/-- A ValueError, for a file that is closed, goes on. -/
theorem send_wrong2 : ¬SendLaw (sendW [10] ["OSError"]) := fun L => off [] (send_iff.1 (L [] (tell [ok, .ok (st "{}"), .error (builtinX "ValueError" [])]) sockS)) (by decide +kernel)
/-- A failure is not kept. -/
theorem send_wrong3 : ¬SendLaw (fun l w s => match sendP l w s with | (r, s) => (r, s.put [(cs "self._write_failed", .bool false)])) := fun L => off ["self._write_failed"] (send_iff.1 (L [] (tell [ok, .ok (st "{}"), .error (builtinX "OSError" [])]) sockS)) (by decide +kernel)
def m1 : World := tell [.ok (st "x"), o 5]
theorem message_wrong1 : ¬ServerMessageLaw (fun m _ => serverMessage m) := fun L => off [] (message_iff.1 (L .none [] m1 ab)) (by decide +kernel)
theorem message_wrong2 : ¬ServerMessageLaw (fun m _ => serverError m) := fun L => off [] (message_iff.1 (L .none [10] m1 ab)) (by decide +kernel)
theorem message_wrong3 : ¬ServerMessageLaw (fun m e => do let t ← text (← call "str" [m]); call "self._send" [] [(cs "message", .str (t ++ e)), (cs "type", st "info")]) := fun L => off [] (message_iff.1 (L .none [10] m1 ab)) (by decide +kernel)
/-- A line end is put behind an error. -/
theorem error_wrong1 : ¬ServerErrorLaw (fun m => do let t ← text (← call "str" [m]); let _ ← call "self._send" [] [(cs "message", .str (t ++ [10])), (cs "type", st "error")]; return .none) := fun L => off [] (error_iff.1 (L .none m1 ab)) (by decide +kernel)
theorem error_wrong2 : ¬ServerErrorLaw (fun m => serverMessage m []) := fun L => off [] (error_iff.1 (L .none m1 ab)) (by decide +kernel)
theorem error_wrong3 : ¬ServerErrorLaw (fun m => do let t ← text (← call "repr" [m]); let _ ← call "self._send" [] [(cs "message", .str t), (cs "type", st "error")]; return .none) := fun L => off [] (error_iff.1 (L .none m1 ab)) (by decide +kernel)

/-! ### Input -/
def cacheS (v : V) : S := have_ [("self._command_name_cache", v)]
def namesW : World := tell [.ok (V.list [st "b"])]
def inputW (always keep : Bool) (p t : V) : M V := do
  let _ ← if t = st "pdb" ∨ always = true then (do
      if (← sv "self._command_name_cache").truth = false then
        let l ← call "self.completenames" [.str [], .str [], .int 0, .int 0]
        if keep = true then set "self._command_name_cache" l; call "self._send" [] [(cs "command_list", l)] else call "self._send" [] [(cs "command_list", l)]
      else return .none) else pure .none
  let _ ← call "self._send" [] [(cs "prompt", p), (cs "state", t)]
  call "self._read_reply"
/-- The names go for each state. -/
theorem getInput_wrong1 : ¬GetInputLaw (inputW true true) := fun L => off ["self._command_name_cache"] (getInput_iff.1 (L .none (st "interact") namesW (cacheS .nil))) (by decide +kernel)
/-- They are not kept, and go each time. -/
theorem getInput_wrong2 : ¬GetInputLaw (inputW false false) := fun L => off ["self._command_name_cache"] (getInput_iff.1 (L .none (st "pdb") namesW (cacheS .nil))) (by decide +kernel)
/-- The prompt goes without the state. -/
theorem getInput_wrong3 : ¬GetInputLaw (fun p t => altered (renamed "self._send" fun c => { c with kw := c.kw.take 1 }) (getInput p t)) := fun L => off [] (getInput_iff.1 (L .none (st "commands") namesW (cacheS .nil))) (by decide +kernel)
theorem loop_wrong {A : R V → Prop} {f g : Nat → Option (R V)} (ns : List String) (hf : Fin f A) (hg : Fin g A) (h1 : (f 9).isSome = true) (h2 : (g 9).isSome = true) (d : (f 9).map (look ns) ≠ (g 9).map (look ns)) : False := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
  exact d (by rw [ha, hb, fin_one hf (hf.2 9 a ha) (hg.2 9 b hb)])
def replyW (turn : Unit → M (Unit ⊕ V)) (n : Nat) (w : World) (s : S) : Option (R V) := (iter turn n () w s).map (·.2)
def turnR (failed : Bool) (json : List String) (answer : V → V → M (Unit ⊕ V)) (_ : Unit) : M (Unit ⊕ V) := do
  if failed = true ∧ (← sv "self._write_failed").truth = true then raise eofX else
  let msg ← call "readline" [← sv "self._sockfile"]
  if msg.truth = false then raise eofX else
  let v ← tryX (call "json.loads" [msg]) json fun _ => notJson msg
  answer msg v
def dv (l : List (String × V)) : A := .ok (dictV (msgL l))
def askV (b : V) : A := dv [("complete", dictV (msgL [("text", st "t"), ("line", st "l"), ("begidx", b), ("endidx", .int 1)]))]
/-- A write that failed is not looked at. -/
theorem readReply_wrong1 : ¬ReadReplyLaw (replyW (turnR false ["JSONDecodeError"] answerTo)) := fun L => loop_wrong [] (L (tell [o 1, dv [("reply", st "x")]]) (have_ [("self._sockfile", .obj 1), ("self._write_failed", .bool true)])) (readReply_proven _ _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- What is no JSON raises a JSONDecodeError. -/
theorem readReply_wrong2 : ¬ReadReplyLaw (replyW (turnR true [] answerTo)) := fun L => loop_wrong [] (L (tell [o 1, .error (builtinX "JSONDecodeError" ["ValueError"])]) sockS) (readReply_proven _ _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Another signal is passed over. -/
theorem readReply_wrong3 : ¬ReadReplyLaw (replyW (turnR true ["JSONDecodeError"] fun m v => if (strAt v "signal").isSome = true ∧ strAt v "signal" ≠ some (cs "INT") then return .inl () else answerTo m v)) :=
  fun L => loop_wrong [] (L (tell [o 1, dv [("signal", st "TERM")]]) sockS) (readReply_proven _ _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A bool is not taken for an int. -/
theorem readReply_wrong4 : ¬ReadReplyLaw (replyW (turnR true ["JSONDecodeError"] fun m v => match completeAsk v with | some (_, _, .bool _, _) => ignored m | _ => answerTo m v)) :=
  fun L => loop_wrong [] (L (tell [o 1, askV (.bool true)]) sockS) (readReply_proven _ _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- b'' is a line, so that the end of a file of bytes goes to json.loads. -/
theorem readReply_wrong5 : ¬ReadReplyLaw (replyW fun _ => do
    if (← sv "self._write_failed").truth = true then raise eofX else
    let msg ← call "readline" [← sv "self._sockfile"]
    if msg = .none ∨ msg = .str [] then raise eofX else
    let v ← tryX (call "json.loads" [msg]) ["JSONDecodeError"] fun _ => notJson msg
    answerTo msg v) := fun L => loop_wrong [] (L (tell [.ok (bytesV []), dv [("reply", st "x")]]) sockS) (readReply_proven _ _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def anyW (state start own : Bool) (t l b e : V) : M V := do
  if state = true ∧ (← sv "self._interact_state").truth = true then call "self.completedefault" [t, l, b, e] else
  if start = true ∧ (b = .int 0 ∨ b = .bool false) then call "self.completenames" [t, l, b, e] else
  let (c, _, _) ← triple (← call "self.parseline" [l])
  if c.truth = true ∧ own = true then completeWith (← text c) [t, l, b, e] else call "self.completedefault" [t, l, b, e]
def anyS (v : V) : S := have_ [("self._interact_state", v), ("self.complete_p", .obj 1)]
def lineP : World := tell [.ok (V.list [st "p", .none, .none])]
theorem any_wrong1 : ¬AnyLaw (anyW false true true) := fun L => off [] (any_at_iff.1 (L .none .none (.int 0) .none lineP (anyS (.obj 1)))) (by decide +kernel)
theorem any_wrong2 : ¬AnyLaw (anyW true false true) := fun L => off [] (any_at_iff.1 (L .none .none (.int 0) .none lineP (anyS .none))) (by decide +kernel)
/-- The method of the command is not asked. -/
theorem any_wrong3 : ¬AnyLaw (anyW true true false) := fun L => off [] (any_at_iff.1 (L .none .none (.int 2) .none lineP (anyS .none))) (by decide +kernel)

/-! ### cmdloop -/
def queueS (q : List V) (i : V := .none) : S := have_ [("self.intro", .none), ("self._interact_state", i), ("self.cmdqueue", V.list q), ("self.prompt", st "P"), ("self.commands_defining", .bool false)]
def loopWr (turn : V → M (V ⊕ V)) (post : Bool) (n : Nat) (i : V) (w : World) (s : S) : Option (R V) :=
  ThenO (introP i w s) fun _ s => (iter turn n .none w s).map fun q => if post = true then Then q.2 fun _ s => Then (w.call ⟨cs "self.postloop", [], []⟩ s) fun _ s => (.ok .none, s) else q.2
def yesA : A := .ok (.bool true)
theorem serverLoop_wrong {p : Nat → V → World → S → Option (R V)} (i w s) (h1 : (p 9 i w s).isSome = true) (h2 : (serverLoop 9 i w s).isSome = true) (d : (p 9 i w s).map (look ["self.cmdqueue", "self._interact_state"]) ≠ (serverLoop 9 i w s).map (look ["self.cmdqueue", "self._interact_state"])) : ¬ServerLoopLaw p :=
  fun L => loop_wrong _ (L i w s) (serverLoop_proven i w s) h1 h2 d
/-- postloop is left out. -/
theorem serverLoop_wrong1 : ¬ServerLoopLaw (loopWr serverTurn false) := serverLoop_wrong .none (tell [ok, ok, ok, yesA]) (queueS [st "a"]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- postcmd does not say whether the loop is over: onecmd does. -/
theorem serverLoop_wrong2 : ¬ServerLoopLaw (loopWr (fun v => if v.truth = true then return .inr .none else do
    let _ ← fillQueue; let l ← call "self.precmd" [← popQueue]; let v ← call "self.onecmd" [l]; let _ ← call "self.postcmd" [v, l]; return .inl v) true) := serverLoop_wrong .none (tell [ok, ok, yesA, ok, ok, ok, yesA]) (queueS [st "a", st "b"]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- An EOFError of the prompt goes on. -/
theorem serverLoop_wrong3 : ¬ServerLoopLaw (loopWr (fun v => if v.truth = true then return .inr .none else do
    let q ← sv "self.cmdqueue"
    if q.truth = false then let r ← call "self._get_input" [] [(cs "prompt", ← sv "self.prompt"), (cs "state", st "pdb")]; set "self.cmdqueue" (V.list [r]); serverTurn v else serverTurn v) true) :=
  serverLoop_wrong .none (tell [ok, .error eofX, ok, ok, yesA]) (queueS []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A KeyboardInterrupt ends interact. -/
theorem serverLoop_wrong4 : ¬ServerLoopLaw (loopWr (fun v => do match ← serverTurn v with | .inl v => set "self._interact_state" .none; return .inl v | r => return r) true) :=
  serverLoop_wrong .none (tell [ok, .error KI, ok, .error eofX, ok, .ok (st "c"), yesA, ok, yesA]) (queueS [] (.obj 1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The other methods -/
def detS (own : Bool) : S := have_ [("self._owns_sockfile", .bool own), ("self._sockfile", .obj 1), ("Pdb._last_pdb_instance", .obj 2), ("self.quitting", .bool true)]
def detN : List String := ["self.quitting", "Pdb._last_pdb_instance"]
/-- A file that belongs to another server is closed. -/
theorem detach_wrong1 : ¬DetachLaw (do set "self.quitting" (.bool false); let _ ← call "close" [← sv "self._sockfile"]; return .none) := fun L => off detN (detach_iff.1 (L (tell []) (detS false))) (by decide +kernel)
/-- An OSError goes on. -/
theorem detach_wrong2 : ¬DetachLaw (do set "self.quitting" (.bool false); set "Pdb._last_pdb_instance" .none; let _ ← call "close" [← sv "self._sockfile"]; return .none) := fun L => off detN (detach_iff.1 (L (tell [.error (builtinX "OSError" [])]) (detS true))) (by decide +kernel)
/-- The instance stays the last one. -/
theorem detach_wrong3 : ¬DetachLaw (do set "self.quitting" (.bool false); tryX (do let _ ← call "close" [← sv "self._sockfile"]; return .none) ["OSError"] fun _ => return .none) := fun L => off detN (detach_iff.1 (L (tell []) (detS true))) (by decide +kernel)
def quitS (q : Bool) : S := have_ [("self.quitting", .bool q)]
theorem postloop_wrong1 : ¬PostloopLaw (do let _ ← call "super().postloop"; let _ ← call "self.detach"; return .none) := fun L => off [] (postloop_iff.1 (L (tell []) (quitS false))) (by decide +kernel)
theorem postloop_wrong2 : ¬PostloopLaw (do let _ ← call "super().postloop"; return .none) := fun L => off [] (postloop_iff.1 (L (tell []) (quitS true))) (by decide +kernel)
theorem postloop_wrong3 : ¬PostloopLaw (do if (← sv "self.quitting").truth = true then let _ ← call "self.detach"; return .none else return .none) := fun L => off [] (postloop_iff.1 (L (tell []) (quitS false))) (by decide +kernel)
/-- What Pdb does -/
theorem stdin_wrong1 : ¬StdinLaw maybePyrepl := fun L => off [] (L (sees "self.prompt") (tell []) (inS (.obj 3))) (by decide +kernel)
theorem stdin_wrong2 : ¬StdinLaw (fun _ => return .none) := fun L => off [] (L (call "body") (tell []) ab) (by decide +kernel)
theorem stdin_wrong3 : ¬StdinLaw (fun b => tryX b ["Exception"] fun _ => return .none) := fun L => off [] (L (call "body") (tell [.error RT]) ab) (by decide +kernel)
def ThreeNames (P : String → Prop) : Prop := P "do_debug" ∧ P "do_alias" ∧ P "do_unalias"
/-- The names are not forgotten. -/
theorem clear_wrong1 : ThreeNames fun n => ¬ClearLaw n fun a => call ("super()." ++ n) [a] :=
  ⟨fun L => off ["self._command_name_cache"] (clear_iff.1 (L .none (tell []) (cacheS (.obj 1)))) (by decide +kernel), fun L => off ["self._command_name_cache"] (clear_iff.1 (L .none (tell []) (cacheS (.obj 1)))) (by decide +kernel), fun L => off ["self._command_name_cache"] (clear_iff.1 (L .none (tell []) (cacheS (.obj 1)))) (by decide +kernel)⟩
/-- They are forgotten behind the command, and stay when it raises. -/
theorem clear_wrong2 : ThreeNames fun n => ¬ClearLaw n fun a => do let v ← call ("super()." ++ n) [a]; set "self._command_name_cache" .nil; return v :=
  ⟨fun L => off ["self._command_name_cache"] (clear_iff.1 (L .none (tell [.error RT]) (cacheS (.obj 1)))) (by decide +kernel), fun L => off ["self._command_name_cache"] (clear_iff.1 (L .none (tell [.error RT]) (cacheS (.obj 1)))) (by decide +kernel), fun L => off ["self._command_name_cache"] (clear_iff.1 (L .none (tell [.error RT]) (cacheS (.obj 1)))) (by decide +kernel)⟩
/-- The answer is dropped. -/
theorem clear_wrong3 : ThreeNames fun n => ¬ClearLaw n fun a => do let _ ← clearing n a; return .none :=
  ⟨fun L => off [] (clear_iff.1 (L .none (tell [o 1]) ab)) (by decide +kernel), fun L => off [] (clear_iff.1 (L .none (tell [o 1]) ab)) (by decide +kernel), fun L => off [] (clear_iff.1 (L .none (tell [o 1]) ab)) (by decide +kernel)⟩
theorem serverHelp_wrong1 : ¬ServerHelpLaw (fun a => call "self._send" [] [(cs "help", a)]) := fun L => off [] (serverHelp_iff.1 (L .none (tell [o 1]) ab)) (by decide +kernel)
theorem serverHelp_wrong2 : ¬ServerHelpLaw (fun _ => serverHelp (.str [])) := fun L => off [] (serverHelp_iff.1 (L (st "p") (tell []) ab)) (by decide +kernel)
theorem serverHelp_wrong3 : ¬ServerHelpLaw (fun a => do let _ ← call "super().do_help" [a]; return .none) := fun L => off [] (serverHelp_iff.1 (L (st "p") (tell []) ab)) (by decide +kernel)
def hookN : List String := ["builtins._"]
theorem hook_wrong1 : ¬HookLaw (fun a => do let _ ← call "self.message" [← call "repr" [a]]; set "builtins._" a; return .none) := fun L => off hookN (hook_iff.1 (L .none (tell []) ab)) (by decide +kernel)
/-- `_` is not set. -/
theorem hook_wrong2 : ¬HookLaw (fun a => if a = .none then return .none else do let _ ← call "self.message" [← call "repr" [a]]; return .none) := fun L => off hookN (hook_iff.1 (L (.obj 1) (tell []) ab)) (by decide +kernel)
/-- `_` is set first, and stays when repr raises. -/
theorem hook_wrong3 : ¬HookLaw (fun a => if a = .none then return .none else do set "builtins._" a; let _ ← call "self.message" [← call "repr" [a]]; return .none) := fun L => off hookN (hook_iff.1 (L (.obj 1) (tell [.error RT]) ab)) (by decide +kernel)
def replS : S := have_ [("self._interact_state", dictV [(cs "compiler", .obj 1), (cs "ns", .obj 2)]), ("sys.displayhook", .obj 3)]
def replN : List String := ["sys.displayhook"]
/-- The hook stays. -/
theorem repl_wrong1 : ¬ReplLaw (fun l => tryX (replBlock l) ["BaseException"] fun e => do let _ ← errorExc e; return .none) := fun L => off replN (repl_iff.1 (L [] (tell [o 5]) replS)) (by decide +kernel)
/-- A SystemExit goes on. -/
theorem repl_wrong2 : ¬ReplLaw (fun l => do let h ← getS "sys.displayhook"; finally_ (tryX (replBlock l) ["Exception"] fun e => do let _ ← errorExc e; return .none) (puts [(cs "sys.displayhook", h)])) :=
  fun L => off replN (repl_iff.1 (L [] (tell [o 5, sysExit]) replS)) (by decide +kernel)
/-- A block that is not complete does nothing. -/
theorem repl_wrong3 : ¬ReplLaw (fun l => do let h ← getS "sys.displayhook"; let _ ← call "compiler" [.obj 1, .str (l ++ [10])]; set "sys.displayhook" h; return .none) := fun L => off replN (repl_iff.1 (L [] (tell []) replS)) (by decide +kernel)
/-- _error_exc is called behind the except clause, where no exception is handled. -/
theorem repl_wrong4 : ¬ReplLaw (fun l => altered (renamed "self._error_exc" fun c => { c with kw := [(cs "sys.exception()", .none)] }) (runInRepl l)) := fun L => off replN (repl_iff.1 (L [] (tell []) replS)) (by decide +kernel)
/-- A block that is not complete is a ValueError. -/
theorem repl_wrong5 : ¬ReplLaw (fun l => altered (renamed "self._error_exc" fun c => { c with kw := handling (builtinX "ValueError" [] (cs "x")) }) (runInRepl l)) := fun L => off replN (repl_iff.1 (L [] (tell []) replS)) (by decide +kernel)
def startS : S := have_ [("self.curframe", .obj 1), ("self._interact_state", .none)]
def startW : World := tell [ok, o 7, .ok (dictV [(cs "x", .int 1)]), .ok (dictV [(cs "x", .int 2)])]
def startP (mix : Names → Names → Names) (tell_ : Bool) : M V := do
  let _ ← if tell_ = true then call "self.message" [st "*pdb interact start*"] else pure .none
  let c ← call "codeop.CommandCompiler"
  let g ← namesM (← ofFrame "f_globals"); let l ← namesM (← ofFrame "f_locals")
  set "self._interact_state" (dictV [(cs "compiler", c), (cs "ns", dictV (mix g l))]); return .none
/-- The globals go over the locals. -/
theorem start_wrong1 : ¬StartLaw (fun _ => startP (fun a b => merged b a) true) := fun L => off ["self._interact_state"] (start_iff (a := .none) |>.1 (L .none startW startS)) (by decide +kernel)
/-- The globals alone -/
theorem start_wrong2 : ¬StartLaw (fun _ => startP (fun a _ => a) true) := fun L => off ["self._interact_state"] (start_iff (a := .none) |>.1 (L .none startW startS)) (by decide +kernel)
/-- The client is not told. -/
theorem start_wrong3 : ¬StartLaw (fun _ => startP merged false) := fun L => off ["self._interact_state"] (start_iff (a := .none) |>.1 (L .none startW startS)) (by decide +kernel)
/-- The new server owns the file. -/
theorem newServer_wrong1 : ¬NewServerLaw (do call "_PdbServer" [← sv "self._sockfile"] [(cs "colorize", ← sv "self.colorize")]) := fun L => off [] (newServer_iff.1 (L (tell []) sockS)) (by decide +kernel)
/-- It has no colors. -/
theorem newServer_wrong2 : ¬NewServerLaw (do call "_PdbServer" [← sv "self._sockfile"] [(cs "owns_sockfile", .bool false)]) := fun L => off [] (newServer_iff.1 (L (tell []) sockS)) (by decide +kernel)
/-- What Pdb does -/
theorem newServer_wrong3 : ¬NewServerLaw newDebugger := fun L => off [] (newServer_iff.1 (L (tell []) sockS)) (by decide +kernel)
def confirmW (caught : List String) (state : String) (p d : V) : M V := tryX (call "self._get_input" [] [(cs "prompt", p), (cs "state", st state)]) caught fun _ => return d
theorem confirm_wrong1 : ¬ConfirmLaw (confirmW ["EOFError"] "confirm") := fun L => off [] (confirm_iff.1 (L .none (st "n") (tell [.error KI]) ab)) (by decide +kernel)
theorem confirm_wrong2 : ¬ConfirmLaw (confirmW ["EOFError", "KeyboardInterrupt"] "pdb") := fun L => off [] (confirm_iff.1 (L .none (st "n") (tell []) ab)) (by decide +kernel)
theorem confirm_wrong3 : ¬ConfirmLaw (fun p _ => confirmW ["EOFError", "KeyboardInterrupt"] "confirm" p .none) := fun L => off [] (confirm_iff.1 (L .none (st "n") (tell [.error KI]) ab)) (by decide +kernel)
theorem noRun_wrong1 : ¬NoRunLaw (fun _ => call "self.error" [st "remote PDB cannot restart the program"]) := fun L => off [] (noRun_iff (a := .none) |>.1 (L .none (tell [o 1]) ab)) (by decide +kernel)
theorem noRun_wrong2 : ¬NoRunLaw (fun _ => return .none) := fun L => off [] (noRun_iff (a := .none) |>.1 (L .none (tell []) ab)) (by decide +kernel)
theorem noRun_wrong3 : ¬NoRunLaw (fun _ => raise (builtinX "Restart" [])) := fun L => off [] (noRun_iff (a := .none) |>.1 (L .none (tell []) ab)) (by decide +kernel)
def excS (i : V) : S := have_ [("self._interact_state", i)]
def excN : List String := ["self._interact_state"]
/-- A SystemExit is an exception as any other. -/
theorem exc_wrong1 : ¬ExcLaw (call "super()._error_exc") := fun L => off excN (exc_iff.1 (L (tell [ok, yesA]) (excS (.obj 1)))) (by decide +kernel)
/-- Outside of interact it is told too. -/
theorem exc_wrong2 : ¬ExcLaw (do let _ ← call "sys.exception"; let r ← call "super()._error_exc"; let _ ← call "self.message" [st "*exit from pdb interact command*"]; return r) := fun L => off excN (exc_iff.1 (L (tell []) (excS .none))) (by decide +kernel)
/-- Any exception ends interact. -/
theorem exc_wrong3 : ¬ExcLaw (do let r ← serverExc; set "self._interact_state" .none; return r) := fun L => off excN (exc_iff.1 (L (tell []) (excS (.obj 1)))) (by decide +kernel)
def defW (strip : T → T) (check : Bool) (l : T) : M V := tryX (do
    let c ← call "codeop.compile_command" [.str (strip l ++ [10]), st "<stdin>", st "single"]
    if c = .none ∧ check = true then raise (builtinX "SyntaxError" [] (cs "Incomplete command")) else call "super().default" [.str (strip l ++ [10])]) ["BaseException"] fun e => do let _ ← errorExc e; return .none
def bang (l : T) : T := if l.take 1 = [33] then l.drop 1 else l
/-- The '!' stays. -/
theorem serverDefault_wrong1 : ¬ServerDefaultLaw (defW id true) := fun L => off [] (serverDefault_iff.1 (L (cs "!x") (tell [o 1]) ab)) (by decide +kernel)
/-- A block that is not complete goes to Pdb, which would read more lines. -/
theorem serverDefault_wrong2 : ¬ServerDefaultLaw (defW bang false) := fun L => off [] (serverDefault_iff.1 (L (cs "x") (tell []) ab)) (by decide +kernel)
/-- Each '!' at the start is taken off. -/
theorem serverDefault_wrong3 : ¬ServerDefaultLaw (defW (fun l => l.dropWhile (· == 33)) true) := fun L => off [] (serverDefault_iff.1 (L (cs "!!x") (tell [o 1]) ab)) (by decide +kernel)
/-- _error_exc is called behind the except clause, where no exception is handled. -/
theorem serverDefault_wrong4 : ¬ServerDefaultLaw (fun l => altered (renamed "self._error_exc" fun c => { c with kw := [(cs "sys.exception()", .none)] }) (serverDefault l)) := fun L => off [] (serverDefault_iff.1 (L (cs "x") (tell []) ab)) (by decide +kernel)
/-- A block that is not complete is a ValueError. -/
theorem serverDefault_wrong5 : ¬ServerDefaultLaw (fun l => altered (renamed "self._error_exc" fun c => { c with kw := handling (builtinX "ValueError" [] (cs "x")) }) (serverDefault l)) := fun L => off [] (serverDefault_iff.1 (L (cs "x") (tell []) ab)) (by decide +kernel)

/-! ### _start_signal_listener -/
/-- The thread is no daemon. -/
theorem listener_wrong1 : ¬ListenerLaw (fun a => altered (renamed "threading.Thread" fun c => { c with kw := c.kw.take 2 }) (startListener a)) := fun L => off [] (listener_iff.1 (L .none (tell []) ab)) (by decide +kernel)
/-- The connection has no timeout. -/
theorem listener_wrong2 : ¬ListenerLaw (fun a => altered (renamed "socket.create_connection" fun c => { c with kw := [] }) (startListener a)) := fun L => off [] (listener_iff.1 (L .none (tell []) ab)) (by decide +kernel)
/-- stop_thread is not registered. -/
theorem listener_wrong3 : ¬ListenerLaw (fun a => altered (renamed "atexit.register" fun c => { c with args := [] }) (startListener a)) := fun L => off [] (listener_iff.1 (L .none (tell []) ab)) (by decide +kernel)
def listenW (turn : V → V → Unit → M (Unit ⊕ V)) (close : Bool) (n : Nat) (e c : V) (w : World) (s : S) : Option (R V) :=
  (ThenO (listenStart c w s) fun _ s => (iter (turn e c) n () w s).map (·.2)).map fun r => match r with
    | (.ok v, s) => Then (w.call ⟨cs "close", [c], []⟩ s) fun _ s => (.ok v, s)
    | (.error x, s) => if close = true then Then (w.call ⟨cs "close", [c], []⟩ s) fun _ s => (.error x, s) else (.error x, s)
theorem listen_wrong {p : Nat → V → V → World → S → Option (R V)} (w) (h1 : (p 9 (.obj 1) (.obj 2) w ab).isSome = true) (h2 : (listener 9 (.obj 1) (.obj 2) w ab).isSome = true) (d : (p 9 (.obj 1) (.obj 2) w ab).map (look []) ≠ (listener 9 (.obj 1) (.obj 2) w ab).map (look [])) : ¬ListenLaw p :=
  fun L => loop_wrong _ (L (.obj 1) (.obj 2) w ab) (listen_proven (.obj 1) (.obj 2) w ab) h1 h2 d
/-- The socket stays open behind an exception. -/
theorem listen_wrong1 : ¬ListenLaw (listenW listenTurn false) := listen_wrong (tell [ok, .error RT]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A timeout ends the thread. -/
theorem listen_wrong2 : ¬ListenLaw (listenW (fun e c _ => do
    if (← call "is_set" [e]).truth = true then return .inr .none else
    let d ← call "recv" [c, .int 1024]
    if d = bytesV [] then return .inr .none else let _ ← call "signal.raise_signal" [.int 2]; return .inl ()) true) := listen_wrong (tell [ok, ok, ok, .error (builtinX "TimeoutError" ["OSError"]), yesA]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The end of the data is a signal too. -/
theorem listen_wrong3 : ¬ListenLaw (listenW (fun e c _ => do
    if (← call "is_set" [e]).truth = true then return .inr .none else
    let _ ← call "recv" [c, .int 1024]
    let _ ← call "signal.raise_signal" [.int 2]; return .inl ()) true) := listen_wrong (tell [ok, ok, ok, .ok (bytesV []), ok, yesA]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem stop_wrong1 : ¬StopLaw (fun e _ => do let _ ← call "set" [e]; return .none) := fun L => off [] (stop_iff.1 (L .none .none (tell []) ab)) (by decide +kernel)
theorem stop_wrong2 : ¬StopLaw (fun _ t => do let _ ← call "join" [t]; return .none) := fun L => off [] (stop_iff.1 (L .none .none (tell []) ab)) (by decide +kernel)
theorem stop_wrong3 : ¬StopLaw (fun e t => do let _ ← call "join" [t]; let _ ← call "set" [e]; return .none) := fun L => off [] (stop_iff.1 (L .none .none (tell []) ab)) (by decide +kernel)

/-! ### Arguments that are left out -/
theorem serverInitArgs_body {p} (h : ¬ServerInitLaw p) : ¬ServerInitArgs fun a b c d k => p a (dflt b .none) (dflt c (.bool true)) (dflt d (.bool false)) k := fun L => h fun a b c d k w s => L a (some b) (some c) (some d) k b c d (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w s
theorem serverMessageArgs_body {p} (h : ¬ServerMessageLaw p) : ¬ServerMessageArgs fun m e => p m (dflt e [10]) := fun L => h fun m e w s => L m (some e) e (arg_iff.2 rfl) w s
theorem serverLoopArgs_body {p} (h : ¬ServerLoopLaw p) : ¬ServerLoopArgs fun n i => p n (dflt i .none) := fun L => h fun i w s => L (some i) i (arg_iff.2 rfl) w s
/-- The server does not own the file when that is left out. -/
theorem serverInitArgs_wrong1 : ¬ServerInitArgs (fun a b c d k => serverInit a (dflt b .none) (dflt c (.bool false)) (dflt d (.bool false)) k) := fun L => off serverNs (serverInit_iff.1 (L .none none none none [] _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) ab)) (by decide +kernel)
/-- It has colors when that is left out. -/
theorem serverInitArgs_wrong2 : ¬ServerInitArgs (fun a b c d k => serverInit a (dflt b .none) (dflt c (.bool true)) (dflt d (.bool true)) k) := fun L => off serverNs (serverInit_iff.1 (L .none none none none [] _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) ab)) (by decide +kernel)
/-- The end is empty when it is left out, or a blank. -/
theorem serverMessageArgs_wrong1 : ¬ServerMessageArgs (fun m e => serverMessage m (dflt e [])) := fun L => off [] (message_iff.1 (L .none none _ (arg_iff.2 rfl) m1 ab)) (by decide +kernel)
theorem serverMessageArgs_wrong2 : ¬ServerMessageArgs (fun m e => serverMessage m (dflt e [32])) := fun L => off [] (message_iff.1 (L .none none _ (arg_iff.2 rfl) m1 ab)) (by decide +kernel)
theorem serverLoopArgs_wrong {p : Nat → Option V → World → S → Option (R V)} (w s) (h1 : (p 9 none w s).isSome = true) (h2 : (serverLoop 9 .none w s).isSome = true) (d : (p 9 none w s).map (look ["self.intro"]) ≠ (serverLoop 9 .none w s).map (look ["self.intro"])) : ¬ServerLoopArgs p :=
  fun L => loop_wrong _ (L none _ (arg_iff.2 rfl) w s) (serverLoop_proven _ w s) h1 h2 d
/-- intro is '' when it is left out, so that the one of the object is not told. -/
theorem serverLoopArgs_wrong1 : ¬ServerLoopArgs (fun n i => serverLoop n (dflt i (.str []))) := serverLoopArgs_wrong (tell [yesA, yesA, yesA, yesA, yesA, yesA, yesA]) ((queueS [st "a"]).put [(cs "self.intro", .obj 1)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The statements of the entries -/
def WireHere : Prop := ServerInitArgs serverInitA ∧ ProtocolLaw protocolVersion ∧ EnsureLaw ensureValid ∧ SendLaw sendP ∧ ServerMessageArgs serverMessageA ∧ ServerErrorLaw serverError ∧ ListenerLaw startListener ∧ ListenLaw listener ∧ StopLaw stopThread
theorem wireHere : WireHere := ⟨serverInitArgs_proven, protocol_proven, fun _ _ _ => ensure_iff.2 rfl, fun _ _ _ => send_iff.2 rfl, serverMessageArgs_proven, fun _ _ _ => error_iff.2 rfl, fun _ _ _ => listener_iff.2 rfl, listen_proven, fun _ _ _ _ => stop_iff.2 rfl⟩
def ServerInputHere : Prop := GetInputLaw getInput ∧ ReadReplyLaw readReply ∧ AnyLaw completeAny ∧ ServerLoopArgs serverLoopA ∧ ConfirmLaw confirmP
theorem serverInputHere : ServerInputHere := ⟨fun _ _ _ _ => getInput_iff.2 rfl, readReply_proven, fun _ _ _ _ _ _ => any_at_iff.2 rfl, serverLoopArgs_proven, fun _ _ _ _ => confirm_iff.2 rfl⟩
def ServerRunHere : Prop := HookLaw interactHook ∧ ReplLaw runInRepl ∧ StartLaw serverInteract ∧ ExcLaw serverExc ∧ ServerDefaultLaw serverDefault ∧ MergeLaw merged
theorem serverRunHere : ServerRunHere := ⟨fun _ _ _ => hook_iff.2 rfl, fun _ _ _ => repl_iff.2 rfl, fun a _ _ => (start_iff (a := a)).2 rfl, fun _ _ => exc_iff.2 rfl, fun _ _ _ => serverDefault_iff.2 rfl, merge_proven⟩
def ServerRestHere : Prop := DetachLaw detachP ∧ PostloopLaw serverPostloop ∧ StdinLaw serverStdin ∧ ThreeNames (fun n => ClearLaw n (clearing n)) ∧ ServerHelpLaw serverHelp ∧ NewServerLaw newServer ∧ NoRunLaw serverRun
theorem serverRestHere : ServerRestHere := ⟨fun _ _ => detach_iff.2 rfl, fun _ _ => postloop_iff.2 rfl, fun _ _ _ => rfl, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => serverHelp_iff.2 rfl, fun _ _ => newServer_iff.2 rfl, fun a _ _ => (noRun_iff (a := a)).2 rfl⟩
end PyLean.TextLibs.Pdb.Out
