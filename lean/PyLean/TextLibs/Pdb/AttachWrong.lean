import PyLean.TextLibs.Pdb.AttachLaw
import PyLean.TextLibs.Pdb.ServerWrong

/-! Wrong functions for the laws of _PdbClient, _connect and attach, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ClientInitLaw (p : V → V → V → M V) : Prop := ∀ a b c w s, ClientInitAt a b c w s (p a b c w s)
def ClientValidLaw (p : Names → M V) : Prop := ∀ l w s, ClientValidAt l w s (p l w s)
def ClientSendLaw (p : Names → M V) : Prop := ∀ l w s, ClientSendAt l w s (p l w s)
def SendInterruptLaw (p : M V) : Prop := ∀ w s, SendInterruptAt w s (p w s)
def ReadInputLaw (p : V → V → M V) : Prop := ∀ a b w s, ReadInputAt a b w s (p a b w s)
def CompletionLaw (p : V → M V → M V) : Prop := ∀ c b w s, CompletionAt c b w s (p c b w s)
/-- `_sigint_handler`: the with statement, and the handler that it sets -/
def clSigintLaw (p : M V → M V) : Prop := ∀ b w s, SigintAt b w s (p b w s)
def OnSigintLaw (p : V → V → M V) : Prop := ∀ a b w s, OnSigintAt w s (p a b w s)
def RaisesLaw (p : M V → M V) : Prop := ∀ b w s, RaisesAt b w s (p b w s)
def PayloadLaw (p : V → M V) : Prop := ∀ a w s, PayloadAt a w s (p a w s)
def ClientCompleteLaw (p : V → Int → M V) : Prop := ∀ t i w s, ClientCompleteAt t i w s (p t i w s)
def ConnectLaw (p : V → V → V → T → Int → V → V → M V) : Prop := ∀ a b c d e f g w s, ConnectAt a b c d e f g w s (p a b c d e f g w s)

def B (t : String) : V := bytesV (cs t)
def SX : X := ⟨[cs "SystemExit", cs "BaseException", cs "object"], []⟩
def OE : X := builtinX "BrokenPipeError" ["ConnectionError", "OSError"]
def clAfter {α : Type} (m : M α) (l : List (String × V)) : M α := do let a ← m; puts (l.map fun x => (cs x.1, x.2)); return a

/-! ### The object and what it sends -/
def clientNs : List String := ["self.pid", "self.read_buf", "self.signal_read", "self.signal_write", "self.sigint_received", "self.raise_on_sigint", "self.server_socket", "self.interrupt_sock", "self.pdb_instance", "self.pdb_commands", "self.completion_matches", "self.state", "self.write_failed", "self.multiline_block"]
theorem clientInit_wrong {p} (w) (d : look clientNs (p (.int 1) (.obj 2) (.obj 3) w ab) ≠ look clientNs (clientInit (.int 1) (.obj 2) (.obj 3) w ab)) : ¬ClientInitLaw p := fun L => off clientNs (clientInit_iff.1 (L _ _ _ w ab)) d
/-- The state is 'pdb' at the start. -/
theorem clientInit_wrong1 : ¬ClientInitLaw (fun a b c => clAfter (clientInit a b c) [("self.state", st "pdb")]) := clientInit_wrong (tell [o 5]) (by decide +kernel)
/-- The interrupt socket is dropped. -/
theorem clientInit_wrong2 : ¬ClientInitLaw (fun a b _ => clientInit a b .none) := clientInit_wrong (tell [o 5]) (by decide +kernel)
/-- An exception of Pdb() is passed over. -/
theorem clientInit_wrong3 : ¬ClientInitLaw (fun a b c => tryX (clientInit a b c) ["Exception"] fun _ => return .none) := clientInit_wrong (tell [.error RT]) (by decide +kernel)
/-- The buffer is a text. -/
theorem clientInit_wrong4 : ¬ClientInitLaw (fun a b c => clAfter (clientInit a b c) [("self.read_buf", .str [])]) := clientInit_wrong (tell [o 5]) (by decide +kernel)
def ask1 (b : V) : Names := msgL [("complete", dictV (msgL [("text", st "t"), ("line", st "l"), ("begidx", b), ("endidx", .int 1)]))]
theorem clientValid_wrong {p} (l : Names) (d : look [] (p l (tell [.ok (st "m")]) ab) ≠ look [] (clientValid l (tell [.ok (st "m")]) ab)) : ¬ClientValidLaw p := fun L => off [] (clientValid_iff.1 (L l _ _)) d
/-- Any signal is taken. -/
theorem clientValid_wrong1 : ¬ClientValidLaw (fun l => if strOf l "signal" = true then return .none else clientValid l) := clientValid_wrong (msgL [("signal", st "TERM")]) (by decide +kernel)
/-- A bool is no place. -/
theorem clientValid_wrong2 : ¬ClientValidLaw (fun l => if l = ask1 (.bool true) then raise (builtinX "AssertionError" []) else clientValid l) := clientValid_wrong (ask1 (.bool true)) (by decide +kernel)
/-- A reply with something else beside it is refused. -/
theorem clientValid_wrong3 : ¬ClientValidLaw (fun l => if l.length ≠ 1 then raise (builtinX "AssertionError" []) else clientValid l) := clientValid_wrong (msgL [("reply", st "x"), ("x", .none)]) (by decide +kernel)
/-- What the server sends is taken too. -/
theorem clientValid_wrong4 : ¬ClientValidLaw (fun l => if strOf l "help" = true then return .none else clientValid l) := clientValid_wrong (msgL [("help", st "x")]) (by decide +kernel)
def clSockS : S := have_ [("self.server_socket", .obj 7), ("self.write_failed", .bool false)]
theorem clientSend_wrong {p} (w s) (d : look ["self.write_failed"] (p [] w s) ≠ look ["self.write_failed"] (clientSend [] w s)) : ¬ClientSendLaw p := fun L => off _ (clientSend_iff.1 (L [] w s)) d
/-- There is no line end. -/
theorem clientSend_wrong1 : ¬ClientSendLaw (fun l => altered (renamed "sendall" fun c => { c with args := [.obj 7, B "{}"] }) (clientSend l)) := clientSend_wrong (tell [ok, .ok (st "{}")]) clSockS (by decide +kernel)
/-- A ValueError is passed over too, as the server does. -/
theorem clientSend_wrong2 : ¬ClientSendLaw (fun l => tryX (clientSend l) ["ValueError"] fun _ => do set "self.write_failed" (.bool true); return .none) := clientSend_wrong (tell [ok, .ok (st "{}"), .error (builtinX "ValueError" [])]) clSockS (by decide +kernel)
/-- write_failed is not set. -/
theorem clientSend_wrong3 : ¬ClientSendLaw (fun l => clAfter (clientSend l) [("self.write_failed", .bool false)]) := clientSend_wrong (tell [ok, .ok (st "{}"), .error OE]) clSockS (by decide +kernel)
/-- The dict is not checked. -/
theorem clientSend_wrong4 : ¬ClientSendLaw (fun l => do
    let p ← text (← call "json.dumps" [dictV l])
    let _ ← call "sendall" [← cl "self.server_socket", bytesV (p ++ [10])]
    return .none) := clientSend_wrong (tell [.error RT]) clSockS (by decide +kernel)
def intrS (i : V) : S := have_ [("self.interrupt_sock", i), ("self.pid", .int 9)]
theorem interrupt_wrong {p} (i) (d : look [] (p (tell []) (intrS i)) ≠ look [] (sendInterrupt (tell []) (intrS i))) : ¬SendInterruptLaw p := fun L => off [] (sendInterrupt_iff.1 (L _ _)) d
/-- Always os.kill -/
theorem interrupt_wrong1 : ¬SendInterruptLaw (do let _ ← call "os.kill" [← cl "self.pid", .int 2]; return .none) := interrupt_wrong (.obj 1) (by decide +kernel)
/-- Another signal, SIGTERM -/
theorem interrupt_wrong2 : ¬SendInterruptLaw (altered (renamed "os.kill" fun c => { c with args := [.int 9, .int 15] }) sendInterrupt) := interrupt_wrong .none (by decide +kernel)
/-- The digit 2, not the byte 2 -/
theorem interrupt_wrong3 : ¬SendInterruptLaw (altered (renamed "sendall" fun c => { c with args := [.obj 1, B "2"] }) sendInterrupt) := interrupt_wrong (.obj 1) (by decide +kernel)

/-! ### _readline -/
def bufS (sig : Bool) (b : String) : S := have_ [("self.sigint_received", .bool sig), ("self.read_buf", B b), ("self.signal_read", .obj 1), ("self.server_socket", .obj 2)]
def keyA (n : Nat) : A := .ok (V.list [V.list [.obj n, .int 1]])
def clReadW (turn : V → Unit → M (Unit ⊕ V)) (n : Nat) (w : World) (s : S) : Option (R V) := ThenO (readlineStart w s) fun sel s => (iter (turn sel) n () w s).map (·.2)
theorem clientRead_wrong {p : Nat → World → S → Option (R V)} (w s) (h1 : (p 9 w s).isSome = true) (h2 : (clientReadline 9 w s).isSome = true) (d : (p 9 w s).map (look ["self.read_buf", "self.sigint_received"]) ≠ (clientReadline 9 w s).map (look ["self.read_buf", "self.sigint_received"])) : ¬ClientReadLaw p :=
  fun L => loop_wrong _ (L w s) (clientRead_proven w s) h1 h2 d
/-- A SIGINT that waits is not looked at before the reading. -/
theorem clientRead_wrong1 : ¬ClientReadLaw (fun n w s => clientReadline n w (s.put [(cs "self.sigint_received", .bool false)])) := clientRead_wrong (tell []) (bufS true "a\n") (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The rest behind the line is dropped. -/
theorem clientRead_wrong2 : ¬ClientReadLaw (clReadW fun sel u => do
    match ← bufTurn sel u with | .inr v => set "self.read_buf" (B ""); return .inr v | r => return r) := clientRead_wrong (tell []) (bufS false "a\nb") (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- At the end of the data a part of a line is the answer. -/
theorem clientRead_wrong3 : ¬ClientReadLaw (clReadW fun sel u => do
    let old ← cl "self.read_buf"
    match ← bufTurn sel u with | .inr v => (if v = B "" then return .inr old else return .inr v) | r => return r) := clientRead_wrong (tell [o 5, ok, ok, keyA 2, .ok (B "")]) (bufS false "ab") (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Each wakeup is a KeyboardInterrupt, that of a SIGINT which was handled too. -/
theorem clientRead_wrong4 : ¬ClientReadLaw (clReadW fun sel u => do
    let buf ← bytesM (← cl "self.read_buf")
    if 10 ∈ buf then bufTurn sel u else
    let l ← listM (← call "select" [sel])
    if V.list [.obj 1, .int 1] ∈ l then do let _ ← call "recv" [.obj 1, .int 1024]; interrupted else return .inr .none) := clientRead_wrong (tell [o 5, ok, ok, keyA 1, .ok (B "x"), keyA 2, .ok (B "\n")]) (bufS false "") (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The line comes without its line end. -/
theorem clientRead_wrong5 : ¬ClientReadLaw (clReadW fun sel u => do
    match ← bufTurn sel u with | .inr v => (do let t ← bytesM v; return .inr (bytesV t.dropLast)) | r => return r) := clientRead_wrong (tell []) (bufS false "a\nb") (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The lines of the user -/
theorem readInput_wrong {p} (w) (d : look ["self.multiline_block"] (p (st "> ") (.bool true) w ab) ≠ look ["self.multiline_block"] (readInput (st "> ") (.bool true) w ab)) : ¬ReadInputLaw p := fun L => off _ (readInput_iff.1 (L _ _ w ab)) d
/-- multiline_block is not kept. -/
theorem readInput_wrong1 : ¬ReadInputLaw (fun a _ => withM "_sigint_raises_keyboard_interrupt" [] (call "input" [a])) := readInput_wrong (tell []) (by decide +kernel)
/-- input is called outside of the with statement. -/
theorem readInput_wrong2 : ¬ReadInputLaw (fun a b => do set "self.multiline_block" b; call "input" [a]) := readInput_wrong (tell []) (by decide +kernel)
/-- The prompt is dropped. -/
theorem readInput_wrong3 : ¬ReadInputLaw (fun _ b => readInput (st "") b) := readInput_wrong (tell []) (by decide +kernel)
/-- An EOFError is None. -/
theorem readInput_wrong4 : ¬ReadInputLaw (fun a b => tryX (readInput a b) ["EOFError"] fun _ => return .none) := readInput_wrong (tell [ok, .error eofX]) (by decide +kernel)
def clCmdS (t : String) : S := have_ [("self.state", st t), ("self.pdb_instance", .obj 5), ("self.pdb_commands", setV [cs "p"])]
def parsedA (c : V) : A := .ok (V.list [c, .none, st "l"])
theorem command_wrong {p : Nat → T → World → S → Option (R V)} (w s) (h1 : (p 9 (cs "(Pdb) ") w s).isSome = true) (h2 : (readCommand 9 (cs "(Pdb) ") w s).isSome = true) (d : (p 9 (cs "(Pdb) ") w s).map (look []) ≠ (readCommand 9 (cs "(Pdb) ") w s).map (look [])) : ¬CommandLaw p :=
  fun L => loop_wrong _ (L (cs "(Pdb) ") w s) (command_proven (cs "(Pdb) ") w s) h1 h2 d
/-- The first line, and then the rest, with something else between -/
def cmdW (f : V ⊕ (T × T) → V ⊕ (T × T)) (more : T → T) (n : Nat) (q : T) (w : World) (s : S) : Option (R V) :=
  ThenO (readFirst q w s) fun a s => match f a with | .inl v => some (.ok v, s) | .inr x => readRest n (more q) x.1 x.2 w s
/-- The '!' is dropped. -/
theorem command_wrong1 : ¬CommandLaw (cmdW (fun | .inr (_, r) => .inr ([], r) | a => a) id) := command_wrong (tell [.ok (st "!  x"), parsedA (.none), o 1]) (clCmdS "pdb") (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The further prompt is '... ', of one width. -/
theorem command_wrong2 : ¬CommandLaw (cmdW id fun _ => cs "    ") := command_wrong (tell [.ok (st "if x:"), ok, ok, .ok (st " y"), o 1]) (clCmdS "interact") (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A blank line is no command. -/
theorem command_wrong3 : ¬CommandLaw (cmdW (fun | .inl (.str t) => if t = [32] then .inr ([], t) else .inl (.str t) | a => a) id) := command_wrong (tell [.ok (st " "), parsedA .none, o 1]) (clCmdS "pdb") (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- In the state 'dumb' the line has to compile too. -/
theorem command_wrong4 : ¬CommandLaw (cmdW (fun | .inl (.str t) => .inr ([], t) | a => a) id) := command_wrong (tell [.ok (st "x"), o 1]) (clCmdS "dumb") (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A SyntaxError makes the line the answer. -/
theorem command_wrong5 : ¬CommandLaw (fun n q w s => match readCommand n q w s with | some (.error e, s) => if e.is "SyntaxError" = true then some (.ok (st "x"), s) else some (.error e, s) | r => r) := command_wrong (tell [.ok (st "x"), .error (builtinX "SyntaxError" [])]) (clCmdS "interact") (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem prompt_wrong {p : Nat → V → World → S → Option (R V)} (w) (h1 : (p 9 (st "> ") w ab).isSome = true) (h2 : (promptForReply 9 (st "> ") w ab).isSome = true) (d : (p 9 (st "> ") w ab).map (look []) ≠ (promptForReply 9 (st "> ") w ab).map (look [])) : ¬PromptLaw p :=
  fun L => loop_wrong _ (L (st "> ") w ab) (prompt_proven (st "> ") w ab) h1 h2 d
def promptW (t : V → Unit → M (Unit ⊕ V)) (n : Nat) (q : V) (w : World) (s : S) : Option (R V) := (iter (t q) n () w s).map (·.2)
/-- An EOFError is the signal INT. -/
theorem prompt_wrong1 : ¬PromptLaw (promptW fun q u => altered (renamed "self._send" fun c => { c with kw := [(cs "signal", st "INT")] }) (promptTurn q u)) := prompt_wrong (tell [.error eofX]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- An exception that was told is the end. -/
theorem prompt_wrong2 : ¬PromptLaw (promptW fun q u => do match ← promptTurn q u with | .inl _ => return .inr .none | r => return r) := prompt_wrong (tell [.error RT, .ok (V.list [st "x\n"]), ok, ok, ok]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The first text is told, not the last. -/
theorem prompt_wrong3 : ¬PromptLaw (promptW fun q u => altered (renamed "print" fun c => { c with args := [st "***", st "a"] }) (promptTurn q u)) := prompt_wrong (tell [.error RT, .ok (V.list [st "a\n", st " b\n"]), ok, ok, ok]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A SystemExit is told too. -/
theorem prompt_wrong4 : ¬PromptLaw (promptW fun q u => tryX (promptTurn q u) ["SystemExit"] fun e => do let _ ← tellIt e; return .inl ()) := prompt_wrong (tell [.error SX, .ok (V.list [st "a\n"])]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The context managers -/
theorem completion_wrong {p} (w) (d : look [] (p (.obj 1) (call "body") w ab) ≠ look [] (readlineCompletion (.obj 1) (call "body") w ab)) : ¬CompletionLaw p := fun L => off [] (completion_iff.1 (L _ _ w ab)) d
/-- The old completer is set again only when nothing was raised. -/
theorem completion_wrong1 : ¬CompletionLaw (fun c b => do
    let _ ← call "import readline"; let old ← call "readline.get_completer"; let _ ← call "readline.set_completer" [c]; let _ ← call "readline.backend"
    let _ ← call "readline.parse_and_bind" [st "tab: complete"]; let v ← b; let _ ← call "readline.set_completer" [old]; return v) := completion_wrong (tell [ok, ok, ok, ok, ok, .error RT]) (by decide +kernel)
/-- Without readline there is an ImportError. -/
theorem completion_wrong2 : ¬CompletionLaw (fun c b => do let _ ← call "import readline"; readlineCompletion c b) := completion_wrong (tell [.error (builtinX "ImportError" [])]) (by decide +kernel)
/-- The backend is not looked at. -/
theorem completion_wrong3 : ¬CompletionLaw (fun c b => altered (renamed "readline.parse_and_bind" fun x => { x with args := [st "tab: complete"] }) (readlineCompletion c b)) := completion_wrong (tell [ok, ok, ok, .ok (st "editline")]) (by decide +kernel)
/-- None is set behind it. -/
theorem completion_wrong4 : ¬CompletionLaw (fun c b => altered (fun x => if x = ⟨cs "readline.set_completer", [.obj 4], []⟩ then { x with args := [.none] } else x) (readlineCompletion c b)) := completion_wrong (tell [ok, o 4]) (by decide +kernel)
def handS (r : Bool) : S := have_ [("self.sigint_received", .bool false), ("self.raise_on_sigint", .bool r)]
theorem onSigint_wrong {p} (r) (d : look ["self.sigint_received", "self.raise_on_sigint"] (p (.int 2) .none (tell []) (handS r)) ≠ look ["self.sigint_received", "self.raise_on_sigint"] (onSigint (.int 2) .none (tell []) (handS r))) : ¬OnSigintLaw p :=
  fun L => off _ (onSigint_iff (a := .int 2) (b := .none) |>.1 (L _ _ _ _)) d
/-- It always raises. -/
theorem onSigint_wrong1 : ¬OnSigintLaw (fun _ _ => do puts [(cs "self.raise_on_sigint", .bool false), (cs "self.sigint_received", .bool false)]; raise intX) := onSigint_wrong false (by decide +kernel)
/-- The note stays behind the KeyboardInterrupt. -/
theorem onSigint_wrong2 : ¬OnSigintLaw (fun _ _ => do set "self.sigint_received" (.bool true); if (← cl "self.raise_on_sigint").truth = true then do set "self.raise_on_sigint" (.bool false); raise intX else return .none) := onSigint_wrong true (by decide +kernel)
/-- It raises again the next time. -/
theorem onSigint_wrong3 : ¬OnSigintLaw (fun _ _ => do if (← cl "self.raise_on_sigint").truth = true then raise intX else do set "self.sigint_received" (.bool true); return .none) := onSigint_wrong true (by decide +kernel)
def pairA : A := .ok (V.list [.obj 1, .obj 2])
theorem clSigint_wrong {p} (w) (d : look ["self.signal_read", "self.signal_write"] (p (call "body") w ab) ≠ look ["self.signal_read", "self.signal_write"] (sigintHandler (call "body") w ab)) : ¬clSigintLaw p := fun L => off _ (sigint_iff.1 (L _ w ab)) d
/-- The handler that was there is set again only when nothing was raised. -/
theorem clSigint_wrong1 : ¬clSigintLaw (fun b w s => match sigintHandler b w s with
    | (.error e, s1) => (.error e, { s1 with log := s1.log.filter fun c => c ≠ ⟨cs "signal.signal", [.int 2, .obj 3], []⟩ }) | r => r) := clSigint_wrong (tell [pairA, ok, ok, o 3, .ok (.int 0), .ok (.int 4), .error RT]) (by decide +kernel)
/-- The wakeup number is set to -1 behind it. -/
theorem clSigint_wrong2 : ¬clSigintLaw (fun b => altered (fun x => if x.fn = cs "signal.set_wakeup_fd" ∧ x.kw = [] then { x with args := [.int (-1)] } else x) (sigintHandler b)) := clSigint_wrong (tell [pairA, ok, ok, o 3, .ok (.int 0), .ok (.int 4)]) (by decide +kernel)
/-- The sockets stay open. -/
theorem clSigint_wrong3 : ¬clSigintLaw (fun b w s => match sigintHandler b w s with | (r, s1) => (r, { s1 with log := s1.log.filter fun c => c.fn ≠ cs "close" })) := clSigint_wrong (tell [pairA]) (by decide +kernel)
/-- The attributes keep the sockets. -/
theorem sigint_wrong4 : ¬clSigintLaw (fun b => clAfter (sigintHandler b) [("self.signal_read", .obj 1), ("self.signal_write", .obj 2)]) := clSigint_wrong (tell [pairA]) (by decide +kernel)
/-- A set_wakeup_fd that raises gives a None to set again. -/
theorem sigint_wrong5 : ¬clSigintLaw (fun b w s => match sigintHandler b w s with | (r, s1) => (r, if (s1.log.filter fun c => c.fn = cs "signal.set_wakeup_fd").length = 1 then { s1 with log := s1.log ++ [⟨cs "signal.set_wakeup_fd", [.none], []⟩] } else s1)) :=
  clSigint_wrong (tell [pairA, ok, ok, o 3, .ok (.int 0), .error RT]) (by decide +kernel)
theorem raises_wrong {p} (w s) (d : look ["self.sigint_received", "self.raise_on_sigint"] (p (call "body") w s) ≠ look ["self.sigint_received", "self.raise_on_sigint"] (sigintRaises (call "body") w s)) : ¬RaisesLaw p := fun L => off _ (raises_iff.1 (L _ w s)) d
/-- A SIGINT that waits is not looked at. -/
theorem raises_wrong1 : ¬RaisesLaw (fun b => finally_ (do set "self.raise_on_sigint" (.bool true); b) (set "self.raise_on_sigint" (.bool false))) := raises_wrong (tell []) (bufS true "") (by decide +kernel)
/-- raise_on_sigint stays True behind an exception. -/
theorem raises_wrong2 : ¬RaisesLaw (fun b => do if (← cl "self.sigint_received").truth = true then interrupted else do set "self.raise_on_sigint" (.bool true); let v ← b; set "self.raise_on_sigint" (.bool false); return v) := raises_wrong (tell [.error RT]) (handS false) (by decide +kernel)
/-- The SIGINT that waits is raised again the next time. -/
theorem raises_wrong3 : ¬RaisesLaw (fun b => do if (← cl "self.sigint_received").truth = true then raise intX else sigintRaises b) := raises_wrong (tell []) (bufS true "") (by decide +kernel)

/-! ### cmdloop -/
def loopS : S := have_ [("self.write_failed", .bool false)]
def loopC (t : Unit → M (Unit ⊕ V)) (n : Nat) : World → S → Option (R V) := withO "_sigint_handler" [] (withO "readline_completion" [.meth (cs "complete")] fun w s => (iter t n () w s).map (·.2))
theorem clientLoop_wrong {p : Nat → World → S → Option (R V)} (w s) (h1 : (p 9 w s).isSome = true) (h2 : (clientLoop 9 w s).isSome = true) (d : (p 9 w s).map (look []) ≠ (clientLoop 9 w s).map (look [])) : ¬ClientLoopLaw p :=
  fun L => loop_wrong _ (L w s) (clientLoop_proven w s) h1 h2 d
/-- A KeyboardInterrupt ends the loop. -/
theorem clientLoop_wrong1 : ¬ClientLoopLaw (loopC fun _ => do
    let b ← call "self._readline"
    if b.truth = false then return .inr .none else payloadTurn b) := clientLoop_wrong (tell [ok, ok, .error KI, ok, .ok (B "")]) loopS (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A line that is no JSON ends the loop. -/
theorem clientLoop_wrong2 : ¬ClientLoopLaw (loopC fun u => tryX (do
    if (← cl "self.write_failed").truth = true then return .inr .none else
    let b ← call "self._readline"
    if b.truth = false then return .inr .none else
    let _ ← call "self.process_payload" [← call "json.loads" [b]]
    return .inl u) ["JSONDecodeError"] fun _ => return .inr .none) := clientLoop_wrong (tell [ok, ok, .ok (B "x\n"), .error (builtinX "JSONDecodeError" ["ValueError"]), .ok (st "r"), ok, .ok (B "")]) loopS (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- write_failed is not looked at. -/
theorem clientLoop_wrong3 : ¬ClientLoopLaw (fun n w s => clientLoop n w (s.put [(cs "self.write_failed", .bool false)])) := clientLoop_wrong (tell [ok, ok, .ok (B "")]) (have_ [("self.write_failed", .bool true)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- There is no completer. -/
theorem clientLoop_wrong4 : ¬ClientLoopLaw (fun n => withO "_sigint_handler" [] fun w s => (iter clientTurn n () w s).map (·.2)) := clientLoop_wrong (tell [ok, .ok (B ""), .ok (B "")]) loopS (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### process_payload and complete -/
theorem payload_wrong {p} (l : List (String × V)) (w) (d : look ["self.state", "self.pdb_commands"] (p (dictV (msgL l)) w (clCmdS "pdb")) ≠ look ["self.state", "self.pdb_commands"] (processPayload (dictV (msgL l)) w (clCmdS "pdb"))) : ¬PayloadLaw p := fun L => off _ (payload_iff.1 (L _ w _)) d
/-- A state that is not known is kept as it is. -/
theorem payload_wrong1 : ¬PayloadLaw (fun p => do match strAt p "prompt", strAt p "state" with | some q, some t => (do set "self.state" (.str t); let _ ← call "self.prompt_for_reply" [.str q]; return .none) | _, _ => processPayload p) := payload_wrong [("prompt", st "> "), ("state", st "confirm")] (tell []) (by decide +kernel)
/-- An error is printed as any message. -/
theorem payload_wrong2 : ¬PayloadLaw (fun p => do match strAt p "message" with | some m => (do let _ ← call "print" [.str m] [(cs "end", .str []), (cs "flush", .bool true)]; return .none) | _ => processPayload p) := payload_wrong [("message", st "m"), ("type", st "error")] (tell []) (by decide +kernel)
/-- The names of the commands are kept as a list. -/
theorem payload_wrong3 : ¬PayloadLaw (fun p => do match fieldOf p "command_list" with | some c => (do set "self.pdb_commands" c; return .none) | _ => processPayload p) := payload_wrong [("command_list", V.list [st "b", st "a", st "b"])] (tell []) (by decide +kernel)
/-- command_list None is passed over, with no TypeError. -/
theorem payload_wrong4 : ¬PayloadLaw (fun p => do if fieldOf p "command_list" = some .none then otherPayload p else processPayload p) := payload_wrong [("command_list", .none), ("help", st "x")] (tell []) (by decide +kernel)
/-- What is not known is passed over. -/
theorem payload_wrong5 : ¬PayloadLaw (fun p => tryX (processPayload p) ["RuntimeError"] fun _ => return .none) := payload_wrong [] (tell [.ok (st "{}")]) (by decide +kernel)
def matchS (q : String) (m : Bool) : S := have_ [("self.state", st q), ("self.multiline_block", .bool m), ("self.write_failed", .bool false), ("self.completion_matches", V.list [st "old"])]
def completeA (v : V) : List A := [ok, .ok (st "  p x"), .ok (.int 4), .ok (.int 5), ok, .ok (B "{}\n"), .ok v]
def compsV (v : V) : V := dictV (msgL [("completions", v)])
theorem clientComplete_wrong {p} (i : Int) (w s) (d : look ["self.completion_matches"] (p (st "x") i w s) ≠ look ["self.completion_matches"] (clientComplete (st "x") i w s)) : ¬ClientCompleteLaw p := fun L => off _ (clientComplete_iff.1 (L _ i w s)) d
/-- The places are those of the whole line. -/
theorem clientComplete_wrong1 : ¬ClientCompleteLaw (fun t i => altered (renamed "self._send" fun c => { c with kw := [(cs "complete", dictV (msgL [("text", t), ("line", st "p x"), ("begidx", .int 4), ("endidx", .int 5)]))] }) (clientComplete t i)) := clientComplete_wrong 0 (tell (completeA (compsV (V.list [st "xa"])))) (matchS "pdb" false) (by decide +kernel)
/-- The '! ' is not put before a line of a block. -/
theorem clientComplete_wrong2 : ¬ClientCompleteLaw (fun t i => do set "self.multiline_block" (.bool false); clientComplete t i) := clientComplete_wrong 0 (tell (completeA (compsV (V.list [st "xa"])))) (matchS "pdb" true) (by decide +kernel)
/-- An IndexError goes on. -/
theorem clientComplete_wrong3 : ¬ClientCompleteLaw (fun t i => if i = 0 then clientComplete t i else do let _ ← call "import readline"; subscript (← cl "self.completion_matches") i) := clientComplete_wrong 1 (tell []) (matchS "pdb" false) (by decide +kernel)
/-- The old matches stay for another state of the client. -/
theorem clientComplete_wrong4 : ¬ClientCompleteLaw (fun t i => do if (← cl "self.state") = st "dumb" then (do let _ ← call "import readline"; return .none) else clientComplete t i) := clientComplete_wrong 0 (tell []) (matchS "dumb" false) (by decide +kernel)
/-- An answer without completions is an empty list. -/
theorem clientComplete_wrong5 : ¬ClientCompleteLaw (fun t i => tryX (clientComplete t i) ["RuntimeError"] fun _ => return .none) := clientComplete_wrong 0 (tell (completeA (dictV []) ++ [.ok (st "{}")])) (matchS "pdb" false) (by decide +kernel)

/-! ### _connect and attach -/
def clLastS (v : V) : S := have_ [("Pdb._last_pdb_instance", v)]
theorem connect_wrong {p} (thread : Bool) (w s) (d : look [] (p (st "h") (.int 1) (.obj 9) (cs "a\nb") 3 (.bool thread) (.bool true) w s) ≠ look [] (connect (st "h") (.int 1) (.obj 9) (cs "a\nb") 3 (.bool thread) (.bool true) w s)) : ¬ConnectLaw p := fun L => off [] (connect_iff.1 (L _ _ _ _ _ _ _ w s)) d
/-- The connection is closed only when makefile gave a file. -/
theorem connect_wrong1 : ¬ConnectLaw (fun a b c d e f g w s => match connect a b c d e f g w s with | (.error x, s1) => (.error x, { s1 with log := s1.log.filter fun c => c.fn ≠ cs "close" }) | r => r) := connect_wrong false (tell [o 1, .error RT]) (clLastS .none) (by decide +kernel)
/-- The address for the signals is given without a thread too. -/
theorem connect_wrong2 : ¬ConnectLaw (fun a b c d e _ g => connect a b c d e (.bool true) g) := connect_wrong false (tell [o 1, o 2, ok, o 3]) (clLastS (.obj 4)) (by decide +kernel)
/-- A Pdb that is there already is not looked at. -/
theorem connect_wrong3 : ¬ConnectLaw (fun a b c d e f g => do set "Pdb._last_pdb_instance" .none; connect a b c d e f g) := connect_wrong false (tell [o 1, o 2, ok, o 3, ok, .ok (.int 3)]) (clLastS (.obj 4)) (by decide +kernel)
/-- colorize is dropped. -/
theorem connect_wrong4 : ¬ConnectLaw (fun a b c d e f _ => connect a b c d e f (.bool false)) := connect_wrong false (tell [o 1, o 2, ok, o 3]) (clLastS (.obj 4)) (by decide +kernel)
/-- The commands are one text, not lines. -/
theorem connect_wrong5 : ¬ConnectLaw (fun a b c d e f g => altered (renamed "set_trace" fun x => { x with kw := [(cs "frame", c), (cs "commands", .str d)] }) (connect a b c d e f g)) := connect_wrong false (tell [o 1, o 2, ok, o 3, ok, .ok (.int 3)]) (clLastS .none) (by decide +kernel)
theorem hex8_wrong {p : Int → T} (n : Int) (h : p n ≠ hex8 n) : ¬∀ n, Hex8 n (p n) := fun L => h (hex8_iff.1 (L n))
/-- The digits are not filled up. -/
theorem hex8_wrong1 : ¬∀ n, Hex8 n ((hexOf n.natAbs).map hexChar) := hex8_wrong 3 (by simp [hex8, hexOf])
/-- A minus sign comes on top of the 8. -/
theorem hex8_wrong2 : ¬∀ n, Hex8 n ((if n < 0 then [45] else []) ++ ((List.replicate (8 - (hexOf n.natAbs).length) 0 ++ hexOf n.natAbs).map hexChar)) := hex8_wrong (-1) (by simp [hex8, hexOf])
/-- The letters are small. -/
theorem hex8_wrong3 : ¬∀ n, Hex8 n ((hex8 n).map fun c => if 65 ≤ c then c + 32 else c) := hex8_wrong 10 (by simp [hex8, hexOf, hexChar])
def attS (p : String) : S := have_ [("sys.platform", st p)]
def attA : List A := [o 1, .ok (V.list [st "l", .int 5]), o 2, o 3, .ok (.bool true), .ok (st "\"\""), .ok (.int 7), ok, ok, .ok (st "n"), .ok (.int 384), .ok (st "n"), ok, .ok (st "n"), ok, .ok (V.list [.obj 4, .none])]
theorem attach_body {p : V → List T → M V} (c : Option (List T)) (w s) (d : look [] (p (.int 9) (dflt c []) w s) ≠ look [] (attachTo (.int 9) (dflt c []) w s)) : ¬AttachArgs fun a c => p a (dflt c []) := fun L => off [] (attachTo_iff.1 (L (.int 9) c _ (arg_iff.2 rfl) w s)) d
/-- The mode is not changed. -/
theorem attach_wrong1 : ¬AttachArgs (fun a c => altered (renamed "os.chmod" fun x => { x with args := [st "n", .int 384] }) (attachTo a (dflt c []))) := attach_body (p := fun a c => altered (renamed "os.chmod" fun x => { x with args := [st "n", .int 384] }) (attachTo a c)) none (tell attA) (attS "linux") (by decide +kernel)
/-- The commands are dropped. -/
theorem attach_wrong2 : ¬AttachArgs (fun a c => attachTo a ((fun _ => []) (dflt c []))) := attach_body (p := fun a _ => attachTo a []) (some [cs "p x"]) (tell attA) (attS "linux") (by decide +kernel)
/-- There is one connection on Windows too. -/
theorem attach_wrong3 : ¬AttachArgs (fun a c => (fun a c => do set "sys.platform" (st "linux"); attachTo a c) a (dflt c [])) := attach_body (p := fun a c => do set "sys.platform" (st "linux"); attachTo a c) none (tell attA) (attS "win32") (by decide +kernel)
/-- The server stays open behind an exception. -/
theorem attach_wrong4 : ¬AttachArgs (fun a c => (fun a c w s => match attachTo a c w s with | (.error x, s1) => (.error x, { s1 with log := s1.log.dropLast }) | r => r) a (dflt c [])) :=
  attach_body (p := fun a c w s => match attachTo a c w s with | (.error x, s1) => (.error x, { s1 with log := s1.log.dropLast }) | r => r) none (tell [o 1, .error RT]) (attS "linux") (by decide +kernel)
/-- One command, an empty one, is the default. -/
theorem attach_wrong5 : ¬AttachArgs (fun a c => attachTo a (dflt c [cs "c"])) := fun L => off [] (attachTo_iff.1 (L (.int 9) none [] (arg_iff.2 rfl) (tell attA) (attS "linux"))) (by decide +kernel)

/-! ### The statements of the entries -/
def ClientWireHere : Prop := ClientInitLaw clientInit ∧ ClientValidLaw clientValid ∧ ClientSendLaw clientSend ∧ ClientReadLaw clientReadline ∧ SendInterruptLaw sendInterrupt
theorem clientWireHere : ClientWireHere := ⟨fun _ _ _ _ _ => clientInit_iff.2 rfl, fun _ _ _ => clientValid_iff.2 rfl, fun _ _ _ => clientSend_iff.2 rfl, clientRead_proven, fun _ _ => sendInterrupt_iff.2 rfl⟩
def ClientInputHere : Prop := ReadInputLaw readInput ∧ CommandLaw readCommand ∧ PromptLaw promptForReply ∧ ClientCompleteLaw clientComplete
theorem clientInputHere : ClientInputHere := ⟨fun _ _ _ _ => readInput_iff.2 rfl, command_proven, prompt_proven, fun _ _ _ _ => clientComplete_iff.2 rfl⟩
def ClientLoopHere : Prop := CompletionLaw readlineCompletion ∧ (clSigintLaw sigintHandler ∧ OnSigintLaw onSigint) ∧ RaisesLaw sigintRaises ∧ ClientLoopLaw clientLoop ∧ PayloadLaw processPayload
theorem clientLoopHere : ClientLoopHere := ⟨fun _ _ _ _ => completion_iff.2 rfl, ⟨fun _ _ _ => sigint_iff.2 rfl, fun a b _ _ => (onSigint_iff (a := a) (b := b)).2 rfl⟩, fun _ _ _ => raises_iff.2 rfl, clientLoop_proven, fun _ _ _ => payload_iff.2 rfl⟩
def AttachHere : Prop := ConnectLaw connect ∧ AttachArgs attachA
theorem attachHere : AttachHere := ⟨fun _ _ _ _ _ _ _ _ _ => connect_iff.2 rfl, attachArgs_proven⟩
end PyLean.TextLibs.Pdb.Out
