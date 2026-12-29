import PyLean.TextLibs.Pdb.Target

/-! Lib/pdb.py: _PdbServer (:2922-3277), the Pdb whose commands come from a client -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def sv (n : String) : M V := getA (cs n) "_PdbServer"
/-- `__init__` (:2923-2943); kw are the other keyword arguments. -/
def serverInit (sockfile : V) (signal : V := .none) (owns : V := .bool true) (colorize : V := .bool false) (kw : Names := []) : M V := do
  puts [(cs "self._owns_sockfile", owns), (cs "self._interact_state", .none), (cs "self._sockfile", sockfile), (cs "self._command_name_cache", .nil), (cs "self._write_failed", .bool false)]
  let _ ← if signal.truth = true then call "self._start_signal_listener" [signal] else pure .none
  let _ ← call "super().__init__" [] ((cs "colorize", .bool false) :: kw)
  set "self.colorize" colorize
  return .none

/-- With what a parameter is when its argument is left out -/
def serverInitA (sockfile : V) (signal owns colorize : Option V) (kw : Names) : M V := serverInit sockfile (dflt signal .none) (dflt owns (.bool true)) (dflt colorize (.bool false)) kw

/-! ### protocol_version (:2946-2956) -/
/-- The digits of `format(n, 'X')`, as numbers -/
def hexOf (n : Nat) : List Nat := if h : n < 16 then [n] else hexOf (n / 16) ++ [n % 16]
termination_by n
/-- `:02X` -/
def hex2 (n : Nat) : List Nat := List.replicate (2 - (hexOf n).length) 0 ++ hexOf n
/-- `int(s, 16)` -/
def ofHex (l : List Nat) : Nat := l.foldl (fun a d => a * 16 + d) 0
def protocolVersion (major minor : Nat) : Nat := ofHex (hex2 major ++ hex2 minor ++ hex2 0 ++ [15, 0])

/-! ### Messages -/
def isStr : V → Bool | .str _ => true | _ => false
def strOf (l : Names) (n : String) : Bool := match l.lookup (cs n) with | some v => isStr v | none => false
def strsOf (l : Names) (n : String) : Bool := match l.lookup (cs n) with | some v => (match v.members with | some m => m.all isStr | none => false) | none => false
/-- `_ensure_valid_message` (:2958-2996); l is the dict msg. -/
def ensureValid (l : Names) : M V := do
  if (strOf l "message" && strOf l "type") = true then return .none
  else if strOf l "help" = true then return .none
  else if (strOf l "prompt" && strOf l "state") = true then return .none
  else if strsOf l "completions" = true then return .none
  else if strsOf l "command_list" = true then return .none
  else raise (builtinX "AssertionError" [] (cs "PDB message doesn't follow the schema! " ++ (← text (← call "format" [dictV l]))))
/-- A bytes object -/
def bytesV (t : T) : V := V.list [.meth (cs "bytes"), .str t]
/-- `_send` (:3031-3044) -/
def sendP (l : Names) : M V := do
  let _ ← call "self._ensure_valid_message" [dictV l]
  let p ← text (← call "json.dumps" [dictV l])
  tryX (do
    let _ ← call "write" [← sv "self._sockfile", bytesV (p ++ [10])]
    let _ ← call "flush" [← sv "self._sockfile"]
    return .none) ["OSError", "ValueError"] fun _ => do
      set "self._write_failed" (.bool true)
      return .none
/-- `message` (:3046-3048) and `error` (:3050-3052) -/
def serverMessage (msg : V) (tail : T := [10]) : M V := do
  let _ ← call "self._send" [] [(cs "message", .str ((← text (← call "str" [msg])) ++ tail)), (cs "type", st "info")]
  return .none
def serverMessageA (msg : V) (tail : Option T) : M V := serverMessage msg (dflt tail [10])
def serverError (msg : V) : M V := do
  let _ ← call "self._send" [] [(cs "message", .str (← text (← call "str" [msg]))), (cs "type", st "error")]
  return .none

/-! ### Input -/
/-- The list of the commands, when it is not known to the client (:3057-3059) -/
def sendNames : M V := do
  if (← sv "self._command_name_cache").truth = false then
    set "self._command_name_cache" (← call "self.completenames" [.str [], .str [], .int 0, .int 0])
    call "self._send" [] [(cs "command_list", ← sv "self._command_name_cache")]
  else return .none
/-- `_get_input` (:3054-3061) -/
def getInput (prompt state : V) : M V := do
  let _ ← if state = st "pdb" then sendNames else pure .none
  let _ ← call "self._send" [] [(cs "prompt", prompt), (cs "state", state)]
  call "self._read_reply"
def eofX : X := builtinX "EOFError" []
def intX : X := ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
/-- The patterns of the match statement (:3078-3104): a dict that has a text at n; one that has a dict at 'complete' with two texts and two ints, a bool too -/
def strAt (v : V) (n : String) : Option T := match ((namesOf v).getD []).lookup (cs n) with | some (.str t) => some t | _ => none
def isInt : V → Bool | .int _ | .bool _ => true | _ => false
def intAt (v : V) (n : String) : Option V := match ((namesOf v).getD []).lookup (cs n) with | some b => if isInt b = true then some b else none | none => none
def completeAsk (v : V) : Option (T × T × V × V) := match ((namesOf v).getD []).lookup (cs "complete") with
  | none => none
  | some c => match strAt c "text", strAt c "line", intAt c "begidx", intAt c "endidx" with | some t, some l, some b, some e => some (t, l, b, e) | _, _, _, _ => none
def signalled (t : T) : M (Unit ⊕ V) :=
  if t = cs "INT" then raise intX else
  if t = cs "EOF" then raise eofX else do
    let _ ← call "self.error" [.str (cs "Received unrecognized signal: " ++ t)]
    raise eofX
def completed (x : T × T × V × V) : M (Unit ⊕ V) := do
  let _ ← call "self._send" [] [(cs "completions", ← call "self._complete_any" [.str x.1, .str x.2.1, x.2.2.1, x.2.2.2])]
  return .inl ()
def ignored (msg : V) : M (Unit ⊕ V) := do
  let _ ← call "self.error" [.str (cs "Ignoring invalid message from client: " ++ (← text (← call "format" [msg])))]
  return .inl ()
def answerTo (msg v : V) : M (Unit ⊕ V) := match strAt v "reply" with
  | some t => return .inr (.str t)
  | none => match strAt v "signal" with
    | some t => signalled t
    | none => match completeAsk v with
      | some x => completed x
      | none => ignored msg
def notJson (msg : V) : M V := do
  let _ ← call "self.error" [.str (cs "Disconnecting: client sent invalid JSON " ++ (← text (← call "repr" [msg])))]
  raise eofX
/-- One turn of `_read_reply` (:3063-3107) -/
def replyTurn (_ : Unit) : M (Unit ⊕ V) := do
  if (← sv "self._write_failed").truth = true then raise eofX else
  let msg ← call "readline" [← sv "self._sockfile"]
  if msg.truth = false then raise eofX else
  let v ← tryX (call "json.loads" [msg]) ["JSONDecodeError"] fun _ => notJson msg
  answerTo msg v
def readReply (n : Nat) (w : World) (s : S) : Option (R V) := (iter replyTurn n () w s).map (·.2)
/-- The method that completes the arguments of a command, else completedefault (:3118-3122) -/
def completeWith (name : T) (args : List V) : M V := do
  if (← attr (cs "self.complete_" ++ name)).isSome = true then callT (cs "self.complete_" ++ name) args else call "self.completedefault" args
/-- `_complete_any` (:3109-3122) -/
def completeAny (t line b e : V) : M V := do
  if (← sv "self._interact_state").truth = true then call "self.completedefault" [t, line, b, e] else
  if b = .int 0 ∨ b = .bool false then call "self.completenames" [t, line, b, e] else
  let (c, _, _) ← triple (← call "self.parseline" [line])
  if c.truth = true then completeWith (← text c) [t, line, b, e] else call "self.completedefault" [t, line, b, e]

/-! ### cmdloop (:3124-3158) -/
def interactTurn (stop : V) : M (V ⊕ V) := do
  let r ← tryX (do return some (← call "self._get_input" [] [(cs "prompt", st ">>> "), (cs "state", st "interact")])) ["KeyboardInterrupt", "EOFError"] fun e => do
    if e.is "KeyboardInterrupt" = true then
      let _ ← call "self.message" [st "\nKeyboardInterrupt"]
      return none
    else
      let _ ← call "self.message" [st "\n*exit from pdb interact command*"]
      set "self._interact_state" .none
      return none
  match r with
  | some r => let _ ← call "self._run_in_python_repl" [r]; return .inl stop
  | none => return .inl stop
def fillQueue : M V := do
  if (← sv "self.cmdqueue").truth = false then
    let r ← tryX (do
      let state := if (← sv "self.commands_defining").truth = true then st "commands" else st "pdb"
      call "self._get_input" [] [(cs "prompt", ← sv "self.prompt"), (cs "state", state)]) ["EOFError"] fun _ => return st "EOF"
    set "self.cmdqueue" (V.list ((← listM (← sv "self.cmdqueue")) ++ [r]))
    return .none
  else return .none
def popQueue : M V := do
  match ← listM (← sv "self.cmdqueue") with
  | [] => raise popped
  | l :: r => set "self.cmdqueue" (V.list r); return l
/-- One turn; stop is what the last command gave. -/
def serverTurn (stop : V) : M (V ⊕ V) := do
  if stop.truth = true then return .inr .none else
  if (← sv "self._interact_state") ≠ .none then interactTurn stop else
  let _ ← fillQueue
  let line ← call "self.precmd" [← popQueue]
  return .inl (← call "self.postcmd" [← call "self.onecmd" [line], line])
def introP (intro : V) : M V := do
  let _ ← call "self.preloop"
  let _ ← if intro ≠ .none then set "self.intro" intro else pure ()
  let i ← sv "self.intro"
  if i.truth = true then call "self.message" [← call "str" [i]] else return .none
def serverLoop (n : Nat) (intro : V := .none) (w : World) (s : S) : Option (R V) :=
  ThenO (introP intro w s) fun _ s => (iter serverTurn n .none w s).map fun q => Then q.2 fun _ s => Then (w.call ⟨cs "self.postloop", [], []⟩ s) fun _ s => (.ok .none, s)

def serverLoopA (n : Nat) (intro : Option V) : World → S → Option (R V) := serverLoop n (dflt intro .none)

/-! ### The other methods -/
/-- `detach` (:3174-3184) -/
def detachP : M V := do
  set "self.quitting" (.bool false)
  if (← sv "self._owns_sockfile").truth = true then
    set "Pdb._last_pdb_instance" .none
    tryX (do let _ ← call "close" [← sv "self._sockfile"]; return .none) ["OSError"] fun _ => return .none
  else return .none
/-- `postloop` (:3160-3163) -/
def serverPostloop : M V := do
  let _ ← call "super().postloop"
  if (← sv "self.quitting").truth = true then
    let _ ← call "self.detach"
    return .none
  else return .none
/-- `_maybe_use_pyrepl_as_stdin` (:3165-3172), body stands in the with statement. -/
def serverStdin (body : M V) : M V := body
/-- `do_debug`, `do_alias`, `do_unalias` (:3186-3200); name is the method. -/
def clearing (name : String) (arg : V) : M V := do
  set "self._command_name_cache" .nil
  call ("super()." ++ name) [arg]
/-- `do_help` (:3202-3204) -/
def serverHelp (arg : V) : M V := do let _ ← call "self._send" [] [(cs "help", arg)]; return .none
/-- `_interact_displayhook` (:3208-3212) -/
def interactHook (obj : V) : M V := do
  if obj ≠ .none then
    let _ ← call "self.message" [← call "repr" [obj]]
    set "builtins._" obj
    return .none
  else return .none
def stateItem (n : String) : M V := do item1 (← namesM (← sv "self._interact_state")) (cs n)
def replBlock (lines : T) : M V := do
  set "sys.displayhook" (.meth (cs "_interact_displayhook"))
  let code ← call "compiler" [← stateItem "compiler", .str (lines ++ [10])]
  if code = .none then raise (builtinX "SyntaxError" [] (cs "Incomplete command")) else
  let _ ← call "exec" [code, ← stateItem "ns"]
  return .none
/-- `_run_in_python_repl` (:3214-3227) -/
def runInRepl (lines : T) : M V := do
  if (← sv "self._interact_state").truth = false then raise (builtinX "AssertionError" []) else
  let save ← getS "sys.displayhook"
  finally_ (tryX (replBlock lines) ["BaseException"] fun e => do let _ ← errorExc e; return .none) (puts [(cs "sys.displayhook", save)])
/-- `do_interact` (:3229-3236); its argument is not looked at. -/
def serverInteract (_arg : V) : M V := do
  let _ ← call "self.message" [st "*pdb interact start*"]
  let c ← call "codeop.CommandCompiler"
  let g ← namesM (← ofFrame "f_globals")
  let l ← namesM (← ofFrame "f_locals")
  set "self._interact_state" (dictV [(cs "compiler", c), (cs "ns", dictV (merged g l))])
  return .none
/-- `_create_recursive_debugger` (:3238-3244) -/
def newServer : M V := do
  let f ← sv "self._sockfile"
  call "_PdbServer" [f] [(cs "owns_sockfile", .bool false), (cs "colorize", ← sv "self.colorize")]
/-- `_prompt_for_confirmation` (:3246-3251) -/
def confirmP (prompt default : V) : M V := tryX (call "self._get_input" [] [(cs "prompt", prompt), (cs "state", st "confirm")]) ["EOFError", "KeyboardInterrupt"] fun _ => return default
/-- `do_run` (:3253-3254) -/
def serverRun (_arg : V) : M V := do let _ ← call "self.error" [st "remote PDB cannot restart the program"]; return .none
/-- `_error_exc` (:3258-3266) -/
def serverExc : M V := do
  if (← sv "self._interact_state").truth = true then
    if (← call "isinstance SystemExit" [← call "sys.exception"]).truth = true then
      set "self._interact_state" .none
      let r ← call "super()._error_exc"
      let _ ← call "self.message" [st "*exit from pdb interact command*"]
      return r
    else call "super()._error_exc"
  else call "super()._error_exc"
/-- `default` (:3268-3277) -/
def serverDefault (line : T) : M V :=
  let candidate := (if line.take 1 = [33] then line.drop 1 else line) ++ [10]
  tryX (do
    if (← call "codeop.compile_command" [.str candidate, st "<stdin>", st "single"]) = .none then raise (builtinX "SyntaxError" [] (cs "Incomplete command")) else
    call "super().default" [.str candidate]) ["BaseException"] fun e => do let _ ← errorExc e; return .none

/-! ### _start_signal_listener (:2999-3029) -/
def startListener (address : V) : M V := do
  let _ ← call "threading.Event"
  let sock ← call "socket.create_connection" [address] [(cs "timeout", .int 5)]
  let thread ← call "threading.Thread" [] [(cs "target", .meth (cs "listener")), (cs "args", V.list [sock]), (cs "daemon", .bool true)]
  let _ ← call "atexit.register" [.meth (cs "stop_thread")]
  let _ ← call "start" [thread]
  return .none
/-- One turn of the loop of `listener` (:3007-3014); e is shut_down. -/
def listenTurn (e sock : V) (_ : Unit) : M (Unit ⊕ V) := do
  if (← call "is_set" [e]).truth = true then return .inr .none else
  let d ← tryX (do return some (← call "recv" [sock, .int 1024])) ["TimeoutError"] fun _ => return none
  match d with
  | none => return .inl ()
  | some d => if d = bytesV [] then return .inr .none else
    let _ ← call "signal.raise_signal" [.int 2]
    return .inl ()
/-- `listener` (:3001-3014); the socket is closed behind it, whatever happened. 0.25 is written as a name. -/
def listenStart (sock : V) : M V := do
  let _ ← call "settimeout" [sock, .meth (cs "0.25")]
  call "shutdown" [sock, .int 1]
def listener (n : Nat) (e sock : V) (w : World) (s : S) : Option (R V) :=
  (ThenO (listenStart sock w s) fun _ s => (iter (listenTurn e sock) n () w s).map (·.2)).map fun r => Then (w.call ⟨cs "close", [sock], []⟩ r.2) fun _ s => (r.1, s)
/-- `stop_thread` (:3016-3018) -/
def stopThread (e thread : V) : M V := do
  let _ ← call "set" [e]
  let _ ← call "join" [thread]
  return .none
end PyLean.TextLibs.Pdb.Out
