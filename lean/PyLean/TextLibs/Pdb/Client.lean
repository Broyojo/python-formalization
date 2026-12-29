import PyLean.TextLibs.Pdb.Server

/-! Lib/pdb.py: _PdbClient (:3280-3602), the terminal of a Pdb in another process, and _connect and attach (:3605-3694), which make the two ends -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def cl (n : String) : M V := getA (cs n) "_PdbClient"

/-! ### Sets of texts, bytes, and what a value of JSON is asked for -/
/-- A text put into a list that ascends, each text once -/
def ins (t : T) : List T → List T
  | [] => [t]
  | a :: l => if t = a then a :: l else if t < a then t :: a :: l else a :: ins t l
/-- `set(l)`: a set is known by its members, which stand here in ascending order. -/
def setV (l : List T) : V := V.list (.meth (cs "set") :: (l.foldr ins []).map .str)
def emptySet : V := V.list [.meth (cs "set")]
/-- The members of a set of texts -/
def setM (v : V) : M (List V) := match v with | .cons (.meth n) r => if n = cs "set" then listM r else raise badShape | _ => raise badShape
def bytesOf (v : V) : Option T := match v with | .cons (.meth n) (.cons (.str t) .nil) => if n = cs "bytes" then some t else none | _ => none
def bytesM (v : V) : M T := match bytesOf v with | some t => pure t | none => raise badShape
def typeX (t : T) : X := builtinX "TypeError" [] t
/-- The name of the type of a value of JSON -/
def typeName : V → T | .none => cs "NoneType" | .bool _ => cs "bool" | .int _ => cs "int" | .str _ => cs "str" | .dict _ => cs "dict" | _ => cs "list"
/-- `iter(v)`, for a value of JSON: the characters of a text, the members of a list, the names of a dict -/
def iterated (v : V) : M (List V) := match v with
  | .none | .bool _ | .int _ => raise (typeX (cs "'" ++ typeName v ++ cs "' object is not iterable"))
  | .str t => pure (t.map fun c => .str [c])
  | .dict _ => do return (← namesM v).map fun x => .str x.1
  | v => listM v
def fieldOf (v : V) (n : String) : Option V := ((namesOf v).getD []).lookup (cs n)

/-! ### The object and what it sends -/
/-- `__init__` (:3281-3295) -/
def clientInit (pid sock interrupt : V) : M V := do
  puts [(cs "self.pid", pid), (cs "self.read_buf", bytesV []), (cs "self.signal_read", .none), (cs "self.signal_write", .none), (cs "self.sigint_received", .bool false), (cs "self.raise_on_sigint", .bool false),
    (cs "self.server_socket", sock), (cs "self.interrupt_sock", interrupt)]
  let p ← call "Pdb"
  puts [(cs "self.pdb_instance", p), (cs "self.pdb_commands", emptySet), (cs "self.completion_matches", .nil), (cs "self.state", st "dumb"), (cs "self.write_failed", .bool false), (cs "self.multiline_block", .bool false)]
  return .none
/-- `_ensure_valid_message` (:3297-3325); l is the dict msg. -/
def clientValid (l : Names) : M V := do
  if (strAt (dictV l) "reply").isSome = true then return .none
  else if fieldOf (dictV l) "signal" = some (st "EOF") then return .none
  else if fieldOf (dictV l) "signal" = some (st "INT") then return .none
  else if (completeAsk (dictV l)).isSome = true then return .none
  else raise (builtinX "AssertionError" [] (cs "PDB message doesn't follow the schema! " ++ (← text (← call "format" [dictV l]))))
/-- `_send` (:3327-3338) -/
def clientSend (l : Names) : M V := do
  let _ ← call "self._ensure_valid_message" [dictV l]
  let p ← text (← call "json.dumps" [dictV l])
  tryX (do
    let _ ← call "sendall" [← cl "self.server_socket", bytesV (p ++ [10])]
    return .none) ["OSError"] fun _ => do
      set "self.write_failed" (.bool true)
      return .none
/-- `send_interrupt` (:3507-3518) -/
def sendInterrupt : M V := do
  let sock ← cl "self.interrupt_sock"
  if sock ≠ .none then
    let _ ← call "sendall" [sock, bytesV [2]]
    return .none
  else
    let _ ← call "os.kill" [← cl "self.pid", .int 2]
    return .none

/-! ### _readline (:3340-3369) -/
/-- A SIGINT that has come is a KeyboardInterrupt now. -/
def interrupted {α : Type} : M α := do
  set "self.sigint_received" (.bool false)
  raise intX
def readlineStart : M V := do
  if (← cl "self.sigint_received").truth = true then interrupted else
  let sel ← call "selectors.DefaultSelector"
  let _ ← call "register" [sel, ← cl "self.signal_read", .int 1]
  let _ ← call "register" [sel, ← cl "self.server_socket", .int 1]
  return sel
def fromServer (sock : V) : M (Option V) := do
  let data ← bytesM (← call "recv" [sock, .int 16384])
  let buf := (← bytesM (← cl "self.read_buf")) ++ data
  set "self.read_buf" (bytesV buf)
  if data = [] ∧ 10 ∉ buf then
    set "self.read_buf" (bytesV [])
    return some (bytesV [])
  else return none
/-- One key of select: some is the answer of _readline. An attribute that is read twice with no call between is read once here. -/
def keyRead (key : V) : M (Option V) := do
  let a ← cl "self.signal_read"
  if key = a then
    let _ ← call "recv" [a, .int 1024]
    if (← cl "self.sigint_received").truth = true then interrupted else return none
  else
    let b ← cl "self.server_socket"
    if key = b then fromServer b else return none
def eachKey : List V → M (Option V)
  | [] => return none
  | k :: l => do
    let (key, _) ← pair k
    match ← keyRead key with
    | some v => return some v
    | none => eachKey l
def bufTurn (sel : V) (_ : Unit) : M (Unit ⊕ V) := do
  let buf ← bytesM (← cl "self.read_buf")
  if 10 ∈ buf then
    set "self.read_buf" (bytesV ((buf.dropWhile (· != 10)).drop 1))
    return .inr (bytesV (buf.takeWhile (· != 10) ++ [10]))
  else match ← eachKey (← listM (← call "select" [sel])) with
    | some v => return .inr v
    | none => return .inl ()
def clientReadline (n : Nat) (w : World) (s : S) : Option (R V) := ThenO (readlineStart w s) fun sel s => (iter (bufTurn sel) n () w s).map (·.2)

/-! ### The lines of the user -/
/-- `read_input` (:3371-3374) -/
def readInput (prompt block : V) : M V := do
  set "self.multiline_block" block
  withM "_sigint_raises_keyboard_interrupt" [] (call "input" [prompt])
/-- The first line (:3377-3392): the whole answer, or a prefix and what is Python -/
def readFirst (prompt : T) : M (V ⊕ (T × T)) := do
  let v ← call "self.read_input" [.str prompt] [(cs "multiline_block", .bool false)]
  let state ← cl "self.state"
  if state = st "dumb" then return .inl v else
  let reply ← text v
  if state = st "pdb" then
    let (cmd, _, _) ← triple (← call "parseline" [← cl "self.pdb_instance", v])
    if cmd ∈ (← setM (← cl "self.pdb_commands")) ∨ Bd.strip reply = [] then return .inl v
    else if reply.take 1 = [33] then return .inr ([33], lstrip (reply.drop 1))
    else return .inr ([], reply)
  else return .inr ([], reply)
def compiled (src : T) : M V := call "codeop.compile_command" [.str src, st "<stdin>", st "single"]
/-- One turn of :3401-3402 -/
def moreTurn (more reply : T) : M (T ⊕ V) := do
  if (← compiled reply) = .none then return .inl (reply ++ [10] ++ (← text (← call "self.read_input" [.str more] [(cs "multiline_block", .bool true)])))
  else return .inr .none
def readRest (n : Nat) (prompt pre reply : T) (w : World) (s : S) : Option (R V) :=
  ThenO (compiled (reply ++ [10]) w s) fun c s => if c ≠ .none then some (.ok (.str (pre ++ reply)), s) else
  (iter (moreTurn (cs "..." ++ List.replicate (prompt.length - 3) 32)) n reply w s).map fun q => Then q.2 fun _ s => (.ok (.str (pre ++ q.1)), s)
/-- `read_command` (:3376-3404) -/
def readCommand (n : Nat) (prompt : T) (w : World) (s : S) : Option (R V) :=
  ThenO (readFirst prompt w s) fun a s => match a with
    | .inl v => some (.ok v, s)
    | .inr x => readRest n prompt x.1 x.2 w s
/-- The class of an exception that is told (:3549-3552) -/
def tellIt (e : X) : M V := do
  match (← textsM (← call "traceback.format_exception_only" [excObj e])).getLast? with
  | none => raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))
  | some t => call "print" [st "***", .str (Bd.strip t)] [(cs "flush", .bool true)]
/-- One turn of `prompt_for_reply` (:3541-3555) -/
def promptTurn (prompt : V) (_ : Unit) : M (Unit ⊕ V) := do
  let kw ← tryX (do return some [(cs "reply", ← call "self.read_command" [prompt])]) ["EOFError", "KeyboardInterrupt", "Exception"] fun e =>
    if e.is "EOFError" = true then return some [(cs "signal", st "EOF")] else
    if e.is "KeyboardInterrupt" = true then return some [(cs "signal", st "INT")] else do
      let _ ← tellIt e
      return none
  match kw with
  | some kw => let _ ← call "self._send" [] kw; return .inr .none
  | none => return .inl ()
def promptForReply (n : Nat) (prompt : V) (w : World) (s : S) : Option (R V) := (iter (promptTurn prompt) n () w s).map (·.2)

/-! ### The context managers; body stands in the with statement. -/
/-- `readline_completion` (:3406-3425) -/
def readlineCompletion (completer : V) (body : M V) : M V := do
  if (← tryX (do let _ ← call "import readline"; return true) ["ImportError"] fun _ => return false) = false then body else
  let old ← call "readline.get_completer"
  finally_ (do
    let _ ← call "readline.set_completer" [completer]
    let b ← call "readline.backend"
    let _ ← call "readline.parse_and_bind" [if b = st "editline" then st "bind ^I rl_complete" else st "tab: complete"]
    body) (do let _ ← call "readline.set_completer" [old]; return ())
/-- `handler` (:3434-3440); its arguments are not looked at. -/
def onSigint (_signum _frame : V) : M V := do
  set "self.sigint_received" (.bool true)
  if (← cl "self.raise_on_sigint").truth = true then
    puts [(cs "self.raise_on_sigint", .bool false), (cs "self.sigint_received", .bool false)]
    raise intX
  else return .none
/-- `with closing(x): m` -/
def closingM (x : V) (m : M V) : M V := finally_ m (do let _ ← call "close" [x]; return ())
/-- `old = sentinel; try: old = get; body finally: back`, where back is told whether there is an old -/
def swapped (get body : M V) (back : Option V → M Unit) : M V := fun w s => match get w s with
  | (.error e, s) => Then (back none w s) fun _ s => (.error e, s)
  | (.ok a, s) => finally_ body (back (some a)) w s
/-- `_sigint_handler` (:3427-3468) -/
def sigintHandler (body : M V) : M V := do
  let (a, b) ← pair (← call "socket.socketpair")
  puts [(cs "self.signal_read", a), (cs "self.signal_write", b)]
  closingM a (closingM b (do
    let _ ← call "setblocking" [← cl "self.signal_read", .bool false]
    let _ ← call "setblocking" [← cl "self.signal_write", .bool false]
    swapped (call "signal.signal" [.int 2, .meth (cs "handler")])
      (swapped (do call "signal.set_wakeup_fd" [← call "fileno" [← cl "self.signal_write"]] [(cs "warn_on_full_buffer", .bool false)]) body fun old => do
        match old with | some fd => let _ ← call "signal.set_wakeup_fd" [fd]; return () | none => return ())
      fun old => do
        puts [(cs "self.signal_read", .none), (cs "self.signal_write", .none)]
        match old with | some h => let _ ← call "signal.signal" [.int 2, h]; return () | none => return ()))
/-- `_sigint_raises_keyboard_interrupt` (:3470-3481) -/
def sigintRaises (body : M V) : M V := do
  if (← cl "self.sigint_received").truth = true then interrupted else
  finally_ (do set "self.raise_on_sigint" (.bool true); body) (puts [(cs "self.raise_on_sigint", .bool false)])

/-! ### cmdloop (:3483-3505) -/
def payloadTurn (b : V) : M (Unit ⊕ V) := do
  match ← tryX (do return some (← call "json.loads" [b])) ["JSONDecodeError"] fun _ => return none with
  | none =>
    let _ ← call "print" [.str (cs "*** Invalid JSON from remote: " ++ (← text (← call "repr" [b])))] [(cs "flush", .bool true)]
    return .inl ()
  | some p =>
    let _ ← call "self.process_payload" [p]
    return .inl ()
def clientTurn (_ : Unit) : M (Unit ⊕ V) := do
  if (← cl "self.write_failed").truth = true then return .inr .none else
  match ← tryX (do return some (← call "self._readline")) ["KeyboardInterrupt"] fun _ => return none with
  | none => let _ ← call "self.send_interrupt"; return .inl ()
  | some b => if b.truth = false then return .inr .none else payloadTurn b
/-- `with name(args):` over a loop -/
def withO {α : Type} (name : String) (args : List V) (m : World → S → Option (R α)) (w : World) (s : S) : Option (R α) :=
  ThenO (w.call ⟨cs "enter " ++ cs name, args, []⟩ s) fun _ s => (m w s).map (leaving name w)
def clientLoop (n : Nat) : World → S → Option (R V) :=
  withO "_sigint_handler" [] (withO "readline_completion" [.meth (cs "complete")] fun w s => (iter clientTurn n () w s).map (·.2))

/-! ### process_payload (:3520-3539) -/
def otherPayload (p : V) : M V := match strAt p "message", strAt p "type" with
  | some m, some t => do
    let _ ← if t = cs "error" then call "print" [st "***", .str m] [(cs "flush", .bool true)] else call "print" [.str m] [(cs "end", .str []), (cs "flush", .bool true)]
    return .none
  | _, _ => match strAt p "help" with
    | some a => do let _ ← call "do_help" [← cl "self.pdb_instance", .str a]; return .none
    | none => match strAt p "prompt", strAt p "state" with
      | some q, some t => do
        set "self.state" (.str (if t = cs "pdb" ∨ t = cs "interact" then t else cs "dumb"))
        let _ ← call "self.prompt_for_reply" [.str q]
        return .none
      | _, _ => do raise (builtinX "RuntimeError" [] (cs "Unrecognized payload " ++ (← text (← call "format" [p]))))
def processPayload (p : V) : M V := match fieldOf p "command_list" with
  | some c => do
    match (← iterated c).mapM (fun | .str t => some t | _ => none) with
    | some l => set "self.pdb_commands" (setV l); return .none
    | none => otherPayload p
  | none => otherPayload p

/-! ### complete (:3557-3602) -/
/-- `v['completions']`, for a value of JSON for which `'completions' in v` is asked first: none when it is not in it -/
def completionsOf (v : V) : M (Option V) := match v with
  | .none | .bool _ | .int _ => raise (typeX (cs "argument of type '" ++ typeName v ++ cs "' is not a container or iterable"))
  | .str t => if cs "completions" <:+: t then raise (typeX (cs "string indices must be integers, not 'str'")) else return none
  | .dict _ => do return (← namesM v).lookup (cs "completions")
  | v => do if st "completions" ∈ (← listM v) then raise (typeX (cs "list indices must be integers or slices, not str")) else return none
/-- `v[i]`, for a value of JSON -/
def subscript (v : V) (i : Int) : M V := match v with
  | .none | .bool _ | .int _ => raise (typeX (cs "'" ++ typeName v ++ cs "' object is not subscriptable"))
  | .dict _ => raise (builtinX "KeyError" ["LookupError"] (cs (toString i)))
  | .str t => match item (t.map fun c => .str [c]) i with | some c => return c | none => raise (builtinX "IndexError" ["LookupError"] (cs "string index out of range"))
  | v => do match item (← listM v) i with | some c => return c | none => raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))
/-- What the line is asked with, and what is kept of the answer; true when the answer of the whole is None -/
def askMatches (t : V) : M Bool := do
  set "self.completion_matches" .nil
  let state ← cl "self.state"
  if ¬(state = st "pdb" ∨ state = st "interact") then return true else
  let orig ← text (← call "readline.get_line_buffer")
  let line := (if (← cl "self.multiline_block").truth = true then cs "! " else []) ++ lstrip orig
  let offset : Int := orig.length - line.length
  let b ← number (← call "readline.get_begidx")
  let e ← number (← call "readline.get_endidx")
  let _ ← call "self._send" [] [(cs "complete", dictV [(cs "text", t), (cs "line", .str line), (cs "begidx", .int (b - offset)), (cs "endidx", .int (e - offset))])]
  if (← cl "self.write_failed").truth = true then return true else
  let p ← call "self._readline"
  if p.truth = false then return true else
  let v ← call "json.loads" [p]
  match ← completionsOf v with
  | none => raise (builtinX "RuntimeError" [] (cs "Failed to get valid completions. Got: " ++ (← text (← call "format" [v]))))
  | some c => set "self.completion_matches" c; return false
def pickMatch (state : Int) : M V := do
  tryX (do subscript (← cl "self.completion_matches") state) ["IndexError"] fun _ => return .none
def clientComplete (t : V) (state : Int) : M V := do
  let _ ← call "import readline"
  if state = 0 then
    if (← askMatches t) = true then return .none else pickMatch state
  else pickMatch state

/-! ### _connect (:3605-3644) -/
def hexChar (d : Nat) : Nat := if d < 10 then 48 + d else 55 + d
/-- `:08X` -/
def hex8 (i : Int) : T := (if i < 0 then [45] else []) ++ ((List.replicate ((if i < 0 then 7 else 8) - (hexOf i.natAbs).length) 0 ++ hexOf i.natAbs).map hexChar)
def attachedText : T := cs "Another PDB instance is already attached."
def versionText (target own : T) : T := cs "The target process is running a Python version that is incompatible with this PDB module.\nTarget process pdb protocol version: 0x" ++ target ++ cs "\nLocal pdb module's protocol version: 0x" ++ own
def connect (host port frame : V) (commands : T) (version : Int) (thread colorize : V) : M V := do
  let conn ← call "socket.create_connection" [V.list [host, port]]
  let f ← closingM conn (call "makefile" [conn, st "rwb"])
  let p ← call "_PdbServer" [f] [(cs "signal_server", if thread.truth = true then V.list [host, port] else .none), (cs "colorize", colorize)]
  let _ ← call "weakref.finalize" [p, V.list [.meth (cs "close"), f]]
  if (← getA (cs "Pdb._last_pdb_instance")) ≠ .none then
    let _ ← call "error" [p, .str attachedText]
    return .none
  else if version ≠ (← number (← call "protocol_version" [p])) then
    let target ← number (← call "protocol_version" [p])
    let _ ← call "error" [p, .str (versionText (hex8 target) (hex8 version))]
    return .none
  else
    let _ ← call "set_trace" [p] [(cs "frame", frame), (cs "commands", V.list ((StrSearch.strSplitlines commands false).map .str))]
    return .none

/-! ### attach (:3647-3694) -/
def boolText (b : Bool) : T := if b = true then cs "True" else cs "False"
def boolM (v : V) : M Bool := match v with | .bool b => pure b | _ => raise badShape
def natM (v : V) : M Nat := match v with | .int (.ofNat n) => pure n | _ => raise badShape
/-- The script that the other process runs; the indentation is taken off by textwrap.dedent. -/
def scriptOf (port : Int) (commands : T) (version : Int) (thread colorize : Bool) : T :=
  cs "\nimport pdb, sys\npdb._connect(\n    host=\"localhost\",\n    port=" ++ Bd.num port ++ cs ",\n    frame=sys._getframe(1),\n    commands=" ++ commands ++ cs ",\n    version=" ++ Bd.num version ++
  cs ",\n    signal_raising_thread=" ++ boolText thread ++ cs ",\n    colorize=" ++ boolText colorize ++ cs ",\n)\n"
/-- The exit of a file in the ExitStack: told of an exception, it may take it away by an answer that is true; then attach is over. -/
def leavingF (f : V) (w : World) (r : R V) : R V := Then (w.call ⟨cs "__exit__", [f, excV r.1], []⟩ r.2) fun a s => match r.1 with
  | .ok v => (.ok v, s)
  | .error e => if a.truth = true then (.ok .none, s) else (.error e, s)
/-- The loop of the client, when both ends are there -/
def runClient (pid sock interrupt : V) : M V := do
  let c ← call "_PdbClient" [pid, sock, interrupt]
  let _ ← call "cmdloop" [c]
  return .none
/-- The client of the other process (:3680-3694) -/
def accepted (pid server : V) (thread : Bool) : M V := do
  let (sock, _) ← pair (← call "accept" [server])
  closingM sock (do
    if thread = true then
      let (interrupt, _) ← pair (← call "accept" [server])
      closingM interrupt (do
        let _ ← call "setblocking" [interrupt, .bool false]
        runClient pid sock interrupt)
    else runClient pid sock .none)
/-- What stands between the making of the file and the first client (:3657-3677) -/
def sendScript (pid port f : V) (commands : List T) : M Bool := do
  let thread := decide ((← getS "sys.platform") = st "win32")
  let color ← call "_colorize.can_colorize"
  let port ← number port
  let c ← text (← call "json.dumps" [.str (joined commands)])
  let v ← number (← call "_PdbServer.protocol_version")
  let color ← boolM color
  let _ ← call "write" [f, .str (scriptOf port c v thread color)]
  let _ ← call "close" [f]
  let mode ← natM (← call "os.stat st_mode" [← call "name" [f]])
  let _ ← call "os.chmod" [← call "name" [f], .int (mode ||| 36 : Nat)]
  let _ ← call "sys.remote_exec" [pid, ← call "name" [f]]
  return thread
def attachTo (pid : V) (commands : List T) : M V := do
  let server ← call "socket.create_server" [V.list [st "localhost", .int 0]]
  closingM server (do
    let (_, port) ← pair (← call "getsockname" [server])
    let file ← call "tempfile.NamedTemporaryFile" [st "w"] [(cs "delete_on_close", .bool false)]
    let f ← call "__enter__" [file]
    fun w s => leavingF file w ((do accepted pid server (← sendScript pid port f commands) : M V) w s))
def attachA (pid : V) (commands : Option (List T)) : M V := attachTo pid (dflt commands [])
end PyLean.TextLibs.Pdb.Out
