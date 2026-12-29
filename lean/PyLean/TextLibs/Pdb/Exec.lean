import PyLean.TextLibs.Pdb.Loop

/-! Lib/pdb.py: how a line that is no command is read, compiled and run, the recursive debugger, interact, and set_trace_async -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Loops with a bound for the turns: none is the end of the bound, which Python does not have. -/
def ThenO {α β : Type} (r : R α) (k : α → S → Option (R β)) : Option (R β) := match r with | (.ok a, s) => k a s | (.error e, s) => some (.error e, s)
/-- `while True:` with a variable x; a turn gives its next value, or ends the loop. With the result comes the last x. -/
def iter {σ α : Type} (t : σ → M (σ ⊕ α)) : Nat → σ → World → S → Option (σ × R α)
  | 0, _, _, _ => none
  | n + 1, x, w, s => match t x w s with
    | (.ok (.inl x'), s) => iter t n x' w s
    | (.ok (.inr a), s) => some (x, .ok a, s)
    | (.error e, s) => some (x, .error e, s)
/-- A context manager of the outside around m; its exit is told the class of the exception, or None, and what it raises replaces the result. -/
def excV {α : Type} (r : Except X α) : V := match r with | .error e => .str (e.mro.headD []) | .ok _ => .none
def leaving {α : Type} (name : String) (w : World) (r : R α) : R α := Then (w.call ⟨cs "exit " ++ cs name, [excV r.1], []⟩ r.2) fun _ s => (r.1, s)
def withM {α : Type} (name : String) (args : List V) (m : M α) : M α := do
  let _ ← callT (cs "enter " ++ cs name) args
  fun w s => leaving name w (m w s)

/-! ### Texts and names -/
def isspace (t : T) : Bool := t != [] && t.all UnicodeObj.isSpace
/-- `textwrap.indent` (Lib/textwrap.py:447-469), without a predicate -/
def indented (pre t : T) : T := (StrSearch.strSplitlines t true).flatMap fun l => if isspace l = true then l else pre ++ l
def joined (l : List T) : T := List.intercalate [10] l
/-- A dict whose keys are texts -/
abbrev Names := List (T × V)
def dictV (l : Names) : V := .dict (V.list (l.map fun x => V.list [.str x.1, x.2]))
def namesOf (v : V) : Option Names := match v with
  | .dict l => (l.members.getD []).mapM fun | .cons (.str n) (.cons v .nil) => some (n, v) | _ => none
  | _ => none
def namesM (v : V) : M Names := match namesOf v with | some l => pure l | none => raise badShape
def listM (v : V) : M (List V) := match v.members with | some l => pure l | none => raise badShape
/-- `d[n] = v` -/
def upd (l : Names) (n : T) (v : V) : Names := if n ∈ l.map (·.1) then l.map fun x => if x.1 = n then (n, v) else x else l ++ [(n, v)]
/-- `{**a, **b}` -/
def merged (a b : Names) : Names := b.foldl (fun l x => upd l x.1 x.2) a

/-! ### _enable_multiline_input (:949-978) -/
/-- input_auto_indent (:956-968) -/
def autoIndent : M V := do
  let i ← call "readline.get_current_history_length"
  let last ← call "readline.get_history_item" [i]
  if last.truth = true then
    let t ← text last
    if isspace t = true then return .none else
    let t := (t.reverse.dropWhile fun c => c = 13 ∨ c = 10).reverse
    let n := t.length - (lstrip t).length
    let n := if t.getLast? = some 58 then n + 4 else n
    let _ ← call "readline.insert_text" [.str (List.replicate n 32)]
    return .none
  else return .none
/-- The context manager; body stands in the with statement. -/
def multilineInput (body : M V) : M V := do
  if (← tryX (do let _ ← call "import readline"; return true) ["ImportError"] fun _ => return false) = false then body else
  let old ← getA (cs "self.completenames")
  finally_ (do
      set "self.completenames" (.meth (cs "complete_multiline_names"))
      let _ ← call "readline.set_startup_hook" [.meth (cs "input_auto_indent")]
      body)
    (do let _ ← call "readline.set_startup_hook"; set "self.completenames" old)

/-! ### _exec_in_closure (:980-1062) -/
/-- A constant that is a code object is written as a function that is named. -/
def isCode : V → Bool | .meth _ => true | _ => false
def evalName : T := cs "__pdb_eval__"
def tried (src : T) : T := cs "try:\n" ++ indented (cs "  ") src ++ cs "\n" ++ cs "finally:\n" ++ cs "  __pdb_eval__['write_back'] = locals()"
def closureText (names : List T) (src : T) : T :=
  cs "def __pdb_outer():\n" ++ joined (names.map fun n => cs "  " ++ n ++ cs " = None") ++ cs "\n" ++ cs "  def __pdb_scope():\n" ++ joined (names.map fun n => cs "    nonlocal " ++ n) ++ cs "\n" ++
    indented (cs "    ") src ++ cs "\n" ++ cs "  return __pdb_scope.__code__"
def asResult (src : T) : M T := tryX (do let _ ← call "compile" [.str src, st "<string>", st "eval"]; return cs "__pdb_eval__['result'] = " ++ src) ["SyntaxError"] fun _ => return src
def attempt (m : M V) : M (Option V) := tryX (do return some (← m)) ["Exception"] fun _ => return none
def noKey (n : T) : X := builtinX "KeyError" ["LookupError"] (cs "'" ++ n ++ cs "'")
/-- What stands behind the exec: left is what the code has put into __pdb_eval__, its result and write_back. -/
def writeBack (locals left : V) : M V := do
  let (result, back) ← pair left
  let back ← namesM back
  if evalName ∉ back.map (·.1) then raise (noKey evalName) else
  let _ ← call "update" [locals, dictV (back.filter fun x => x.1 != evalName)]
  if result ≠ .none then
    let _ ← call "self.message" [← call "repr" [result]]
    return .bool true
  else return .bool true
/-- The exec of the text with the closure, and the call of its function, which gives the code; the names that this takes from outside get cells with the values that they have in copy. -/
def inScope (copy : Names) (src : T) (globals locals : V) : M V := do
  match ← attempt (call "exec" [.str (closureText (copy.map (·.1)) (tried src)), .dict .nil, .dict .nil]) with
  | none => return .bool false
  | some _ =>
    let code ← call "__pdb_outer"
    let free ← listM (← call "co_freevars" [code])
    let cells := free.map fun v => V.list [match v with | .str n => (copy.lookup n).getD .none | _ => .none]
    match ← attempt (call "exec" [code, globals, dictV copy] [(cs "closure", V.list cells)]) with
    | none => return .bool false
    | some left => writeBack locals left
def execInClosure (src : T) (globals locals : V) : M V := do
  let code ← call "compile" [.str src, st "<string>", st "exec"]
  let consts ← listM (← call "co_consts" [code])
  if consts.any isCode = false then return .bool false else
  let copy ← namesM (← call "dict" [locals])
  let src ← asResult src
  inScope (upd copy evalName (dictV [(cs "result", .none), (cs "write_back", .dict .nil)])) src globals locals

/-! ### _exec_await (:1064-1076) -/
def awaitText (src : T) : T := cs "async def __pdb_await():\n" ++ indented (cs "    ") src ++ cs "\n" ++ cs "    __pdb_locals.update(locals())"
def execAwait (src : T) (globals locals : V) : M V := do
  let ns ← namesM (← call "|" [globals, locals])
  let _ ← call "exec" [.str (awaitText src), dictV (upd ns (cs "__pdb_locals") locals)]
  set "self.async_awaitable" (← call "__pdb_await")
  return .none

/-! ### _read_code (:1078-1123) -/
def compileC (t : T) : M V := call "codeop.compile_command" [.str t, st "<stdin>", st "single"]
/-- The next line, none when there is no more input (:1090-1107) -/
def nextLine : M (Option T) := do
  if (← getA (cs "self.use_rawinput")).truth = true then
    tryX (do return some (← text (← call "input" [st "...   "]))) ["EOFError", "KeyboardInterrupt"] fun _ => do
      set "self.lastcmd" (.str [])
      let _ ← call "print" [st "\n"]
      return none
  else
    let _ ← call "write" [← getA (cs "self.stdout"), st "...   "]
    let _ ← call "flush" [← getA (cs "self.stdout")]
    let line ← text (← call "readline" [← getA (cs "self.stdin")])
    if line.length = 0 then
      set "self.lastcmd" (.str [])
      let _ ← call "write" [← getA (cs "self.stdout"), st "\n"]
      let _ ← call "flush" [← getA (cs "self.stdout")]
      return none
    else return some (line.reverse.dropWhile fun c => c = 13 ∨ c = 10).reverse
def readTurn (buffer : T) : M (T ⊕ Option V) := do
  let code ← compileC buffer
  if code ≠ .none then return .inr (some code) else
  match ← nextLine with
  | none => return .inr none
  | some line => return .inl (if isspace line = true then buffer ++ cs "\n" else buffer ++ (cs "\n" ++ line))
def awaitOutside : T := cs "'await' outside function"
/-- The except clause (:1112-1121); code is what the name code is bound to then. The text of a SyntaxError is its msg here. -/
def refused (code : V) (buffer : T) (e : X) : M V := do
  if (← getA (cs "self.async_shim_frame")) ≠ .none ∧ e.text = awaitOutside then return V.list [code, .str buffer, .bool true] else raise e
/-- What comes behind the loop, whose result is r, with the buffer of that time: with code, lastcmd is the text (:1111); the with statement is left, and code stays bound when this raises. -/
def readEnd (buffer : T) (r : R (Option V)) (w : World) : R V := match r with
  | (.ok (some code), s) => Else (leaving "_enable_multiline_input" w ((.ok (some code), s.put [(cs "self.lastcmd", .str buffer)]) : R (Option V))) ["SyntaxError"] (fun e s => refused code buffer e w s) fun _ s => (.ok (V.list [code, .str buffer, .bool false]), s)
  | r => Else (leaving "_enable_multiline_input" w r) ["SyntaxError"] (fun e s => refused .none buffer e w s) fun _ s => (.ok (V.list [.none, .none, .bool false]), s)
def ElseO {α β : Type} (r : R α) (c : List String) (g : X → S → R β) (k : α → S → Option (R β)) : Option (R β) := match r with
  | (.ok a, s) => k a s
  | (.error e, s) => some (if c.any e.is = true then g e s else (.error e, s))
def readCode (n : Nat) (line : T) (w : World) (s : S) : Option (R V) :=
  ElseO (compileC (line ++ cs "\n") w s) ["SyntaxError"] (fun e s => refused .none line e w s) fun code s =>
  if code ≠ .none then some (.ok (V.list [code, .str line, .bool false]), s) else
  ElseO (call "enter _enable_multiline_input" [] [] w s) ["SyntaxError"] (fun e s => refused .none line e w s) fun _ s =>
  (iter readTurn n line w s).map fun q => readEnd q.1 q.2 w

/-! ### default (:1125-1151) -/
/-- f_locals or f_globals of the current frame -/
def ofFrame (what : String) : M V := do
  let f ← getA (cs "self.curframe")
  if f = .none then raise (builtinX "AttributeError" [] (cs "'NoneType' object has no attribute '" ++ cs what ++ cs "'")) else call what [f]
def getS (n : String) : M V := fun _ s => (.ok (sysV s n), s)
/-- The inner try statement, but for its finally clause (:1137-1146) -/
def runIn (code buffer aw globals locals : V) : M V := do
  set "sys.stdin" (← getA (cs "self.stdin"))
  set "sys.stdout" (← getA (cs "self.stdout"))
  set "sys.displayhook" (.meth (cs "displayhook"))
  if aw.truth = true then
    let _ ← call "self._exec_await" [buffer, globals, locals]
    return .bool true
  else
    if (← call "self._exec_in_closure" [buffer, globals, locals]).truth = false then
      let _ ← call "exec" [code, globals, locals]
      return .none
    else return .none
def runLine (line : T) (globals locals : V) : M V := do
  let (code, buffer, aw) ← triple (← call "self._read_code" [.str line])
  if buffer = .none then return .none else
  fun w s => finally_ (runIn code buffer aw globals locals) (puts [(cs "sys.stdout", sysV s "sys.stdout"), (cs "sys.stdin", sysV s "sys.stdin"), (cs "sys.displayhook", sysV s "sys.displayhook")]) w s
def pdbDefault (line : T) : M V := do
  let line := if line.take 1 = [33] then Bd.strip (line.drop 1) else line
  let locals ← ofFrame "f_locals"
  let globals ← ofFrame "f_globals"
  tryX (runLine line globals locals) ["BaseException"] fun e => do
    let _ ← errorExc e
    return .none

/-! ### debug and interact -/
/-- `_create_recursive_debugger` (:2167-2168) -/
def newDebugger : M V := do call "Pdb" [← getA (cs "self.completekey"), ← getA (cs "self.stdin"), ← getA (cs "self.stdout")]
/-- `do_debug` (:2170-2192) -/
def doDebug (arg : T) : M V := do
  if arg = [] then
    let _ ← call "self._print_invalid_arg" [.str arg]
    return .none
  else
  let _ ← call "self.stop_trace"
  let globals ← ofFrame "f_globals"
  let locals ← ofFrame "f_locals"
  let p ← call "self._create_recursive_debugger"
  let prompt ← text (← getA (cs "self.prompt"))
  let _ ← call "setattr" [p, st "prompt", .str (cs "(" ++ Bd.strip prompt ++ cs ") ")]
  let _ ← call "self.message" [st "ENTERING RECURSIVE DEBUGGER"]
  let _ ← tryX (do call "sys.call_tracing" [← call "run" [p], V.list [.str arg, globals, locals]]) ["Exception"] errorExc
  let _ ← call "self.message" [st "LEAVING RECURSIVE DEBUGGER"]
  let _ ← call "self.start_trace"
  set "self.lastcmd" (← call "lastcmd" [p])
  return .none
/-- `do_interact` (:2529-2550); arg is not looked at. -/
def doInteract (_arg : V) : M V := do
  let g ← namesM (← ofFrame "f_globals")
  let l ← namesM (← ofFrame "f_locals")
  let ns := dictV (merged g l)
  let console ← call "_PdbInteractiveConsole" [ns] [(cs "message", .meth (cs "message"))]
  if (← getA (cs "self.pyrepl_input")) ≠ .none then
    let _ ← call "import _pyrepl.simple_interact"
    let _ ← call "self.message" [st "*pdb interact start*"]
    let _ ← tryX (call "run_multiline_interactive_console" [console]) ["SystemExit"] fun _ => return .none
    let _ ← call "self.message" [st "*exit from pdb interact command*"]
    return .none
  else
    let _ ← withM "_enable_rlcompleter" [ns] (call "interact" [console] [(cs "banner", st "*pdb interact start*"), (cs "exitmsg", st "*exit from pdb interact command*")])
    return .none

/-! ### set_trace_async (:583-632) -/
def awaited : M (Unit ⊕ Unit) := do
  let _ ← call "await" [← getA (cs "self.async_awaitable")]
  return .inl ()
/-- The body of the try statement (:612-618) -/
def awake (frame : V) : M (Unit ⊕ Unit) := do
  if (← getA (cs "self.breaks")).truth = true then
    let _ ← withM "set_enterframe" [frame] (call "self.set_continue")
    let _ ← call "self.start_trace"
    awaited
  else awaited
/-- One turn of its loop (:605-622) -/
def asyncTurn (frame : V) (_ : Unit) : M (Unit ⊕ Unit) := do
  set "self.async_awaitable" .none
  let _ ← call "self.trace_dispatch" [frame, st "opcode", .none]
  if (← getA (cs "self.async_awaitable")) ≠ .none then
    tryX (awake frame) ["Exception"] fun e => do
        let _ ← errorExc e
        return .inl ()
  else return .inr ()
/-- returnframe is None, stoplineno is -1 and there are no breaks (:627), each looked at only when those before it are so -/
def goesOn : M Bool := do
  if (← getA (cs "self.returnframe")) ≠ .none then return false else
  if (← getA (cs "self.stoplineno")) ≠ .int (-1) then return false else return !(← getA (cs "self.breaks")).truth
/-- Behind the loop (:624-632) -/
def asyncEnd : M V := do
  set "self.async_shim_frame" .none
  if (← goesOn) = true then return .none else
  let _ ← call "self.start_trace"
  return .none
def callerOf (frame : V) : M V := if frame = .none then do call "f_back" [← call "sys._getframe"] else pure frame
def asyncStart (frame commands : V) : M V := do
  let frame ← callerOf frame
  let _ ← call "self.set_trace" [frame] [(cs "commands", commands)]
  set "self.stopframe" frame
  let _ ← call "self.stop_trace"
  let shim ← call "sys._getframe"
  puts [(cs "self.async_shim_frame", shim), (cs "self.async_awaitable", .none)]
  return frame
def setTraceAsync (n : Nat) (frame commands : V := .none) (w : World) (s : S) : Option (R V) :=
  ThenO (getA (cs "self.async_awaitable") "Pdb" w s) fun v s => if v ≠ .none then some (.ok .none, s) else
  ThenO (asyncStart frame commands w s) fun frame s =>
  (iter (asyncTurn frame) n () w s).map fun q => Then q.2 fun _ s => asyncEnd w s
/-- With what a parameter is when its argument is left out (:583) -/
def setTraceAsyncA (n : Nat) (frame commands : Option V) : World → S → Option (R V) := setTraceAsync n (dflt frame .none) (dflt commands .none)
end PyLean.TextLibs.Pdb.Out
