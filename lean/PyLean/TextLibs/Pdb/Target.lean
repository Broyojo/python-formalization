import PyLean.TextLibs.Pdb.Help

/-! Lib/pdb.py: the targets, the functions of the module, and main -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _ScriptTarget (:188-242) -/
def noItem : X := builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")
def scriptInit (target : V) : M V := do
  let _ ← call "self._check" [target]
  set "self._target" (← call "self._safe_realpath" [target])
  if (← getS "sys.flags.safe_path").truth = false then
    let d ← call "os.path.dirname" [← getA (cs "self._target")]
    match ← listM (← getS "sys.path") with
    | [] => raise noItem
    | _ :: r => set "sys.path" (V.list (d :: r)); return .none
  else return .none
/-- `print(m)` and `sys.exit(1)`; what stands behind them runs when exit gives an answer. -/
def exitWith (m : T) : M V := do
  let _ ← call "print" [.str m]
  let _ ← call "sys.exit" [.int 1]
  return .none
def present (target : T) (e : V) : M V := if e.truth = false then exitWith (cs "Error: " ++ target ++ cs " does not exist") else pure .none
def scriptCheck (target : T) : M V := do
  let _ ← present target (← call "os.path.exists" [.str target])
  if (← call "os.path.isdir" [.str target]).truth = true then exitWith (cs "Error: " ++ target ++ cs " is a directory") else return .none
def safeRealpath (path : V) : M V := do
  let r ← call "os.path.realpath" [path]
  if (← call "os.path.exists" [r]).truth = true then return r else return path
/-- `__repr__` of the three targets -/
def targetOf (c : String) : M V := getA (cs "self._target") c
/-- `filename` of _ScriptTarget (:226-227) -/
def scriptFilename : M V := getA (cs "self._target") "_ScriptTarget"
/-- repr of what was read is a call, because it is a bytes object of the outside. -/
def scriptCode : M V := do
  let f ← call "io.open_code" [← getA (cs "self._target") "_ScriptTarget"]
  fun w s => match (do
      let src ← text (← call "repr" [← call "read" [f]])
      let t ← text (← getA (cs "self._target") "_ScriptTarget")
      return .str (cs "exec(compile(" ++ src ++ cs ", " ++ quoted t ++ cs ", 'exec'))") : M V) w s with
  | (r, s) => Then (w.call ⟨cs "close", [f], []⟩ s) fun _ s => (r, s)
def scriptNamespace : M V := do
  let t ← getA (cs "self._target") "_ScriptTarget"
  return dictV [(cs "__name__", st "__main__"), (cs "__file__", t), (cs "__builtins__", ← getS "pdb.__builtins__"), (cs "__spec__", .none)]

/-! ### _ModuleTarget and _ZipTarget (:245-317) -/
/-- The try statement of both `__init__`; what the call gives is unpacked into _, _spec and _code. -/
def details (m : M V) : M V := tryX (do
    let (_, spec, code) ← triple (← m)
    puts [(cs "self._spec", spec), (cs "self._code", code)]
    return .none) ["ImportError", "Exception"] fun e => do
  if e.is "ImportError" = true then
    exitWith (cs "ImportError: " ++ e.text)
  else
    let _ ← call "traceback.print_exc" [] (handling e)
    let _ ← call "sys.exit" [.int 1]
    return .none
def moduleInit (target : V) : M V := do
  set "self._target" target
  let _ ← call "import runpy"
  details do call "runpy._get_module_details" [← getA (cs "self._target") "_ModuleTarget"]
def zipInit (target : V) : M V := do
  let _ ← call "import runpy"
  let t ← call "os.path.realpath" [target]
  set "self._target" t
  let path ← listM (← getS "sys.path")
  set "sys.path" (V.list (t :: path))
  details (call "runpy._get_main_module_details")
/-- filename and code of both; c is the class. -/
def codeFile (c : String) : M V := do call "co_filename" [← getA (cs "self._code") c]
def codeOf (c : String) : M V := getA (cs "self._code") c
def codeNamespace (c : String) : M V := do
  let f ← call "os.path.normcase" [← call "os.path.abspath" [← codeFile c]]
  let p ← call "parent" [← getA (cs "self._spec") c]
  let l ← call "loader" [← getA (cs "self._spec") c]
  let s ← getA (cs "self._spec") c
  return dictV [(cs "__name__", st "__main__"), (cs "__file__", f), (cs "__package__", p), (cs "__loader__", l), (cs "__spec__", s), (cs "__builtins__", ← getS "pdb.__builtins__")]

/-! ### _run (:2748-2770) -/
def runTarget (target : V) : M V := do
  set "self._wait_for_mainpyfile" (.bool true)
  set "self._user_requested_quit" (.bool false)
  set "self.mainpyfile" (← call "self.canonic" [← call "filename" [target]])
  let _ ← call "import __main__"
  let _ ← call "__main__.__dict__.clear"
  let _ ← call "__main__.__dict__.update" [← call "namespace" [target]]
  let _ ← call "self._file_mtime_table.clear"
  let _ ← call "self.run" [← call "code" [target]]
  return .none

/-! ### The functions of the module (:2851-2919, 3699-3775) -/
def modRun (statement : V) (globals locals : V := .none) : M V := do
  let _ ← call "run" [← call "Pdb", statement, globals, locals]
  return .none
def modRuneval (expression : V) (globals locals : V := .none) : M V := do call "runeval" [← call "Pdb", expression, globals, locals]
def modRunctx (statement globals locals : V) : M V := do let _ ← call "pdb.run" [statement, globals, locals]; return .none
def modRuncall (args : List V) (kw : Names) : M V := do call "runcall" (((← call "Pdb") :: args)) kw
def instanceOf (last : V) : M V := if last ≠ .none then pure last else call "Pdb" [] [(cs "mode", st "inline"), (cs "backend", st "monitoring"), (cs "colorize", .bool true)]
/-- The instance that is there, or a new one, told the header (:2900-2904, :2913-2917) -/
def lastOrNew (header : V) : M V := do
  let p ← instanceOf (← getA (cs "Pdb._last_pdb_instance"))
  if header ≠ .none then
    let _ ← call "message" [p, header]
    return p
  else return p
def modSetTrace (header commands : V := .none) : M V := do
  let p ← lastOrNew header
  let _ ← call "set_trace" [p, ← call "f_back" [← call "sys._getframe"]] [(cs "commands", commands)]
  return .none
def modSetTraceAsync (header commands : V := .none) : M V := do
  let p ← lastOrNew header
  let _ ← call "await" [← call "set_trace_async" [p, ← call "f_back" [← call "sys._getframe"]] [(cs "commands", commands)]]
  return .none
def modPostMortem (t : V := .none) : M V := do call "pdb._post_mortem" [t, ← call "Pdb"]
/-! The same functions, with what a parameter is when its argument is left out -/
def modRunA (statement : V) (globals locals : Option V) : M V := modRun statement (dflt globals .none) (dflt locals .none)
def modRunevalA (expression : V) (globals locals : Option V) : M V := modRuneval expression (dflt globals .none) (dflt locals .none)
def modSetTraceA (header commands : Option V) : M V := modSetTrace (dflt header .none) (dflt commands .none)
def modSetTraceAsyncA (header commands : Option V) : M V := modSetTraceAsync (dflt header .none) (dflt commands .none)
def modPostMortemA (t : Option V) : M V := modPostMortem (dflt t .none)
def noTrace : X := builtinX "ValueError" [] (cs "A valid traceback must be passed if no exception is being handled")
/-- An exception that is given needs a traceback of its own (:3725). -/
def hasNone (t : V) : M Bool := do
  if (← call "isinstance BaseException" [t]).truth = true then return decide ((← call "__traceback__" [t]) = .none) else return false
/-- The default for None (:3719-3723) -/
def traceOf (t : V) : M V := if t = .none then do
    let e ← call "sys.exception"
    if e ≠ .none then call "__traceback__" [e] else pure .none
  else pure t
def postMortem (t p : V) : M V := do
  let t ← traceOf t
  if t = .none then raise noTrace else
  if (← hasNone t) = true then raise noTrace else
  let _ ← call "reset" [p]
  let _ ← call "interaction" [p, .none, t]
  return .none
def noLast : X := builtinX "AttributeError" [] (cs "module 'sys' has no attribute 'last_exc'")
def modPm : M V := do
  match ← attr (cs "sys.last_exc") with
  | none => raise noLast
  | some e => let _ ← call "pdb.post_mortem" [e]; return .none
def modTest : M V := do let _ ← call "pdb.run" [st "import x; x.main()"]; return .none
def modHelp : M V := do
  let _ ← call "import pydoc"
  let _ ← call "pydoc.pager" [← getS "pdb.__doc__"]
  return .none
def permissionText : T := cs "Error: The specified process cannot be attached to due to insufficient permissions.\nSee the Python documentation for details on required privileges and troubleshooting:\nhttps://docs.python.org/3.14/howto/remote_debugging.html#permission-requirements\n"
def permissionExit : M V := exitWith permissionText

/-! ### parse_args (:3778-3836) -/
def usageLine : T := cs "%(prog)s [-h] [-c command] (-m module | -p pid | pyfile) [args ...]"
def pidKw : Names := [(cs "type", .meth (cs "int")), (cs "help", st "attach to the specified PID"), (cs "default", .none)]
def moduleKw : Names := [(cs "metavar", st "module"), (cs "dest", st "module")]
def unrecognized (l : List T) : V := .str (cs "unrecognized arguments: " ++ List.intercalate [32] l)
def parseArgs : M V := do
  let _ ← call "import argparse"
  let parser ← call "ArgumentParser" [] [(cs "usage", .str usageLine), (cs "description", ← getS "pdb._usage"), (cs "formatter_class", .meth (cs "RawDescriptionHelpFormatter")), (cs "allow_abbrev", .bool false)]
  let _ ← call "add_argument" [parser, st "-c", st "--command"] [(cs "action", st "append"), (cs "default", .nil), (cs "metavar", st "command"), (cs "dest", st "commands"), (cs "help", st "pdb commands to execute as if given in a `.pdbrc` file")]
  let (opts, args) ← pair (← call "parse_known_args" [parser])
  match ← textsM args with
  | [] =>
    let _ ← call "add_argument" [parser, st "-m"] moduleKw
    let _ ← call "add_argument" [parser, st "-p", st "--pid"] pidKw
    let _ ← call "print_help" [parser]
    let _ ← call "sys.exit" [.int 2]
    return V.list [opts, .nil]
  | a :: rest =>
    if a = cs "-p" ∨ a = cs "--pid" then
      let _ ← call "add_argument" [parser, st "-p", st "--pid"] pidKw
      let (opts, args) ← pair (← call "parse_known_args" [parser])
      let args ← textsM args
      if args ≠ [] then
        let _ ← call "error" [parser, unrecognized args]
        return V.list [opts, V.list (args.map .str)]
      else return V.list [opts, .nil]
    else if a = cs "-m" then
      let _ ← call "add_argument" [parser, st "-m"] moduleKw
      let o ← call "parse_args" [parser, V.list ((a :: rest.take 1).map .str)]
      let _ ← call "setattr" [opts, st "module", ← call "module" [o]]
      return V.list [opts, V.list ((rest.drop 1).map .str)]
    else if a = cs "--" then
      if rest = [] then
        let _ ← call "error" [parser, st "missing script or module to run"]
        return V.list [opts, .nil]
      else return V.list [opts, V.list (rest.map .str)]
    else if starts [45] a = true then
      let _ ← call "error" [parser, unrecognized ((a :: rest).takeWhile (starts [45]))]
      return V.list [opts, V.list ((a :: rest).map .str)]
    else return V.list [opts, V.list ((a :: rest).map .str)]

/-! ### main (:3838-3893) -/
def popped : X := builtinX "IndexError" ["LookupError"] (cs "pop from empty list")
/-- `-p` (:3841-3852) -/
def mainAttach (opts : V) : M V := tryX (do
    let pid ← call "pid" [opts]
    let _ ← call "attach" [pid, ← call "commands" [opts]]
    return .none) ["RuntimeError", "PermissionError"] fun e => do
  if e.is "RuntimeError" = true then
    let pid ← number (← call "pid" [opts])
    exitWith (cs "Cannot attach to pid " ++ cs (toString pid) ++ cs ", please make sure that the process exists and is using the same Python version.")
  else
    let _ ← call "exit_with_permission_help_text"
    return .none
/-- "Restarting", with the arguments that there are now -/
def restarting (target : V) : M Unit := do
  let _ ← call "print" [st "Restarting", target, st "with arguments:"]
  let args ← textsM (V.list (← listM (← getS "sys.argv")).tail)
  let _ ← call "print" [.str (cs "\t" ++ List.intercalate [32] args)]
/-- The post-mortem session behind an exception (:3878-3889); True when the program is to run again at once -/
def afterwards (p target : V) (e : X) : M Bool := do
  let c ← call "_colorize.can_colorize"
  let _ ← call "traceback.print_exception" [excObj e] [(cs "colorize", c)]
  let _ ← call "print" [st "Uncaught exception. Entering post mortem debugging"]
  let _ ← call "print" [st "Running 'cont' or 'step' will restart the program"]
  tryX (do let _ ← call "interaction" [p, .none, excObj e]; return false) ["Restart"] fun _ => do
    restarting target
    return true
def mainRun (p target : V) : M Bool := tryX (do let _ ← call "_run" [p, target]; return false) ["Restart", "SystemExit", "BaseException"] fun e => do
  if e.is "Restart" = true then
    restarting target
    return false
  else if e.is "SystemExit" = true then
    let _ ← call "print" [st "The program exited via sys.exit(). Exit status:"] [(cs "end", st " ")]
    let _ ← call "print" [excObj e]
    return false
  else afterwards p target e
/-- One turn of the loop (:3867-3893) -/
def mainTurn (p target : V) (_ : Unit) : M (Unit ⊕ V) := do
  if (← mainRun p target) = true then return .inl () else
  if (← call "_user_requested_quit" [p]).truth = true then return .inr .none else
  let _ ← call "print" [st "The program finished and will be restarted"]
  return .inl ()
/-- What is run: the name, the target, and the arguments behind it (:3853-3862) -/
def mainTarget (opts : V) (args : List T) : M (V × V × List T) := do
  if (← call "getattr" [opts, st "module", .none]) ≠ .none then
    let file ← call "module" [opts]
    return (file, ← call "_ModuleTarget" [file], args)
  else match args with
    | [] => raise popped
    | file :: args =>
      if ends (cs ".pyz") file = true then return (.str file, ← call "_ZipTarget" [.str file], args)
      else return (.str file, ← call "_ScriptTarget" [.str file], args)
/-- What stands before the loop; the instance and the target -/
def mainStart (opts : V) (args : List T) : M (V × V) := do
  let (file, target, args) ← mainTarget opts args
  set "sys.argv" (V.list (file :: args.map .str))
  let p ← call "Pdb" [] [(cs "mode", st "cli"), (cs "backend", st "monitoring"), (cs "colorize", .bool true)]
  let _ ← call "rcLines.extend" [p, ← call "commands" [opts]]
  return (p, target)
def mainHead : M (V × List T) := do
  let (opts, args) ← pair (← call "pdb.parse_args")
  return (opts, ← textsM args)
def pdbMain (n : Nat) (w : World) (s : S) : Option (R V) :=
  ThenO (mainHead w s) fun x s => ThenO (call "getattr" [x.1, st "pid", .none] [] w s) fun pid s =>
  if pid ≠ .none then some (mainAttach x.1 w s) else
  ThenO (mainStart x.1 x.2 w s) fun y s => (iter (mainTurn y.1 y.2) n () w s).map (·.2)
end PyLean.TextLibs.Pdb.Out
