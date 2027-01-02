/-!
The small functions of Modules/main.c that pymain_run_python() uses: the conditions on the config, the header, readline, the exit code of an exception, sys.path[0], the inspect flag and the importer of a file name.

Each outside call is written down with its arguments; what it answers is in Env. Objects and pointers are numbers.
-/

namespace PyLean.CoreLibs.Mrs

/-- The fields of PyConfig that are read here; 0 is NULL for the first three -/
structure Config where
  runCommand : Nat
  runFilename : Nat
  runModule : Nat
  interactive : Int
  inspect : Int
  quiet : Int
  verbose : Int
  siteImport : Int
  isolated : Int
  deriving Repr, DecidableEq
inductive Ev
  | makePending
  /-- isatty(fileno(stdin)) -/
  | isatty
  /-- fprintf(stderr, ...), and PySys_WriteStderr() -/
  | stderr (text : String) | sysStderr (text : String)
  | importModule (name : String)
  | errClear
  /-- PyErr_Print() -/
  | errPrint
  | decref (o : Nat)
  /-- _Py_HandleSystemExitAndKeyboardInterrupt(&exitcode) -/
  | handleExit
  /-- PyDict_GetItemWithError(sysdict, key) -/
  | getItem (dict : Nat) (key : String)
  /-- PyErr_SetString(PyExc_RuntimeError, text) -/
  | runtimeError (text : String)
  /-- PyList_Insert(list, index, item) -/
  | insert (list : Nat) (index : Int) (item : Nat)
  /-- PyLong_FromLong(v), PyConfig_Set(name, value) -/
  | fromLong (v : Int) | configSet (name : String) (value : Nat)
  /-- PyUnicode_FromWideChar(s, size), PyImport_GetImporter(path) -/
  | fromWide (s : Nat) (size : Int) | getImporter (path : Nat)
  deriving Repr, DecidableEq
/-- What a search in a dict gives -/
inductive Item | found (o : Nat) | missing | raises
  deriving Repr, DecidableEq
inductive Importer | null | none (o : Nat) | object (o : Nat)
  deriving Repr, DecidableEq
structure Env where
  pending : Int
  isatty : Int
  version : String
  platform : String
  module : String → Option Nat
  /-- the exit code when it was a SystemExit or a KeyboardInterrupt that ends Python -/
  exits : Option Int
  item : Item
  insert : Int
  long : Option Nat
  configSet : Int
  wide : Option Nat
  importer : Importer

/-- main.c:83-87 -/
def checkSignals (env : Env) : Int × List Ev := (env.pending, [.makePending])
/-- main.c:91-96 -/
def runCode (c : Config) : Bool := c.runCommand ≠ 0 || c.runFilename ≠ 0 || c.runModule ≠ 0
/-- main.c:100-104 -/
def stdinInteractive (env : Env) (c : Config) : Bool × List Ev := (env.isatty ≠ 0 || c.interactive ≠ 0, [.isatty])
/-- main.c:108-119: the answer, *exitcode_p if it is written -/
def errPrint (env : Env) : (Int × Option Int) × List Ev :=
  match env.exits with
  | some exitcode => ((1, some exitcode), [.handleExit])
  | none => ((0, none), [.handleExit, .errPrint])
/-- main.c:122-128 -/
def exitErrPrint (env : Env) : Int × List Ev :=
  let exitcode := 1
  let r := errPrint env
  (r.1.2.getD exitcode, r.2)
/-- main.c:133-163: the answer, *exitcode and *importer_p if they are written -/
def getImporter (env : Env) (filename : Nat) : (Int × Option Int × Option Nat) × List Ev :=
  let error (log : List Ev) : (Int × Option Int × Option Nat) × List Ev :=
    let r := errPrint env
    ((r.1.1, r.1.2, none), log ++ [.sysStderr "Failed checking if argv[0] is an import path entry\n"] ++ r.2)
  let log := [Ev.fromWide filename (-1)]
  match env.wide with
  | none => error log
  | some sysPath0 =>
    let log := log ++ [.getImporter sysPath0]
    match env.importer with
    | .null => error (log ++ [.decref sysPath0])
    | .none o => ((0, none, none), log ++ [.decref sysPath0, .decref o])
    | .object o => ((0, none, some sysPath0), log ++ [.decref o])
/-- main.c:166-189; sysdict is 0 for NULL -/
def addPath0 (env : Env) (sysdict path0 : Nat) : Int × List Ev :=
  let (sysPath, log, raised) := if sysdict ≠ 0 then
      (match env.item with
      | .found o => (some o, [Ev.getItem sysdict "path"], false)
      | .missing => (none, [.getItem sysdict "path"], false)
      | .raises => (none, [.getItem sysdict "path"], true))
    else (none, [], false)
  if raised then (-1, log) else
  match sysPath with
  | none => (-1, log ++ [.runtimeError "unable to get sys.path"])
  | some l =>
    let log := log ++ [.insert l 0 path0]
    if env.insert ≠ 0 then (-1, log) else (0, log)
/-- main.c:192-207 -/
def header (env : Env) (c : Config) : List Ev :=
  if c.quiet ≠ 0 then [] else
  let text := [Ev.stderr s!"Python {env.version} on {env.platform}\n"] ++ (if c.siteImport ≠ 0 then [.stderr "Type \"help\", \"copyright\", \"credits\" or \"license\" for more information.\n"] else [])
  if c.verbose ≠ 0 then text
  else if runCode c then []
  else
    let (r, log) := stdinInteractive env c
    if !r then log else log ++ text
/-- main.c:210-242 -/
def importReadline (env : Env) (c : Config) : Int × List Ev :=
  let (r, log) := checkSignals env
  if r < 0 then (-1, log)
  else if c.isolated ≠ 0 then (0, log)
  else if c.inspect = 0 ∧ runCode c then (0, log)
  else
    let log := log ++ [.isatty]
    if env.isatty = 0 then (0, log)
    else
      let log := log ++ [.importModule "readline"]
      let log := log ++ (match env.module "readline" with | none => [.errClear] | some o => [.decref o])
      let log := log ++ [.importModule "rlcompleter"]
      let log := log ++ (match env.module "rlcompleter" with | none => [.errClear] | some o => [.decref o])
      (0, log)
/-- main.c:560-572 -/
def setInspect (env : Env) (inspect : Int) : List Ev :=
  let log := [Ev.fromLong inspect]
  let fail := [Ev.stderr "Could not set the inspect flag\n", .errPrint]
  match env.long with
  | none => log ++ fail
  | some value =>
    let log := log ++ [.configSet "inspect" value]
    (if env.configSet < 0 then log ++ fail else log) ++ [.decref value]

end PyLean.CoreLibs.Mrs
