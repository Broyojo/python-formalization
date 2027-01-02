/-!
The way through Modules/main.c from Py_Main() to the exit code: the setup, pymain_run_python() as one outside call, the end.

Each outside call is written down with its arguments. What the calls answer is in Env. A function that does not return, since the process ends, gives none. POSIX only.
-/

namespace PyLean.CoreLibs.Mrm

inductive Kind | ok | error | exit
  deriving Repr, DecidableEq
/-- PyStatus -/
structure Status where
  type : Kind
  func : String := ""
  msg : String := ""
  exitcode : Int := 0
  deriving Repr, DecidableEq
/-- _PyStatus_OK() -/
def okStatus : Status := { type := .ok }
/-- _PyArgv; an argv is a pointer, 0 for NULL -/
structure Args where
  argc : Int
  useBytes : Bool
  bytesArgv : Nat
  wcharArgv : Nat
  deriving Repr, DecidableEq
inductive Ev
  | runtimeInit | preconfigPython
  /-- _Py_PreInitializeFromPyArgv(&preconfig, args) -/
  | preInit (args : Args)
  | configPython
  /-- PyConfig_SetBytesArgv(&config, argc, argv), PyConfig_SetArgv() -/
  | setBytes (argc : Int) (argv : Nat) | setWide (argc : Int) (argv : Nat)
  /-- Py_InitializeFromConfig(&config), PyConfig_Clear(&config) -/
  | startUp | configClear
  /-- _PyImport_Fini2(), _PyPathConfig_ClearGlobal(), _Py_ClearArgcArgv(), _PyRuntime_Finalize() -/
  | importFini | pathClear | argcClear | runtimeFinalize
  /-- PyOS_setsig(sig, SIG_DFL), perror(text), kill(getpid(), sig) -/
  | setDefault (sig : Nat) | perror (text : String) | killSelf (sig : Nat)
  /-- Py_ExitStatusException(status), which does not return -/
  | exitStatus (s : Status)
  /-- pymain_run_python(&exitcode), with exitcode and unhandled_keyboard_interrupt as they are then -/
  | runPython (exitcode : Int) (interrupted : Bool)
  /-- Py_FinalizeEx() -/
  | finalize
  deriving Repr, DecidableEq
structure Env where
  runtimeInit : Status
  preInit : Status
  setArgv : Status
  start : Status
  /-- the exit code that pymain_run_python() leaves, from the one it gets, and whether it sets unhandled_keyboard_interrupt -/
  run : Int → Int × Bool
  /-- the answer of Py_FinalizeEx(), and whether it sets unhandled_keyboard_interrupt -/
  finalize : Int × Bool
  /-- PyOS_setsig() gives SIG_ERR -/
  setsigFails : Bool
  /-- the process ends by the signal -/
  killEnds : Bool
structure World where
  log : List Ev := []
  /-- _PyRuntime.signals.unhandled_keyboard_interrupt -/
  interrupted : Bool := false
  deriving Repr, DecidableEq
def World.tell (w : World) (e : Ev) : World := { w with log := w.log ++ [e] }

/-- main.c:36-78 -/
def init (env : Env) (args : Args) (w : World) : Status × World :=
  let w := w.tell .runtimeInit
  let status := env.runtimeInit
  if status.type ≠ .ok then (status, w) else
  let w := w.tell .preconfigPython
  let w := w.tell (.preInit args)
  let status := env.preInit
  if status.type ≠ .ok then (status, w) else
  let w := w.tell .configPython
  let w := if args.useBytes then w.tell (.setBytes args.argc args.bytesArgv) else w.tell (.setWide args.argc args.wcharArgv)
  let status := env.setArgv
  if status.type ≠ .ok then (status, w.tell .configClear) else
  let w := w.tell .startUp
  let status := env.start
  if status.type ≠ .ok then (status, w.tell .configClear) else
  (okStatus, w.tell .configClear)
/-- main.c:777-789 -/
def free (w : World) : World := (((w.tell .importFini).tell .pathClear).tell .argcClear).tell .runtimeFinalize
def SIGINT : Nat := 2
/-- main.c:792-815 -/
def exitSigint (env : Env) (w : World) : Option Int × World :=
  let w := w.tell (.setDefault SIGINT)
  if env.setsigFails then (some (SIGINT + 128), w.tell (.perror "signal"))
  else
    let w := w.tell (.killSelf SIGINT)
    if env.killEnds then (none, w) else (some (SIGINT + 128), w)
/-- main.c:818-828 -/
def exitError (status : Status) (w : World) : Option Int × World :=
  let w := if status.type = .exit then free w else w
  (none, w.tell (.exitStatus status))
/-- main.c:831-853 -/
def runMain (env : Env) (w : World) : Option Int × World :=
  let exitcode := 0
  let w := { w with interrupted := false }
  let w := w.tell (.runPython exitcode w.interrupted)
  let r := env.run exitcode
  let exitcode := r.1
  let w := { w with interrupted := w.interrupted || r.2 }
  let w := w.tell .finalize
  let w := { w with interrupted := w.interrupted || env.finalize.2 }
  let exitcode := if env.finalize.1 < 0 then 120 else exitcode
  let w := free w
  if w.interrupted then exitSigint env w else (some exitcode, w)
/-- main.c:856-869 -/
def main (env : Env) (args : Args) (w : World) : Option Int × World :=
  let (status, w) := init env args w
  if status.type = .exit then (some status.exitcode, free w)
  else if status.type ≠ .ok then exitError status w
  else runMain env w
/-- main.c:872-881 -/
def pyMain (env : Env) (argc : Int) (argv : Nat) (w : World) : Option Int × World := main env { argc, useBytes := false, bytesArgv := 0, wcharArgv := argv } w
/-- main.c:884-893 -/
def pyBytesMain (env : Env) (argc : Int) (argv : Nat) (w : World) : Option Int × World := main env { argc, useBytes := true, bytesArgv := argv, wcharArgv := 0 } w

end PyLean.CoreLibs.Mrm
