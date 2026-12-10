import PyLean.ImportSys.CachePath

/-!
File-system helpers of `Lib/importlib/_bootstrap_external.py` (CPython 3.15.2, POSIX):
`_make_relax_case` (`:60-74`), `_path_stat` (`:145-152`), `_path_is_mode_type` (`:155-161`),
`_path_isfile` (`:164-166`), `_path_isdir` (`:169-173`), `_path_isabs` (POSIX, `:185-187`),
`_path_abspath` (`:190-197`), `_write_atomic` (`:200-219`) and `_calc_mode` (`:370-379`).

Scope: the `posix` module the code calls as `_os` is an abstract fallible interface (`FS`); every
call may raise an `OSError` subclass or any other exception (`os.stat('a\0')` raises
`ValueError`), and the model fixes only which calls are made, in which order, and what happens
to each outcome. Paths are `str` (every caller in the file passes one). Exceptions are told apart
by class name; a user-defined `OSError` subclass is out of scope. `mode` arguments are
non-negative ints.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- The built-in subclasses of `OSError` (and `OSError` itself; `IOError` and
`EnvironmentError` are the same class), which `except OSError:` catches. -/
def osErrorNames : List String :=
  ["OSError", "BlockingIOError", "ChildProcessError", "ConnectionError", "BrokenPipeError",
   "ConnectionAbortedError", "ConnectionRefusedError", "ConnectionResetError", "FileExistsError",
   "FileNotFoundError", "InterruptedError", "IsADirectoryError", "NotADirectoryError",
   "PermissionError", "ProcessLookupError", "TimeoutError", "UnsupportedOperation"]

/-- `isinstance(e, OSError)`. -/
def isOSError (e : Exc) : Bool := osErrorNames.contains e.cls

/-- The parts of `os.stat_result` the file reads: `st_mode` and `st_mtime` (an abstract value;
the code only compares it). -/
structure Stat where
  mode : Nat
  mtime : Int
  size : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- `_os`, as far as the functions here call it. -/
structure FS where
  /-- `_os.stat(path)`. -/
  stat : UStr → PyE Stat
  /-- `_os.getcwd()`. -/
  getcwd : PyE UStr

/-! ### `_make_relax_case` -/

/-- A key of `_os.environ`: a `str` or a `bytes`. -/
inductive EnvKey where
  | str (s : String)
  | bytes (s : String)
  deriving Repr, DecidableEq

/-- `s.startswith(tuple)`. -/
def startsWithAny (s : String) (pres : List String) : Bool := pres.any (fun p => p.isPrefixOf s)

def caseInsensitiveStrKey : List String := ["win"]
def caseInsensitiveBytesKey : List String := ["cygwin", "darwin", "ios", "tvos", "watchos"]
/-- `_CASE_INSENSITIVE_PLATFORMS`, `:54-56`: the bytes-key platforms, then the str-key ones. -/
def caseInsensitive : List String := caseInsensitiveBytesKey ++ caseInsensitiveStrKey

/-- `_make_relax_case()`, `:60-74`, for `sys.platform = plat`: the `_relax_case` closure it
returns, given as the key it captured (`none`: the closure that returns `False`). -/
def makeRelaxCase (plat : String) : Option EnvKey :=
  if startsWithAny plat caseInsensitive then
    if startsWithAny plat caseInsensitiveStrKey then some (.str "PYTHONCASEOK")
    else some (.bytes "PYTHONCASEOK")
  else none

/-- Calling the closure: `not sys.flags.ignore_environment and key in _os.environ` (`:68-69`), or
`False` (`:71-73`). `inEnv k` is `k in _os.environ`, a dict lookup that cannot raise for a
`str` or `bytes` key. -/
def relaxCase (f : Option EnvKey) (ignoreEnv : Bool) (inEnv : EnvKey → Bool) : Bool :=
  match f with
  | some key => !ignoreEnv && inEnv key
  | none => false

/-! ### `stat`-based predicates -/

/-- `_path_stat(path)`, `:145-152`: `return _os.stat(path)`. -/
def pathStat (fs : FS) (p : UStr) : PyE Stat := fs.stat p

/-- `_path_is_mode_type(path, mode)`, `:155-161`. -/
def pathIsModeType (fs : FS) (p : UStr) (mode : Nat) : PyE Bool :=
  match pathStat fs p with
  | .error e => if isOSError e then pure false else throw e
  | .ok st => pure ((st.mode &&& 0o170000) == mode)

/-- `_path_isfile(path)`, `:164-166`. -/
def pathIsfile (fs : FS) (p : UStr) : PyE Bool := pathIsModeType fs p 0o100000

/-- `_path_isdir(path)`, `:169-173`: an empty path is first replaced by `_os.getcwd()` (outside
the `try`, so its `OSError` propagates). -/
def pathIsdir (fs : FS) (p : UStr) : PyE Bool := do
  let p ← if p = [] then fs.getcwd else pure p
  pathIsModeType fs p 0o040000

/-- `_path_abspath(path)`, `:190-197`, with `_os.getcwd()` from `fs`. -/
def pathAbspathFs (fs : FS) (p : UStr) : PyE UStr :=
  pathAbspath { tag := none, optimize := 0, pfx := none, cwd := fs.getcwd } p

/-- `_calc_mode(path)`, `:370-379`. -/
def calcMode (fs : FS) (p : UStr) : PyE Nat := do
  let mode ← match pathStat fs p with
    | .ok st => pure st.mode
    | .error e => if isOSError e then pure 0o666 else throw e
  pure (mode ||| 0o200)

/-! ### `_write_atomic` -/

/-- A call `_write_atomic` makes on `_os` or `_io`. -/
inductive WOp where
  | open_ (path : UStr) (mode : Nat)
  | write
  | replace (src dst : UStr)
  | unlink (path : UStr)
  deriving Repr, DecidableEq

/-- The outcomes of those calls: `_os.open(path_tmp, O_EXCL|O_CREAT|O_WRONLY, mode)`, writing
`data` through `_io.open(fd, 'wb')` (open, write and close together), `_os.replace` and
`_os.unlink`. -/
structure WFS where
  open_ : UStr → Nat → PyE Unit
  write : PyE Unit
  replace : UStr → UStr → PyE Unit
  unlink : UStr → PyE Unit

/-- `_write_atomic(path, data, mode)`, `:200-219`; `idp` is `id(path)`. Returns the calls made,
in order, and the outcome. -/
def writeAtomic (w : WFS) (path : UStr) (idp : Nat) (mode : Nat) : List WOp × PyE Unit :=
  let tmp := path ++ [DOT] ++ natStr idp
  let m := mode &&& 0o666
  match w.open_ tmp m with
  | .error e => ([.open_ tmp m], .error e)
  | .ok () =>
    let cleanup (log : List WOp) (e : Exc) : List WOp × PyE Unit :=
      if isOSError e then
        match w.unlink tmp with
        | .ok () => (log ++ [.unlink tmp], .error e)
        | .error e2 => (log ++ [.unlink tmp], .error (if isOSError e2 then e else e2))
      else (log, .error e)
    match w.write with
    | .error e => cleanup [.open_ tmp m, .write] e
    | .ok () =>
      match w.replace tmp path with
      | .error e => cleanup [.open_ tmp m, .write, .replace tmp path] e
      | .ok () => ([.open_ tmp m, .write, .replace tmp path], .ok ())

end PyLean.ImportSys.Ext
