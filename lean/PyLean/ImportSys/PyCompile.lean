import PyLean.ImportSys.Pkgutil

/-!
`Lib/py_compile.py`, CPython 3.15.2: `PyCompileError.__init__`, `_get_default_invalidation_mode`,
`compile` and `main`. The pyc header is built by the model of `_code_to_timestamp_pyc` /
`_code_to_hash_pyc` (`ImportSys/Pyc.lean`); everything else outside the file is a callback of
`Ops`. Scope (besides `RunBase`): `file`, `cfile`, `dfile` are `str` (or `None`), `doraise` and
`args.quiet` are `bool`s, `quiet` and `optimize` are `int`s; `invalidation_mode` is `None`, one
of the three `PycInvalidationMode` members, or another object (unequal to all of them); a class
is `SyntaxError` exactly when its MRO is the builtin one.
-/

namespace PyLean.ImportSys.Run

variable {U : Type}

/-! ### `PyCompileError` -/

def syntaxErrorMro : List String := ["SyntaxError", "Exception", "BaseException"]
def pyCompileErrorMro : List String := ["PyCompileError", "Exception", "BaseException"]

/-- A `PyCompileError`: `exc_type_name`, `exc_value`, `file`, `msg`. Its `args` are
`(msg, exc_type_name, exc_value, file)` and `str()` of it is `msg` (`__str__`, `:62-63`). -/
structure PCE where
  excTypeName : String
  excValue : PExc
  file : String
  msg : String
  deriving Repr, DecidableEq

/-- `s.replace(old, new)` for a non-empty `old`: every occurrence, left to right, without
overlap. `fuel` bounds the scan (the length of `s` suffices). -/
def replaceAll (old new : List Char) : Nat → List Char → List Char
  | 0, s => s
  | f + 1, s =>
    match s with
    | [] => []
    | c :: r =>
      if old.isPrefixOf s && !old.isEmpty then new ++ replaceAll old new f (s.drop old.length)
      else c :: replaceAll old new f r

def replaceStr (s old new : String) : String :=
  String.ofList (replaceAll old.toList new.toList s.length s.toList)

/-- `PyCompileError.__init__(exc_type, exc_value, file, msg)`, `Lib/py_compile.py:46-60`:
for `exc_type is SyntaxError`, `traceback.format_exception_only(exc_type, exc_value)` joined,
with `File "<string>"` replaced by `File "<file>"`; otherwise `"Sorry: %s: %s" %
(exc_type.__name__, exc_value)`; `msg or errmsg` is the message. -/
def pceInit (O : Ops U) (excType : List String) (excValue : PExc) (file msg : String) :
    RM U PCE := do
  let name := excType.headD ""
  let errmsg ← if excType = syntaxErrorMro then do
      let tb ← O.formatExcOnly excValue
      pure (replaceStr tb "File \"<string>\"" s!"File \"{file}\"")
    else pure s!"Sorry: {name}: {excValue.msg}"
  pure { excTypeName := name, excValue, file, msg := if msg.isEmpty then errmsg else msg }

/-- The exception `raise py_exc` raises. -/
def PCE.exc (p : PCE) : PExc := { mro := pyCompileErrorMro, msg := p.msg }

/-! ### `compile` -/

/-- `invalidation_mode`. -/
inductive IMode where
  | none
  | ts
  | checked
  | unchecked
  | other
  deriving Repr, DecidableEq

/-- `_get_default_invalidation_mode()`, `Lib/py_compile.py:72-76`: `CHECKED_HASH` when
`os.environ.get('SOURCE_DATE_EPOCH')` is a non-empty string, else `TIMESTAMP`. -/
def defaultMode (O : Ops U) : RM U IMode := do
  let v ← O.getenv "SOURCE_DATE_EPOCH"
  match v with
  | some x => pure (if x.isEmpty then .ts else .checked)
  | none => pure .ts

/-- A `Pyc` model outcome, raised as is. -/
def liftPyc {α : Type} : Except Exc α → RM U α
  | .ok a => pure a
  | .error e => raise (mkE e.cls e.msg)

def symlinkMsg (cfile : String) : String :=
  s!"{cfile} is a symlink and will be changed into a regular file if import writes a " ++
    "byte-compiled file to it"

def nonRegularMsg (cfile : String) : String :=
  s!"{cfile} is a non-regular file and will be changed into a regular one if import writes a " ++
    "byte-compiled file to it"

/-- `:154-159`: `os.makedirs(os.path.dirname(cfile))` when that is not empty, its
`FileExistsError` ignored. -/
def makeParent (O : Ops U) (cfile : String) : RM U Unit :=
  tryE (let dn := dirname cfile; if dn.isEmpty then pure () else O.makedirs dn)
    (fun e => if e.isA "FileExistsError" then pure () else raise e)

/-- `:160-170`: the pyc bytes. Each header writer runs to its `marshal.dumps(code)` (its packs
and the `assert` on the hash length come first), then `marshal.dumps`. -/
def pycBytes (O : Ops U) (mode : IMode) (file : String) (src : List Nat) (code : Obj) :
    RM U (List Nat) :=
  if mode = .ts then do
    let (mt, sz) ← O.pathStats file
    let hdr ← liftPyc (Pyc.codeToTimestampPyc (.ok mt) (.ok sz) (.ok []))
    let body ← O.dumps code
    pure (hdr ++ body)
  else do
    let h ← O.sourceHash src
    let hdr ← liftPyc (Pyc.codeToHashPyc (.int (if mode = .checked then 1 else 0)) h (.ok []))
    let body ← O.dumps code
    pure (hdr ++ body)

/-- `:124-132`: the invalidation mode (`None` → `_get_default_invalidation_mode()`) and `cfile`
(`None` → `importlib.util.cache_from_source(file, optimization=...)`: `optimization=''` for
`optimize == 0`, the integer for `optimize >= 1`, no argument for `optimize < 0`). -/
def pcTarget (O : Ops U) (file : String) (cfile : Option String) (optimize : Int) (mode : IMode) :
    RM U (IMode × String) := do
  let mode ← if mode = .none then defaultMode O else pure mode
  let cfile ← match cfile with
    | some c => pure c
    | none =>
      if optimize ≥ 0 then O.cacheFromSource file (if optimize ≥ 1 then .int optimize else .empty)
      else O.cacheFromSource file .absent
  pure (mode, cfile)

/-- `:133-140`: the symlink and non-regular-file checks. -/
def pcCheck (O : Ops U) (cfile : String) : RM U Unit := do
  let l ← O.islink cfile
  if l then raise (mkE "FileExistsError" (symlinkMsg cfile))
  else do
    let e ← O.pexists cfile
    let nonreg ← if e then do let f ← O.isfile cfile; pure !f else pure false
    if nonreg then raise (mkE "FileExistsError" (nonRegularMsg cfile))
    else pure ()

/-- `:154-173`: after a successful compile. -/
def pcFinish (O : Ops U) (file cfile : String) (mode : IMode) (src : List Nat) (code : Obj) :
    RM U (Option String) := do
  makeParent O cfile
  let bc ← pycBytes O mode file src code
  let m ← O.calcMode file
  O.writeAtomic cfile bc m
  pure (some cfile)

/-- `dfile or file`. -/
def dfOr (file : String) : Option String → String
  | some d => if d.isEmpty then file else d
  | none => file

/-- `:133-173`, from the symlink check on. -/
def pcAfter (O : Ops U) (file cfile : String) (dfile : Option String) (doraise : Bool)
    (optimize : Int) (mode : IMode) (quiet : Int) : RM U (Option String) := do
  pcCheck O cfile
  let src ← O.getData file
  let r ← tryE (do let c ← O.sourceToCode src (dfOr file dfile) optimize; pure (Sum.inr c))
    (fun err => if err.isA "Exception" then pure (Sum.inl err) else raise err)
  match r with
  | .inl err => do
    let p ← pceInit O err.mro err (dfOr file dfile) ""
    if quiet < 2 then
      if doraise then raise p.exc
      else do
        writeErr (p.msg ++ "\n")
        pure none
    else pure none
  | .inr code => pcFinish O file cfile mode src code

/-- `compile(file, cfile, dfile, doraise, optimize, invalidation_mode, quiet)`,
`Lib/py_compile.py:79-173`; the result is the `cfile` written, or `None`. -/
def pyCompile (O : Ops U) (file : String) (cfile dfile : Option String) (doraise : Bool)
    (optimize : Int) (mode : IMode) (quiet : Int) : RM U (Option String) := do
  let (mode, cfile) ← pcTarget O file cfile optimize mode
  pcAfter O file cfile dfile doraise optimize mode quiet

/-! ### `main` -/

/-- `parser.exit(1, message)` (`Lib/argparse.py`, `ArgumentParser.exit`): a non-empty message
is written to `sys.stderr`, then `SystemExit(1)`. -/
def parserExit (msg : Option String) : RM U Unit := do
  match msg with
  | some m => if m.isEmpty then pure () else writeErr m
  | none => pure ()
  raise (mkE "SystemExit" "1")

/-- The `for filename in filenames` loop of `main`, `:196-210`. -/
def mainLoop (O : Ops U) (quiet : Bool) : List String → RM U Unit
  | [] => pure ()
  | f :: rest => do
    let tag ← O.cacheTag
    let t ← truthyM O tag
    let cf := if t then none else some (rpartition0 f ++ ".pyc")
    tryE (do let _ ← pyCompile O f cf none true (-1) .none 0; pure ()) (fun e =>
      if e.isA "PyCompileError" || e.isA "OSError" then
        parserExit (if quiet then none else some e.msg)
      else raise e)
    mainLoop O quiet rest

/-- `main()`, `Lib/py_compile.py:176-210`: `['-']` reads the names from `sys.stdin`
(`rstrip('\n')`); the first failing file ends the run with `SystemExit(1)`. -/
def pyCompileMain (O : Ops U) : RM U Unit := do
  let (quiet, names) ← O.parseArgs
  let filenames ← if names = ["-"] then do
      let ls ← O.stdinLines
      pure (ls.map (rstripC '\n'))
    else pure names
  mainLoop O quiet filenames

end PyLean.ImportSys.Run
