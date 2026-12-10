import PyLean.ImportSys.ExtLoad

/-!
`SourceLoader.get_code(fullname)` (`Lib/importlib/_bootstrap_external.py:814-897`) and
`SourceLoader.source_to_code(data, path, fullname=None, *, _optimize=-1)` (`:805-812`), CPython
3.15.2.

Scope:
* Every method `get_code` calls on `self` (`get_filename`, `path_stats`, `get_data`,
  `source_to_code`, `_cache_bytecode`), the module function `cache_from_source` (its own row),
  `marshal.loads`/`marshal.dumps` and `_imp.source_hash` are arbitrary fallible callbacks, each a
  function of its arguments. `path_stats`'s result is read twice, `int(st['mtime'])` (`:837`)
  and `st['size']` (`:866`), each fallible; `st['size']` is an `int` or an object of another
  type (`Pyc.Arg`).
* Paths are `str`; file contents are `Bytes`; the code object `source_to_code` returns is a user
  object by identity (`Nat`). `_imp.check_hash_based_pycs` is a `str` and
  `sys.dont_write_bytecode` a `bool`. `-v` is off, so `_verbose_message` does nothing.
* The observable outcome is the result and the one `self._cache_bytecode(source_path,
  bytecode_path, data)` call, if made (its arguments).
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- `st = self.path_stats(source_path)`: the two reads `get_code` makes of it. -/
structure SLStats where
  /-- `int(st['mtime'])` (`:837`). -/
  mtime : PyE Int
  /-- `st['size']` (`:866`). -/
  size : PyE Pyc.Arg

/-- The callbacks `get_code` runs. -/
structure SLEnv where
  /-- `self.get_filename(fullname)`, a function of its argument. -/
  getFilename : String → PyE String
  cacheFromSource : String → PyE String
  pathStats : String → PyE SLStats
  getData : String → PyE Bytes
  /-- `_imp.check_hash_based_pycs`. -/
  checkHash : String
  /-- `_imp.source_hash(_imp.pyc_magic_number_token, source_bytes)`. -/
  sourceHash : Bytes → PyE Bytes
  loads : Bytes → PyE Pyc.Loaded
  /-- `self.source_to_code(source_bytes, source_path, fullname)`. -/
  sourceToCode : Bytes → String → String → PyE Nat
  dumps : Nat → PyE Bytes
  /-- `sys.dont_write_bytecode`. -/
  dontWrite : Bool
  cacheBytecode : String → String → Bytes → PyE Unit

/-- What `get_code` returns: the code object of the pyc (`_compile_bytecode`) or the object
`source_to_code` returned. -/
inductive GCRes where
  | pyc (l : Pyc.Loaded)
  | src (c : Nat)
  deriving Repr, DecidableEq

/-- The locals the `try` block (`:845-870`) may have set before it ends: `source_bytes`,
`source_hash`, `hash_based`, `check_source` (initial values at `:822-826`). -/
structure GCState where
  sourceBytes : Option Bytes := none
  sourceHash : Option Bytes := none
  hashBased : Bool := false
  checkSource : Bool := true
  deriving Repr, DecidableEq

/-- `except (ImportError, EOFError)` (`:871`), with the built-in subclasses of `ImportError`. -/
def isImpOrEof (e : Exc) : Bool :=
  e.cls == "ImportError" || e.cls == "ModuleNotFoundError" || e.cls == "ZipImportError" ||
    e.cls == "EOFError"

/-- The `try` block `:845-870` on the pyc `data`, as far as it runs: the state reached and its
outcome. `_classify_pyc` (`:846`); `flags & 0b1` (`:848`); for a hash-based pyc `flags & 0b10`
(`:850`) and, unless `check_hash_based_pycs` is `'never'` and when the source is checked or the
mode is `'always'` (`:851-853`), `get_data(source_path)` (`:854`), `_imp.source_hash` (`:855-858`)
and `_validate_hash_pyc` (`:859-860`); else `_validate_timestamp_pyc(data, source_mtime,
st['size'], ...)` (`:862-868`). -/
def slValidate (E : SLEnv) (fullname sp : String) (mt : Int) (st : SLStats) (data : Bytes) :
    GCState × PyE Unit :=
  let det := some fullname
  match Pyc.classifyPyc data fullname det with
  | .error e => ({}, .error e)
  | .ok flags =>
    if flags % 2 != 0 then
      let cs := (flags / 2) % 2 != 0
      let s0 : GCState := { hashBased := true, checkSource := cs }
      if E.checkHash != "never" && (cs || E.checkHash == "always") then
        match E.getData sp with
        | .error e => (s0, .error e)
        | .ok sb =>
          let s1 := { s0 with sourceBytes := some sb }
          match E.sourceHash sb with
          | .error e => (s1, .error e)
          | .ok h => ({ s1 with sourceHash := some h }, Pyc.validateHashPyc data h fullname det)
      else (s0, .ok ())
    else
      ({}, do
        let sz ← st.size
        Pyc.validateTimestampPyc data (.int mt) (some sz) fullname det)

/-- The bytecode `get_code` writes (`:884-892`): a hash-based pyc with the saved or a fresh
source hash and `check_source`, else a timestamp pyc with `source_mtime` and
`len(source_bytes)`. -/
def slPycData (E : SLEnv) (s : GCState) (mt : Int) (sb : Bytes) (code : Nat) : PyE Bytes :=
  if s.hashBased then do
    let h ← match s.sourceHash with
      | some h => pure h
      | none => E.sourceHash sb
    Pyc.codeToHashPyc (.int (if s.checkSource then 1 else 0)) h (E.dumps code)
  else Pyc.codeToTimestampPyc (.ok mt) (.ok sb.length) (E.dumps code)

/-- The source path of `get_code`, `:879-897`, from the state `s` the `try` left: read the source
unless the `try` did, `self.source_to_code`, then, unless `sys.dont_write_bytecode` or no
bytecode path or no source mtime, build the pyc and call `self._cache_bytecode`, whose
`NotImplementedError` is ignored (`:893-896`). -/
def slFromSource (E : SLEnv) (fullname sp : String) (bp : Option String) (mt : Option Int)
    (s : GCState) : Option (String × String × Bytes) × PyE GCRes :=
  let sbR : PyE Bytes := match s.sourceBytes with
    | some b => .ok b
    | none => E.getData sp
  match sbR with
  | .error e => (none, .error e)
  | .ok sb =>
    match E.sourceToCode sb sp fullname with
    | .error e => (none, .error e)
    | .ok code =>
      match bp, mt with
      | some bp, some mt =>
        if E.dontWrite then (none, .ok (.src code))
        else
          match slPycData E s mt sb code with
          | .error e => (none, .error e)
          | .ok d =>
            match E.cacheBytecode sp bp d with
            | .ok () => (some (sp, bp, d), .ok (.src code))
            | .error e =>
              if e.cls = "NotImplementedError" then (some (sp, bp, d), .ok (.src code))
              else (some (sp, bp, d), .error e)
      | _, _ => (none, .ok (.src code))

/-- `SourceLoader.get_code(fullname)`, `:814-897`: the `_cache_bytecode` call made, if any, and
the outcome. `cache_from_source`'s `NotImplementedError` gives no bytecode path (`:827-830`);
`path_stats`'s and the pyc `get_data`'s `OSError` skip the pyc (`:832-841`); the `try`'s
`ImportError`/`EOFError` fall through to the source (`:871-872`); otherwise the pyc's code
object is returned (`:873-878`). -/
def slGetCode (E : SLEnv) (fullname : String) : Option (String × String × Bytes) × PyE GCRes :=
  match E.getFilename fullname with
  | .error e => (none, .error e)
  | .ok sp =>
    match E.cacheFromSource sp with
    | .error e =>
      if e.cls = "NotImplementedError" then slFromSource E fullname sp none none {}
      else (none, .error e)
    | .ok bp =>
      match E.pathStats sp with
      | .error e =>
        if isOSError e then slFromSource E fullname sp (some bp) none {} else (none, .error e)
      | .ok st =>
        match st.mtime with
        | .error e => (none, .error e)
        | .ok mt =>
          match E.getData bp with
          | .error e =>
            if isOSError e then slFromSource E fullname sp (some bp) (some mt) {}
            else (none, .error e)
          | .ok data =>
            match slValidate E fullname sp mt st data with
            | (s, .error e) =>
              if isImpOrEof e then slFromSource E fullname sp (some bp) (some mt) s
              else (none, .error e)
            | (_, .ok ()) =>
              (none, (Pyc.compileBytecode (E.loads (data.drop 16)) (some fullname) (some bp)
                (some sp)).map .pyc)

/-- The arguments of `compile(data, path, 'exec', dont_inherit=True, optimize=_optimize,
module=fullname)`. -/
structure CompileCall (D P N : Type) where
  source : D
  filename : P
  mode : String
  dontInherit : Bool
  optimize : Int
  module : N

/-- `SourceLoader.source_to_code(data, path, fullname=None, *, _optimize=-1)`, `:805-812`:
`_call_with_frames_removed(compile, data, path, 'exec', dont_inherit=True, optimize=_optimize,
module=fullname)`; `compile` is any fallible function of its arguments. -/
def slSourceToCode {D P N R : Type} (compile : CompileCall D P N → PyE R) (data : D) (path : P)
    (fullname : N) (optimize : Int) : PyE R :=
  compile { source := data, filename := path, mode := "exec", dontInherit := true,
            optimize, module := fullname }

end PyLean.ImportSys.Ext
