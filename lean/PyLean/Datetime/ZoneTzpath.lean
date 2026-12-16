import PyLean.TextLibs.PathPxModel

/-!
# `zoneinfo`'s search path and key handling (CPython 3.15.2)

`Lib/zoneinfo/_tzpath.py` (`_reset_tzpath`, `reset_tzpath`, `_parse_python_tzpath`,
`_get_invalid_paths_message`, `find_tzfile`, `_validate_tzfile_path`, `available_timezones`)
and `load_tzdata` of `Lib/zoneinfo/_common.py`, as the Linux build runs them.

Text is a list of code points (`Str`), so keys and paths may hold NUL or lone surrogates; a raised
exception is `ZExc`: the names of its class's MRO (so `except C` is a membership test, and a
subclass of a caught class is caught) and the text of its single argument.

The environment is explicit and every part of it is an arbitrary function, so every file system
and every installed (or missing) `tzdata` is one of them:

* `posixpath` is the model of `TextLibs/PathPxModel` (`isabs`, `join`, the C `normpath`,
  `relpath`); `os.sep` and `os.pathsep` are `/` and `:`.
* `os.stat` of a path (`Fs.stat`): the kind of what it reaches, or `none` for the `OSError` or
  `ValueError` (a NUL, an unencodable surrogate) that `genericpath.exists` and `isfile` catch
  (`Lib/genericpath.py:17-23`, `:37-43`); `os.path.islink` (`Fs.islink`, which catches its errors
  the same way); `os.scandir(top)` with the `entry.is_dir()` of each entry (`Fs.scandir`: an
  `OSError` there is swallowed by `os.walk`, anything else propagates); and
  `open(p, "rb").read(4)` (`Fs.head4`: the bytes, or `none` for any `Exception`).
* `importlib.resources`: each call (`files`, `joinpath`, `is_dir`, `open`, iteration over the
  `zones` text file, `close`) succeeds or raises an arbitrary exception.
* `os.environ.get("PYTHONTZPATH")`, `sysconfig.get_config_var("TZPATH")` (which can raise), and
  `warnings.warn(msg, InvalidTZPathWarning, stacklevel=n)`, which records the call and either
  returns or raises (the `"error"` filter raises `InvalidTZPathWarning(msg)`).

Scope limits, stated: keys, paths and the `str` values handled are exact `str` (or, for
`_validate_tzfile_path`, exact `bytes`); a `str` subclass with its own `startswith`, `__len__`,
`split` or `__format__` is out of scope, as are `os.PathLike` keys. `sysconfig` gives `None` or a
`str`. No audit hook is installed (`os.walk` and `os.scandir` call `sys.audit`), and
`from importlib import resources` and `import warnings` succeed. Type names in `os.fspath`'s
messages are at most 200 characters (`%.200s`). Windows (`ntpath`, `os.sep == "\\"`, the
`key.replace(os.sep, "/")` of `_tzpath.py:167-168`) is not modelled: the pod is Linux.
`BaseException`s that are not `Exception`s (`KeyboardInterrupt`) are out of scope where the code
catches `Exception`.
-/

namespace PyLean.Datetime.Zone.Tzpath

open PyLean PyLean.TextLibs.Path

/-- A `str`, as code points. -/
abbrev Str := List Nat

/-- A raised exception: its class's MRO (class first) and the text of `args[0]` (empty when there
are no arguments). -/
structure ZExc where
  mro : List String
  msg : Str
  deriving Repr, DecidableEq, Inhabited

/-- An exception, or the model's walk running out of fuel (never a Python outcome). -/
inductive ZErr where
  | exc (e : ZExc)
  | fuel
  deriving Repr, DecidableEq, Inhabited

abbrev ZPy (α : Type) := Except ZErr α

instance {α : Type} [DecidableEq α] : DecidableEq (ZPy α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b =>
    if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- `isinstance(e, cls)`. -/
def ZErr.isa (e : ZErr) (cls : String) : Bool :=
  match e with
  | .exc x => x.mro.contains cls
  | .fuel => false

def strOf (s : String) : Str := s.toList.map Char.toNat

def mkExc (mro : List String) (msg : Str) : ZErr := .exc ⟨mro, msg⟩

def valueErr (m : Str) : ZErr := mkExc ["ValueError", "Exception", "BaseException"] m
def typeErr (m : Str) : ZErr := mkExc ["TypeError", "Exception", "BaseException"] m

/-- The MRO of the built-in classes the shared path models raise. -/
def pyMro (c : String) : List String :=
  if c == "TypeError" || c == "ValueError" || c == "AttributeError" then [c, "Exception", "BaseException"]
  else if c == "UnicodeEncodeError" || c == "UnicodeDecodeError" then
    [c, "UnicodeError", "ValueError", "Exception", "BaseException"]
  else if c == "OSError" then [c, "Exception", "BaseException"]
  else if osClasses.contains c then [c, "OSError", "Exception", "BaseException"]
  else [c, "Exception", "BaseException"]

/-- An exception of the shared `posixpath` model. -/
def ofPyExc : PyExc → ZErr
  | .modelFuel => .fuel
  | e => mkExc (pyMro e.className) (strOf e.message)

def liftPy {α : Type} (r : Py α) : ZPy α :=
  match r with
  | .ok a => .ok a
  | .error e => .error (ofPyExc e)

/-! ### Paths -/

/-- `posixpath.isabs` of a `str`, `Lib/posixpath.py:62-66`: `s.startswith('/')`. -/
def isabsS (s : Str) : Bool := startsWithL s [47]

/-- `posixpath.join(a, b)` of two `str`s, `Lib/posixpath.py:73-93`. -/
def joinS (a b : Str) : Str :=
  if b.head? == some 47 || a.isEmpty then b
  else if a.getLast? == some 47 then a ++ b
  else a ++ [47] ++ b

/-! ### `_get_invalid_paths_message`, `_tzpath.py:66-75` -/

def indentPrefix : Str := strOf "\n    "

def invalidMsg (tzpaths : List Str) : Str :=
  let invalidPaths := tzpaths.filter (fun p => !isabsS p)                    -- :67
  let indented := indentPrefix ++ List.intercalate indentPrefix invalidPaths  -- :69-70
  strOf "Paths should be absolute but found the following relative paths:" ++ indented

/-! ### `_parse_python_tzpath`, `_tzpath.py:43-63` -/

/-- A call `warnings.warn(msg, InvalidTZPathWarning, stacklevel=stacklevel)`. -/
structure Warn where
  msg : Str
  stacklevel : Int
  deriving Repr, DecidableEq, Inhabited

/-- `warnings.warn(msg, InvalidTZPathWarning, stacklevel=n)`: `none` when it returns (shown,
recorded or ignored), or the exception it raises. -/
abbrev WarnFn := Str → Int → Option ZExc

def warnPrefix : Str := strOf "Invalid paths specified in PYTHONTZPATH environment variable. "

/-- `env_var` is `None` (`none`) or a `str`. The result and the `warnings.warn` calls made. -/
def parseTzpath (warn : WarnFn) (envVar : Option Str) (stacklevel : Int) :
    ZPy (List Str) × List Warn :=
  match envVar with
  | none => (.ok [], [])                                                     -- :44-45
  | some ev =>
    if ev.isEmpty then (.ok [], [])                                          -- :44-45
    else
      let rawTzpath := ev.splitOn 58                                         -- :47
      let newTzpath := rawTzpath.filter isabsS                               -- :48
      if newTzpath.length != rawTzpath.length then                           -- :51
        let msg := invalidMsg rawTzpath                                      -- :54
        let w : Warn := ⟨warnPrefix ++ msg, stacklevel⟩                      -- :56-61
        match warn w.msg w.stacklevel with
        | none => (.ok newTzpath, [w])
        | some e => (.error (.exc e), [w])
      else (.ok newTzpath, [])                                               -- :63

/-! ### `_reset_tzpath`, `reset_tzpath`, `_tzpath.py:5-40` -/

/-- What `__fspath__` returned: a `str`, a `bytes`, or an object of another type (its name). -/
inductive FspRes where
  | str (s : Str)
  | bytes (b : Str)
  | bad (tyName : String)
  deriving Repr, DecidableEq, Inhabited

/-- An element of `to`: a `str`, a `bytes`, an `os.PathLike` (class name, and what its
`__fspath__` returns or raises), or any other object (class name). -/
inductive Item where
  | str (s : Str)
  | bytes (b : Str)
  | pathlike (cls : String) (r : Except ZExc FspRes)
  | other (cls : String)
  deriving Repr, Inhabited

/-- `os.fspath(p)`, `PyOS_FSPath` (`Modules/posixmodule.c`): a `str` or `bytes` as it is,
`__fspath__`'s result checked, any other object a `TypeError`. -/
def fspathI : Item → ZPy PV
  | .str s => .ok ⟨false, s⟩
  | .bytes b => .ok ⟨true, b⟩
  | .other c => .error (typeErr (strOf s!"expected str, bytes or os.PathLike object, not {c}"))
  | .pathlike c r =>
    match r with
    | .error e => .error (.exc e)
    | .ok (.str s) => .ok ⟨false, s⟩
    | .ok (.bytes b) => .ok ⟨true, b⟩
    | .ok (.bad t) =>
      .error (typeErr (strOf s!"expected {c}.__fspath__() to return str or bytes, not {t}"))

/-- The `to` argument:
* `none`: `None`;
* `strBytes ty r`: an instance of `str` or `bytes`, with `str(type(to))` and what `repr(to)`
  returns or raises;
* `iterFail e`: `iter(to)` raises `e` (a non-iterable gives `TypeError`);
* `iter items stop`: iterating yields `items`, then `next` raises `stop` (`none`: it stops). -/
inductive ToArg where
  | none
  | strBytes (ty : Str) (repr : Except ZExc Str)
  | iterFail (e : ZExc)
  | iter (items : List Item) (stop : Option ZExc)
  deriving Inhabited

/-- What `_reset_tzpath` reads when `to` is `None`. -/
structure REnv where
  /-- `os.environ.get("PYTHONTZPATH", None)`. -/
  environ : Option Str
  /-- `sysconfig.get_config_var("TZPATH")`: `None`, a `str`, or the exception. -/
  configVar : Except ZExc (Option Str)
  warn : WarnFn

def mustBeListMsg (ty r : Str) : Str :=
  strOf "tzpaths must be a list or tuple, " ++ (strOf "not " ++ ty ++ strOf ": " ++ r)

def elemsMsg : Str :=
  strOf ("All elements of a tzpath sequence must be strings or " ++
    "os.PathLike objects which convert to strings.")

/-- `[os.fspath(p) for p in tzpaths]`, `_tzpath.py:16`: each element converted as it is yielded,
then the exception that ends the iteration, if any. -/
def fspathAll (items : List Item) (stop : Option ZExc) : ZPy (List PV) :=
  match items.mapM fspathI with
  | .error e => .error e
  | .ok ps =>
    match stop with
    | some e => .error (.exc e)
    | none => .ok ps

/-- `_reset_tzpath(to, stacklevel)`: the new `TZPATH` (the global is assigned only on success,
at :32) and the warnings issued. -/
def resetTzpath (env : REnv) (to : ToArg) (stacklevel : Int) : ZPy (List Str) × List Warn :=
  match to with
  | .strBytes ty r =>                                                        -- :10-14
    match r with
    | .error e => (.error (.exc e), [])
    | .ok rs => (.error (typeErr (mustBeListMsg ty rs)), [])
  | .iterFail e => (.error (.exc e), [])                                     -- :16
  | .iter items stop =>
    match fspathAll items stop with                                          -- :16
    | .error e => (.error e, [])
    | .ok ps =>
      if !ps.all (fun p => !p.isb) then (.error (typeErr elemsMsg), [])     -- :17-21
      else
        let ss := ps.map (·.s)
        if !ss.all isabsS then (.error (valueErr (invalidMsg ss)), [])       -- :23-24
        else (.ok ss, [])                                                    -- :25, :32
  | .none =>
    match env.environ with                                                   -- :27
    | some v => parseTzpath env.warn (some v) stacklevel                     -- :30
    | none =>
      match env.configVar with                                               -- :28-29
      | .error e => (.error (.exc e), [])
      | .ok cv => parseTzpath env.warn cv stacklevel                         -- :30

/-- The global `TZPATH` after a call: unchanged when it raised. -/
def newTzpath (old : List Str) (r : ZPy (List Str)) : List Str :=
  match r with
  | .ok t => t
  | .error _ => old

/-- `reset_tzpath(to)`, `_tzpath.py:35-40`: `_reset_tzpath(to)`, whose `stacklevel` is 4. -/
def resetTzpathPublic (env : REnv) (to : ToArg) : ZPy (List Str) × List Warn :=
  resetTzpath env to 4

/-! ### `_validate_tzfile_path`, `find_tzfile`, `_tzpath.py:78-112` -/

/-- `_TEST_PATH = os.path.normpath(os.path.join("_", "_"))[:-1]`, `_tzpath.py:89`. -/
def testPath : Str := (normpathC (joinS [95] [95])).dropLast

/-- `f"{path}"` of a `str` (itself) or a `bytes` (`str(b)`, its `repr`). -/
def fmtKey (k : PV) : Str := if k.isb then bytesReprNt k.s else k.s

def absMsg (k : PV) : Str := strOf "ZoneInfo keys may not be absolute paths, got: " ++ fmtKey k
def normMsg (k : PV) : Str := strOf "ZoneInfo keys must be normalized relative paths, got: " ++ fmtKey k
def subdirMsg (k : PV) : Str :=
  strOf "ZoneInfo keys must refer to subdirectories of TZPATH, got: " ++ fmtKey k

/-- `_validate_tzfile_path(path, _base)`, `_tzpath.py:92-112`, for a `str` or `bytes` key and a
`str` base. -/
def validate (path : PV) (base : Str) : ZPy Unit := do
  if ← liftPy (isabsP (.val path)) then                                     -- :93
    throw (valueErr (absMsg path))                                           -- :94-96
  let newPath ← liftPy (normpathPx path)                                     -- :102
  if newPath.s.length != path.s.length then                                  -- :103
    throw (valueErr (normMsg path))                                          -- :104-106
  let joined ← liftPy (joinP (.val ⟨false, base⟩) [.val newPath])            -- :108
  let resolved ← liftPy (normpathPx joined)                                  -- :108
  if !startsWithL resolved.s base then                                       -- :109
    throw (valueErr (subdirMsg path))                                        -- :110-112

/-- The kind of what `os.stat` reaches. -/
inductive Kind where
  | reg
  | dir
  | other
  deriving Repr, DecidableEq, Inhabited

/-- `os.scandir(top)` with `entry.is_dir()` of each entry (an `OSError` of `is_dir` is `False`,
`Lib/os.py:397-405`): the entries in order, an `OSError` (anywhere in the scan), or another
exception. -/
inductive ScanRes where
  | ok (entries : List (Str × Bool))
  | oserr
  | exc (e : ZExc)
  deriving Repr, Inhabited

/-- The file system, as the module's calls see it. -/
structure Fs where
  stat : Str → Option Kind
  islink : Str → Bool
  scandir : Str → ScanRes
  head4 : Str → Option Str

/-- `os.path.isfile`, `Lib/genericpath.py:37-43`. -/
def isfileG (fs : Fs) (p : Str) : Bool := fs.stat p == some .reg

/-- `os.path.exists`, `Lib/genericpath.py:17-23`. -/
def existsG (fs : Fs) (p : Str) : Bool := (fs.stat p).isSome

/-- The loop of `find_tzfile`, `_tzpath.py:81-86`. -/
def findLoop (fs : Fs) (key : PV) : List Str → ZPy (Option Str)
  | [] => .ok none
  | sp :: rest => do
    let filepath ← liftPy (joinP (.val ⟨false, sp⟩) [.val key])               -- :82
    if isfileG fs filepath.s then return some filepath.s                       -- :83-84
    findLoop fs key rest

/-- `find_tzfile(key)`, `_tzpath.py:78-86`, with the global `TZPATH`. -/
def findTzfile (fs : Fs) (tzpath : List Str) (key : PV) : ZPy (Option Str) := do
  validate key testPath                                                      -- :80
  findLoop fs key tzpath

/-! ### `available_timezones`, `_tzpath.py:118-185` -/

/-- The `tzdata` package's `zones` resource: `resources.files("tzdata")` (with its import),
`.joinpath("zones")`, `.open("r", encoding="utf-8")`, the lines iteration yields, the exception
that then ends it, and `close()` in `__exit__`. -/
structure TzdataEnv where
  files : Option ZExc
  joinpath : Option ZExc
  openR : Option ZExc
  lines : List Str
  iterEnd : Option ZExc
  close : Option ZExc
  deriving Inhabited

structure AEnv where
  fs : Fs
  tzdata : TzdataEnv
  /-- The `posixpath` operating system `relpath` runs with. -/
  px : PxOs
  /-- Bound on the directories the model's `os.walk` visits (Python has none). -/
  fuel : Nat

/-- `set.add`. -/
def setAdd (l : List Str) (x : Str) : List Str := if x ∈ l then l else l ++ [x]

/-- `str.strip()`, `do_strip` with `Py_UNICODE_ISSPACE`. -/
def stripS (s : Str) : Str := rstrip UnicodeObj.isSpace (s.dropWhile UnicodeObj.isSpace)

/-- `except (ImportError, FileNotFoundError)`, `_tzpath.py:140`. -/
def tzCaught (e : ZErr) : Bool := e.isa "ImportError" || e.isa "FileNotFoundError"

/-- The `for zone in f` loop, `_tzpath.py:136-139`. -/
def addZones (acc : List Str) (lines : List Str) : List Str :=
  lines.foldl (fun acc z => let z := stripS z; if z.isEmpty then acc else setAdd acc z) acc

/-- The `try` statement, `_tzpath.py:133-141`: `valid_zones` after it. An exception in the loop
leaves the zones already added; `__exit__`'s `close()` raising replaces the exception. -/
def readZones (t : TzdataEnv) : ZPy (List Str) :=
  let body : List Str × Option ZErr :=
    match t.files with
    | some e => ([], some (.exc e))                                          -- :134
    | none =>
      match t.joinpath with
      | some e => ([], some (.exc e))                                        -- :134
      | none =>
        match t.openR with
        | some e => ([], some (.exc e))                                      -- :135
        | none =>
          let zs := addZones [] t.lines                                      -- :136-139
          match t.close with
          | some c => (zs, some (.exc c))
          | none => (zs, t.iterEnd.map .exc)
  match body.2 with
  | none => .ok body.1
  | some e => if tzCaught e then .ok body.1 else .error e                    -- :140-141

/-- `valid_key(fpath)`, `_tzpath.py:143-148`. -/
def validKey (fs : Fs) (fpath : Str) : Bool := fs.head4 fpath == some [84, 90, 105, 102]

/-- A triple `os.walk` yields. -/
abbrev Triple := Str × List Str × List Str

/-- `os.walk(top)`, `Lib/os.py:315-447`, top-down, `onerror=None`, `followlinks=False`: the stack
(its top first), the triples yielded so far, and the exception it ends with. `hook root dirs` is
what the caller leaves in `dirnames` after the `yield`. -/
def walkGo (fs : Fs) (hook : Str → List Str → List Str) :
    Nat → List Str → List Triple → List Triple × Option ZErr
  | _, [], acc => (acc, none)                                                -- :379
  | 0, _ :: _, acc => (acc, some .fuel)
  | n + 1, top :: rest, acc =>                                               -- :380
    match fs.scandir top with                                                -- :394-396
    | .exc e => (acc, some (.exc e))
    | .oserr => walkGo fs hook n rest acc                                    -- :429-432
    | .ok es =>
      let dirs := (es.filter (·.2)).map (·.1)                                -- :407-408
      let nondirs := (es.filter (fun e => !e.2)).map (·.1)                   -- :409-410
      let dirs := hook top dirs                                              -- :436
      let acc := acc ++ [(top, dirs, nondirs)]
      let pre := joinS top []                                                -- :439
      -- :440-447: pushed in reverse, so popped in order
      let subs := (dirs.map (pre ++ ·)).filter (fun p => !fs.islink p)
      walkGo fs hook n (subs ++ rest) acc

/-- `list.remove(x)` guarded by `x in list`, `_tzpath.py:158-161`. -/
def removeIf (l : List Str) (x : Str) : List Str := if l.contains x then l.erase x else l

/-- What `available_timezones` leaves in `dirnames`, `_tzpath.py:155-161`. -/
def pruneHook (tzRoot root : Str) (dirs : List Str) : List Str :=
  if root == tzRoot then removeIf (removeIf dirs (strOf "right")) (strOf "posix") else dirs

/-- `os.path.relpath(fpath, start=tz_root)` of two `str`s. -/
def relKey (px : PxOs) (fpath tzRoot : Str) : ZPy Str := do
  let k ← liftPy (relpathPx px (.val ⟨false, fpath⟩) (some (.val ⟨false, tzRoot⟩)))
  return k.s

/-- The `for file in files` loop, `_tzpath.py:163-174`. -/
def fileLoop (env : AEnv) (tzRoot root : Str) : List Str → List Str → ZPy (List Str)
  | [], vz => .ok vz
  | file :: rest, vz => do
    let fpath := joinS root file                                             -- :164
    let key ← relKey env.px fpath tzRoot                                     -- :166
    if key.isEmpty || vz.contains key then fileLoop env tzRoot root rest vz  -- :170-171
    else if validKey env.fs fpath then                                       -- :173
      fileLoop env tzRoot root rest (setAdd vz key)                          -- :174
    else fileLoop env tzRoot root rest vz

/-- The body of `for root, dirnames, files in os.walk(tz_root)` over the triples. -/
def tripleLoop (env : AEnv) (tzRoot : Str) : List Triple → List Str → ZPy (List Str)
  | [], vz => .ok vz
  | (root, _, files) :: rest, vz => do
    let vz ← fileLoop env tzRoot root files vz
    tripleLoop env tzRoot rest vz

/-- One `tz_root`, `_tzpath.py:151-174`. The walk is lazy: an exception of the loop body at a
triple comes before any exception the walk raises later. -/
def scanRoot (env : AEnv) (vz : List Str) (tzRoot : Str) : ZPy (List Str) :=
  if !existsG env.fs tzRoot then .ok vz                                      -- :151-152
  else
    let (ts, err) := walkGo env.fs (pruneHook tzRoot) env.fuel [tzRoot] []   -- :154
    match tripleLoop env tzRoot ts vz with
    | .error e => .error e
    | .ok vz =>
      match err with
      | some e => .error e
      | none => .ok vz

def posixrules : Str := strOf "posixrules"
def localtime : Str := strOf "localtime"

/-- `available_timezones()`, `_tzpath.py:118-185`, with the global `TZPATH`. The set is a list
without repeats (its order is not observable). -/
def availableTimezones (env : AEnv) (tzpath : List Str) : ZPy (List Str) := do
  let vz ← readZones env.tzdata                                              -- :129-141
  let vz ← tzpath.foldlM (scanRoot env) vz                                   -- :150-174
  let vz := if vz.contains posixrules then vz.erase posixrules else vz       -- :176-179
  let vz := if vz.contains localtime then vz.erase localtime else vz         -- :180-183
  return vz

/-! ### `load_tzdata`, `_common.py:4-29` -/

/-- `importlib.resources` for `load_tzdata`: `files(package_name)`, `.joinpath(resource_name)`,
`.is_dir()`, `.open("rb")` (a file object, by number), each of which may raise. -/
structure LEnv where
  files : Str → Option ZExc
  joinpath : Str → Str → Option ZExc
  isDir : Str → Str → Except ZExc Bool
  openRb : Str → Str → Except ZExc Nat

def ldCaught (e : ZErr) : Bool :=
  e.isa "ImportError" || e.isa "FileNotFoundError" || e.isa "UnicodeEncodeError" ||
    e.isa "IsADirectoryError"

/-- `IsADirectoryError()`, `_common.py:15`. -/
def isADirErr : ZErr := mkExc ["IsADirectoryError", "OSError", "Exception", "BaseException"] []

def zoneNotFound (m : Str) : ZErr :=
  mkExc ["ZoneInfoNotFoundError", "KeyError", "LookupError", "Exception", "BaseException"] m

def pkgOf (key : Str) : Str := List.intercalate [46] (strOf "tzdata.zoneinfo" :: (key.splitOn 47).dropLast)
def resOf (key : Str) : Str := (key.splitOn 47).getLastD []

/-- The `try` body, `_common.py:11-16`. -/
def loadBody (env : LEnv) (pkg res : Str) : ZPy Nat := do
  if let some e := env.files pkg then throw (.exc e)                        -- :12
  if let some e := env.joinpath pkg res then throw (.exc e)                 -- :12
  let d ← match env.isDir pkg res with                                      -- :14
    | .ok b => pure b
    | .error e => throw (.exc e)
  if d then throw isADirErr                                                 -- :15
  match env.openRb pkg res with                                             -- :16
  | .ok h => pure h
  | .error e => throw (.exc e)

/-- `load_tzdata(key)`, `_common.py:4-29`, for a `str` key. -/
def loadTzdata (env : LEnv) (key : Str) : ZPy Nat :=
  let components := key.splitOn 47                                          -- :7
  let packageName := List.intercalate [46] (strOf "tzdata.zoneinfo" :: components.dropLast)  -- :8
  let resourceName := components.getLastD []                                -- :9
  match loadBody env packageName resourceName with
  | .ok h => .ok h
  | .error e =>
    if ldCaught e then .error (zoneNotFound (strOf "No time zone found with key " ++ key))  -- :17-29
    else .error e

end PyLean.Datetime.Zone.Tzpath
