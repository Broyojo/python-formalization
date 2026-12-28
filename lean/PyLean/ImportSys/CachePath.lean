import PyLean.CoreLibs.Operator.NameCut
import PyLean.ImportSys.Base
import PyLean.UnicodeObj.TextCase
import PyLean.UnicodeObj.Repr

/-!
PEP 3147/488 cache paths, `Lib/importlib/_bootstrap_external.py` (CPython 3.15.2), on POSIX:
`path_separators` is `'/'` (`:41-49`), so the model fixes the POSIX definitions of `_path_join`
(`:131-134`) and `_path_isabs` (`:185-187`); the Windows ones (`:101-128`, `:177-182`) are not
modelled. Also `_path_split` (`:137-142`), `_path_abspath` (`:190-197`), `cache_from_source`
(`:239-296`), `source_from_cache` (`:299-336`), `_get_sourcefile` (`:339-355`), `_get_cached`
(`:358-367`) and the `ModuleSpec.cached` property (`Lib/importlib/_bootstrap.py:616-627`).

A `str` is its list of code points. `str.isalnum`, `str.lower` and `repr` are the
`UnicodeObj` models of `Objects/unicodeobject.c`. The interpreter state the code reads is `Env`:
`sys.implementation.cache_tag`, `sys.flags.optimize`, `sys.pycache_prefix` (a `str` or `None`)
and the outcome of `os.getcwd()`. `_os.stat` is not modelled: `_path_isfile` is an oracle.
-/

namespace PyLean.ImportSys.CachePath

open PyLean.ImportSys

abbrev PyE := Except Exc
/-- A `str`, as code points. -/
abbrev UStr := List Nat

/-- A literal. -/
def u (s : String) : UStr := s.toList.map Char.toNat

def SEP : Nat := 47
def DOT : Nat := 46

structure Env where
  /-- `sys.implementation.cache_tag`. -/
  tag : Option UStr
  /-- `sys.flags.optimize`. -/
  optimize : Nat
  /-- `sys.pycache_prefix`. -/
  pfx : Option UStr
  /-- `_os.getcwd()`: the working directory, or the `OSError` it raises. -/
  cwd : PyE UStr

/-- What a user `__fspath__` returns: a `str`, a `bytes`, or an object of type `tp` that is
neither. -/
inductive FsRet where
  | str (s : UStr)
  | bytes
  | other (tp : String)

/-- A `path` argument: a `str`, a `bytes`, an object of type `tp` with no `__fspath__`, or an
`os.PathLike` of type `tp` whose `__fspath__()` returns `r` or raises (user code). -/
inductive PathArg where
  | str (s : UStr)
  | bytes
  | other (tp : String)
  | pathlike (tp : String) (r : PyE FsRet)

/-- `repr(s)`. -/
def reprU (s : UStr) : UStr := UnicodeObj.unicodeRepr s

/-- `str.isalnum()`. -/
def isAlnum (s : UStr) : Bool := UnicodeObj.unicodeIsAlnum s

def toExc : PyExc → Exc
  | e => { cls := e.className, msg := e.message }

/-- `str.lower()`. -/
def lower (s : UStr) : PyE UStr :=
  match UnicodeObj.unicodeLower s with
  | .ok v => pure v
  | .error e => throw (toExc e)

def Exc.notImpl : Exc :=
  { cls := "NotImplementedError", msg := "sys.implementation.cache_tag is None" }

/-- `ValueError(text)` with a message built from code points. -/
def valueErr (msg : UStr) : Exc := .valueError (String.ofList (msg.map Char.ofNat))

/-- Index of the last `c`. -/
def rfind (c : Nat) : UStr → Option Nat
  | [] => none
  | x :: xs =>
    match rfind c xs with
    | some i => some (i + 1)
    | none => if x = c then some 0 else none

/-- `_path_split(path)`, `:137-142`: `i = max(path.rfind(p) for p in path_separators)`;
`('', path)` when `i < 0`, else `(path[:i], path[i + 1:])`. -/
def pathSplit (p : UStr) : UStr × UStr :=
  match rfind SEP p with
  | none => ([], p)
  | some i => (p.take i, p.drop (i + 1))

/-- `s.rstrip(path_separators)`. -/
def rstripSep (s : UStr) : UStr := (s.reverse.dropWhile (· == SEP)).reverse

/-- `s.lstrip(path_separators)`. -/
def lstripSep (s : UStr) : UStr := s.dropWhile (· == SEP)

/-- `_path_join(*path_parts)` (POSIX), `:131-134`:
`path_sep.join([part.rstrip(path_separators) for part in path_parts if part])`. -/
def pathJoin (parts : List UStr) : UStr :=
  [SEP].intercalate ((parts.filter (· ≠ [])).map rstripSep)

/-- `_path_isabs(path)` (POSIX), `:185-187`: `path.startswith(path_separators)`. -/
def pathIsabs (p : UStr) : Bool := p.head? == some SEP

/-- `s.removeprefix(pre)`. -/
def removePrefix (pre s : UStr) : UStr := if pre.isPrefixOf s then s.drop pre.length else s

/-- `_path_abspath(path)`, `:190-197`. -/
def pathAbspath (E : Env) (p : UStr) : PyE UStr :=
  if !pathIsabs p then do
    let p := removePrefix [DOT, SEP] p
    let c ← E.cwd
    pure (pathJoin [c, p])
  else pure p

/-- `s.rpartition('.')`. -/
def rpartitionDot (s : UStr) : UStr × UStr × UStr :=
  match rfind DOT s with
  | none => ([], [], s)
  | some i => (s.take i, [DOT], s.drop (i + 1))

/-- `os.fspath(path)` (`PyOS_FSPath`, `Modules/posixmodule.c:17371-17406`) followed by
`_path_split`, the first use of the result: `bytes` fails in `bytes.rfind('/')`. A `str` or
`bytes` passes through; otherwise `__fspath__` is looked up (none: `TypeError`), called (its
exception propagates), and a result that is neither `str` nor `bytes` is `TypeError`. The texts cut a type
name at 200 bytes (`%.200s`). -/
def fspathSplit : PathArg → PyE (UStr × UStr × UStr)
  | .str s => pure (s, pathSplit s)
  | .bytes => throw (.typeError "argument should be integer or bytes-like object, not 'str'")
  | .other tp => throw (.typeError s!"expected str, bytes or os.PathLike object, not {NameCut.cut200 (NameCut.short tp)}")
  | .pathlike tp r => do
    match ← r with
    | .str s => pure (s, pathSplit s)
    | .bytes => throw (.typeError "argument should be integer or bytes-like object, not 'str'")
    | .other rtp => throw (.typeError s!"expected {NameCut.cut200 (NameCut.short tp)}.__fspath__() to return str or bytes, not {NameCut.cut200 (NameCut.short rtp)}")

/-- The `optimization` argument: `None`, or an object whose `str()` has this outcome. -/
inductive OptArg where
  | none
  | obj (str : PyE UStr)

/-- `if head[1:2] == ':' and head[0:1] not in path_separators: head = head[2:]`, `:286-287`. -/
def driveStrip (head : UStr) : UStr :=
  if (head.drop 1).take 1 == u ":" && !(head.take 1 == [SEP]) then head.drop 2 else head

/-- `str(n)` of a non-negative `int`. -/
def natStr (n : Nat) : UStr := u (toString n)

/-- `optimization` after `:260-265`: `''` or `sys.flags.optimize` for `None`, then
`str(optimization)`. -/
def optStr (E : Env) : OptArg → PyE UStr
  | .none => pure (if E.optimize = 0 then [] else natStr E.optimize)
  | .obj r => r

/-- `cache_from_source(path, *, optimization)`, `:239-296`. -/
def cacheFromSource (E : Env) (path : PathArg) (opt : OptArg) : PyE UStr := do
  let (_, head, tail) ← fspathSplit path
  let (base, sep, rest) := rpartitionDot tail
  let tag ← match E.tag with
    | none => throw Exc.notImpl
    | some t => pure t
  let almost := (if base ≠ [] then base else rest) ++ sep ++ tag
  let o ← optStr E opt
  let almost ← if o ≠ [] then do
      if !isAlnum o then throw (valueErr (reprU o ++ u " is not alphanumeric"))
      pure (almost ++ [DOT] ++ u "opt-" ++ o)
    else pure almost
  let filename := almost ++ u ".pyc"
  match E.pfx with
  | some pfx =>
    let head ← pathAbspath E head
    let head := driveStrip head
    pure (pathJoin [pfx, lstripSep head, filename])
  | none => pure (pathJoin [head, u "__pycache__", filename])

/-- `s.count('.')`. -/
def countDot (s : UStr) : Nat := s.count DOT

/-- `s.rsplit('.', 2)[-2]` for a string with at least two dots: the part between the last two. -/
def rsplit2Mid (s : UStr) : UStr :=
  match rfind DOT s with
  | none => []
  | some i =>
    let before := s.take i
    match rfind DOT before with
    | none => before
    | some j => before.drop (j + 1)

/-- `s.partition('.')[0]`. -/
def partition0 (s : UStr) : UStr := s.takeWhile (· != DOT)

/-- The end of `source_from_cache`, `:323-336`: the checks of the file name `fname` and the
source path in directory `head`. -/
def sfcFinish (head fname : UStr) : PyE UStr := do
  let dots := countDot fname
  if !(dots == 2 || dots == 3) then
    throw (valueErr (u "expected only 2 or 3 dots in " ++ reprU fname))
  else if dots == 3 then
    let optimization := rsplit2Mid fname
    if !(u "opt-").isPrefixOf optimization then
      throw (valueErr (u "optimization portion of filename does not start with 'opt-'"))
    let level := optimization.drop 4
    if !isAlnum level then
      throw (valueErr (u "optimization level " ++ reprU optimization ++
        u " is not an alphanumeric value"))
  let base := partition0 fname
  pure (pathJoin [head, base ++ u ".py"])

/-- `source_from_cache(path)`, `:299-336`. -/
def sourceFromCache (E : Env) (path : PathArg) : PyE UStr := do
  if E.tag.isNone then throw Exc.notImpl
  let (p, head, fname) ← fspathSplit path
  let (head, found) := match E.pfx with
    | some pfx =>
      let stripped := rstripSep pfx
      if (stripped ++ [SEP]).isPrefixOf head then (head.drop stripped.length, true)
      else (head, false)
    | none => (head, false)
  let head ← if !found then do
      let (head, pycache) := pathSplit head
      if pycache != u "__pycache__" then
        throw (valueErr (u "__pycache__ not bottom-level directory in " ++ reprU p))
      pure head
    else pure head
  sfcFinish head fname

/-- `s[-3:-1]`. -/
def sliceM3M1 (s : UStr) : UStr := (s.take (s.length - 1)).drop (s.length - 3)

/-- `_get_sourcefile(bytecode_path)`, `:339-355`, for a `str`; `isFile` is
`_path_isfile` (a `stat`, whose `OSError` gives `False`; other exceptions propagate). -/
def getSourcefile (E : Env) (isFile : UStr → PyE Bool) (bp : UStr) : PyE (Option UStr) := do
  if bp.length = 0 then return none
  let (rest, _, ext) := rpartitionDot bp
  let low ← lower ext
  if rest = [] || sliceM3M1 low != u "py" then return some bp
  let sp ← match sourceFromCache E (.str bp) with
    | .ok v => pure v
    | .error e =>
      if e.cls = "NotImplementedError" || e.cls = "ValueError" then pure bp.dropLast
      else throw e
  let f ← isFile sp
  pure (some (if f then sp else bp))

/-- `s.endswith(suffix)`. -/
def endsWith (s suffix : UStr) : Bool := suffix.reverse.isPrefixOf s.reverse

/-- `_get_cached(filename)`, `:358-367` (`SOURCE_SUFFIXES = ['.py']`,
`BYTECODE_SUFFIXES = ['.pyc']` on POSIX); `NotImplementedError` from `cache_from_source` falls
off the end of the `try` and returns `None`. -/
def getCached (E : Env) (filename : UStr) : PyE (Option UStr) :=
  if endsWith filename (u ".py") then
    match cacheFromSource E (.str filename) .none with
    | .ok v => pure (some v)
    | .error e => if e.cls = "NotImplementedError" then pure none else throw e
  else if endsWith filename (u ".pyc") then pure (some filename)
  else pure none

/-- A value `ModuleSpec._cached` can hold: `None`, a `str`, the spec's origin object itself (what
`_get_cached` returns for a bytecode name), or any other object (the setter stores anything). -/
inductive CV where
  | none
  | str (s : UStr)
  | origin
  | other (tag : Nat)
  deriving DecidableEq

def CV.ofOpt : Option UStr → CV
  | Option.some s => .str s
  | Option.none => .none

/-- `ModuleSpec.origin` as `cached` reads it: `None`, a `str`, or another object `p` (as
`cache_from_source` takes it: `bytes`, an `os.PathLike`, or anything else) whose
`p.endswith(suffixes)` followed by `bool()` is `ends suffixes`, fallible: `AttributeError` without
such a method, `bytes.endswith`'s `TypeError` for a tuple of `str`, or whatever a user method and
its result's `__bool__` do. A `str` subclass is out of scope. -/
inductive Origin where
  | none
  | str (s : UStr)
  | other (p : PathArg) (ends : List String → PyE Bool)

/-- `_get_cached(filename)`, `:358-367`, for a non-`str` `filename` (the same body as `getCached`,
with each `endswith` a call on the object): a source suffix gives `cache_from_source(filename)`
(its `NotImplementedError` gives `None`), else a bytecode suffix gives `filename` itself, else
`None`. -/
def getCachedObj (E : Env) (p : PathArg) (ends : List String → PyE Bool) : PyE CV := do
  if ← ends [".py"] then
    match cacheFromSource E p .none with
    | .ok v => pure (.str v)
    | .error e => if e.cls = "NotImplementedError" then pure .none else throw e
  else if ← ends [".pyc"] then pure .origin
  else pure .none

/-- The `ModuleSpec.cached` getter, `Lib/importlib/_bootstrap.py:616-623` (after `_setup`, so
`_bootstrap_external` is set): `cached` is `_cached`, `fa` is `_set_fileattr`. Returns the value
and the new `_cached`. -/
def specCachedGet (E : Env) (cached : CV) (origin : Origin) (fa : Bool) : PyE (CV × CV) :=
  match cached with
  | .none =>
    match origin with
    | .none => pure (.none, .none)
    | .str o =>
      if fa then do
        let v ← getCached E o
        pure (CV.ofOpt v, CV.ofOpt v)
      else pure (.none, .none)
    | .other p ends =>
      if fa then do
        let v ← getCachedObj E p ends
        pure (v, v)
      else pure (.none, .none)
  | c => pure (c, c)

/-- The `ModuleSpec.cached` setter, `:625-627`: `self._cached = cached`. -/
def specCachedSet (c : CV) : CV := c

end PyLean.ImportSys.CachePath
