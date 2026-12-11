import PyLean.ImportSys.MetaMsg

/-!
`importlib.metadata` (CPython 3.15.2), the remaining bodies of `__init__.py`:
`DistributionFinder.Context.__init__` (`:779-780`), `PathDistribution.__init__` (`:1013-1018`),
`Distribution._normalized_name` (`:563-566`), `PathDistribution._normalized_name`
(`:1037-1047`), `Distribution.files` (`:583-624`) with `_read_files_egginfo_installed`
(`:633-659`), `entry_points` (`:1113-1125`), `packages_distributions` (`:1147-1161`),
`_top_level_inferred` (`:1200-1206`), and `diagnose.inspect`/`run` (`diagnose.py:6-17`).

Externals (`MX6`): module globals read at call time (`LOAD_GLOBAL`, so a replaced
`distributions` or `_unique` is what runs), `pathlib`/`PackagePath` construction and attribute
stores, `int()`, `csv` (a parser state machine fed one line at a time, `Modules/_csv.c`),
`print`, `sys.path`, `isinstance`, a set's iteration order (hash-seed dependent).

Scope (stated limits, as `MetaDist.lean`): the class of `self` does not override the concrete
methods these bodies call by name (`_read_files_*`, `_name_from_stem`); `read_text` returns a
`str` or `None` (a truthy non-`str` result's lines are `MM.linesOther`); the module's own
classes (`EntryPoints`, `Prepared`, `Distribution`) and helper functions (`_top_level_declared`,
`_top_level_inferred`, `_get_toplevel_name`) are not replaced.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `csv.reader`'s parser (`Modules/_csv.c`, the default `excel` dialect): its state between
lines, one line fed (a completed record or not; `csv.Error` for a field past the limit), the end
of input (a pending record), and the error for an item that is not a `str`. -/
structure CsvM (σ O : Type) where
  start : σ
  feed : σ → UStr → Except (PE O) (σ × Option (List UStr))
  eof : σ → Option (List UStr)
  notStr : V O → PE O

/-- The externals of these bodies. -/
structure MX6 (S O : Type) where
  /-- `LOAD_GLOBAL name` in `importlib.metadata` (`NameError` when missing). -/
  glob : String → R S O (V O)
  /-- `isinstance(obj, cls)` (a class's `__instancecheck__` may run). -/
  isinst : V O → V O → R S O Bool
  /-- A `PackagePath`'s `parts` and `str()` as `_get_toplevel_name` reads them (pathlib). -/
  ppOf : V O → R S O PPath
  /-- The iteration order of a `set` of `str` built by adding these (distinct) in order. -/
  setOrder : List UStr → List UStr
  /-- `PackagePath(name)` (pathlib's parse). -/
  mkPP : V O → R S O (V O)
  /-- A new `FileHash` whose `mode` and `value` are given (its `__init__` is `fileHash`). -/
  mkFH : UStr → UStr → R S O (V O)
  /-- `obj.attr = value`. -/
  setattr : V O → String → V O → R S O Unit
  /-- `int(x)` (`ValueError "invalid literal for int() with base 10: ..."`). -/
  intOf : V O → R S O (V O)
  /-- `import csv` inside `make_files`. -/
  impCsv : R S O Unit
  /-- `print(*args, end=end)` (`str()` of each argument; writes to `sys.stdout`). -/
  print : List (V O) → UStr → R S O Unit
  /-- `sys.path` (`AttributeError` when deleted). -/
  sysPath : R S O (V O)

/-! ### `Context.__init__`, `PathDistribution.__init__` -/

/-- `DistributionFinder.Context.__init__(self, **kwargs)`, `:779-780`: `vars(self).update(kwargs)`
on the instance dictionary at `CD self`. -/
def ctxInit (CD : V O → Lens S (List (String × V O))) (self : V O) (kwargs : List (String × V O)) :
    R S O (V O) := do
  let cur ← rdL (CD self)
  wrL (CD self) (dictUpdate cur kwargs)
  pure .none

/-- `PathDistribution.__init__(self, path)`, `:1013-1018`: `self._path = path` (the instance
attribute at `PD self`). -/
def pdInit (PD : V O → Lens S (Option (V O))) (self path : V O) : R S O (V O) := do
  wrL (PD self) (some path)
  pure .none

/-- `PathDistribution.read_text(filename)` reading `self._path` from the instance (`AttributeError`
when it was never set), then `pdReadText`. -/
def pdReadTextSelf (d : D S O) (PD : V O → Lens S (Option (V O))) (self filename : V O) : R S O (V O) := do
  match ← rdL (PD self) with
  | some p => pdReadText d p filename
  | none => RE.raise (mkE "AttributeError" "'PathDistribution' object has no attribute '_path'")

/-! ### `_normalized_name` -/

/-- `while "__" in value: value = value.replace("__", "_")` (`Prepared.normalize`, `:966-968`) on
any value: an exact `str` without user code, another object through `in` and `replace`. -/
def condenseV (d : D S O) (T : Ext S O) : Nat → V O → R S O (V O)
  | 0, _ => RE.raise fuelE
  | n + 1, v => do
    let has ← match v with
      | .str s => pure (hasUU s)
      | o => T.contains (.str [95, 95]) o
    if has then do
      let v' ← match v with
        | .str s => pure (V.str (replUU s))
        | o => callm d o "replace" [.str [95, 95], .str [95]]
      condenseV d T n v'
    else pure v

/-- `Prepared.normalize(name)`, `:957-969`, on any value: `name.lower().replace("-", "_")
.replace(".", "_")` (each an exact `str` method, or a call through the dispatcher), then the
loop. -/
def normalizeV (d : D S O) (T : Ext S O) (fuel : Nat) (name : V O) : R S O (V O) := do
  let v1 ← match name with
    | .str s => pure (V.str (lowerS s))
    | v => callm d v "lower" []
  let v2 ← match v1 with
    | .str s => pure (V.str (replaceCh 45 95 s))
    | v => callm d v "replace" [.str [45], .str [95]]
  let v3 ← match v2 with
    | .str s => pure (V.str (replaceCh 46 95 s))
    | v => callm d v "replace" [.str [46], .str [95]]
  condenseV d T fuel v3

/-- `Distribution._normalized_name`, `:563-566`: `Prepared.normalize(self.name)`. -/
def distNormName (d : D S O) (T : Ext S O) (fuel : Nat) (self : V O) : R S O (V O) := do
  let n ← d.getattr self "name"
  normalizeV d T fuel n

/-- `PathDistribution._normalized_name`, `:1037-1047`: `stem = os.path.basename(str(self._path))`
(`str()` may raise; `basename` of the `str` without user code), then
`pass_none(Prepared.normalize)(self._name_from_stem(stem))` (`None` passes through, a name is
normalized) `or super()._normalized_name` (`distNormName`, run when the first is `None` or `''`). -/
def pdNormName (d : D S O) (T : Ext S O) (fuel : Nat) (self : V O) : R S O (V O) := do
  let p ← d.getattr self "_path"
  let s ← T.strOf p
  let stem := basename s
  match nameFromStem stem with
  | some n => if normalize n ≠ [] then pure (.str (normalize n)) else distNormName d T fuel self
  | none => distNormName d T fuel self

/-! ### `Distribution.files` -/

/-- What `_read_files_egginfo_installed` returns: `None`, or the lazy
`map('"{}"'.format, paths)` over the generator `paths` (`subdir`, the lines still to read). -/
def egginfoInstalled (d : D S O) (M : MM S O) (self : V O) : R S O (Option (V O × List UStr)) := do
  let text ← readText d self "installed-files.txt"
  let subdir ← getattrDflt d self "_path"
  if !(← d.truth text) then pure none
  else if !(← d.truth subdir) then pure none
  else do
    let lines ← match text with
      | .str s => pure (splitlinesS s)
      | v => M.linesOther v
    pure (some (subdir, lines))

/-- One item of the generator `paths` (`:652-658`): `(subdir / name).resolve().relative_to(
self.locate_file('').resolve(), walk_up=True).as_posix()` in evaluation order (the callee
`relative_to` read before its argument is computed); a `StopIteration` is `RuntimeError`. -/
def eggPath (d : D S O) (T : Ext S O) (self subdir : V O) (name : UStr) : R S O (V O) :=
  genGuard (do
    let p1 ← T.binop "/" subdir (.str name)
    let p2 ← callm d p1 "resolve" []
    let rt ← d.getattr p2 "relative_to"
    let lf ← callm d self "locate_file" [.str []]
    let lr ← callm d lf "resolve" []
    let p3 ← d.call rt [lr] [("walk_up", .bool true)]
    callm d p3 "as_posix" [])

/-- The iterator `csv.reader` reads lines from: a list of `str` (`splitlines`' result, or the
characters of a false `str`), the `map` of `_read_files_egginfo_installed`, or `iter()` of any
other object. -/
inductive LSrc (O : Type) where
  | lines (ls : List UStr)
  | egg (self subdir : V O) (ls : List UStr)
  | obj (it : V O)

/-- `PyIter_Next` on that source: the next item (an `str` line, or anything from an object), its
end (a `StopIteration` cleared). The `map`'s item is `'"{}"'.format(path)`: `format(path, '')`
between quotes. -/
def srcPull (d : D S O) (T : Ext S O) : LSrc O → R S O (Option (V O × LSrc O))
  | .lines [] => pure none
  | .lines (l :: r) => pure (some (.str l, .lines r))
  | .egg _ _ [] => pure none
  | .egg self subdir (n :: r) => do
    let p ← eggPath d T self subdir n
    let s ← fmtS d p
    pure (some (.str ([34] ++ s ++ [34]), .egg self subdir r))
  | .obj it => do
    match ← pyNext (d.next it) with
    | none => pure none
    | some x => pure (some (x, .obj it))

/-- `next()` of `csv.reader(lines)` (`Reader_iternext`): lines pulled and fed to the parser until
a record completes; an item that is not a `str` is `csv.Error`; the end of input gives the
pending record, if any, else the end. -/
def csvRow {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (C : CsvM σ O) :
    Nat → LSrc O → σ → R S O (Option (List UStr) × LSrc O × σ)
  | 0, _, _ => RE.raise fuelE
  | n + 1, src, cs => do
    match ← srcPull d T src with
    | none => pure (C.eof cs, src, C.start)
    | some (x, src') => match strCodes M x with
      | none => RE.raise (C.notStr x)
      | some l => match C.feed cs l with
        | .error e => RE.raise e
        | .ok (cs', some row) => pure (some row, src', cs')
        | .ok (cs', none) => csvRow d M T C n src' cs'

/-- The truth of a value: an exact `str` or `None` without user code, anything else `bool()`. -/
def truthV (d : D S O) : V O → R S O Bool
  | .str s => pure (s ≠ [])
  | .none => pure false
  | v => d.truth v

/-- `def make_file(name, hash=None, size_str=None)` (`:599`). -/
def sigMakeFile : Sig O :=
  { qn := "Distribution.files.<locals>.make_file", pos := [("name", none), ("hash", some .none), ("size_str", some .none)] }

/-- `make_file(name, hash=None, size_str=None)`, `:599-604`: `PackagePath(name)`; `result.hash =
FileHash(hash) if hash else None`; `result.size = int(size_str) if size_str else None`;
`result.dist = self`. -/
def makeFile (d : D S O) (X : MX6 S O) (self name hash size : V O) : R S O (V O) := do
  let r ← X.mkPP name
  let hv ← if ← truthV d hash then (match hash with
      | .str h => let (m, v) := fileHash h; X.mkFH m v
      | _ => RE.raise (mkE "AttributeError" "~partition"))
    else pure .none
  X.setattr r "hash" hv
  let sz ← if ← truthV d size then X.intOf size else pure .none
  X.setattr r "size" sz
  X.setattr r "dist" self
  pure r

/-- One `next()` of `filter(lambda path: path.locate().exists(), starmap(make_file, reader))`
(`filter_next`, `starmap_next`): a record, `make_file(*record)` (bound: a wrong field count is
the binding `TypeError`), then the predicate `path.locate().exists()` and its truth; a false one
reads on. -/
def filesStep {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O)
    (fuel : Nat) : Nat → LSrc O → σ → R S O (Option (V O) × LSrc O × σ)
  | 0, _, _ => RE.raise fuelE
  | n + 1, src, cs => do
    let (row, src', cs') ← csvRow d M T C fuel src cs
    match row with
    | none => pure (none, src', cs')
    | some fields => do
      let r ← callBound sigMakeFile (fields.map V.str) [] (fun b =>
        makeFile d X self (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none))
      let loc ← ppLocate d r
      let ex ← callm d loc "exists" []
      if ← d.truth ex then pure (some r, src', cs')
      else filesStep d M T X C self fuel n src' cs'

/-- `list(...)` of that filter (`list_extend`): steps until the end; a `StopIteration` from any
stage is the end too (`PyIter_Next`), any other exception propagates. -/
def filesDrain {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O)
    (fuel : Nat) : Nat → LSrc O → σ → List (V O) → R S O (List (V O))
  | 0, _, _, _ => RE.raise fuelE
  | n + 1, src, cs, acc => do
    let r ← catchC "StopIteration" (filesStep d M T X C self fuel fuel src cs) (fun _ => pure (none, src, cs))
    match r with
    | (none, _, _) => pure acc
    | (some x, src', cs') => filesDrain d M T X C self fuel n src' cs' (acc ++ [x])

/-- The value the `or` chain hands to `make_files`. -/
inductive FilesSrc (O : Type) where
  | val (v : V O)
  | lines (ls : List UStr)
  | egg (subdir : V O) (ls : List UStr)

/-- The truth of an operand of `self._read_files_distinfo() or ...`: a list of lines is true when
non-empty, a false value returned as it is has its truth tested again. -/
def srcTruth (d : D S O) : V O ⊕ List UStr → R S O Bool
  | .inl v => d.truth v
  | .inr ls => pure (ls ≠ [])

def ofSum : V O ⊕ List UStr → FilesSrc O
  | .inl v => .val v
  | .inr ls => .lines ls

/-- `Distribution.files`, `:583-624`: `self._read_files_distinfo() or
self._read_files_egginfo_installed() or self._read_files_egginfo_sources()`, then
`make_files` (`pass_none`: `None` is `None`; else `import csv` and the lazy
`starmap(make_file, csv.reader(lines))`, `iter(lines)` taken at once), then `skip_missing_files`
(`pass_none`, then `list(filter(...))`). -/
def distFiles {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O)
    (fuel : Nat) : R S O (V O) := do
  let a ← readFilesDistinfo d M self
  let src ← if ← srcTruth d a then pure (ofSum a) else do
    match ← egginfoInstalled d M self with
    | some (sub, ls) => pure (FilesSrc.egg sub ls)
    | none => do
      let c ← readFilesSources d M self
      pure (ofSum c)
  match src with
  | .val .none => pure .none
  | _ => do
    X.impCsv
    let ls ← match src with
      | .lines ls => pure (LSrc.lines ls)
      | .egg sub ls => pure (LSrc.egg self sub ls)
      | .val (.str t) => pure (LSrc.lines (t.map fun c => [c]))
      | .val v => do let it ← d.iter v; pure (LSrc.obj it)
    let xs ← filesDrain d M T X C self fuel fuel ls C.start []
    pure (.tup xs)

/-! ### `entry_points` -/

/-- `tuple(itertools.chain.from_iterable(dist.entry_points for dist in it))` drained by
`EntryPoints(...)`: without an active iterator the generator's next (`next(it)`, its end the end;
`dist.entry_points`, a `StopIteration` from it `RuntimeError`), then `iter()` of it; the active
iterator's items in order, its end moving on; any exception propagates. -/
def epDrain (d : D S O) (it : V O) : Nat → Option (V O) → List (V O) → R S O (List (V O))
  | 0, _, _ => RE.raise fuelE
  | n + 1, none, acc => do
    match ← pyNext (d.next it) with
    | none => pure acc
    | some dist => do
      let eps ← genGuard (d.getattr dist "entry_points")
      let a ← d.iter eps
      epDrain d it n (some a) acc
  | n + 1, some a, acc => do
    match ← pyNext (d.next a) with
    | none => epDrain d it n none acc
    | some x => epDrain d it n (some a) (acc ++ [x])

/-- `entry_points(**params)`, `:1113-1125`: the globals `_unique` and `distributions` read,
`_unique(distributions())` called and `iter()` of it taken (the generator's first iterable),
then `EntryPoints(chain)` drains everything, then `.select(**params)` (`epsSelect`). -/
def entryPoints (d : D S O) (X : MX6 S O) (params : List (String × V O)) (fuel : Nat) :
    R S O (List (V O)) := do
  let uq ← X.glob "_unique"
  let df ← X.glob "distributions"
  let ds ← d.call df [] []
  let un ← d.call uq [ds] []
  let it ← d.iter un
  let eps ← epDrain d it fuel none []
  epsSelect d eps params

/-! ### `_top_level_inferred`, `packages_distributions` -/

/-- `_get_toplevel_name(x)` (`__init__.py:1176-1197`) on an item of `dist.files`, in source order:
the deferred `import inspect` first (:1195; its exception, e.g. the `ImportError` of
`sys.modules['inspect'] = None`, propagates before the item is touched), then the item read as a
`PackagePath` (`X.ppOf`: its `.parts`, which `_topmost` reads first at :1197, and its `str`; a
`str` item has no `.parts`, an `AttributeError`), then the return expression (`tlnBody`). -/
def getToplevelNameOf (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (x : V O) : R S O UStr := do
  imp
  let p ← X.ppOf x
  tlnBody sfx p

/-- `set(map(_get_toplevel_name, ai))` filled: each item's name (`getToplevelNameOf`: the import,
then its `PackagePath` view), added unless present; a `StopIteration` from the iterator or from the
mapped call ends the filling (`PyIter_Next`). -/
def tliFill (d : D S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (it : V O) :
    Nat → List UStr → R S O (List UStr)
  | 0, _ => RE.raise fuelE
  | n + 1, acc => do
    let r ← catchC "StopIteration" (do
      match ← d.next it with
      | none => pure none
      | some x => do
        let nm ← getToplevelNameOf X imp sfx x
        pure (some nm)) (fun _ => pure none)
    match r with
    | none => pure acc
    | some nm => tliFill d X imp sfx it n (if acc.contains nm then acc else acc ++ [nm])

/-- `_top_level_inferred(dist)`, `:1200-1206`: `dist.files`, `always_iterable(files)` (base type
`(str, bytes)`), the set of the names, then `filter(importable_name, opt_names)`: the names
without a `.`, in the set's iteration order (no user code reads them). -/
def topLevelInferred (d : D S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (dist : V O)
    (fuel : Nat) : R S O (List UStr) := do
  let files ← d.getattr dist "files"
  let ai ← alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"])
  let names ← match ai with
    | .empty => pure []
    | .single v => do
      let p ← catchC "StopIteration" (do let nm ← getToplevelNameOf X imp sfx v; pure (some nm))
        (fun _ => pure none)
      pure p.toList
    | .of it => tliFill d X imp sfx it fuel []
  pure ((X.setOrder names).filter (fun n => !n.contains 46))

/-- `pkg_to_dist[pkg].append(dist.metadata['Name'])` for each package of one distribution: the
key inserted if missing first, then the value read, then appended. -/
def pdAppend (d : D S O) (T : Ext S O) (dist : V O) :
    List UStr → List (UStr × List (V O)) → R S O (List (UStr × List (V O)))
  | [], acc => pure acc
  | pkg :: r, acc => do
    let acc1 := if acc.any (·.1 == pkg) then acc else acc ++ [(pkg, [])]
    let md ← d.getattr dist "metadata"
    let nm ← T.getitem md (.str (u "Name"))
    pdAppend d T dist r (ddAppend' acc1 pkg nm)
where
  ddAppend' (dd : List (UStr × List (V O))) (k : UStr) (v : V O) : List (UStr × List (V O)) :=
    dd.map fun p => if p.1 == k then (p.1, p.2 ++ [v]) else p

/-- The `for dist in distributions():` loop of `packages_distributions` (`:1158-1160`):
`_top_level_declared(dist) or _top_level_inferred(dist)` (a non-empty list is true; the filter
object is always true), then the appends. -/
def pkgLoop (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr)
    (it : V O) (fuel : Nat) : Nat → List (UStr × List (V O)) → R S O (List (UStr × List (V O)))
  | 0, _ => RE.raise fuelE
  | n + 1, acc => do
    match ← pyNext (d.next it) with
    | none => pure acc
    | some dist => do
      let decl ← topLevelDeclared d M dist
      let pkgs ← if decl ≠ [] then pure decl else topLevelInferred d X imp sfx dist fuel
      let acc' ← pdAppend d T dist pkgs acc
      pkgLoop d M T X imp sfx it fuel n acc'

/-- `packages_distributions()`, `:1147-1161`: `pkg_to_dist = collections.defaultdict(list)`, the
global `distributions` called and iterated, then `dict(pkg_to_dist)`. -/
def packagesDistributions (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (imp : R S O Unit)
    (sfx : List UStr) (fuel : Nat) : R S O (List (UStr × List (V O))) := do
  let df ← X.glob "distributions"
  let ds ← d.call df [] []
  let it ← d.iter ds
  pkgLoop d M T X imp sfx it fuel fuel []

/-! ### `diagnose` -/

/-- `list()` of a `discover` chain: `chainNext` until the end, an exception propagating. -/
def drainChain (d : D S O) : Nat → Chain O → List (V O) → R S O (List (V O))
  | 0, _, _ => RE.raise fuelE
  | n + 1, c, acc => do
    let (r, c') ← chainNext d (n + 1) c
    match r with
    | .error e => RE.raise e
    | .ok none => pure acc
    | .ok (some x) => drainChain d n c' (acc ++ [x])

/-- The generator `(dist.name for dist in dists)` drained by `str.join` (`PySequence_Fast`): each
`dist.name`, a `StopIteration` becoming `RuntimeError`. -/
def namesOf (d : D S O) : List (V O) → R S O (List (V O))
  | [] => pure []
  | x :: r => do
    let n ← genGuard (d.getattr x "name")
    let t ← namesOf d r
    pure (n :: t)

/-- `diagnose.inspect(path)`, `diagnose.py:6-12`: `print("Inspecting", path)`;
`dists = list(Distribution.discover(path=[path]))`; nothing found returns; else
`print("Found", len(dists), "packages:", end=' ')` and `print(', '.join(dist.name for dist in
dists))` (every name read before the join's `str` check). -/
def mdInspect (d : D S O) (M : MM S O) (X : MX6 S O) (distCls path : V O) (fuel : Nat) : R S O Unit := do
  X.print [.str (u "Inspecting"), path] [10]
  let ch ← discover d M distCls .none [("path", .tup [path])]
  let dists ← drainChain d fuel ch []
  if dists = [] then pure ()
  else do
    X.print [.str (u "Found"), .int dists.length, .str (u "packages:")] [32]
    let names ← namesOf d dists
    let s ← joinStrs M (u ", ") names
    X.print [.str s] [10]

/-- The `for path in sys.path: inspect(path)` loop of `run` (over the live list's iterator). -/
def runLoop (d : D S O) (M : MM S O) (X : MX6 S O) (distCls it : V O) (fuel : Nat) : Nat → R S O Unit
  | 0 => RE.raise fuelE
  | n + 1 => do
    match ← pyNext (d.next it) with
    | none => pure ()
    | some p => do
      mdInspect d M X distCls p fuel
      runLoop d M X distCls it fuel n

/-- `diagnose.run()`, `diagnose.py:15-17`. -/
def mdRun (d : D S O) (M : MM S O) (X : MX6 S O) (distCls : V O) (fuel : Nat) : R S O Unit := do
  let sp ← X.sysPath
  let it ← d.iter sp
  runLoop d M X distCls it fuel fuel

end PyLean.ImportSys.Meta
