import PyLean.ImportSys.MetaEp

/-!
`importlib.metadata` (CPython 3.15.2): `Distribution`'s concrete methods (`__init__.py:399-739`),
`DistributionFinder.Context` (`:745-791`), `Prepared` (`:927-980`), `Lookup` (`:876-924`),
`PathDistribution` (`:1012-1064`), `PackagePath` (`:373-388`), `MetadataPathFinder.
find_distributions` (`:983-997`) and the module functions (`:1067-1144`).

`self` of a `Distribution` method is any object (a subclass implements `read_text` and
`locate_file`), so every `self.m(...)` is a lookup and a call through the dispatcher. Scope (stated
limits): the class of `self` and `cls` does not override the concrete methods the bodies call on
it by name (`_ensure_metadata_present`, `_assemble_message`, `_read_*`, `_deps_from_requires_text`,
`_convert_egg_info_reqs_to_simple_reqs`), which are run as the models here; `read_text` returns a
`str` or `None` as documented, a truthy non-`str` result's lines being `MM.linesOther`.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `self.read_text(filename)`. -/
def readText (d : D S O) (self : V O) (fname : String) : R S O (V O) := callm d self "read_text" [.str (u fname)]

/-- `Distribution._ensure_metadata_present(text)`, `:552-556`. -/
def ensureMetadata (text : V O) : R S O (V O) :=
  match text with
  | .none => RE.raise (mkMNF "No package metadata was found.")
  | t => pure t

/-- `Distribution.metadata`, `:522-543`: `read_text('METADATA') or read_text('PKG-INFO') or
read_text('')` (each result's truth decides, the last one taken as it is), then
`_ensure_metadata_present` and `_assemble_message`. -/
def distMetadata (d : D S O) (M : MM S O) (self : V O) : R S O (V O) := do
  let t1 ← readText d self "METADATA"
  let text ← if ← d.truth t1 then pure t1 else do
    let t2 ← readText d self "PKG-INFO"
    if ← d.truth t2 then pure t2 else readText d self ""
  let t ← ensureMetadata text
  M.assemble t

/-- `Distribution.name`/`version`, `:559-571`: `self.metadata[key]`. -/
def distKey (d : D S O) (X : Ext S O) (self : V O) (key : String) : R S O (V O) := do
  let md ← d.getattr self "metadata"
  X.getitem md (.str (u key))

/-- `Distribution.entry_points`, `:574-581`. -/
def distEntryPoints (d : D S O) (M : MM S O) (self : V O) : R S O (List (EP O)) := do
  let t ← readText d self "entry_points.txt"
  epsFromTextFor d M t self

/-- `Distribution._read_dist_info_reqs`, `:682-683`: `self.metadata.get_all('Requires-Dist')`. -/
def readDistInfoReqs (d : D S O) (self : V O) : R S O (V O) := do
  let md ← d.getattr self "metadata"
  callm d md "get_all" [.str (u "Requires-Dist")]

/-- `list(...)` of an object: `iter()` then `next` until the end (a `StopIteration` is the end). -/
def drainV (d : D S O) (fuel : Nat) (v : V O) : R S O (List (V O)) := do
  let it ← d.iter v
  drainIt d fuel it []

/-- `Distribution._deps_from_requires_text(source)` drained (`:689-691`): `Sectioned.read(source)`
(no filter: non-empty stripped lines; a `[...]` line names the section) converted. -/
def depsFromRequires (d : D S O) (M : MM S O) (source : V O) : R S O (List UStr) := do
  let lines ← match source with
    | .str t => pure (splitlinesS t)
    | v => M.linesOther v
  let ps ← readLoop d none lines none []
  pure (convertReqs ps)

/-- `Distribution.requires`, `:677-680`: `reqs = self._read_dist_info_reqs() or
self._read_egg_info_reqs()`, then `reqs and list(reqs)`. `_read_egg_info_reqs` (`:685-687`) is
`None` when `requires.txt` is missing, else a generator (true; drained by `list`). The
dist-info result's truth is taken twice when it is true. -/
def distRequires (d : D S O) (M : MM S O) (fuel : Nat) (self : V O) : R S O (Option (List (V O))) := do
  let r1 ← readDistInfoReqs d self
  if ← d.truth r1 then do
    if ← d.truth r1 then do
      let xs ← drainV d fuel r1
      pure (some xs)
    else pure none
  else do
    let src ← readText d self "requires.txt"
    match src with
    | .none => pure none
    | s => do
      let rs ← depsFromRequires d M s
      pure (some (rs.map .str))

/-- `Distribution._read_files_distinfo`, `:626-631`: `text and text.splitlines()`. -/
def readFilesDistinfo (d : D S O) (M : MM S O) (self : V O) : R S O (Option (List UStr)) := do
  let t ← readText d self "RECORD"
  if !(← d.truth t) then pure none
  else match t with
    | .str s => pure (some (splitlinesS s))
    | v => do let ls ← M.linesOther v; pure (some ls)

/-- `Distribution._read_files_egginfo_sources`, `:661-674`: `text and map('"{}"'.format,
text.splitlines())` (drained). -/
def readFilesSources (d : D S O) (M : MM S O) (self : V O) : R S O (Option (List UStr)) := do
  let t ← readText d self "SOURCES.txt"
  if !(← d.truth t) then pure none
  else do
    let ls ← match t with
      | .str s => pure (splitlinesS s)
      | v => M.linesOther v
    pure (some (ls.map fun l => [34] ++ l ++ [34]))

/-! ### `from_name`, `discover`, `_discover_resolvers` -/

/-- `Distribution.from_name(name)`, `:452-467`: a false `name` is `ValueError`; else
`next(iter(cls._prefer_valid(cls.discover(name=name))))`, a `StopIteration` from anywhere in that
expression becoming `PackageNotFoundError(name)`. -/
def fromNameBody (d : D S O) (cls name : V O) : R S O (V O) := do
  let ds ← callm d cls "discover" [] [("name", name)]
  let pv ← callm d cls "_prefer_valid" [ds]
  let it ← d.iter pv
  match ← d.next it with
  | some x => pure x
  | none => RE.raise (mkE0 "StopIteration")

def fromName (d : D S O) (cls name : V O) : R S O (V O) := do
  if !(← d.truth name) then RE.raise (mkE "ValueError" "A distribution name is required.")
  else catchC "StopIteration" (fromNameBody d cls name) (fun _ => RE.raise (mkPNF name))

/-- The lazy result of `discover`: `itertools.chain.from_iterable` over the generator
`(resolver(context) for resolver in resolvers)`: the context, the iterator over the resolvers
(`iter()` taken when the generator is made), and the sub-iterator being read. -/
structure Chain (O : Type) where
  ctx : V O
  src : V O
  cur : Option (V O) := none
  done : Bool := false

/-- `Distribution.discover(context=None, **kwargs)`, `:470-487`: `context and kwargs` (the
context's truth, then whether `kwargs` is non-empty) raises `ValueError`; `context or
Context(**kwargs)` takes the context's truth again; then `cls._discover_resolvers()` and the
generator's `iter()` of it, and nothing else until the chain is read. -/
def discover (d : D S O) (M : MM S O) (cls context : V O) (kwargs : List (String × V O)) :
    R S O (Chain O) := do
  if (← d.truth context) ∧ kwargs ≠ [] then RE.raise (mkE "ValueError" "cannot accept context and kwargs")
  else do
    let ctx ← do if ← d.truth context then pure context else pure (M.mkContext kwargs)
    let rs ← callm d cls "_discover_resolvers" []
    let it ← d.iter rs
    pure { ctx, src := it }

/-- `next()` of that chain (`chain_next`, `Modules/itertoolsmodule.c`): the current sub-iterator's
next item (a `StopIteration` from it moves on, another exception propagates); else the
generator's next (`PyIter_Next` on it: its end ends the chain): `next(resolvers)` (its end ends
the generator), `resolver(context)` (a `StopIteration` there is `RuntimeError`, PEP 479), and
`iter()` of the result, whose exception propagates. -/
def chainNext (d : D S O) : Nat → Chain O → R S O (Option (V O) × Chain O)
  | 0, _ => RE.raise fuelE
  | n + 1, c =>
    if c.done then pure (none, c)
    else match c.cur with
    | some it => do
      match ← pyNext (d.next it) with
      | some x => pure (some x, c)
      | none => chainNext d n { c with cur := none }
    | none => do
      match ← pyNext (d.next c.src) with
      | none => pure (none, { c with done := true })
      | some r => do
        let res ← genGuard (d.call r [c.ctx] [])
        let it ← d.iter res
        chainNext d n { c with cur := some it }

/-- `filter(None, (getattr(finder, 'find_distributions', None) for finder in sys.meta_path))`
(`_discover_resolvers`, `:514-519`) read once: `next(finders)` (its end is the end), the
`getattr` with default (in the generator: `StopIteration` is `RuntimeError`), then its truth;
false ones are skipped. -/
def resolversNext (d : D S O) (it : V O) : Nat → R S O (Option (V O))
  | 0 => RE.raise fuelE
  | n + 1 => do
    match ← pyNext (d.next it) with
    | none => pure none
    | some f => do
      let r ← genGuard (getattrDflt d f "find_distributions")
      if ← d.truth r then pure (some r) else resolversNext d it n

/-! ### `DistributionFinder.Context` -/

/-- `Context(**kwargs)` (`:779-780`) stores `kwargs`; `Context.path` (`:783-791`):
`vars(self).get('path', sys.path)`. -/
def ctxPath (kwargs : List (String × V O)) (sysPath : V O) : V O :=
  match kwargs.find? (·.1 == "path") with
  | some (_, p) => p
  | none => sysPath

/-! ### `Prepared` -/

/-- `Prepared(name)`, `:950-955`, for `None` or a `str`: `(normalized, legacy_normalized)`,
both `None` (the class attributes) for `None`. -/
def preparedInit (name : Option UStr) : Option (UStr × UStr) :=
  name.map fun n => (normalize n, legacyNormalize n)

/-- `Prepared.__bool__`, `:979-980`: `bool(self.name)`. -/
def preparedBool (name : Option UStr) : Bool :=
  match name with
  | none => false
  | some n => n ≠ []

/-! ### `Lookup` -/

/-- `s.endswith(t)`. -/
def endsWith (s t : UStr) : Bool := t.reverse.isPrefixOf s.reverse

/-- `s.rpartition('.')[0]`: the part before the last `.`, `''` without one. -/
def rpartHead (s : UStr) : UStr :=
  let i := rfindCh 46 s
  if i < 0 then [] else s.take i.toNat

/-- `os.path.basename(p)` for a `str`: the part after the last `/`. -/
def basename (p : UStr) : UStr := (p.reverse.takeWhile (· ≠ 47)).reverse

/-- A dictionary built by appends to `self.infos[k]`/`self.eggs[k]` (`FreezableDefaultDict(list)`
before `freeze`: a missing key gets `[]` inserted at the end). -/
def ddAppend (dd : List (UStr × List (V O))) (k : UStr) (v : V O) : List (UStr × List (V O)) :=
  if dd.any (·.1 == k) then dd.map fun p => if p.1 == k then (p.1, p.2 ++ [v]) else p
  else dd ++ [(k, [v])]

/-- The loop of `Lookup.__init__`, `:892-905`: per child (a `str`), `.lower()`; a `.dist-info` or
`.egg-info` name keyed by `normalize` of the part before the first `-` of its stem; inside a
`.egg` root an `egg-info` child keyed by `legacy_normalize` of the root's stem; `path.joinpath`
(may raise) of the child appended. -/
def lookupLoop (d : D S O) (path : V O) (base : UStr) :
    List UStr → List (UStr × List (V O)) × List (UStr × List (V O)) →
      R S O (List (UStr × List (V O)) × List (UStr × List (V O)))
  | [], acc => pure acc
  | child :: cs, (infos, eggs) => do
    let low := lowerS child
    if endsWith low (u ".dist-info") || endsWith low (u ".egg-info") then do
      let name := (partitionS (rpartHead low) (u "-")).1
      let j ← callm d path "joinpath" [.str child]
      lookupLoop d path base cs (ddAppend infos (normalize name) j, eggs)
    else if endsWith base (u ".egg") && low == u "egg-info" then do
      let name := (partitionS (rpartHead base) (u "-")).1
      let j ← callm d path "joinpath" [.str child]
      lookupLoop d path base cs (infos, ddAppend eggs (legacyNormalize name) j)
    else lookupLoop d path base cs (infos, eggs)

/-- `Lookup(path)`, `:881-908`, for a `FastPath` whose `root` is a `str`: `path.children()` (may
raise; its items `str`s), the loop, then `freeze`. -/
def lookupInit (d : D S O) (path : V O) (root : UStr) (children : R S O (List UStr)) :
    R S O (List (UStr × List (V O)) × List (UStr × List (V O))) := do
  let base := lowerS (basename root)
  let cs ← children
  lookupLoop d path base cs ([], [])

/-- `self.infos[k]` after `freeze`: the list, or a fresh `[]` (not inserted). -/
def ddGet (dd : List (UStr × List (V O))) (k : UStr) : List (V O) :=
  match dd.find? (·.1 == k) with
  | some (_, l) => l
  | none => []

/-- `Lookup.search(prepared)`, `:910-924`, drained: a true `prepared` takes the
`normalized`/`legacy_normalized` entries, a false one every entry in insertion order; infos
before eggs. -/
def lookupSearch (infos eggs : List (UStr × List (V O))) (prepared : Option UStr) : List (V O) :=
  match preparedInit prepared with
  | some (n, l) => if preparedBool prepared then ddGet infos n ++ ddGet eggs l
      else (infos.flatMap (·.2)) ++ (eggs.flatMap (·.2))
  | none => (infos.flatMap (·.2)) ++ (eggs.flatMap (·.2))

/-! ### `PathDistribution`, `PackagePath` -/

/-- `PathDistribution.read_text(filename)`, `:1020-1030`: `self._path.joinpath(filename)
.read_text(encoding='utf-8')`, `FileNotFoundError`, `IsADirectoryError`, `KeyError`,
`NotADirectoryError` and `PermissionError` (and subclasses) giving `None` (a `with suppress`;
an exception group is split). -/
def pdReadText (d : D S O) (path filename : V O) : R S O (V O) :=
  suppressC d ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError",
    "PermissionError"] (do
      let p ← callm d path "joinpath" [filename]
      callm d p "read_text" [] [("encoding", .str (u "utf-8"))])

/-- `PathDistribution.locate_file(path)`, `:1034-1035`: `self._path.parent / path`. -/
def pdLocateFile (d : D S O) (X : Ext S O) (path p : V O) : R S O (V O) := do
  let par ← d.getattr path "parent"
  X.binop "/" par p

/-- `PackagePath.locate()`, `:386-388`: `self.dist.locate_file(self)`. -/
def ppLocate (d : D S O) (self : V O) : R S O (V O) := do
  let dist ← d.getattr self "dist"
  callm d dist "locate_file" [self]

/-- `PackagePath.read_text(encoding='utf-8')`, `:380-381`. -/
def ppReadText (d : D S O) (self encoding : V O) : R S O (V O) := do
  let p ← ppLocate d self
  callm d p "read_text" [] [("encoding", encoding)]

/-- `PackagePath.read_binary()`, `:383-384`. -/
def ppReadBinary (d : D S O) (self : V O) : R S O (V O) := do
  let p ← ppLocate d self
  callm d p "read_bytes" []

/-! ### `MetadataPathFinder.find_distributions` and the module functions -/

/-- `MetadataPathFinder.find_distributions(context)`, `:985-997`: `context.name`, then
`context.path`, then `cls._search_paths(name, path)`; the result is `map(PathDistribution,
found)` (`iter()` of `found` taken now). -/
def mpfFind (d : D S O) (cls context : V O) : R S O (V O) := do
  let n ← d.getattr context "name"
  let p ← d.getattr context "path"
  let found ← callm d cls "_search_paths" [n, p]
  d.iter found

/-- `distribution(name)` (`:1067-1073`) is `Distribution.from_name(name)`; `metadata`, `version`,
`files`, `requires` (`:1084-1144`) read that attribute of it. -/
def modAttr (d : D S O) (distCls name : V O) (attr : String) : R S O (V O) := do
  let dist ← fromName d distCls name
  d.getattr dist attr

/-- `distributions(**kwargs)`, `:1076-1081`: `Distribution.discover(**kwargs)`. -/
def distributions (d : D S O) (distCls : V O) (kwargs : List (String × V O)) : R S O (V O) :=
  callm d distCls "discover" [] kwargs

/-- `_top_level_declared(dist)`, `:1164-1165`: `(dist.read_text('top_level.txt') or '').split()`
for a `str` or false result. -/
def topLevelDeclared (d : D S O) (M : MM S O) (dist : V O) : R S O (List UStr) := do
  let t ← readText d dist "top_level.txt"
  if !(← d.truth t) then pure []
  else match t with
    | .str s => pure (splitWs s)
    | v => M.linesOther v

end PyLean.ImportSys.Meta
