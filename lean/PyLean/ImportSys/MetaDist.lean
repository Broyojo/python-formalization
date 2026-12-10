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

/-- `self.metadata[key]`. -/
def distKey (d : D S O) (X : Ext S O) (self : V O) (key : String) : R S O (V O) := do
  let md ← d.getattr self "metadata"
  X.getitem md (.str (u key))

/-- `Distribution.name`, `:558-561`: `self.metadata['Name']`. -/
def distName (d : D S O) (X : Ext S O) (self : V O) : R S O (V O) := distKey d X self "Name"

/-- `Distribution.version`, `:568-571`: `self.metadata['Version']`. -/
def distVersion (d : D S O) (X : Ext S O) (self : V O) : R S O (V O) := distKey d X self "Version"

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

/-- `Distribution._read_egg_info_reqs`, `:685-687`: `source = self.read_text('requires.txt')`, then
`pass_none(self._deps_from_requires_text)(source)`: `None` for a `None` source, otherwise the
generator (drained here: `requires` drains it with `list`, `:680`). -/
def readEggInfoReqs (d : D S O) (M : MM S O) (self : V O) : R S O (Option (List UStr)) := do
  let src ← readText d self "requires.txt"
  match src with
  | .none => pure none
  | s => do
    let rs ← depsFromRequires d M s
    pure (some rs)

/-- `Distribution.requires`, `:677-680`: `reqs = self._read_dist_info_reqs() or
self._read_egg_info_reqs()`, then `reqs and list(reqs)`: `.inl v` is a value returned as it is
(a false `reqs`), `.inr xs` the new list. A true dist-info result has its truth taken a second
time by `and`; a false one is replaced by the egg-info result: `None` (false: returned as it
is) or a generator (true without user code: drained). -/
def distRequires (d : D S O) (M : MM S O) (fuel : Nat) (self : V O) : R S O (V O ⊕ List (V O)) := do
  let r1 ← readDistInfoReqs d self
  if ← d.truth r1 then do
    if ← d.truth r1 then do
      let xs ← drainV d fuel r1
      pure (.inr xs)
    else pure (.inl r1)
  else do
    match ← readEggInfoReqs d M self with
    | none => pure (.inl .none)
    | some rs => pure (.inr (rs.map .str))

/-- `Distribution._read_files_distinfo`, `:626-631`: `text and text.splitlines()`: a false text is
returned as it is (`.inl`: `None`, `''`, ...), a true one gives its lines (`.inr`). -/
def readFilesDistinfo (d : D S O) (M : MM S O) (self : V O) : R S O (V O ⊕ List UStr) := do
  let t ← readText d self "RECORD"
  if !(← d.truth t) then pure (.inl t)
  else match t with
    | .str s => pure (.inr (splitlinesS s))
    | v => do let ls ← M.linesOther v; pure (.inr ls)

/-- `Distribution._read_files_egginfo_sources`, `:661-674`: `text and map('"{}"'.format,
text.splitlines())`: a false text as it is (`.inl`), else the lines quoted (`.inr`; the `map`
drained: formatting a `str` runs no user code). -/
def readFilesSources (d : D S O) (M : MM S O) (self : V O) : R S O (V O ⊕ List UStr) := do
  let t ← readText d self "SOURCES.txt"
  if !(← d.truth t) then pure (.inl t)
  else do
    let ls ← match t with
      | .str s => pure (splitlinesS s)
      | v => M.linesOther v
    pure (.inr (ls.map fun l => [34] ++ l ++ [34]))

/-! ### `from_name`, `discover`, `_discover_resolvers` -/

/-- `Distribution.from_name(name)`, `:452-467`: a false `name` is `ValueError` (`:463-464`); else
`next(iter(cls._prefer_valid(cls.discover(name=name))))` (`:466`), a `StopIteration` from anywhere
in that expression becoming `PackageNotFoundError(name)` (`:467`). Python's evaluation order: the
callee `cls._prefer_valid` is looked up first (`LOAD_ATTR`), then `cls.discover`, then
`discover(name=name)` is called, then `_prefer_valid` with its result; then `iter`, then `next`. -/
def fromNameBody (d : D S O) (cls name : V O) : R S O (V O) := do
  let pvf ← d.getattr cls "_prefer_valid"
  let ds ← callm d cls "discover" [] [("name", name)]
  let pv ← d.call pvf [ds] []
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

/-- Run `x`, its exception returned as a value. -/
def tryR {β : Type} (x : R S O β) : R S O (Except (PE O) β) :=
  RE.catchIf (fun _ => true) (do let v ← x; pure (.ok v)) (fun e => pure (.error e))

/-- `next()` of that chain (`chain_next_lock_held`, `Modules/itertoolsmodule.c:1966-2003`), with the
chain object after the call (it is mutated whether or not the call raises): while `source` is
set (`done` false): without an active iterator, `PyIter_Next(source)` on the generator, i.e.
`next(resolvers)` then `resolver(context)` (a `StopIteration` from the call is `RuntimeError`,
PEP 479); its end or its exception clears `source` (`:1977-1980`); then `iter()` of the result,
whose failure clears `source` too (`:1982-1986`); then the active iterator's `next`: an item is
returned, a `StopIteration` drops the active iterator and loops, another exception propagates
leaving the chain as it was (`:1989-1999`). Scope: a resolver re-entering `next()` on this same
chain is not modelled (the chain object is not part of the state). -/
def chainNext (d : D S O) : Nat → Chain O → R S O (Except (PE O) (Option (V O)) × Chain O)
  | 0, _ => RE.raise fuelE
  | n + 1, c =>
    if c.done then pure (.ok none, c)
    else match c.cur with
    | some it => do
      match ← tryR (pyNext (d.next it)) with
      | .ok (some x) => pure (.ok (some x), c)
      | .ok none => chainNext d n { c with cur := none }
      | .error e => pure (.error e, c)
    | none => do
      let r ← tryR (do
        match ← pyNext (d.next c.src) with
        | none => pure none
        | some r => do
          let res ← genGuard (d.call r [c.ctx] [])
          pure (some res))
      match r with
      | .error e => pure (.error e, { c with done := true })
      | .ok none => pure (.ok none, { c with done := true })
      | .ok (some res) => do
        match ← tryR (d.iter res) with
        | .error e => pure (.error e, { c with done := true })
        | .ok it => chainNext d n { c with cur := some it }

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

/-- The `map(PathDistribution, found)` object: the iterator of `found`. -/
structure PDMap (O : Type) where
  it : V O

/-- `MetadataPathFinder.find_distributions(context)`, `:985-997`: `found =
cls._search_paths(context.name, context.path)` (`:996`) in Python's evaluation order: the callee
`cls._search_paths` is looked up first, then `context.name`, then `context.path`, then the call;
the result is `map(PathDistribution, found)` (`:997`), whose construction takes `iter(found)`
(`map_new`). -/
def mpfFind (d : D S O) (cls context : V O) : R S O (PDMap O) := do
  let spf ← d.getattr cls "_search_paths"
  let n ← d.getattr context "name"
  let p ← d.getattr context "path"
  let found ← d.call spf [n, p] []
  let it ← d.iter found
  pure ⟨it⟩

/-- `next()` of that `map` (`map_next`): `next` of the iterator (its end and exceptions as they
are), then `PathDistribution(item)`. -/
def pdMapNext (d : D S O) (M : MM S O) (m : PDMap O) : R S O (Option (V O)) := do
  match ← d.next m.it with
  | none => pure none
  | some x => do
    let pd ← M.mkPathDist x
    pure (some pd)

/-- `distribution(name)` (`:1067-1073`) is `Distribution.from_name(name)`; `metadata`, `version`,
`files`, `requires` (`:1084-1144`) read that attribute of it. -/
def modAttr (d : D S O) (distCls name : V O) (attr : String) : R S O (V O) := do
  let dist ← fromName d distCls name
  d.getattr dist attr

/-- `metadata(distribution_name)`, `:1084-1091`: `Distribution.from_name(name).metadata`. -/
def modMetadata (d : D S O) (distCls name : V O) : R S O (V O) := modAttr d distCls name "metadata"
/-- `version(distribution_name)`, `:1094-1101`: `distribution(name).version`. -/
def modVersion (d : D S O) (distCls name : V O) : R S O (V O) := modAttr d distCls name "version"
/-- `files(distribution_name)`, `:1128-1134`: `distribution(name).files`. -/
def modFiles (d : D S O) (distCls name : V O) : R S O (V O) := modAttr d distCls name "files"
/-- `requires(distribution_name)`, `:1137-1144`: `distribution(name).requires`. -/
def modRequires (d : D S O) (distCls name : V O) : R S O (V O) := modAttr d distCls name "requires"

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

/-! ### `Distribution._load_json`, `origin`, `at` -/

/-- `Distribution._load_json(filename)`, `__init__.py:732-739` (3.15.2): the deferred `import json`
(`imp`: the module, from `sys.modules` once imported; its exception propagates); then the
expression `pass_none(json.loads)(self.read_text(filename), object_hook=hook)` in Python's order:
`json.loads` read off the module (may raise), `pass_none` of it (no user code: `functools.wraps`
of a plain function), `self.read_text(filename)` (its exception propagates), the lambda `hook`
(`lambda data: types.SimpleNamespace(**data)`, no user code to make), then the wrapper: a `None`
text gives `None` without calling `loads` (`pass_none`, `_functools.py:101-104`: `is None`, so
`''` is parsed); anything else is `loads(text, object_hook=hook)` (decoding errors such as
`JSONDecodeError`, a non-text argument's `TypeError`, and the hook's calls are its own). -/
def loadJson (d : D S O) (imp : R S O (V O)) (hook : V O) (self fname : V O) : R S O (V O) := do
  let j ← imp
  let loads ← d.getattr j "loads"
  let t ← callm d self "read_text" [fname]
  match t with
  | .none => pure .none
  | t => d.call loads [t] [("object_hook", hook)]

/-- `Distribution.origin`, `:729-730`: `self._load_json('direct_url.json')` (the method looked
up on `self`; for a class that does not override `_load_json` it is `loadJson`). -/
def distOrigin (d : D S O) (self : V O) : R S O (V O) :=
  callm d self "_load_json" [.str (u "direct_url.json")]

/-- `Distribution.at(path)`, `:505-511`: `PathDistribution(pathlib.Path(path))`: `pathlib.Path`
of the argument (its `TypeError` for a non-path, or a raising `__fspath__`, propagates), then a
new `PathDistribution` whose `_path` is that path. -/
def distAt (X : Ext S O) (M : MM S O) (path : V O) : R S O (V O) := do
  let p ← X.pathOf path
  M.mkPathDist p

end PyLean.ImportSys.Meta
