import PyLean.ImportSys.ExtFs

/-!
`PathFinder` (`Lib/importlib/_bootstrap_external.py:1176-1288`, CPython 3.15.2) and
`NamespacePath` (`:1061-1140`): the path-based meta path finder over `sys.path`,
`sys.path_hooks` and `sys.path_importer_cache`, and the namespace-package `__path__` that
recomputes itself when its parent's path or the invalidation epoch changes.

Scope:
* The interpreter state the code reads and writes is `St`: `sys.path_hooks` (`None` or a list),
  `sys.path_importer_cache` (a dict with `str` keys, in insertion order), `sys.modules` (only
  what `NamespacePath` reads: `None` entries and modules with or without a list `__path__`;
  `sys.modules['sys']` is the `sys` module), `sys.path`, `NamespacePath._epoch` and the
  `ImportWarning`s issued.
* Path hooks, path-entry finders' `find_spec` and `invalidate_caches`, `_os.getcwd` and a
  `NamespacePath`'s path finder are arbitrary stateful fallible callbacks (`Env`): they may raise
  and change the state (re-entrancy), except that they do not rebind or mutate the
  `sys.path_hooks` list or the path list being iterated, which the loops iterate as a snapshot.
* Path entries are `str` or `int` (any non-`str` object); specs a finder returns have a loader
  (by identity, or `None`), `submodule_search_locations` (`None` or a list) and an origin. A
  parent's `__path__` is a list (not itself a `NamespacePath`).
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- An item of `sys.path`, a package path or a `NamespacePath`: a `str` or another object
(an `int`). -/
inductive PEntry where
  | str (s : String)
  | int (n : Int)
  deriving Repr, DecidableEq, Inhabited

/-- A `str` from code points. -/
def sOf (s : UStr) : String := String.ofList (s.map Char.ofNat)

/-- `repr(entry)`. -/
def PEntry.repr : PEntry → String
  | .str s => sOf (reprU (u s))
  | .int n => toString n

/-- `repr(list)`. -/
def reprList (l : List PEntry) : String := "[" ++ ", ".intercalate (l.map PEntry.repr) ++ "]"

/-- A module spec as `PathFinder` sees it. -/
structure SpecR where
  name : String
  loader : Option Nat
  ssl : Option (List PEntry)
  origin : Option String := none
  deriving Repr, DecidableEq, Inhabited

/-- A `sys.modules` value: `None`, or a module with a list `__path__` or none. -/
inductive ModV where
  | none
  | mod (path : Option (List PEntry))
  deriving Repr, DecidableEq

structure St where
  hooks : Option (List Nat)
  cache : List (String × Option Nat)
  modules : List (String × ModV)
  sysPath : List PEntry
  epoch : Nat
  warns : List String := []
  deriving Repr, DecidableEq

/-- A computation on the interpreter state: its outcome and the state afterwards (an exception
keeps the effects before it). -/
abbrev M (α : Type) := St → PyE α × St

def M.pure {α : Type} (a : α) : M α := fun s => (.ok a, s)
def M.bind {α β : Type} (m : M α) (f : α → M β) : M β := fun s =>
  match m s with
  | (.ok a, s') => f a s'
  | (.error e, s') => (.error e, s')
instance : Monad M where
  pure := M.pure
  bind := M.bind
def M.throw {α : Type} (e : Exc) : M α := fun s => (.error e, s)
def M.get : M St := fun s => (.ok s, s)
def M.set (s : St) : M Unit := fun _ => (.ok (), s)
/-- Run `m` and catch its exception. -/
def M.attempt {α : Type} (m : M α) : M (PyE α) := fun s =>
  let (r, s') := m s
  (.ok r, s')

/-- The callbacks. -/
structure Env where
  /-- Calling path hook `h` on a path: a finder (by identity), `None`, or an exception. -/
  hook : Nat → String → M (Option Nat)
  /-- `finder.find_spec(fullname, target)`. -/
  findSpec : Nat → String → M (Option SpecR)
  /-- `finder.invalidate_caches` if the finder has it (`none`: `hasattr` is false). -/
  inval : Nat → Option (M Unit)
  /-- `_os.getcwd()`. -/
  getcwd : M String
  /-- `from importlib.metadata import MetadataPathFinder; MetadataPathFinder.invalidate_caches()`. -/
  metaInval : M Unit

/-- `isinstance(e, ImportError)` for the built-in subclasses. -/
def isImportError (e : Exc) : Bool :=
  e.cls == "ImportError" || e.cls == "ModuleNotFoundError" || e.cls == "ZipImportError"

def warn (msg : String) : M Unit := fun s => (.ok (), { s with warns := s.warns ++ [msg] })

/-! ### `PathFinder._path_hooks`, `_path_importer_cache` -/

/-- The `for hook in sys.path_hooks` loop of `_path_hooks`, `:1208-1213`. -/
def hookLoop (E : Env) (path : String) : List Nat → M (Option Nat)
  | [] => pure none
  | h :: hs => do
    match ← (E.hook h path).attempt with
    | .ok f => pure f
    | .error e => if isImportError e then hookLoop E path hs else M.throw e

/-- `PathFinder._path_hooks(path)`, `:1203-1213`. -/
def pathHooks (E : Env) (path : String) : M (Option Nat) := do
  let s ← M.get
  match s.hooks with
  | none => M.throw (.typeError "'NoneType' object is not iterable")
  | some hs =>
    if hs.isEmpty then warn "sys.path_hooks is empty"
    hookLoop E path hs

/-- `d[k] = v` on an insertion-ordered dict. -/
def dictSet {β : Type} (d : List (String × β)) (k : String) (v : β) : List (String × β) :=
  if d.any (·.1 == k) then d.map (fun p => if p.1 == k then (k, v) else p) else d ++ [(k, v)]

/-- `PathFinder._path_importer_cache(path)`, `:1216-1235`. -/
def pathImporterCache (E : Env) (path : String) : M (Option Nat) := do
  let path ← if path = "" then do
      match ← E.getcwd.attempt with
      | .ok c => pure (some c)
      | .error e =>
        if e.cls = "FileNotFoundError" || e.cls = "PermissionError" then pure none
        else M.throw e
    else pure (some path)
  match path with
  | none => pure none
  | some path =>
    let s ← M.get
    match s.cache.find? (·.1 == path) with
    | some (_, f) => pure f
    | none =>
      let f ← pathHooks E path
      let s ← M.get
      M.set { s with cache := dictSet s.cache path f }
      pure f

/-! ### `PathFinder._get_spec`, `find_spec` -/

/-- The loop of `PathFinder._get_spec`, `:1243-1260`, with `namespace_path` so far. -/
def getSpecLoop (E : Env) (fullname : String) : List PEntry → List PEntry → M SpecR
  | [], ns => pure { name := fullname, loader := none, ssl := some ns }
  | .int _ :: rest, ns => getSpecLoop E fullname rest ns
  | .str entry :: rest, ns => do
    match ← pathImporterCache E entry with
    | none => getSpecLoop E fullname rest ns
    | some f =>
      match ← E.findSpec f fullname with
      | none => getSpecLoop E fullname rest ns
      | some sp =>
        if sp.loader.isSome then pure sp
        else match sp.ssl with
          | none => M.throw (Exc.importError "spec missing loader")
          | some portions => getSpecLoop E fullname rest (ns ++ portions)

/-- `PathFinder._get_spec(fullname, path, target)`, `:1238-1264`: the finder's spec with a
loader, or a fresh `ModuleSpec(fullname, None)` whose `submodule_search_locations` collects the
portions. -/
def getSpec (E : Env) (fullname : String) (path : List PEntry) : M SpecR :=
  getSpecLoop E fullname path []

/-! ### `NamespacePath` -/

/-- A `NamespacePath` object; its path finder is passed to the methods that call it. -/
structure NP where
  name : String
  path : List PEntry
  lastParent : List PEntry
  lastEpoch : Nat
  deriving Repr, DecidableEq

/-- `NamespacePath._find_parent_path_names`, `:1085-1093`. -/
def findParentPathNames (name : String) : String × String :=
  match rfindChar '.' name.toList with
  | none => ("sys", "path")
  | some i => (String.ofList (name.toList.take i), "__path__")

/-- `NamespacePath._get_parent_path`, `:1095-1105`, followed by `tuple()`. -/
def getParentPath (name : String) : M (List PEntry) := do
  let (pm, attr) := findParentPathNames name
  let s ← M.get
  if pm = "sys" then
    if attr = "path" then pure s.sysPath
    else M.throw (.attrError s!"module 'sys' has no attribute '{attr}'")
  else
    match s.modules.find? (·.1 == pm) with
    | none =>
      M.throw (.notFound s!"{sOf (reprU (u pm))} must be imported before finding {sOf (reprU (u name))}." pm)
    | some (_, .none) => M.throw (.attrError s!"'NoneType' object has no attribute '{attr}'")
    | some (_, .mod none) => M.throw (.attrError s!"module '{pm}' has no attribute '{attr}'")
    | some (_, .mod (some l)) => pure l

/-- `NamespacePath(name, path, path_finder)`, `:1078-1083`. -/
def npInit (name : String) (path : List PEntry) : M NP := do
  let lp ← getParentPath name
  let s ← M.get
  pure { name, path, lastParent := lp, lastEpoch := s.epoch }

/-- `NamespacePath._recalculate`, `:1107-1119`; `pf` is the path finder. Returns `self._path`
and the object afterwards. -/
def recalc (pf : String → List PEntry → M (Option SpecR)) (np : NP) : M (List PEntry × NP) := do
  let pp ← getParentPath np.name
  let s ← M.get
  if pp != np.lastParent || s.epoch != np.lastEpoch then
    let spec ← pf np.name pp
    let np := match spec with
      | some sp =>
        if sp.loader.isNone then
          match sp.ssl with
          | some l => if l.isEmpty then np else { np with path := l }
          | none => np
        else np
      | none => np
    let s ← M.get
    let np := { np with lastParent := pp, lastEpoch := s.epoch }
    pure (np.path, np)
  else pure (np.path, np)

/-- `list[i]` (`IndexError` out of range; negative from the end). -/
def listGet {α : Type} (l : List α) (i : Int) : PyE α :=
  let j := if i < 0 then i + l.length else i
  if 0 ≤ j ∧ j < l.length then match l[j.toNat]? with
    | some v => .ok v
    | none => .error { cls := "IndexError", msg := "list index out of range" }
  else .error { cls := "IndexError", msg := "list index out of range" }

/-- `list[i] = v`. -/
def listSet {α : Type} (l : List α) (i : Int) (v : α) : PyE (List α) :=
  let j := if i < 0 then i + l.length else i
  if 0 ≤ j ∧ j < l.length then .ok (l.set j.toNat v)
  else .error { cls := "IndexError", msg := "list assignment index out of range" }

def liftE {α : Type} : PyE α → M α
  | .ok a => pure a
  | .error e => M.throw e

/-- `NamespacePath.__iter__` (`:1121-1122`), as the list it iterates. -/
def npIter (pf : String → List PEntry → M (Option SpecR)) (np : NP) : M (List PEntry × NP) :=
  recalc pf np

/-- `NamespacePath.__getitem__(index)`, `:1124-1125`, for an int index: the recalculation's
update of the object stays when the indexing raises. -/
def npGetitem (pf : String → List PEntry → M (Option SpecR)) (np : NP) (i : Int) :
    M (PyE PEntry × NP) := do
  let (p, np) ← recalc pf np
  pure (listGet p i, np)

/-- `NamespacePath.__len__`, `:1130-1131`. -/
def npLen (pf : String → List PEntry → M (Option SpecR)) (np : NP) : M (Nat × NP) := do
  let (p, np) ← recalc pf np
  pure (p.length, np)

/-- `NamespacePath.__contains__(item)`, `:1136-1137`. -/
def npContains (pf : String → List PEntry → M (Option SpecR)) (np : NP) (item : PEntry) :
    M (Bool × NP) := do
  let (p, np) ← recalc pf np
  pure (p.contains item, np)

/-- `NamespacePath.__setitem__(index, path)`, `:1127-1128`: no recalculation. -/
def npSetitem (np : NP) (i : Int) (v : PEntry) : PyE NP := do
  let p ← listSet np.path i v
  pure { np with path := p }

/-- `NamespacePath.append(item)`, `:1139-1140`: no recalculation. -/
def npAppend (np : NP) (v : PEntry) : NP := { np with path := np.path ++ [v] }

/-- `NamespacePath.__repr__`, `:1133-1134`: `self._path` as it stands, no recalculation. -/
def npRepr (np : NP) : String := "NamespacePath(" ++ reprList np.path ++ ")"

/-! ### `PathFinder.find_spec`, `invalidate_caches` -/

/-- What `PathFinder.find_spec` returns: `None`, a finder's spec, or the fresh namespace spec
(origin `None`) whose `submodule_search_locations` is a `NamespacePath` with path finder
`PathFinder._get_spec`. -/
inductive FSRes where
  | none
  | found (sp : SpecR)
  | ns (name : String) (np : NP)
  deriving Repr, DecidableEq

/-- `PathFinder.find_spec(fullname, path, target)`, `:1267-1288` (`path = none`: `sys.path`). -/
def pfFindSpec (E : Env) (fullname : String) (path : Option (List PEntry)) : M FSRes := do
  let s ← M.get
  let path := path.getD s.sysPath
  let spec ← getSpec E fullname path
  if spec.loader.isNone then
    match spec.ssl with
    | some l =>
      if l.isEmpty then pure .none
      else do
        let np ← npInit fullname l
        pure (.ns spec.name np)
    | none => pure .none
  else pure (.found spec)

/-- `del d[k]` (`KeyError(k)` when absent). -/
def dictDel (k : String) : M Unit := do
  let s ← M.get
  if s.cache.any (·.1 == k) then M.set { s with cache := s.cache.filter (·.1 != k) }
  else M.throw (.keyError (sOf (reprU (u k))))

/-- The loop of `PathFinder.invalidate_caches`, `:1190-1196`, over `list(cache.items())`. -/
def invalLoop (E : Env) : List (String × Option Nat) → M Unit
  | [] => pure ()
  | (name, f) :: rest => do
    match f with
    | none => dictDel name
    | some fid =>
      if !pathIsabs (u name) then dictDel name
      else match E.inval fid with
        | some act => act
        | none => pure ()
    invalLoop E rest

/-- `PathFinder.invalidate_caches()`, `:1185-1200`. -/
def pfInvalidateCaches (E : Env) : M Unit := do
  let s ← M.get
  invalLoop E s.cache
  let s ← M.get
  M.set { s with epoch := s.epoch + 1 }
  E.metaInval

end PyLean.ImportSys.Ext
