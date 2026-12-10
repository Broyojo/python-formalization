import PyLean.ImportSys.ExtLoad

/-!
`FileFinder` (`Lib/importlib/_bootstrap_external.py:1322-1488`, CPython 3.15.2, POSIX):
`__init__`, `invalidate_caches`, `find_spec`, `_fill_cache`, `path_hook` and `__repr__`.

Scope:
* Paths and names are `str` (`UStr`); `_path_join` is the POSIX one, which cannot raise, so the
  `except ValueError: return None` of `find_spec` (`:1391-1394`) is unreachable and not modelled.
* `_os.stat`, `_os.getcwd` and `_os.listdir` are arbitrary fallible functions of their argument
  (`FFS`); `sys.platform` and the result of `_relax_case()` are parameters.
* `self._get_spec(loader_class, fullname, path, smsl, target)` is a method a subclass may
  override; it is an arbitrary fallible callback returning a spec object (by identity) or `None`.
  `self._fill_cache()` is the method below (not overridden).
* The caches are Python sets; only membership is read, so they are lists here.
* Loader classes in `loader_details` are any objects (by identity, `Nat`).
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- `_os` for `FileFinder`: `stat`, `getcwd` and `listdir`. -/
structure FFS where
  fs : FS
  listdir : UStr → PyE (List UStr)

/-- A `FileFinder`'s attributes: `_loaders` (suffix, loader class), `path`, `_path_mtime`,
`_path_cache`, `_relaxed_path_cache`. -/
structure FF where
  loaders : List (UStr × Nat)
  path : UStr
  mtime : Int
  cache : List UStr
  relaxed : List UStr
  deriving Repr, DecidableEq

/-- `FileFinder.__init__(path, *loader_details)`, `:1330-1345`. -/
def ffInit (fs : FS) (path : UStr) (details : List (Nat × List UStr)) : PyE FF := do
  let loaders := details.flatMap fun (ld, sfx) => sfx.map (·, ld)
  let p ← if path = [] ∨ path = u "." then fs.getcwd else pathAbspathFs fs path
  pure { loaders, path := p, mtime := -1, cache := [], relaxed := [] }

/-- `FileFinder.invalidate_caches()`, `:1347-1349`. -/
def ffInvalidate (ff : FF) : FF := { ff with mtime := -1 }

/-- The Windows entry of `_fill_cache` (`:1425-1430`): `name, dot, suffix =
item.partition('.')`, then `f'{name}.{suffix.lower()}'` or `name`. -/
def winLowerSuffix (item : UStr) : PyE UStr :=
  match item.findIdx? (· == DOT) with
  | none => pure item
  | some i => do
    let sfx ← lower (item.drop (i + 1))
    pure (item.take i ++ [DOT] ++ sfx)

/-- The classes `_fill_cache` catches around `listdir` (`:1412`); none has a built-in subclass. -/
def fillCaught (e : Exc) : Bool :=
  e.cls = "FileNotFoundError" || e.cls = "PermissionError" || e.cls = "NotADirectoryError"

/-- `_os.listdir(path or _os.getcwd())`, `:1411`. -/
def ffListed (o : FFS) (ff : FF) : PyE (List UStr) := do
  let d ← if ff.path = [] then o.fs.getcwd else pure ff.path
  o.listdir d

/-- `contents` of `_fill_cache`, `:1410-1415`: the listing, or `[]` for the caught classes. -/
def ffContents (o : FFS) (ff : FF) : PyE (List UStr) :=
  match ffListed o ff with
  | .ok c => pure c
  | .error e => if fillCaught e then pure [] else throw e

/-- `FileFinder._fill_cache()`, `:1407-1436`, for `sys.platform = plat`: the finder afterwards.
The `getcwd` for an empty path is inside the `try`. `_relaxed_path_cache` is only replaced on a
case-insensitive platform. -/
def ffFill (o : FFS) (plat : String) (ff : FF) : PyE FF := do
  let contents ← ffContents o ff
  let pc ← if !"win".isPrefixOf plat then pure contents else contents.mapM winLowerSuffix
  let ff := { ff with cache := pc }
  if startsWithAny plat caseInsensitive then do
    let r ← contents.mapM lower
    pure { ff with relaxed := r }
  else pure ff

/-- What `find_spec` returns: `None`, what `self._get_spec` returned (a spec object or `None`),
or the namespace spec `ModuleSpec(fullname, None)` with `submodule_search_locations =
[base_path]`. -/
inductive FFRes where
  | none
  | spec (sp : Option Nat)
  | ns (base : UStr)
  deriving Repr, DecidableEq

/-- `self._get_spec(loader_class, fullname, path, smsl, target)`: a function of all five
arguments; `target` is `None` or an object by identity. -/
abbrev FFGetSpec := Nat → UStr → UStr → Option (List UStr) → Option Nat → PyE (Option Nat)

/-- The package loop of `find_spec`, `:1381-1385`: the first `__init__` + suffix that is a file;
`none` when the loop ends without `return`. -/
def ffPkgLoop (o : FFS) (gs : FFGetSpec) (target : Option Nat) (fullname base : UStr) :
    List (UStr × Nat) → PyE (Option FFRes)
  | [] => pure none
  | (sfx, cls) :: rest => do
    let full := pathJoin [base, u "__init__" ++ sfx]
    if ← pathIsfile o.fs full then
      return some (.spec (← gs cls fullname full (some [base]) target))
    ffPkgLoop o gs target fullname base rest

/-- The module loop of `find_spec`, `:1390-1399`. -/
def ffModLoop (o : FFS) (gs : FFGetSpec) (target : Option Nat) (dir fullname tail cm : UStr) (cache : List UStr) :
    List (UStr × Nat) → PyE (Option FFRes)
  | [] => pure none
  | (sfx, cls) :: rest => do
    let full := pathJoin [dir, tail ++ sfx]
    if cache.contains (cm ++ sfx) then
      if ← pathIsfile o.fs full then
        return some (.spec (← gs cls fullname full none target))
    ffModLoop o gs target dir fullname tail cm cache rest

/-- The directory's mtime read of `find_spec`, `:1363-1366`: `_path_stat(self.path or
_os.getcwd()).st_mtime`, `-1` on any `OSError` (of `getcwd` too). -/
def ffMtime (o : FFS) (ff : FF) : PyE Int :=
  let st : PyE Stat := do
    let d ← if ff.path = [] then o.fs.getcwd else pure ff.path
    o.fs.stat d
  match st with
  | .ok s => .ok s.mtime
  | .error e => if isOSError e then .ok (-1) else .error e

/-- The search of `find_spec` once `cache` and `cache_module` are chosen, `:1377-1405`: the
package directory test and loop (`:1378-1388`), the module loop (`:1390-1399`) and the namespace
or `None` tail (`:1400-1405`). `base_path` and every `full_path` use `tail_module` in its
original casing (`:1370`); the cache lookups use `cm`. -/
def ffSearchIn (o : FFS) (gs : FFGetSpec) (target : Option Nat) (ff : FF) (fullname : UStr) (cache : List UStr)
    (cm : UStr) : PyE FFRes := do
  let tail := rpartTail fullname
  let basePath := pathJoin [ff.path, tail]
  let isNs ← if cache.contains cm then do
      match ← ffPkgLoop o gs target fullname basePath ff.loaders with
      | some r => return r
      | none => pathIsdir o.fs basePath
    else pure false
  match ← ffModLoop o gs target ff.path fullname tail cm cache ff.loaders with
  | some r => return r
  | none => if isNs then return .ns basePath else return .none

/-- The search after the cache is current, `:1370-1405`, on the finder `ff`: `tail_module =
fullname.rpartition('.')[2]` (`:1359`), then `_relaxed_path_cache` and `tail_module.lower()`
when `_relax_case()` is true, else `_path_cache` and `tail_module` (`:1371-1376`). -/
def ffSearch (o : FFS) (relax : Bool) (gs : FFGetSpec) (target : Option Nat) (ff : FF) (fullname : UStr) :
    PyE FFRes := do
  let tail := rpartTail fullname
  let (cache, cm) ← if relax then do pure (ff.relaxed, ← lower tail) else pure (ff.cache, tail)
  ffSearchIn o gs target ff fullname cache cm

/-- `FileFinder.find_spec(fullname, target)`, `:1356-1405`; `relax` is `_relax_case()`. Returns
the result and the finder afterwards (the refilled cache and new mtime stay when the search then
raises). -/
def ffFindSpec (o : FFS) (plat : String) (relax : Bool) (gs : FFGetSpec) (target : Option Nat) (ff : FF)
    (fullname : UStr) : PyE FFRes × FF :=
  match ffMtime o ff with
  | .error e => (.error e, ff)
  | .ok mtime =>
    let filled : PyE FF := if mtime ≠ ff.mtime then
        (ffFill o plat ff).map ({ · with mtime := mtime }) else .ok ff
    match filled with
    | .error e => (.error e, ff)
    | .ok ff => (ffSearch o relax gs target ff fullname, ff)

/-- `FileFinder.path_hook(*loader_details)`'s closure, `:1450-1454`. -/
def ffPathHook (fs : FS) (details : List (Nat × List UStr)) (path : UStr) : PyE FF := do
  if !(← pathIsdir fs path) then
    throw { cls := "ImportError", msg := "only directories are supported", path := some (String.ofList (path.map Char.ofNat)) }
  ffInit fs path details

/-- `FileFinder.__repr__`, `:1487-1488`: `f'FileFinder({self.path!r})'`. -/
def ffRepr (ff : FF) : UStr := u "FileFinder(" ++ reprU ff.path ++ u ")"

/-! ### Properties -/

/-- `FileFinder.__init__` (`:1330-1345`), `invalidate_caches` (`:1347-1349`), `path_hook`'s
closure (`:1450-1454`) and `__repr__` (`:1487-1488`), for every `_os`. `__init__` has one loop
and one branch: `_loaders` lists `(suffix, loader)` for each detail and each of its suffixes, in
order (clause 1); an empty path or `'.'` takes `_os.getcwd()`, whose exception propagates
(clauses 2-3); any other path goes through `_path_abspath`, whose exception propagates
(clauses 4-5); the mtime starts at `-1` and the caches empty. `invalidate_caches` sets the mtime to
`-1` and nothing else (clause 6). The closure: `_path_isdir(path)`'s exception propagates
(clause 7), false raises `ImportError('only directories are supported', path=path)` (clause 8),
true builds `FileFinder(path, *loader_details)` (clause 9). `__repr__` is `'FileFinder(' +
repr(path) + ')'` (clause 10). -/
def FfInitRules : Prop :=
  ∀ (fs : FS) (details : List (Nat × List UStr)),
    (∀ path ff, ffInit fs path details = .ok ff →
      ff.loaders = details.flatMap (fun d => d.2.map (·, d.1)) ∧ ff.mtime = -1 ∧ ff.cache = [] ∧
        ff.relaxed = []) ∧
    (∀ path c, (path = [] ∨ path = u ".") → fs.getcwd = .ok c →
      (ffInit fs path details).map (·.path) = .ok c) ∧
    (∀ path e, (path = [] ∨ path = u ".") → fs.getcwd = .error e → ffInit fs path details = .error e) ∧
    (∀ path a, path ≠ [] → path ≠ u "." → pathAbspathFs fs path = .ok a →
      (ffInit fs path details).map (·.path) = .ok a) ∧
    (∀ path e, path ≠ [] → path ≠ u "." → pathAbspathFs fs path = .error e →
      ffInit fs path details = .error e) ∧
    (∀ ff, ffInvalidate ff = { ff with mtime := -1 }) ∧
    (∀ path e, pathIsdir fs path = .error e → ffPathHook fs details path = .error e) ∧
    (∀ path, pathIsdir fs path = .ok false → ffPathHook fs details path =
      .error { cls := "ImportError", msg := "only directories are supported", path := some (String.ofList (path.map Char.ofNat)) }) ∧
    (∀ path, pathIsdir fs path = .ok true → ffPathHook fs details path = ffInit fs path details) ∧
    (∀ ff, ffRepr ff = u "FileFinder(" ++ reprU ff.path ++ u ")")

theorem ffInitRules_proven : FfInitRules := by
  intro fs details
  refine ⟨fun path ff h => ?_, fun path c hp hc => ?_, fun path e hp hc => ?_,
    fun path a h1 h2 ha => ?_, fun path e h1 h2 ha => ?_, fun ff => rfl, fun path e h => ?_,
    fun path h => ?_, fun path h => ?_, fun ff => rfl⟩
  · unfold ffInit at h
    split at h
    · cases hc : fs.getcwd <;> simp [hc, bind, Except.bind, pure, Except.pure] at h
      subst h; simp
    · cases hc : pathAbspathFs fs path <;> simp [hc, bind, Except.bind, pure, Except.pure] at h
      subst h; simp
  · simp [ffInit, hp, hc, bind, Except.bind, pure, Except.pure, Except.map]
  · simp [ffInit, hp, hc, bind, Except.bind]
  · simp [ffInit, h1, h2, ha, bind, Except.bind, pure, Except.pure, Except.map]
  · simp [ffInit, h1, h2, ha, bind, Except.bind]
  · simp [ffPathHook, h, bind, Except.bind]
  · simp [ffPathHook, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [ffPathHook, h, bind, Except.bind]

/-- `FileFinder._fill_cache` (`:1407-1436`) and `find_spec` (`:1356-1405`), for every `_os`,
platform, `_relax_case()` result and `_get_spec`.
`_fill_cache`: `listdir(path or getcwd())` raising `FileNotFoundError`, `PermissionError` or
`NotADirectoryError` (from `getcwd` too) gives an empty listing, another exception propagates
(clause 1); on a non-Windows platform `_path_cache` is the listing (clause 2); on Windows the
part after the first dot is lower-cased (clause 3); `_relaxed_path_cache` is the lower-cased
listing on a case-insensitive platform and is kept otherwise (clause 4).
`find_spec`: the mtime read's non-`OSError` exception propagates with the finder unchanged
(clause 5); a new mtime refills the cache, whose exception propagates with the finder unchanged
(clause 6), and otherwise stores the cache and the mtime (clause 7); an unchanged mtime keeps the
cache (clause 8); so after `invalidate_caches` the cache is refilled unless the mtime read fails
with an `OSError` (read as `-1`) (clause 9). The search: with `cache_module` in the cache, the
first `__init__` + suffix that `_path_isfile` gives `self._get_spec(..., [base_path])` (clause
10), else `is_namespace = _path_isdir(base_path)`; then the first `tail + suffix` in the cache that
is a file gives `self._get_spec(..., None)` (clause 11); else the namespace spec when
`is_namespace` (clause 12) and `None` otherwise (clause 13). Every `_path_isfile`,
`_path_isdir` and `_get_spec` exception propagates (they are steps of `do` blocks, clauses 14-15
for the loops). -/
def FfFindBase : Prop :=
  ∀ (o : FFS) (plat : String) (relax : Bool) (gs : FFGetSpec) (target : Option Nat) (ff : FF) (fullname : UStr),
    let listed := ffListed o ff
    (∀ e, listed = .error e → fillCaught e = false → ffFill o plat ff = .error e) ∧
    ((∀ c, listed = .ok c → "win".isPrefixOf plat = false → startsWithAny plat caseInsensitive = false →
        ffFill o plat ff = .ok { ff with cache := c }) ∧
      (∀ e, listed = .error e → fillCaught e = true → "win".isPrefixOf plat = false →
        startsWithAny plat caseInsensitive = false → ffFill o plat ff = .ok { ff with cache := [] })) ∧
    (∀ c pc, listed = .ok c → "win".isPrefixOf plat = true → c.mapM winLowerSuffix = .ok pc →
      ∀ r, c.mapM lower = .ok r → ffFill o plat ff = .ok { ff with cache := pc, relaxed := r }) ∧
    (∀ c r, listed = .ok c → "win".isPrefixOf plat = false →
      startsWithAny plat caseInsensitive = true → c.mapM lower = .ok r →
      ffFill o plat ff = .ok { ff with cache := c, relaxed := r }) ∧
    (∀ e, ffMtime o ff = .error e → ffFindSpec o plat relax gs target ff fullname = (.error e, ff)) ∧
    (∀ m e, ffMtime o ff = .ok m → m ≠ ff.mtime → ffFill o plat ff = .error e →
      ffFindSpec o plat relax gs target ff fullname = (.error e, ff)) ∧
    (∀ m ff', ffMtime o ff = .ok m → m ≠ ff.mtime → ffFill o plat ff = .ok ff' →
      ffFindSpec o plat relax gs target ff fullname =
        (ffSearch o relax gs target { ff' with mtime := m } fullname, { ff' with mtime := m })) ∧
    (ffMtime o ff = .ok ff.mtime →
      ffFindSpec o plat relax gs target ff fullname = (ffSearch o relax gs target ff fullname, ff)) ∧
    (ffMtime o (ffInvalidate ff) = .ok (-1) →
      ffFindSpec o plat relax gs target (ffInvalidate ff) fullname =
        (ffSearch o relax gs target (ffInvalidate ff) fullname, ffInvalidate ff)) ∧
    (∀ base sfx cls rest,
      pathIsfile o.fs (pathJoin [base, u "__init__" ++ sfx]) = .ok true →
      ffPkgLoop o gs target fullname base ((sfx, cls) :: rest) =
        (gs cls fullname (pathJoin [base, u "__init__" ++ sfx]) (some [base]) target).map
          (fun r => some (.spec r))) ∧
    (∀ dir tail cm cache sfx cls rest, cache.contains (cm ++ sfx) = true →
      pathIsfile o.fs (pathJoin [dir, tail ++ sfx]) = .ok true →
      ffModLoop o gs target dir fullname tail cm cache ((sfx, cls) :: rest) =
        (gs cls fullname (pathJoin [dir, tail ++ sfx]) none target).map (fun r => some (.spec r))) ∧
    (relax = false → (ff.cache.contains (rpartTail fullname)) = true →
      ffPkgLoop o gs target fullname (pathJoin [ff.path, rpartTail fullname]) ff.loaders = .ok none →
      pathIsdir o.fs (pathJoin [ff.path, rpartTail fullname]) = .ok true →
      ffModLoop o gs target ff.path fullname (rpartTail fullname) (rpartTail fullname) ff.cache
        ff.loaders = .ok none →
      ffSearch o relax gs target ff fullname = .ok (.ns (pathJoin [ff.path, rpartTail fullname]))) ∧
    (relax = false → (ff.cache.contains (rpartTail fullname)) = false →
      ffModLoop o gs target ff.path fullname (rpartTail fullname) (rpartTail fullname) ff.cache
        ff.loaders = .ok none →
      ffSearch o relax gs target ff fullname = .ok .none) ∧
    (∀ base sfx cls rest, pathIsfile o.fs (pathJoin [base, u "__init__" ++ sfx]) = .ok false →
      ffPkgLoop o gs target fullname base ((sfx, cls) :: rest) = ffPkgLoop o gs target fullname base rest) ∧
    (∀ dir tail cm cache sfx cls rest,
      (cache.contains (cm ++ sfx) = false ∨ pathIsfile o.fs (pathJoin [dir, tail ++ sfx]) = .ok false) →
      ffModLoop o gs target dir fullname tail cm cache ((sfx, cls) :: rest) =
        ffModLoop o gs target dir fullname tail cm cache rest)

theorem ffFindBase_proven : FfFindBase := by
  intro o plat relax gs target ff fullname listed
  refine ⟨fun e h hc => ?_, ⟨fun c h hw hci => ?_, fun e h hc hw hci => ?_⟩,
    fun c pc h hw hp r hr => ?_, fun c r h hw hci hr => ?_, fun e h => ?_, fun m e h hm hf => ?_,
    fun m ff' h hm hf => ?_, fun h => ?_, fun h => ?_, fun base sfx cls rest hf => ?_,
    fun dir tail cm cache sfx cls rest hc hf => ?_, fun hr hc hp hd hm => ?_, fun hr hc hm => ?_,
    fun base sfx cls rest hf => ?_, fun dir tail cm cache sfx cls rest h => ?_⟩
  · simp [ffFill, ffContents, show ffListed o ff = _ from h, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [ffFill, ffContents, show ffListed o ff = _ from h, hw, hci, bind, Except.bind, pure, Except.pure]
  · simp [ffFill, ffContents, show ffListed o ff = _ from h, hc, hw, hci, bind, Except.bind, pure, Except.pure]
  · have hci : startsWithAny plat caseInsensitive = true := by
      simp only [startsWithAny, caseInsensitive, caseInsensitiveBytesKey, caseInsensitiveStrKey,
        List.any_append, List.any_cons, List.any_nil]
      simp [hw]
    simp [ffFill, ffContents, show ffListed o ff = _ from h, hw, hci, hp, hr, bind, Except.bind, pure, Except.pure]
  · simp [ffFill, ffContents, show ffListed o ff = _ from h, hw, hci, hr, bind, Except.bind, pure, Except.pure]
  · simp [ffFindSpec, h]
  · simp [ffFindSpec, h, hm, hf, Except.map]
  · simp [ffFindSpec, h, hm, hf, Except.map]
  · simp [ffFindSpec, h]
  · rw [ffFindSpec, h]; simp [ffInvalidate]
  · cases hg : gs cls fullname (pathJoin [base, u "__init__" ++ sfx]) (some [base]) target <;>
      simp [ffPkgLoop, hf, hg, bind, Except.bind, pure, Except.pure, Except.map]
  · have hc' : cm ++ sfx ∈ cache := by simpa using hc
    cases hg : gs cls fullname (pathJoin [dir, tail ++ sfx]) none target <;>
      simp [ffModLoop, hc', hf, hg, bind, Except.bind, pure, Except.pure, Except.map]
  · have hc' : rpartTail fullname ∈ ff.cache := by simpa using hc
    simp [ffSearch, ffSearchIn, hr, hc', hp, hd, hm, bind, Except.bind, pure, Except.pure]
  · have hc' : rpartTail fullname ∉ ff.cache := by simpa using hc
    simp [ffSearch, ffSearchIn, hr, hc', hm, bind, Except.bind, pure, Except.pure]
  · simp [ffPkgLoop, hf, bind, Except.bind, pure, Except.pure]
  · rcases h with h | h
    · have hc' : cm ++ sfx ∉ cache := by simpa using h
      simp [ffModLoop, hc', bind, Except.bind, pure, Except.pure]
    · by_cases hc : cm ++ sfx ∈ cache
      · simp [ffModLoop, hc, h, bind, Except.bind, pure, Except.pure]
      · simp [ffModLoop, hc, bind, Except.bind, pure, Except.pure]

/-! ### The search, end to end, and `_fill_cache` on every platform -/

/-- Which cache and `cache_module` `find_spec` reads (`:1371-1376`): `_path_cache` and
`tail_module` when `_relax_case()` is false; `_relaxed_path_cache` and `tail_module.lower()` when
it is true. -/
def FfKey (relax : Bool) (ff : FF) (fullname : UStr) (cache : List UStr) (cm : UStr) : Prop :=
  (relax = false ∧ cache = ff.cache ∧ cm = rpartTail fullname) ∨
  (relax = true ∧ cache = ff.relaxed ∧ lower (rpartTail fullname) = .ok cm)

theorem ffSearch_key {o : FFS} {relax : Bool} {gs : FFGetSpec} {target : Option Nat} {ff : FF} {fullname : UStr}
    {cache : List UStr} {cm : UStr} (h : FfKey relax ff fullname cache cm) :
    ffSearch o relax gs target ff fullname = ffSearchIn o gs target ff fullname cache cm := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hl⟩
  · simp [ffSearch, bind, Except.bind, pure, Except.pure]
  · simp [ffSearch, hl, bind, Except.bind, pure, Except.pure]

theorem ffPkgLoop_prefix (o : FFS) (gs : FFGetSpec) (target : Option Nat) (fullname base : UStr) (sfx : UStr) (cls : Nat)
    (rest : List (UStr × Nat))
    (hf : pathIsfile o.fs (pathJoin [base, u "__init__" ++ sfx]) = .ok true) :
    ∀ pre : List (UStr × Nat),
      (∀ p ∈ pre, pathIsfile o.fs (pathJoin [base, u "__init__" ++ p.1]) = .ok false) →
      ffPkgLoop o gs target fullname base (pre ++ (sfx, cls) :: rest) =
        (gs cls fullname (pathJoin [base, u "__init__" ++ sfx]) (some [base]) target).map
          (fun r => some (.spec r))
  | [], _ => by
    cases hg : gs cls fullname (pathJoin [base, u "__init__" ++ sfx]) (some [base]) target <;>
      simp [ffPkgLoop, hf, hg, bind, Except.bind, pure, Except.pure, Except.map]
  | p :: pre, h => by
    have hp := h p (by simp)
    have ih := ffPkgLoop_prefix o gs target fullname base sfx cls rest hf pre
      (fun q hq => h q (by simp [hq]))
    simp only [List.cons_append]
    rw [← ih]
    simp [ffPkgLoop, hp, bind, Except.bind, pure, Except.pure]

theorem ffModLoop_prefix (o : FFS) (gs : FFGetSpec) (target : Option Nat) (dir fullname tail cm : UStr)
    (cache : List UStr) (sfx : UStr) (cls : Nat) (rest : List (UStr × Nat))
    (hc : cache.contains (cm ++ sfx) = true)
    (hf : pathIsfile o.fs (pathJoin [dir, tail ++ sfx]) = .ok true) :
    ∀ pre : List (UStr × Nat),
      (∀ p ∈ pre, cache.contains (cm ++ p.1) = false ∨
        pathIsfile o.fs (pathJoin [dir, tail ++ p.1]) = .ok false) →
      ffModLoop o gs target dir fullname tail cm cache (pre ++ (sfx, cls) :: rest) =
        (gs cls fullname (pathJoin [dir, tail ++ sfx]) none target).map (fun r => some (.spec r))
  | [], _ => by
    have hc' : cm ++ sfx ∈ cache := by simpa using hc
    cases hg : gs cls fullname (pathJoin [dir, tail ++ sfx]) none target <;>
      simp [ffModLoop, hc', hf, hg, bind, Except.bind, pure, Except.pure, Except.map]
  | p :: pre, h => by
    have ih := ffModLoop_prefix o gs target dir fullname tail cm cache sfx cls rest hc hf pre
      (fun q hq => h q (by simp [hq]))
    simp only [List.cons_append]
    rw [← ih]
    rcases h p (by simp) with hp | hp
    · have hc' : cm ++ p.1 ∉ cache := by simpa using hp
      simp [ffModLoop, hc', bind, Except.bind, pure, Except.pure]
    · by_cases hc' : cm ++ p.1 ∈ cache
      · simp [ffModLoop, hc', hp, bind, Except.bind, pure, Except.pure]
      · simp [ffModLoop, hc', bind, Except.bind, pure, Except.pure]

/-- `FileFinder.find_spec`'s search (`:1370-1405`), end to end, for every `_os`, `_relax_case()`
result, `_get_spec` and finder. Branches of the body, each with its clause, where `tail` is
`fullname.rpartition('.')[2]`, `base` is `_path_join(self.path, tail)` (original casing) and
(`cache`, `cm`) is chosen by `FfKey` (`_relaxed_path_cache` and `tail.lower()` when relax is true,
`_path_cache` and `tail` otherwise; `str.lower()` never raises in Python, clause 1 is the model's
propagation only):
* `cm in cache` (`:1378`) and the package loop (`:1380-1384`) meets, after loaders whose
  `base/__init__<suffix>` is not a file, one that is: `self._get_spec(cls, fullname,
  base/__init__<suffix>, [base], target)`'s result or exception, whatever the module loop would
  find (packages before modules) (clause 2);
* the package loop's exception (`_path_isfile` or `_get_spec`) propagates (clause 3), and so does
  `_path_isdir(base)`'s when the loop ends (`:1388`, clause 4);
* the module loop (`:1390-1399`) with `is_namespace = b` (`_path_isdir(base)` when `cm in cache`
  and no package file, `False` when `cm not in cache`): after loaders that are not cached or not
  files, the first `cm + suffix` in `cache` whose `path/tail<suffix>` is a file gives
  `self._get_spec(cls, fullname, path/tail<suffix>, None, target)`'s result or exception
  (clause 5); the loop's exception propagates (clause 6); a loop that finds nothing gives the
  namespace spec `[base]` when `b` and `None` otherwise (clause 7);
* the loops step by step: an empty loop finds nothing (clause 8); `_path_isfile`'s exception in
  either loop propagates (clauses 9-10).
`_fill_cache` (`:1407-1436`) on every platform: a listing that raises `FileNotFoundError`,
`PermissionError` or `NotADirectoryError` is an empty listing, so `_path_cache` becomes empty and,
on a case-insensitive platform (Windows, darwin, cygwin, iOS, ...), `_relaxed_path_cache` too; on
the others `_relaxed_path_cache` is kept (clause 11). -/
def FfSearchRules : Prop :=
  ∀ (o : FFS) (relax : Bool) (gs : FFGetSpec) (target : Option Nat) (ff : FF) (fullname : UStr),
    let tail := rpartTail fullname
    let base := pathJoin [ff.path, tail]
    (∀ e, relax = true → lower tail = .error e → ffSearch o relax gs target ff fullname = .error e) ∧
    (∀ cache cm, FfKey relax ff fullname cache cm →
      (cache.contains cm = true → ∀ pre sfx cls rest, ff.loaders = pre ++ (sfx, cls) :: rest →
        (∀ p ∈ pre, pathIsfile o.fs (pathJoin [base, u "__init__" ++ p.1]) = .ok false) →
        pathIsfile o.fs (pathJoin [base, u "__init__" ++ sfx]) = .ok true →
        ffSearch o relax gs target ff fullname =
          (gs cls fullname (pathJoin [base, u "__init__" ++ sfx]) (some [base]) target).map .spec) ∧
      (cache.contains cm = true → ∀ e, ffPkgLoop o gs target fullname base ff.loaders = .error e →
        ffSearch o relax gs target ff fullname = .error e) ∧
      (cache.contains cm = true → ffPkgLoop o gs target fullname base ff.loaders = .ok none →
        ∀ e, pathIsdir o.fs base = .error e → ffSearch o relax gs target ff fullname = .error e) ∧
      (∀ b, ((cache.contains cm = true ∧ ffPkgLoop o gs target fullname base ff.loaders = .ok none ∧
            pathIsdir o.fs base = .ok b) ∨ (cache.contains cm = false ∧ b = false)) →
        (∀ pre sfx cls rest, ff.loaders = pre ++ (sfx, cls) :: rest →
          (∀ p ∈ pre, cache.contains (cm ++ p.1) = false ∨
            pathIsfile o.fs (pathJoin [ff.path, tail ++ p.1]) = .ok false) →
          cache.contains (cm ++ sfx) = true →
          pathIsfile o.fs (pathJoin [ff.path, tail ++ sfx]) = .ok true →
          ffSearch o relax gs target ff fullname =
            (gs cls fullname (pathJoin [ff.path, tail ++ sfx]) none target).map .spec) ∧
        (∀ e, ffModLoop o gs target ff.path fullname tail cm cache ff.loaders = .error e →
          ffSearch o relax gs target ff fullname = .error e) ∧
        (ffModLoop o gs target ff.path fullname tail cm cache ff.loaders = .ok none →
          ffSearch o relax gs target ff fullname = .ok (if b then .ns base else .none)))) ∧
    (∀ bs, ffPkgLoop o gs target fullname bs [] = .ok none ∧
      ∀ cm cache, ffModLoop o gs target ff.path fullname tail cm cache [] = .ok none) ∧
    (∀ bs sfx cls rest e, pathIsfile o.fs (pathJoin [bs, u "__init__" ++ sfx]) = .error e →
      ffPkgLoop o gs target fullname bs ((sfx, cls) :: rest) = .error e) ∧
    (∀ cm cache sfx cls rest e, cache.contains (cm ++ sfx) = true →
      pathIsfile o.fs (pathJoin [ff.path, tail ++ sfx]) = .error e →
      ffModLoop o gs target ff.path fullname tail cm cache ((sfx, cls) :: rest) = .error e) ∧
    (∀ plat e, ffListed o ff = .error e → fillCaught e = true →
      ffFill o plat ff = .ok
        { ff with cache := [], relaxed := (if startsWithAny plat caseInsensitive then [] else ff.relaxed) })

theorem ffSearchRules_proven : FfSearchRules := by
  intro o relax gs target ff fullname tail base
  refine ⟨fun e hr hl => ?_, fun cache cm hk => ?_, fun bs => ⟨rfl, fun _ _ => rfl⟩,
    fun bs sfx cls rest e hf => ?_, fun cm cache sfx cls rest e hc hf => ?_, fun plat e h hc => ?_⟩
  · subst hr; simp [ffSearch, show lower (rpartTail fullname) = _ from hl, bind, Except.bind]
  · rw [ffSearch_key hk]
    refine ⟨fun hc pre sfx cls rest hl hpre hf => ?_, fun hc e hp => ?_, fun hc hp e hd => ?_,
      fun b hb => ⟨fun pre sfx cls rest hl hpre hc2 hf => ?_, fun e hm => ?_, fun hm => ?_⟩⟩
    · have hc' : cm ∈ cache := by simpa using hc
      have hp := ffPkgLoop_prefix o gs target fullname base sfx cls rest hf pre hpre
      rw [← hl] at hp
      cases hg : gs cls fullname (pathJoin [base, u "__init__" ++ sfx]) (some [base]) target <;>
        simp_all [ffSearchIn, base, tail, bind, Except.bind, pure, Except.pure, Except.map]
    · have hc' : cm ∈ cache := by simpa using hc
      simp_all [ffSearchIn, base, tail, bind, Except.bind]
    · have hc' : cm ∈ cache := by simpa using hc
      simp_all [ffSearchIn, base, tail, bind, Except.bind, pure, Except.pure]
    · have hm := ffModLoop_prefix o gs target ff.path fullname tail cm cache sfx cls rest hc2 hf pre hpre
      rw [← hl] at hm
      rcases hb with ⟨hc, hp, hd⟩ | ⟨hc, rfl⟩
      · have hc' : cm ∈ cache := by simpa using hc
        cases hg : gs cls fullname (pathJoin [ff.path, tail ++ sfx]) none target <;>
          simp_all [ffSearchIn, base, tail, bind, Except.bind, pure, Except.pure, Except.map]
      · have hc' : cm ∉ cache := by simpa using hc
        cases hg : gs cls fullname (pathJoin [ff.path, tail ++ sfx]) none target <;>
          simp_all [ffSearchIn, base, tail, bind, Except.bind, pure, Except.pure, Except.map]
    · rcases hb with ⟨hc, hp, hd⟩ | ⟨hc, rfl⟩
      · have hc' : cm ∈ cache := by simpa using hc
        simp_all [ffSearchIn, base, tail, bind, Except.bind, pure, Except.pure]
      · have hc' : cm ∉ cache := by simpa using hc
        simp_all [ffSearchIn, base, tail, bind, Except.bind, pure, Except.pure]
    · rcases hb with ⟨hc, hp, hd⟩ | ⟨hc, rfl⟩
      · have hc' : cm ∈ cache := by simpa using hc
        cases b <;> simp_all [ffSearchIn, base, tail, bind, Except.bind, pure, Except.pure]
      · have hc' : cm ∉ cache := by simpa using hc
        simp_all [ffSearchIn, base, tail, bind, Except.bind, pure, Except.pure]
  · simp [ffPkgLoop, hf, bind, Except.bind]
  · have hc' : cm ++ sfx ∈ cache := by simpa using hc
    simp [ffModLoop, hc', hf, bind, Except.bind]
  · by_cases hw : "win".isPrefixOf plat = true
    · have hci : startsWithAny plat caseInsensitive = true := by
        simp only [startsWithAny, caseInsensitive, caseInsensitiveBytesKey, caseInsensitiveStrKey,
          List.any_append, List.any_cons, List.any_nil]
        simp [hw]
      simp [ffFill, ffContents, h, hc, hw, hci, bind, Except.bind, pure, Except.pure, List.mapM_nil]
    · cases hci : startsWithAny plat caseInsensitive <;>
        simp [ffFill, ffContents, h, hc, hw, hci, bind, Except.bind, pure, Except.pure, List.mapM_nil]

/-! ### The directory reads: `ffMtime` and `ffListed` unfolded -/

/-- The two reads of the directory, unfolded. Branches:
`find_spec`'s `mtime = _path_stat(self.path or _os.getcwd()).st_mtime` inside
`try: ... except OSError: mtime = -1` (`:1363-1366`):
* a nonempty path is stat'ed itself (no `getcwd` call): its `st_mtime` (clause 1), its `OSError`
  (a subclass included) read as `-1`, another exception propagating (clause 2);
* an empty path calls `_os.getcwd()` inside the `try`: its `OSError` is `-1`, another exception
  propagates (clause 3); its result is stat'ed, with the same two outcomes (clauses 4-5);
`_fill_cache`'s `contents = _os.listdir(path or _os.getcwd())` inside `try: ... except
(FileNotFoundError, PermissionError, NotADirectoryError): contents = []` (`:1410-1415`):
* a nonempty path is listed itself (clause 6);
* an empty path lists `_os.getcwd()` (clause 8), and `getcwd`'s exception is the listing's
  (clause 7), so it is caught like `listdir`'s: a caught class gives empty caches (clause 9), any
  other propagates (clause 10).
End to end through `find_spec` (`:1367-1369`): a stat `OSError` is mtime `-1`, so a finder whose
`_path_mtime` is `-1` (fresh or invalidated) searches without refilling (clause 11), and one whose
mtime differs refills and stores `-1` (clause 12); a non-`OSError` from stat propagates with the
finder unchanged (clause 13). -/
def FfDirReads : Prop :=
  ∀ (o : FFS) (plat : String) (relax : Bool) (gs : FFGetSpec) (target : Option Nat) (ff : FF)
    (fullname : UStr),
    (ff.path ≠ [] → ∀ s, o.fs.stat ff.path = .ok s → ffMtime o ff = .ok s.mtime) ∧
    (ff.path ≠ [] → ∀ e, o.fs.stat ff.path = .error e →
      ffMtime o ff = if isOSError e then .ok (-1) else .error e) ∧
    (ff.path = [] → ∀ e, o.fs.getcwd = .error e →
      ffMtime o ff = if isOSError e then .ok (-1) else .error e) ∧
    (ff.path = [] → ∀ c s, o.fs.getcwd = .ok c → o.fs.stat c = .ok s →
      ffMtime o ff = .ok s.mtime) ∧
    (ff.path = [] → ∀ c e, o.fs.getcwd = .ok c → o.fs.stat c = .error e →
      ffMtime o ff = if isOSError e then .ok (-1) else .error e) ∧
    (ff.path ≠ [] → ffListed o ff = o.listdir ff.path) ∧
    (ff.path = [] → ∀ e, o.fs.getcwd = .error e → ffListed o ff = .error e) ∧
    (ff.path = [] → ∀ c, o.fs.getcwd = .ok c → ffListed o ff = o.listdir c) ∧
    (ff.path = [] → ∀ e, o.fs.getcwd = .error e → fillCaught e = true →
      ffFill o plat ff = .ok { ff with cache := [], relaxed := (if startsWithAny plat caseInsensitive then [] else ff.relaxed) }) ∧
    (ff.path = [] → ∀ e, o.fs.getcwd = .error e → fillCaught e = false →
      ffFill o plat ff = .error e) ∧
    (ff.path ≠ [] → ∀ e, o.fs.stat ff.path = .error e → isOSError e = true → ff.mtime = -1 →
      ffFindSpec o plat relax gs target ff fullname =
        (ffSearch o relax gs target ff fullname, ff)) ∧
    (ff.path ≠ [] → ∀ e, o.fs.stat ff.path = .error e → isOSError e = true → ff.mtime ≠ -1 →
      ∀ ff', ffFill o plat ff = .ok ff' →
      ffFindSpec o plat relax gs target ff fullname =
        (ffSearch o relax gs target { ff' with mtime := -1 } fullname, { ff' with mtime := -1 })) ∧
    (ff.path ≠ [] → ∀ e, o.fs.stat ff.path = .error e → isOSError e = false →
      ffFindSpec o plat relax gs target ff fullname = (.error e, ff))

theorem ffDirReads_proven : FfDirReads := by
  intro o plat relax gs target ff fullname
  have hmt : ∀ e, ff.path ≠ [] → o.fs.stat ff.path = .error e →
      ffMtime o ff = if isOSError e then .ok (-1) else .error e := by
    intro e hp h
    cases ho : isOSError e <;> simp [ffMtime, hp, h, ho, bind, Except.bind, pure, Except.pure]
  refine ⟨fun hp s h => ?_, fun hp e h => hmt e hp h, fun hp e h => ?_, fun hp c s hc h => ?_,
    fun hp c e hc h => ?_, fun hp => ?_, fun hp e h => ?_, fun hp c h => ?_,
    fun hp e h hc => ?_, fun hp e h hc => ?_, fun hp e h ho hm => ?_,
    fun hp e h ho hm ff' hf => ?_, fun hp e h ho => ?_⟩
  · simp [ffMtime, hp, h, bind, Except.bind, pure, Except.pure]
  · cases ho : isOSError e <;> simp [ffMtime, hp, h, ho, bind, Except.bind]
  · simp [ffMtime, hp, h, hc, bind, Except.bind, pure, Except.pure]
  · cases ho : isOSError e <;> simp [ffMtime, hp, h, hc, ho, bind, Except.bind, pure, Except.pure]
  · simp [ffListed, hp, bind, Except.bind, pure, Except.pure]
  · simp [ffListed, hp, h, bind, Except.bind]
  · simp [ffListed, hp, h, bind, Except.bind, pure, Except.pure]
  · have hl : ffListed o ff = .error e := by simp [ffListed, hp, h, bind, Except.bind]
    exact (ffSearchRules_proven o relax gs target ff fullname).2.2.2.2.2 plat e hl hc
  · have hl : ffListed o ff = .error e := by simp [ffListed, hp, h, bind, Except.bind]
    exact (ffFindBase_proven o plat relax gs target ff fullname).1 e hl hc
  · have h1 := hmt e hp h
    rw [ho] at h1
    simp only [ite_true] at h1
    rw [← hm] at h1
    exact (ffFindBase_proven o plat relax gs target ff fullname).2.2.2.2.2.2.2.1 h1
  · have h1 := hmt e hp h
    rw [ho] at h1
    simp only [ite_true] at h1
    exact (ffFindBase_proven o plat relax gs target ff fullname).2.2.2.2.2.2.1 (-1) ff' h1
      (fun h => hm h.symm) hf
  · have h1 := hmt e hp h
    rw [ho] at h1
    exact (ffFindBase_proven o plat relax gs target ff fullname).2.2.2.2.1 e h1

/-- `FileFinder.find_spec` and `_fill_cache`: the refill and mtime rules and the loop steps
(`FfFindBase`), the search end to end with `_relax_case()` and `_fill_cache`'s caught listing
on every platform (`FfSearchRules`), and the directory reads unfolded (`FfDirReads`). -/
def FfFindRules : Prop := FfFindBase ∧ FfSearchRules ∧ FfDirReads

theorem ffFindRules_proven : FfFindRules :=
  ⟨ffFindBase_proven, ffSearchRules_proven, ffDirReads_proven⟩

end PyLean.ImportSys.Ext
