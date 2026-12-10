import PyLean.ImportSys.ExtPath
import PyLean.ImportSys.SpecProps

/-!
Properties of `PathFinder` and `NamespacePath` (`ImportSys/ExtPath.lean`), for every
interpreter state and every behaviour of the callbacks (hooks, finders, `getcwd`, path finders),
which may raise and change the state. The comment above each statement lists the branches and
the clause fixing each; states are threaded explicitly, so each clause also fixes the effects.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

@[simp] theorem M.bind_apply {α β : Type} (m : M α) (f : α → M β) (s : St) :
    (m >>= f) s = match m s with
      | (.ok a, s') => f a s'
      | (.error e, s') => (.error e, s') := rfl
@[simp] theorem M.pure_apply {α : Type} (a : α) (s : St) : (pure a : M α) s = (.ok a, s) := rfl
@[simp] theorem M.throw_apply {α : Type} (e : Exc) (s : St) : (M.throw e : M α) s = (.error e, s) :=
  rfl
@[simp] theorem M.get_apply (s : St) : M.get s = (.ok s, s) := rfl
@[simp] theorem M.set_apply (s t : St) : M.set t s = (.ok (), t) := rfl
@[simp] theorem M.attempt_apply {α : Type} (m : M α) (s : St) :
    m.attempt s = (.ok (m s).1, (m s).2) := rfl

/-! ### `PathFinder._path_hooks` -/

/-- `PathFinder._path_hooks(path)`, `:1203-1213`, for every hook behaviour and state.
Branches: `sys.path_hooks is None`: no warning, and iterating `None` raises `TypeError`
(clause 1); an empty list calls `_warnings.warn('sys.path_hooks is empty', ImportWarning)`, whose
exception (the `ImportWarning` itself under `-W error`, or whatever a `showwarning` raises)
propagates (clause 2a), and otherwise the empty loop returns `None` with the warning's effects
kept (clause 2b; with the default filters the warning is recorded, clause 2c); a non-empty list
runs the loop without a warning (clause 3). The loop: no hook left
gives `None` (the `for`'s `else`, clause 4); a hook's result, `None` included, is returned at once
(clause 5); an `ImportError` (or subclass) moves to the next hook with the hook's effects kept
(clause 6); any other exception propagates (clause 7). -/
def PathHooksRules : Prop :=
  ∀ (E : Env) (path : String) (s : St),
    (s.hooks = none → pathHooks E path s =
      (.error (.typeError "'NoneType' object is not iterable"), s)) ∧
    (∀ e s', s.hooks = some [] → E.warn "sys.path_hooks is empty" s = (.error e, s') →
      pathHooks E path s = (.error e, s')) ∧
    (∀ s', s.hooks = some [] → E.warn "sys.path_hooks is empty" s = (.ok (), s') →
      pathHooks E path s = (.ok none, s')) ∧
    (s.hooks = some [] → E.warn = warnRecord → pathHooks E path s =
      (.ok none, { s with warns := s.warns ++ ["sys.path_hooks is empty"] })) ∧
    (∀ hs, s.hooks = some hs → hs ≠ [] → pathHooks E path s = hookLoop E path hs s) ∧
    hookLoop E path [] s = (.ok none, s) ∧
    (∀ h hs f s', E.hook h path s = (.ok f, s') → hookLoop E path (h :: hs) s = (.ok f, s')) ∧
    (∀ h hs e s', E.hook h path s = (.error e, s') → isImportError e = true →
      hookLoop E path (h :: hs) s = hookLoop E path hs s') ∧
    (∀ h hs e s', E.hook h path s = (.error e, s') → isImportError e = false →
      hookLoop E path (h :: hs) s = (.error e, s'))

theorem pathHooksRules_proven : PathHooksRules := by
  intro E path s
  refine ⟨fun h => ?_, fun e s' h hw => ?_, fun s' h hw => ?_, fun h hw => ?_, fun hs h hne => ?_,
    rfl, fun h hs f s' hh => ?_, fun h hs e s' hh hi => ?_, fun h hs e s' hh hi => ?_⟩
  · simp [pure, M.pure, pathHooks, h]
  · simp [pure, M.pure, pathHooks, h, hw]
  · simp [pure, M.pure, pathHooks, h, hw, hookLoop]
  · simp [pure, M.pure, pathHooks, h, hw, warnRecord, hookLoop]
  · have : hs.isEmpty = false := by cases hs <;> simp_all
    simp [pure, M.pure, pathHooks, h, hne]
  · simp [pure, M.pure, hookLoop, hh]
  · simp [pure, M.pure, hookLoop, hh, hi]
  · simp [pure, M.pure, hookLoop, hh, hi]

/-! ### `PathFinder._path_importer_cache` -/

/-- The cache step of `_path_importer_cache` for the path `p` in state `s`, as an outcome `r`
must satisfy it (`:1229-1235`): a cached entry (a finder or `None`) is returned with no hook run
and no change; a missing one runs `_path_hooks(p)`, whose exception propagates with nothing
cached, and whose result `f` is stored under `p` (replacing an entry a hook added, else
appended) and returned. -/
def CacheStep (E : Env) (p : String) (s : St) (r : PyE (Option Nat) × St) : Prop :=
  (∀ q, s.cache.find? (·.1 == p) = some q → r = (.ok q.2, s)) ∧
  (s.cache.find? (·.1 == p) = none → ∀ e s', pathHooks E p s = (.error e, s') → r = (.error e, s')) ∧
  (s.cache.find? (·.1 == p) = none → ∀ f s', pathHooks E p s = (.ok f, s') →
    r = (.ok f, { s' with cache := dictSet s'.cache p f }))

/-- `PathFinder._path_importer_cache(path)`, `:1216-1235`, for every state, hook behaviour and
`getcwd`. Branches: a non-empty path goes to the cache step (clause 1, `CacheStep`'s three
branches); `path == ''` calls `_os.getcwd()`: `FileNotFoundError` or `PermissionError` returns
`None` with nothing cached (clause 2), another exception propagates (clause 3), and a result `c`
goes to the cache step with `c` (clause 4). -/
def PathImporterCacheRules : Prop :=
  ∀ (E : Env) (s : St),
    (∀ path, path ≠ "" → CacheStep E path s (pathImporterCache E path s)) ∧
    (∀ e s', E.getcwd s = (.error e, s') → (e.cls = "FileNotFoundError" ∨ e.cls = "PermissionError") →
      pathImporterCache E "" s = (.ok none, s')) ∧
    (∀ e s', E.getcwd s = (.error e, s') → e.cls ≠ "FileNotFoundError" →
      e.cls ≠ "PermissionError" → pathImporterCache E "" s = (.error e, s')) ∧
    (∀ c s', E.getcwd s = (.ok c, s') → CacheStep E c s' (pathImporterCache E "" s))

theorem pathImporterCacheRules_proven : PathImporterCacheRules := by
  intro E s
  refine ⟨fun path hp => ⟨fun q h => ?_, fun h e s' hh => ?_, fun h f s' hh => ?_⟩,
    fun e s' h hc => ?_, fun e s' h h1 h2 => ?_,
    fun c s' h => ⟨fun q h' => ?_, fun h' e s'' hh => ?_, fun h' f s'' hh => ?_⟩⟩
  · obtain ⟨k, v⟩ := q; simp [pure, M.pure, pathImporterCache, hp, h]
  · simp [pure, M.pure, pathImporterCache, hp, h, hh]
  · simp [pure, M.pure, pathImporterCache, hp, h, hh]
  · rcases hc with hc | hc <;> simp [pure, M.pure, pathImporterCache, h, hc]
  · simp [pure, M.pure, pathImporterCache, h, h1, h2]
  · obtain ⟨k, v⟩ := q; simp [pure, M.pure, pathImporterCache, h, h']
  · simp [pure, M.pure, pathImporterCache, h, h', hh]
  · simp [pure, M.pure, pathImporterCache, h, h', hh]

/-! ### `PathFinder._get_spec`, `find_spec` -/

/-- `PathFinder._get_spec(fullname, path, target)`, `:1238-1264`, for every state and callback,
with `namespace_path` so far `ns`. Branches of the loop: no entry left builds
`ModuleSpec(fullname, None)` with `submodule_search_locations = namespace_path` (clause 1); a
non-`str` entry is skipped (clause 2); for a `str` entry, `_path_importer_cache`'s exception
propagates (clause 3) and `None` skips it (clause 4); `finder.find_spec`'s exception propagates
(clause 5) and `None` skips (clause 6); a spec with a loader is returned at once (clause 7); a
loaderless spec with `submodule_search_locations` `None` raises `ImportError('spec missing
loader')` (clause 8), otherwise its portions are appended and the loop goes on (clause 9).
Before the loop, `for entry in path` iterates `path` (`:1243`): a list as it is, the loop
starting with `[]` (clause 10); a `NamespacePath` (a namespace parent's `__path__`, as
`_bootstrap._find_spec` passes it) runs its `__iter__`, i.e. its `_recalculate` (`IterNsRules`),
which may re-enter `_get_spec` and the hooks for the parent: its exception propagates with its
effects (clause 11), and otherwise the loop runs over the recalculated list in the state it left
(clause 12). -/
def GetSpecRules : Prop :=
  ∀ (E : Env) (fullname : String) (s : St) (ns : List PEntry),
    getSpecLoop E fullname [] ns s = (.ok { name := fullname, loader := none, ssl := some ns }, s) ∧
    (∀ n rest, getSpecLoop E fullname (.int n :: rest) ns s = getSpecLoop E fullname rest ns s) ∧
    (∀ (entry : String) (rest : List PEntry),
      (∀ e s', pathImporterCache E entry s = (.error e, s') →
        getSpecLoop E fullname (.str entry :: rest) ns s = (.error e, s')) ∧
      (∀ s', pathImporterCache E entry s = (.ok none, s') →
        getSpecLoop E fullname (.str entry :: rest) ns s = getSpecLoop E fullname rest ns s') ∧
      ∀ f s', pathImporterCache E entry s = (.ok (some f), s') →
        (∀ e s'', E.findSpec f fullname s' = (.error e, s'') →
          getSpecLoop E fullname (.str entry :: rest) ns s = (.error e, s'')) ∧
        (∀ s'', E.findSpec f fullname s' = (.ok none, s'') →
          getSpecLoop E fullname (.str entry :: rest) ns s = getSpecLoop E fullname rest ns s'') ∧
        (∀ sp s'', E.findSpec f fullname s' = (.ok (some sp), s'') → sp.loader.isSome →
          getSpecLoop E fullname (.str entry :: rest) ns s = (.ok sp, s'')) ∧
        (∀ sp s'', E.findSpec f fullname s' = (.ok (some sp), s'') → sp.loader = none →
          sp.ssl = none → getSpecLoop E fullname (.str entry :: rest) ns s =
            (.error (Exc.importError "spec missing loader"), s'')) ∧
        (∀ sp s'' portions, E.findSpec f fullname s' = (.ok (some sp), s'') →
          sp.loader = none → sp.ssl = some portions →
          getSpecLoop E fullname (.str entry :: rest) ns s =
            getSpecLoop E fullname rest (ns ++ portions) s'')) ∧
    (∀ l, getSpec E fullname (.list l) s = getSpecLoop E fullname l [] s) ∧
    (∀ k e s', iterNsF E nsFuel k s = (.error e, s') → getSpec E fullname (.ns k) s = (.error e, s')) ∧
    (∀ k l s', iterNsF E nsFuel k s = (.ok l, s') →
      getSpec E fullname (.ns k) s = getSpecLoop E fullname l [] s')

theorem getSpecRules_proven : GetSpecRules := by
  intro E fullname s ns
  refine ⟨rfl, fun n rest => rfl, fun entry rest => ⟨fun e s' h => ?_, fun s' h => ?_,
    fun f s' h => ⟨fun e s'' h2 => ?_, fun s'' h2 => ?_, fun sp s'' h2 hl => ?_,
      fun sp s'' h2 hl hs => ?_, fun sp s'' portions h2 hl hs => ?_⟩⟩, fun l => rfl,
    fun k e s' h => ?_, fun k l s' h => ?_⟩
  · rw [getSpecLoop]; simp [pure, M.pure, h]
  · rw [getSpecLoop]; simp [pure, M.pure, h]
  · rw [getSpecLoop]; simp [pure, M.pure, h, h2]
  · rw [getSpecLoop]; simp [pure, M.pure, h, h2]
  · rw [getSpecLoop]; simp [pure, M.pure, h, h2, hl]
  · rw [getSpecLoop]; simp [pure, M.pure, h, h2, hl, hs]
  · rw [getSpecLoop]; simp [pure, M.pure, h, h2, hl, hs]
  · simp [getSpec, iterPath, h]
  · simp [getSpec, iterPath, h]

/-- `PathFinder.find_spec(fullname, path, target)`, `:1267-1288`, for every state and callback.
Branches: `path is None` uses `sys.path` (`P`; a given `path` is a list or a `NamespacePath`,
which `_get_spec` iterates, `GetSpecRules` clauses 10-12); `_get_spec`'s exception propagates (clause 1); a
spec with a loader is returned (clause 2); a loaderless spec whose `submodule_search_locations`
is `None` or empty gives `None` (clause 3); a non-empty one builds
`NamespacePath(fullname, namespace_path, cls._get_spec)`, whose construction's exception (for
instance `ModuleNotFoundError` when the parent package is not in `sys.modules`) propagates
(clause 4), and otherwise the spec with origin `None` and that path is returned (clause 5). -/
def PfFindSpecRules : Prop :=
  ∀ (E : Env) (fullname : String) (path : Option PathArg) (s : St),
    let P := path.getD (.list s.sysPath)
    (∀ e s', getSpec E fullname P s = (.error e, s') →
      pfFindSpec E fullname path s = (.error e, s')) ∧
    (∀ sp s', getSpec E fullname P s = (.ok sp, s') → sp.loader.isSome →
      pfFindSpec E fullname path s = (.ok (.found sp), s')) ∧
    (∀ sp s', getSpec E fullname P s = (.ok sp, s') → sp.loader = none →
      (sp.ssl = none ∨ sp.ssl = some []) → pfFindSpec E fullname path s = (.ok .none, s')) ∧
    (∀ sp s' l e s'', getSpec E fullname P s = (.ok sp, s') → sp.loader = none →
      sp.ssl = some l → l ≠ [] → npInit E fullname l s' = (.error e, s'') →
      pfFindSpec E fullname path s = (.error e, s'')) ∧
    (∀ sp s' l np s'', getSpec E fullname P s = (.ok sp, s') → sp.loader = none →
      sp.ssl = some l → l ≠ [] → npInit E fullname l s' = (.ok np, s'') →
      pfFindSpec E fullname path s = (.ok (.ns sp.name np), s''))

theorem pfFindSpecRules_proven : PfFindSpecRules := by
  intro E fullname path s P
  refine ⟨fun e s' h => ?_, fun sp s' h hl => ?_, fun sp s' h hl hs => ?_,
    fun sp s' l e s'' h hl hs hne hn => ?_, fun sp s' l np s'' h hl hs hne hn => ?_⟩
  · simp only [pure, M.pure, pfFindSpec, M.bind_apply, M.get_apply]; simp only [pure, M.pure, P] at h; simp [pure, M.pure, h]
  · simp only [pure, M.pure, pfFindSpec, M.bind_apply, M.get_apply]; simp only [pure, M.pure, P] at h
    have : sp.loader.isNone = false := by cases hh : sp.loader <;> simp_all
    simp [pure, M.pure, h, this]
  · simp only [pure, M.pure, pfFindSpec, M.bind_apply, M.get_apply]; simp only [pure, M.pure, P] at h
    rcases hs with hs | hs <;> simp [pure, M.pure, h, hl, hs]
  · have : l.isEmpty = false := by cases l <;> simp_all
    simp only [pure, M.pure, pfFindSpec, M.bind_apply, M.get_apply]; simp only [pure, M.pure, P] at h
    simp [pure, M.pure, h, hl, hs, this, hn]
  · have : l.isEmpty = false := by cases l <;> simp_all
    simp only [pure, M.pure, pfFindSpec, M.bind_apply, M.get_apply]; simp only [pure, M.pure, P] at h
    simp [pure, M.pure, h, hl, hs, this, hn]

/-! ### `NamespacePath` -/

/-- `NamespacePath._find_parent_path_names` (`:1085-1093`) and `_get_parent_path`
(`:1095-1105`, with the `tuple()` of its callers), for every state and every behaviour of
`iterNs`, the `tuple()` of a `NamespacePath`. Names: a name without a dot gives
`('sys', 'path')`, otherwise `(P, '__path__')` with `P` the text before the last dot (clause 1).
Branches of `_get_parent_path` with `(pm, attr)`: `sys.path` for `('sys', 'path')` (clause 2);
the `sys` module has no `__path__` (clause 3); a parent missing from `sys.modules` raises
`ModuleNotFoundError("'P' must be imported before finding 'N'.", name=P)` (clause 4); a `None`
entry or a module without `__path__` raises `AttributeError` (clauses 5-6); a module's list is
returned (clause 7); none of these change the state. A module whose `__path__` is a
`NamespacePath` (nested namespace packages) has it iterated, with that iteration's outcome and
effects, raising included (clause 8; `IterNsRules` says what the iteration does). -/
def ParentPathRules : Prop :=
  (∀ name : String, ∃ p, findParentPathNames name = p ∧
    (('.' ∉ name.toList ∧ p = ("sys", "path")) ∨
      ∃ q, name.toList = p.1.toList ++ '.' :: q ∧ '.' ∉ q ∧ p.2 = "__path__")) ∧
  ∀ (iterNs : Nat → M (List PEntry)) (name : String) (s : St),
    (findParentPathNames name = ("sys", "path") →
      getParentPathWith iterNs name s = (.ok s.sysPath, s)) ∧
    (∀ attr, findParentPathNames name = ("sys", attr) → attr ≠ "path" →
      getParentPathWith iterNs name s =
        (.error (.attrError s!"module 'sys' has no attribute '{attr}'"), s)) ∧
    ∀ pm attr, findParentPathNames name = (pm, attr) → pm ≠ "sys" →
      (s.modules.find? (·.1 == pm) = none → getParentPathWith iterNs name s =
        (.error (.notFound s!"{sOf (reprU (u pm))} must be imported before finding {sOf (reprU (u name))}." pm), s)) ∧
      (∀ k, s.modules.find? (·.1 == pm) = some (k, .none) → getParentPathWith iterNs name s =
        (.error (.attrError s!"'NoneType' object has no attribute '{attr}'"), s)) ∧
      (∀ k, s.modules.find? (·.1 == pm) = some (k, .mod none) → getParentPathWith iterNs name s =
        (.error (.attrError s!"module '{pm}' has no attribute '{attr}'"), s)) ∧
      (∀ k l, s.modules.find? (·.1 == pm) = some (k, .mod (some l)) →
        getParentPathWith iterNs name s = (.ok l, s)) ∧
      (∀ k id, s.modules.find? (·.1 == pm) = some (k, .ns id) →
        getParentPathWith iterNs name s = iterNs id s)

theorem parentPathRules_proven : ParentPathRules := by
  refine ⟨fun name => ⟨_, rfl, ?_⟩, fun iterNs name s => ⟨fun h => ?_, fun attr h ha => ?_,
    fun pm attr h hp => ⟨fun hm => ?_, fun k hm => ?_, fun k hm => ?_, fun k l hm => ?_,
      fun k id hm => ?_⟩⟩⟩
  · unfold findParentPathNames
    rcases Spec.rfindChar_spec '.' name.toList with ⟨h1, h2⟩ | ⟨i, h1, h2, h3⟩
    · rw [h1]; exact .inl ⟨h2, rfl⟩
    · rw [h1]; refine .inr ⟨name.toList.drop (i + 1), ?_, h3, rfl⟩
      simp only [pure, M.pure, String.toList_ofList]; exact h2
  · simp [pure, M.pure, getParentPathWith, h]
  · simp [pure, M.pure, getParentPathWith, h, ha]
  · simp [pure, M.pure, getParentPathWith, h, hp, hm]
  · simp [pure, M.pure, getParentPathWith, h, hp, hm]
  · simp [pure, M.pure, getParentPathWith, h, hp, hm]
  · simp [pure, M.pure, getParentPathWith, h, hp, hm]
  · simp [pure, M.pure, getParentPathWith, h, hp, hm]

/-- The new `_path` of `_recalculate` after the path finder returned `spec` (`:1112-1116`):
the spec's `submodule_search_locations` when it is a spec with no loader and a non-empty list,
else the old path. -/
def newPath (old : List PEntry) : Option SpecR → List PEntry
  | some sp => match sp.loader, sp.ssl with
    | none, some l => if l = [] then old else l
    | _, _ => old
  | none => old

/-- `NamespacePath.__init__` (`:1078-1083`) and `_recalculate` (`:1107-1119`), for every state,
every parent-path read `gpp` (which may raise and change the state: for a nested namespace
package it recalculates the parent's `NamespacePath`, `ParentPathRules` clause 8 and
`IterNsRules`) and every path finder `pf`.
`__init__`: the parent path's exception propagates with its effects (clause 1); otherwise the
object has the name, the path given, the parent path and the epoch read after it (clause 2);
for a parent whose `__path__` is a `NamespacePath`, the parent path is that object's iteration,
whose exception propagates (clause 3) and whose list is saved (clause 4).
`_recalculate`: the parent path's exception propagates with its effects and the object unchanged
(clause 5); when the parent path and the epoch (read after it) both equal the saved ones nothing
is called and `_path` is returned (clause 6); otherwise `pf(name, parent_path)` is called: its
exception propagates with the object unchanged (clause 7); its result replaces `_path` only when
it is a spec with no loader and non-empty `submodule_search_locations`, and the parent path and
the epoch read after the call are saved (clause 8, with `newPath`'s cases pinned in clauses
9-12). -/
def RecalcRules : Prop :=
  ∀ (E : Env) (gpp : String → M (List PEntry)) (pf : String → List PEntry → M (Option SpecR))
    (s : St),
    (∀ name path e s', getParentPath E name s = (.error e, s') →
      npInit E name path s = (.error e, s')) ∧
    (∀ name path lp s', getParentPath E name s = (.ok lp, s') →
      npInit E name path s = (.ok { name, path, lastParent := lp, lastEpoch := s'.epoch }, s')) ∧
    (∀ name path k id e s', (findParentPathNames name).1 ≠ "sys" →
      s.modules.find? (·.1 == (findParentPathNames name).1) = some (k, .ns id) →
      iterNsF E nsFuel id s = (.error e, s') → npInit E name path s = (.error e, s')) ∧
    (∀ name path k id lp s', (findParentPathNames name).1 ≠ "sys" →
      s.modules.find? (·.1 == (findParentPathNames name).1) = some (k, .ns id) →
      iterNsF E nsFuel id s = (.ok lp, s') →
      npInit E name path s = (.ok { name, path, lastParent := lp, lastEpoch := s'.epoch }, s')) ∧
    (∀ np : NP,
      (∀ e s', gpp np.name s = (.error e, s') → recalcWith gpp pf np s = (.error e, s')) ∧
      ∀ pp s1, gpp np.name s = (.ok pp, s1) →
        (pp = np.lastParent → s1.epoch = np.lastEpoch →
          recalcWith gpp pf np s = (.ok (np.path, np), s1)) ∧
        ((pp ≠ np.lastParent ∨ s1.epoch ≠ np.lastEpoch) →
          (∀ e s', pf np.name pp s1 = (.error e, s') → recalcWith gpp pf np s = (.error e, s')) ∧
          ∀ spec s', pf np.name pp s1 = (.ok spec, s') →
            recalcWith gpp pf np s = (.ok (newPath np.path spec,
              { np with path := newPath np.path spec, lastParent := pp, lastEpoch := s'.epoch }),
              s'))) ∧
    (∀ old, newPath old none = old) ∧
    (∀ old sp, sp.loader.isSome → newPath old (some sp) = old) ∧
    (∀ old sp, sp.loader = none → (sp.ssl = none ∨ sp.ssl = some []) →
      newPath old (some sp) = old) ∧
    (∀ old sp l, sp.loader = none → sp.ssl = some l → l ≠ [] → newPath old (some sp) = l)

theorem recalcRules_proven : RecalcRules := by
  intro E gpp pf s
  refine ⟨fun name path e s' h => by simp [npInit, h],
    fun name path lp s' h => by simp [pure, M.pure, npInit, h],
    fun name path k id e s' hp hm hi => ?_, fun name path k id lp s' hp hm hi => ?_,
    fun np => ⟨fun e s' h => by simp [recalcWith, h], fun pp s1 h => ⟨fun h1 h2 => ?_, fun hc =>
      ⟨fun e s' hp => ?_, fun spec s' hp => ?_⟩⟩⟩, fun old => rfl, fun old sp hl => ?_,
    fun old sp hl hs => ?_, fun old sp l hl hs hne => ?_⟩
  · have hg : getParentPath E name s = (.error e, s') := by
      have := (parentPathRules_proven.2 (iterNsF E nsFuel) name s).2.2 _ _ rfl hp
      rw [getParentPath, this.2.2.2.2 k id hm, hi]
    simp [npInit, hg]
  · have hg : getParentPath E name s = (.ok lp, s') := by
      have := (parentPathRules_proven.2 (iterNsF E nsFuel) name s).2.2 _ _ rfl hp
      rw [getParentPath, this.2.2.2.2 k id hm, hi]
    simp [pure, M.pure, npInit, hg]
  · simp [pure, M.pure, recalcWith, h, h1, h2]
  · simp [pure, M.pure, recalcWith, h]; rw [if_pos (by rcases hc with hc | hc <;> simp [hc])]
    simp [pure, M.pure, hp]
  · simp [pure, M.pure, recalcWith, h]; rw [if_pos (by rcases hc with hc | hc <;> simp [hc])]
    simp [pure, M.pure, hp]
    rcases spec with _ | sp
    · simp [newPath]
    · rcases hl : sp.loader with _ | l
      · rcases hs : sp.ssl with _ | l
        · simp [pure, M.pure, newPath, hl, hs]
        · cases l <;> simp [pure, M.pure, newPath, hl, hs]
      · simp [pure, M.pure, newPath, hl]
  · cases hh : sp.loader <;> simp_all [pure, M.pure, newPath]
  · rcases hs with hs | hs <;> simp [pure, M.pure, newPath, hl, hs]
  · simp [pure, M.pure, newPath, hl, hs, hne]

/-- Iterating a `NamespacePath` held in `sys.modules` (a namespace package's `__path__`), as
`tuple()` in a child's `_get_parent_path` or `for entry in path` in `PathFinder._get_spec` do:
`__iter__` (`:1121-1122`) runs `_recalculate` on the object once. Its parent-path read iterates
the grandparent's `NamespacePath` in turn (one level less of fuel), and its path finder is
`PathFinder._get_spec` (what `PathFinder.find_spec` installs, `:1283`), which walks the parent
path with the hooks and finders (re-entrant callbacks), or a user path finder. Out of fuel
(a cyclic chain, `RecursionError` in CPython) is not a Python outcome (clause 1). The
recalculation's exception propagates with its effects and the object unchanged (clause 2);
otherwise the updated object is stored and the recalculated `_path` is the result (clause 3).
The path finder `_get_spec(name, parent_path)` is the loop over the parent path, its spec
wrapped (clause 4); a user path finder is the callback (clause 5). -/
def IterNsRules : Prop :=
  ∀ (E : Env) (k : Nat) (s : St),
    iterNsF E 0 k s = (.error Exc.fuel, s) ∧
    ∀ n kk np, s.nps.find? (·.1 == k) = some (kk, np) →
      (∀ e s', recalcWith (getParentPathWith (iterNsF E n)) (pfOf E np) np s = (.error e, s') →
        iterNsF E (n + 1) k s = (.error e, s')) ∧
      (∀ p np' s', recalcWith (getParentPathWith (iterNsF E n)) (pfOf E np) np s =
          (.ok (p, np'), s') →
        iterNsF E (n + 1) k s =
          (.ok p, { s' with nps := s'.nps.map fun q => if q.1 == k then (k, np') else q })) ∧
      (np.finder = none → ∀ name pp, pfOf E np name pp = fun t =>
        match getSpecLoop E name pp [] t with
        | (.ok sp, t') => (.ok (some sp), t')
        | (.error e, t') => (.error e, t')) ∧
      (∀ f, np.finder = some f → pfOf E np = E.pathFinder f)

theorem iterNsRules_proven : IterNsRules := by
  intro E k s
  refine ⟨rfl, fun n kk np hf => ⟨fun e s' h => ?_, fun p np' s' h => ?_, fun hn name pp => ?_,
    fun f hn => ?_⟩⟩
  · simp [pure, M.pure, iterNsF, heapGet, hf, h]
  · simp [pure, M.pure, iterNsF, heapGet, heapPut, hf, h]
  · funext t; simp only [pfOf, hn, getSpecPf, M.bind_apply]; split <;> simp_all [pure, M.pure]
  · simp [pfOf, hn]

/-- `__iter__` (`:1121-1122`), `__getitem__` (`:1124-1125`), `__len__` (`:1130-1131`) and
`__contains__` (`:1136-1137`) recalculate first, whose exception propagates (clause 1) and whose
update of the object stays, also when indexing then raises (clause 2); then they answer on the
recalculated `_path`: Python indexing with `IndexError('list index out of range')` (clause 3),
length, membership. `__setitem__` (`:1127-1128`), `append` (`:1139-1140`) and `__repr__`
(`:1133-1134`) act on `_path` as it stands with no recalculation: `list[i] = v` with Python
indexing and `IndexError('list assignment index out of range')` (clause 4), appending
(clause 5), `'NamespacePath(' + repr(list) + ')'` (clause 6). -/
def NpMethodRules : Prop :=
  ∀ (E : Env) (pf : String → List PEntry → M (Option SpecR)) (np : NP) (s : St),
    (∀ e s', recalc E pf np s = (.error e, s') →
      npIter E pf np s = (.error e, s') ∧ (∀ i, npGetitem E pf np i s = (.error e, s')) ∧
      npLen E pf np s = (.error e, s') ∧ (∀ x, npContains E pf np x s = (.error e, s'))) ∧
    (∀ p np' s', recalc E pf np s = (.ok (p, np'), s') →
      npIter E pf np s = (.ok (p, np'), s') ∧
      (∀ i, npGetitem E pf np i s = (.ok (listGet p i, np'), s')) ∧
      npLen E pf np s = (.ok (p.length, np'), s') ∧
      (∀ x, npContains E pf np x s = (.ok (p.contains x, np'), s'))) ∧
    (∀ (l : List PEntry) (i : Int),
      let j := if i < 0 then i + l.length else i
      (0 ≤ j → j < l.length → ∃ v, l[j.toNat]? = some v ∧ listGet l i = .ok v) ∧
      (¬ (0 ≤ j ∧ j < l.length) →
        listGet l i = .error { cls := "IndexError", msg := "list index out of range" })) ∧
    (∀ (i : Int) (v : PEntry),
      let j := if i < 0 then i + np.path.length else i
      (0 ≤ j → j < np.path.length → npSetitem np i v = .ok { np with path := np.path.set j.toNat v }) ∧
      (¬ (0 ≤ j ∧ j < np.path.length) → npSetitem np i v =
        .error { cls := "IndexError", msg := "list assignment index out of range" })) ∧
    (∀ v, npAppend np v = { np with path := np.path ++ [v] }) ∧
    npRepr np = "NamespacePath(" ++ ("[" ++ (", ".intercalate (np.path.map PEntry.repr) ++ "])"))

theorem npMethodRules_proven : NpMethodRules := by
  intro E pf np s
  refine ⟨fun e s' h => ?_, fun p np' s' h => ?_, fun l i => ⟨fun h1 h2 => ?_, fun hb => ?_⟩,
    fun i v => ⟨fun h1 h2 => ?_, fun hb => ?_⟩, fun v => rfl, ?_⟩
  · simp [pure, M.pure, npIter, npGetitem, npLen, npContains, h]
  · simp [pure, M.pure, npIter, npGetitem, npLen, npContains, h]
  · have : (if i < 0 then i + ↑l.length else i).toNat < l.length := by omega
    refine ⟨_, List.getElem?_eq_getElem this, ?_⟩
    simp [pure, M.pure, listGet, h1, h2, List.getElem?_eq_getElem this]
  · simp [pure, M.pure, listGet, hb]
  · simp [npSetitem, listSet, h1, h2]; rfl
  · simp [npSetitem, listSet, hb]; rfl
  · simp [pure, M.pure, npRepr, reprList, String.append_assoc]

/-! ### `PathFinder.invalidate_caches` -/

/-- `PathFinder.invalidate_caches()`, `:1185-1200`, for every state and finder behaviour.
The loop over `list(sys.path_importer_cache.items())`: done (clause 1); a `None` finder is
deleted (clause 2) and so is a finder under a relative name (`not _path_isabs(name)`, clause 3);
`del` raises `KeyError(name)` when a callback already removed the entry (clause 4); an absolute
name's finder with `invalidate_caches` has it called, its exception stopping the loop (clause 5),
one without is left alone (clause 6). After the loop the epoch is incremented, then
`MetadataPathFinder.invalidate_caches()` runs (clause 7); an exception in the loop skips both
(clause 8). -/
def InvalidateRules : Prop :=
  ∀ (E : Env) (s : St),
    invalLoop E [] s = (.ok (), s) ∧
    (∀ name rest, s.cache.any (·.1 == name) →
      invalLoop E ((name, none) :: rest) s =
        invalLoop E rest { s with cache := s.cache.filter (·.1 != name) }) ∧
    (∀ name f rest, pathIsabs (u name) = false → s.cache.any (·.1 == name) →
      invalLoop E ((name, some f) :: rest) s =
        invalLoop E rest { s with cache := s.cache.filter (·.1 != name) }) ∧
    (∀ name f rest, (f = none ∨ ∃ g, f = some g ∧ pathIsabs (u name) = false) →
      s.cache.any (·.1 == name) = false →
      invalLoop E ((name, f) :: rest) s = (.error (.keyError (sOf (reprU (u name)))), s)) ∧
    (∀ name g rest act, pathIsabs (u name) = true → E.inval g = some act →
      (∀ e s', act s = (.error e, s') → invalLoop E ((name, some g) :: rest) s = (.error e, s')) ∧
      (∀ s', act s = (.ok (), s') → invalLoop E ((name, some g) :: rest) s = invalLoop E rest s')) ∧
    (∀ name g rest, pathIsabs (u name) = true → E.inval g = none →
      invalLoop E ((name, some g) :: rest) s = invalLoop E rest s) ∧
    (∀ s', invalLoop E s.cache s = (.ok (), s') →
      pfInvalidateCaches E s = E.metaInval { s' with epoch := s'.epoch + 1 }) ∧
    (∀ e s', invalLoop E s.cache s = (.error e, s') → pfInvalidateCaches E s = (.error e, s'))

theorem invalidateRules_proven : InvalidateRules := by
  intro E s
  refine ⟨rfl, fun name rest h => ?_, fun name f rest hr h => ?_, fun name f rest hf h => ?_,
    fun name g rest act ha hi => ⟨fun e s' h => ?_, fun s' h => ?_⟩, fun name g rest ha hi => ?_,
    fun s' h => ?_, fun e s' h => ?_⟩
  · simp [pure, M.pure, invalLoop, dictDel, h]
  · simp [pure, M.pure, invalLoop, dictDel, h, hr]
  · rcases hf with rfl | ⟨g, rfl, hr⟩
    · simp [pure, M.pure, invalLoop, dictDel, h]
    · simp [pure, M.pure, invalLoop, dictDel, h, hr]
  · simp [pure, M.pure, invalLoop, ha, hi, h]
  · simp [pure, M.pure, invalLoop, ha, hi, h]
  · simp [pure, M.pure, invalLoop, ha, hi]
  · simp [pure, M.pure, pfInvalidateCaches, h]
  · simp [pure, M.pure, pfInvalidateCaches, h]

end PyLean.ImportSys.Ext
