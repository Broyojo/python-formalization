import PyLean.ImportSys.MetaFix

/-!
Second-round properties of `importlib.metadata`'s `Distribution`, `discover`, `PathDistribution`,
`PackagePath`, `Lookup`, the module functions and the helper modules (CPython 3.15.2), closing
what review found missing in `DistRules`, `DiscoverRules`, `PathDistRules`, `PreparedLookupRules`,
`HelperRules` and `TextAdapterRules`. Every docstring lists, for its body, the calls that can
raise and the clause that pins what happens to each exception.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### `Distribution` -/

/-- `Distribution` (`__init__.py:399-739`), the paths review found unstated.
`metadata` (`:522-543`): the calls that can raise are `read_text('METADATA')` (`DistRules` 1),
the truth test of its result (1), `read_text('PKG-INFO')` (2), the truth test of that (3),
`read_text('')` (4), `_assemble_message` (5); each propagates with the state it left.
`name` (`:558-561`) is `self.metadata['Name']` (6), `version` (`:568-571`) `self.metadata
['Version']` (7); reading `metadata` raising propagates (8), as does the subscription (9).
`_read_dist_info_reqs` (`:682-683`): `self.metadata` raising propagates (10), `get_all` raising
propagates (11).
`_read_egg_info_reqs` (`:685-687`): `read_text('requires.txt')` raising propagates (12); `None`
gives `None` (13); a `str` its converted requirements (14).
`requires` (`:677-680`): `_read_dist_info_reqs` raising propagates (15); its result's truth test
raising propagates (16); a false result falls to `_read_egg_info_reqs`, whose exception
propagates (17); a true result whose second truth test is false is returned itself, not `None`
(`DistRules` 11); `requires.txt` missing gives `None` itself (`DistRules` 12).
`_read_files_distinfo` (`:626-631`) and `_read_files_egginfo_sources` (`:661-674`):
`read_text` raising propagates (18, 19); a false text is returned as it is (an empty `RECORD`
is `''`, not `None`) (20, 21).
`_convert_egg_info_reqs_to_simple_reqs`' `quoted_marker` of the section `':'` (empty extra and
markers) is no marker (22). -/
def DistRules2 : Prop :=
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 : S) t e, readText d self "METADATA" s = (s1, .ok t) →
    d.truth t s1 = (s2, .error e) → distMetadata d M self s = (s2, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 s3 : S) t e, readText d self "METADATA" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok false) → readText d self "PKG-INFO" s2 = (s3, .error e) → distMetadata d M self s = (s3, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 s3 s4 : S) t t2 e, readText d self "METADATA" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok false) → readText d self "PKG-INFO" s2 = (s3, .ok t2) → d.truth t2 s3 = (s4, .error e) →
    distMetadata d M self s = (s4, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 s3 s4 s5 : S) t t2 e, readText d self "METADATA" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok false) → readText d self "PKG-INFO" s2 = (s3, .ok t2) → d.truth t2 s3 = (s4, .ok false) →
    readText d self "" s4 = (s5, .error e) → distMetadata d M self s = (s5, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 s3 : S) t e, readText d self "METADATA" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok true) → t ≠ .none → M.assemble t s2 = (s3, .error e) → distMetadata d M self s = (s3, .error e)) ∧
  (∀ (d : D S O) (X : Ext S O) self (s s1 : S) md, d.getattr self "metadata" s = (s1, .ok md) →
    distName d X self s = X.getitem md (.str (u "Name")) s1) ∧
  (∀ (d : D S O) (X : Ext S O) self (s s1 : S) md, d.getattr self "metadata" s = (s1, .ok md) →
    distVersion d X self s = X.getitem md (.str (u "Version")) s1) ∧
  (∀ (d : D S O) (X : Ext S O) self (s s1 : S) e, d.getattr self "metadata" s = (s1, .error e) →
    distName d X self s = (s1, .error e) ∧ distVersion d X self s = (s1, .error e)) ∧
  (∀ (d : D S O) (X : Ext S O) self (s s1 s2 : S) md e, d.getattr self "metadata" s = (s1, .ok md) →
    X.getitem md (.str (u "Name")) s1 = (s2, .error e) → distName d X self s = (s2, .error e)) ∧
  (∀ (d : D S O) self (s s1 : S) e, d.getattr self "metadata" s = (s1, .error e) → readDistInfoReqs d self s = (s1, .error e)) ∧
  (∀ (d : D S O) self (s s1 s2 : S) md e, d.getattr self "metadata" s = (s1, .ok md) →
    callm d md "get_all" [.str (u "Requires-Dist")] [] s1 = (s2, .error e) → readDistInfoReqs d self s = (s2, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 : S) e, readText d self "requires.txt" s = (s1, .error e) →
    readEggInfoReqs d M self s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 : S), readText d self "requires.txt" s = (s1, .ok .none) →
    readEggInfoReqs d M self s = (s1, .ok none)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 : S) t, readText d self "requires.txt" s = (s1, .ok (.str t)) →
    readEggInfoReqs d M self s = (s1, .ok (some (convertReqs ((readLoop d none (splitlinesS t) none [] s1).2.toOption.getD []))))) ∧
  (∀ (d : D S O) (M : MM S O) fuel self (s s1 : S) e, readDistInfoReqs d self s = (s1, .error e) →
    distRequires d M fuel self s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) fuel self (s s1 s2 : S) r e, readDistInfoReqs d self s = (s1, .ok r) →
    d.truth r s1 = (s2, .error e) → distRequires d M fuel self s = (s2, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) fuel self (s s1 s2 s3 : S) r e, readDistInfoReqs d self s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok false) → readEggInfoReqs d M self s2 = (s3, .error e) → distRequires d M fuel self s = (s3, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 : S) e, readText d self "RECORD" s = (s1, .error e) →
    readFilesDistinfo d M self s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 : S) e, readText d self "SOURCES.txt" s = (s1, .error e) →
    readFilesSources d M self s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 : S), readText d self "RECORD" s = (s1, .ok (.str [])) →
    d.truth (.str []) s1 = (s2, .ok false) → readFilesDistinfo d M self s = (s2, .ok (.inl (.str [])))) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 : S), readText d self "SOURCES.txt" s = (s1, .ok (.str [])) →
    d.truth (.str []) s1 = (s2, .ok false) → readFilesSources d M self s = (s2, .ok (.inl (.str [])))) ∧
  quotedMarker (some [58]) = []

theorem distRules2_proven : DistRules2 (S := S) (O := O) := by
  refine ⟨fun d M self s s1 s2 t e h h2 => by simp [distMetadata, h, h2],
    fun d M self s s1 s2 s3 t e h h2 h3 => by simp [distMetadata, h, h2, h3],
    fun d M self s s1 s2 s3 s4 t t2 e h h2 h3 h4 => by simp [distMetadata, h, h2, h3, h4],
    fun d M self s s1 s2 s3 s4 s5 t t2 e h h2 h3 h4 h5 => by simp [distMetadata, h, h2, h3, h4, h5],
    fun d M self s s1 s2 s3 t e h h2 ht h3 => ?_,
    fun d X self s s1 md h => by simp [distName, distKey, h],
    fun d X self s s1 md h => by simp [distVersion, distKey, h],
    fun d X self s s1 e h => ⟨by simp [distName, distKey, h], by simp [distVersion, distKey, h]⟩,
    fun d X self s s1 s2 md e h h2 => by simp [distName, distKey, h, h2],
    fun d self s s1 e h => by simp [readDistInfoReqs, h],
    fun d self s s1 s2 md e h h2 => by simp [readDistInfoReqs, h, h2],
    fun d M self s s1 e h => by simp [readEggInfoReqs, h],
    fun d M self s s1 h => by simp [readEggInfoReqs, h],
    fun d M self s s1 t h => ?_,
    fun d M fuel self s s1 e h => by simp [distRequires, h],
    fun d M fuel self s s1 s2 r e h h2 => by simp [distRequires, h, h2],
    fun d M fuel self s s1 s2 s3 r e h h2 h3 => by simp [distRequires, h, h2, h3],
    fun d M self s s1 e h => by simp [readFilesDistinfo, h],
    fun d M self s s1 e h => by simp [readFilesSources, h],
    fun d M self s s1 s2 h h2 => by simp [readFilesDistinfo, h, h2],
    fun d M self s s1 s2 h h2 => by simp [readFilesSources, h, h2],
    by decide⟩
  · have he : ensureMetadata (S := S) t s2 = (s2, .ok t) := by
      cases t with
      | none => exact absurd rfl ht
      | _ => rfl
    simp [distMetadata, h, h2, he, h3]
  · simp only [readEggInfoReqs, RE.bind_apply, h, depsFromRequires, RE.pure_apply]
    rw [readLoop_none_pure d (splitlinesS t) none [] s1]; rfl

/-! ### `from_name`, `discover`, `_discover_resolvers` -/

/-- `from_name(name)` (`:452-467`), the calls inside its `try` that can raise, in Python's evaluation
order: the lookup of `cls._prefer_valid` (0, before `discover` is looked up or called), `cls.discover
(name=name)` (1), the call of `_prefer_valid` (2), `iter()` (3), `next()` (4); each exception leaves
the body as it is (`fromNameBody`), and `from_name` turns only a `StopIteration` into
`PackageNotFoundError(name)` (`DiscoverRules` 3-4). `discover`'s chain (`chain_next`,
`Modules/itertoolsmodule.c:1966-2003`), with the chain after the call: the active iterator
raising a `StopIteration` moves to the next resolver (5), raising anything else propagates and
leaves the chain as it was (the same iterator is read again next time) (6); `next(resolvers)`
raising (not `StopIteration`) propagates and clears the source, so the chain is exhausted
afterwards (7, 8); a resolver's result iterated goes on with it as the active iterator (9).
`_discover_resolvers`' `filter` over its generator: the end of `sys.meta_path` is the end (10),
`next()` of `sys.meta_path`'s iterator raising (not `StopIteration`) propagates (11), the truth
test of `find_distributions` raising propagates (12). -/
def DiscoverRules2 : Prop :=
  (∀ (d : D S O) cls name (s s0 : S) e, d.getattr cls "_prefer_valid" s = (s0, .error e) →
    fromNameBody d cls name s = (s0, .error e)) ∧
  (∀ (d : D S O) cls name (s s0 s1 : S) f e, d.getattr cls "_prefer_valid" s = (s0, .ok f) →
    callm d cls "discover" [] [("name", name)] s0 = (s1, .error e) → fromNameBody d cls name s = (s1, .error e)) ∧
  (∀ (d : D S O) cls name (s s0 s1 s2 : S) f ds e, d.getattr cls "_prefer_valid" s = (s0, .ok f) →
    callm d cls "discover" [] [("name", name)] s0 = (s1, .ok ds) →
    d.call f [ds] [] s1 = (s2, .error e) → fromNameBody d cls name s = (s2, .error e)) ∧
  (∀ (d : D S O) cls name (s s0 s1 s2 s3 : S) f ds pv e, d.getattr cls "_prefer_valid" s = (s0, .ok f) →
    callm d cls "discover" [] [("name", name)] s0 = (s1, .ok ds) →
    d.call f [ds] [] s1 = (s2, .ok pv) → d.iter pv s2 = (s3, .error e) → fromNameBody d cls name s = (s3, .error e)) ∧
  (∀ (d : D S O) cls name (s s0 s1 s2 s3 s4 : S) f ds pv it e, d.getattr cls "_prefer_valid" s = (s0, .ok f) →
    callm d cls "discover" [] [("name", name)] s0 = (s1, .ok ds) →
    d.call f [ds] [] s1 = (s2, .ok pv) → d.iter pv s2 = (s3, .ok it) → d.next it s3 = (s4, .error e) →
    fromNameBody d cls name s = (s4, .error e)) ∧
  (∀ (d : D S O) n (c : Chain O) it (s s1 : S) e, c.done = false → c.cur = some it → d.next it s = (s1, .error e) →
    e.isA "StopIteration" = true → chainNext d (n + 1) c s = chainNext d n { c with cur := none } s1) ∧
  (∀ (d : D S O) n (c : Chain O) it (s s1 : S) e, c.done = false → c.cur = some it → d.next it s = (s1, .error e) →
    e.isA "StopIteration" = false → chainNext d (n + 1) c s = (s1, .ok (.error e, c))) ∧
  (∀ (d : D S O) n (c : Chain O) (s s1 : S) e, c.done = false → c.cur = none → d.next c.src s = (s1, .error e) →
    e.isA "StopIteration" = false → chainNext d (n + 1) c s = (s1, .ok (.error e, { c with done := true }))) ∧
  (∀ (d : D S O) n (c : Chain O) (s : S), c.done = true → chainNext d (n + 1) c s = (s, .ok (.ok none, c))) ∧
  (∀ (d : D S O) n (c : Chain O) (s s1 s2 s3 : S) r res it, c.done = false → c.cur = none →
    d.next c.src s = (s1, .ok (some r)) → d.call r [c.ctx] [] s1 = (s2, .ok res) → d.iter res s2 = (s3, .ok it) →
    chainNext d (n + 1) c s = chainNext d n { c with cur := some it } s3) ∧
  (∀ (d : D S O) it n (s s1 : S), d.next it s = (s1, .ok none) → resolversNext d it (n + 1) s = (s1, .ok none)) ∧
  (∀ (d : D S O) it n (s s1 : S) e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false →
    resolversNext d it (n + 1) s = (s1, .error e)) ∧
  (∀ (d : D S O) it n (s s1 s2 s3 : S) f r e, d.next it s = (s1, .ok (some f)) →
    getattrDflt d f "find_distributions" s1 = (s2, .ok r) → d.truth r s2 = (s3, .error e) →
    resolversNext d it (n + 1) s = (s3, .error e))

theorem discoverRules2_proven : DiscoverRules2 (S := S) (O := O) := by
  refine ⟨fun d cls name s s0 e h0 => by simp [fromNameBody, h0],
    fun d cls name s s0 s1 f e h0 h => by simp [fromNameBody, h0, h],
    fun d cls name s s0 s1 s2 f ds e h0 h h2 => by simp [fromNameBody, h0, h, h2],
    fun d cls name s s0 s1 s2 s3 f ds pv e h0 h h2 h3 => by simp [fromNameBody, h0, h, h2, h3],
    fun d cls name s s0 s1 s2 s3 s4 f ds pv it e h0 h h2 h3 h4 => by simp [fromNameBody, h0, h, h2, h3, h4],
    fun d n c it s s1 e hd hc h he => by simp [chainNext, tryR, hd, hc, pyNext, catchC, h, he],
    fun d n c it s s1 e hd hc h he => by simp [chainNext, tryR, hd, hc, pyNext, catchC, h, he],
    fun d n c s s1 e hd hc h he => by simp [chainNext, tryR, hd, hc, pyNext, catchC, h, he],
    fun d n c s hd => by simp [chainNext, hd],
    fun d n c s s1 s2 s3 r res it hd hc h h2 h3 => by
      simp [chainNext, tryR, hd, hc, pyNext, catchC, genGuard, h, h2, h3],
    fun d it n s s1 h => by simp [resolversNext, pyNext, catchC, h],
    fun d it n s s1 e h he => by simp [resolversNext, pyNext, catchC, h, he],
    fun d it n s s1 s2 s3 f r e h h2 h3 => by simp [resolversNext, pyNext, catchC, genGuard, h, h2, h3]⟩

/-! ### `PathDistribution`, `PackagePath`, `find_distributions`, `_top_level_declared` -/

theorem leadDots_true (p : UStr) (dot : Nat) : ∀ n i, (∃ j, i ≤ j ∧ j < dot ∧ dot ≤ i + n ∧ p[j]? ≠ some 46) →
    leadDots p dot n i = true
  | 0, i, ⟨j, h1, h2, h3, _⟩ => by omega
  | n + 1, i, ⟨j, h1, h2, h3, h4⟩ => by
    unfold leadDots
    have hi : i < dot := by omega
    simp only [hi, ↓reduceIte]
    by_cases hp : p[i]? ≠ some 46
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hij : i ≠ j := by intro e; subst e; exact hp h4
      exact leadDots_true p dot n (i + 1) ⟨j, by omega, h2, by omega, h4⟩

/-- `os.path.splitext` of `n ++ '.' ++ e` for a dot-free, slash-free extension `e` and a
slash-free `n` holding some code point other than `.`: the split is at that last dot (`n` may
start with `.` or hold dots). -/
theorem splitext_ext2 (n e : UStr) (hn : ∃ c ∈ n, c ≠ 46) (h47 : 47 ∉ n) (he46 : 46 ∉ e) (he47 : 47 ∉ e) :
    splitext (n ++ 46 :: e) = (n, 46 :: e) := by
  have hs : rfindCh 47 (n ++ 46 :: e) = -1 := by
    unfold rfindCh; apply rfindAux_absent; simp; exact ⟨h47, he47⟩
  have hd : rfindCh 46 (n ++ 46 :: e) = n.length := by
    unfold rfindCh; rw [rfindAux_last 46 n e 0 _ he46]; simp
  obtain ⟨c, hc, hc46⟩ := hn
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc
  have hlt : (n.length : Int) > -1 := by omega
  unfold splitext
  simp only [hs, hd, hlt, ↓reduceIte]
  have hl : leadDots (n ++ 46 :: e) (n.length : Int).toNat (n ++ 46 :: e).length ((-1 : Int) + 1).toNat = true := by
    apply leadDots_true
    refine ⟨j, by omega, by simpa using hj, by simp, ?_⟩
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hjc]
    all_goals simpa using hc46
  simp only [hl, ↓reduceIte]
  simp [List.drop_append]

/-- `PathDistribution`, `PackagePath`, `MetadataPathFinder.find_distributions`, `Lookup.__init__`,
`_name_from_stem`, `_top_level_declared`, the paths review found unstated.
`PackagePath.locate` (`:386-388`): `self.dist` raising propagates (1); `read_text`/`read_binary`
(`:380-384`): `locate()` raising propagates (2, 3).
`PathDistribution.read_text` (`:1020-1030`): the joined path's `read_text` raising one of the five
suppressed classes gives `None` (4), anything else (not an exception group) propagates (5).
`locate_file` (`:1034-1035`): `self._path.parent` raising propagates (6).
`find_distributions` (`:985-997`), after the lookup of `cls._search_paths` (which comes first,
`MetaFix3.EvalOrderRules`): `context.name` (7), `context.path` (8), the `_search_paths` call (9)
and `iter()` of its result (10) raising propagate; the result is `map(PathDistribution, found)`:
its `next` is `PathDistribution(item)` of the iterator's next item (11), the end is the end (12),
the iterator raising propagates (13).
`_name_from_stem` (`:1049-1064`): a stem with a leading dot and a later extension (`.foo.dist-info`)
gives the part before the first `-` of `.foo` (14).
`_top_level_declared` (`:1164-1165`): `read_text('top_level.txt')` raising propagates (15), the
truth test of its result raising propagates (16); `str.split()`: no text gives nothing (17), a
leading whitespace code point is skipped (18), a run of non-whitespace up to whitespace is the
next word (19).
`Lookup.__init__` (`:881-908`): the key base is the root's basename lower-cased, then
`path.children()` and the loop (20); `children()` raising propagates (21); the loop's end is the
dictionaries built (22); in an `.egg` root, an `egg-info` child's `joinpath` raising propagates
(23). -/
def PathDistRules2 : Prop :=
  (∀ (d : D S O) self (s s1 : S) e, d.getattr self "dist" s = (s1, .error e) → ppLocate d self s = (s1, .error e)) ∧
  (∀ (d : D S O) self enc (s s1 : S) e, ppLocate d self s = (s1, .error e) → ppReadText d self enc s = (s1, .error e)) ∧
  (∀ (d : D S O) self (s s1 : S) e, ppLocate d self s = (s1, .error e) → ppReadBinary d self s = (s1, .error e)) ∧
  (∀ (d : D S O) path fn (s s1 s2 : S) p e, callm d path "joinpath" [fn] [] s = (s1, .ok p) →
    callm d p "read_text" [] [("encoding", .str (u "utf-8"))] s1 = (s2, .error e) →
    ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"].any e.isA = true →
    pdReadText d path fn s = (s2, .ok .none)) ∧
  (∀ (d : D S O) path fn (s s1 s2 : S) p e, callm d path "joinpath" [fn] [] s = (s1, .ok p) →
    callm d p "read_text" [] [("encoding", .str (u "utf-8"))] s1 = (s2, .error e) →
    ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"].any e.isA = false →
    e.isA "BaseExceptionGroup" = false → pdReadText d path fn s = (s2, .error e)) ∧
  (∀ (d : D S O) (X : Ext S O) path p (s s1 : S) e, d.getattr path "parent" s = (s1, .error e) →
    pdLocateFile d X path p s = (s1, .error e)) ∧
  (∀ (d : D S O) cls ctx (s s0 s1 : S) g e, d.getattr cls "_search_paths" s = (s0, .ok g) →
    d.getattr ctx "name" s0 = (s1, .error e) → mpfFind d cls ctx s = (s1, .error e)) ∧
  (∀ (d : D S O) cls ctx (s s0 s1 s2 : S) g n e, d.getattr cls "_search_paths" s = (s0, .ok g) →
    d.getattr ctx "name" s0 = (s1, .ok n) → d.getattr ctx "path" s1 = (s2, .error e) →
    mpfFind d cls ctx s = (s2, .error e)) ∧
  (∀ (d : D S O) cls ctx (s s0 s1 s2 s3 : S) g n p e, d.getattr cls "_search_paths" s = (s0, .ok g) →
    d.getattr ctx "name" s0 = (s1, .ok n) → d.getattr ctx "path" s1 = (s2, .ok p) →
    d.call g [n, p] [] s2 = (s3, .error e) → mpfFind d cls ctx s = (s3, .error e)) ∧
  (∀ (d : D S O) cls ctx (s s0 s1 s2 s3 s4 : S) g n p f e, d.getattr cls "_search_paths" s = (s0, .ok g) →
    d.getattr ctx "name" s0 = (s1, .ok n) → d.getattr ctx "path" s1 = (s2, .ok p) →
    d.call g [n, p] [] s2 = (s3, .ok f) → d.iter f s3 = (s4, .error e) → mpfFind d cls ctx s = (s4, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) (m : PDMap O) (s s1 : S) x, d.next m.it s = (s1, .ok (some x)) →
    pdMapNext d M m s = (do let pd ← M.mkPathDist x; pure (some pd)) s1) ∧
  (∀ (d : D S O) (M : MM S O) (m : PDMap O) (s s1 : S), d.next m.it s = (s1, .ok none) → pdMapNext d M m s = (s1, .ok none)) ∧
  (∀ (d : D S O) (M : MM S O) (m : PDMap O) (s s1 : S) e, d.next m.it s = (s1, .error e) → pdMapNext d M m s = (s1, .error e)) ∧
  (∀ n : UStr, n ≠ [] → n.head? = some 46 → (∃ c ∈ n, c ≠ 46) → 47 ∉ n →
    nameFromStem (n ++ u ".dist-info") = some (partitionS n [45]).1) ∧
  (∀ (d : D S O) (M : MM S O) dist (s s1 : S) e, readText d dist "top_level.txt" s = (s1, .error e) →
    topLevelDeclared d M dist s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) dist (s s1 s2 : S) t e, readText d dist "top_level.txt" s = (s1, .ok t) →
    d.truth t s1 = (s2, .error e) → topLevelDeclared d M dist s = (s2, .error e)) ∧
  splitWs [] = [] ∧
  (∀ c r, isSp c = true → splitWs (c :: r) = splitWs r) ∧
  (∀ w c r, w ≠ [] → (∀ x ∈ w, isSp x = false) → isSp c = true → splitWs (w ++ c :: r) = w :: splitWs r) ∧
  (∀ (d : D S O) path root (children : R S O (List UStr)) (s s1 : S) cs, children s = (s1, .ok cs) →
    lookupInit d path root children s = lookupLoop d path (lowerS (basename root)) cs ([], []) s1) ∧
  (∀ (d : D S O) path root (children : R S O (List UStr)) (s s1 : S) e, children s = (s1, .error e) →
    lookupInit d path root children s = (s1, .error e)) ∧
  (∀ (d : D S O) path base acc (s : S), lookupLoop d path base [] acc s = (s, .ok acc)) ∧
  (∀ (d : D S O) path base child cs infos eggs (s s1 : S) e,
    (endsWith (lowerS child) (u ".dist-info") || endsWith (lowerS child) (u ".egg-info")) = false →
    endsWith base (u ".egg") = true → lowerS child = u "egg-info" →
    callm d path "joinpath" [.str child] [] s = (s1, .error e) →
    lookupLoop d path base (child :: cs) (infos, eggs) s = (s1, .error e))

theorem pathDistRules2_proven : PathDistRules2 (S := S) (O := O) := by
  have R := runs_rules (fun c => !isSp c)
  refine ⟨fun d self s s1 e h => by simp [ppLocate, h],
    fun d self enc s s1 e h => by simp [ppReadText, h],
    fun d self s s1 e h => by simp [ppReadBinary, h],
    fun d path fn s s1 s2 p e h h2 h3 => by simp [pdReadText, suppressC, suppressExit, h, h2, h3],
    fun d path fn s s1 s2 p e h h2 h3 h4 => by simp [pdReadText, suppressC, suppressExit, h, h2, h3, h4],
    fun d X path p s s1 e h => by simp [pdLocateFile, h],
    fun d cls ctx s s0 s1 g e h0 h => by simp [mpfFind, h0, h],
    fun d cls ctx s s0 s1 s2 g n e h0 h h2 => by simp [mpfFind, h0, h, h2],
    fun d cls ctx s s0 s1 s2 s3 g n p e h0 h h2 h3 => by simp [mpfFind, h0, h, h2, h3],
    fun d cls ctx s s0 s1 s2 s3 s4 g n p f e h0 h h2 h3 h4 => by simp [mpfFind, h0, h, h2, h3, h4],
    fun d M m s s1 x h => by simp [pdMapNext, h],
    fun d M m s s1 h => by simp [pdMapNext, h],
    fun d M m s s1 e h => by simp [pdMapNext, h],
    fun n hn hh hc h47 => ?_,
    fun d M dist s s1 e h => by simp [topLevelDeclared, h],
    fun d M dist s s1 s2 t e h h2 => by simp [topLevelDeclared, h, h2],
    R.1, fun c r hc => R.2.1 c r (by simp [hc]),
    fun w c r hw hp hc => R.2.2 w c r hw (fun x hx => by simp [hp x hx]) (by simp [hc]),
    fun d path root children s s1 cs h => by simp [lookupInit, h],
    fun d path root children s s1 e h => by simp [lookupInit, h],
    fun d path base acc s => by obtain ⟨_, _⟩ := acc; rfl,
    fun d path base child cs infos eggs s s1 e h h2 h3 h4 => ?_⟩
  · have hd : u ".dist-info" = 46 :: u "dist-info" := rfl
    have hd1 : 46 ∉ u "dist-info" := by decide
    have hd2 : 47 ∉ u "dist-info" := by decide
    rw [hd]; unfold nameFromStem; rw [splitext_ext2 n _ hc h47 hd1 hd2]; simp [← hd]; rfl
  · simp only [lookupLoop, h, Bool.false_eq_true, ↓reduceIte]
    rw [if_pos (by simp [h2, h3])]; simp [h4]

/-! ### The module functions -/

/-- `metadata(name)` (`:1084-1091`), `version(name)` (`:1094-1101`), `files(name)` (`:1128-1134`),
`requires(name)` (`:1137-1144`): `Distribution.from_name(name)` (through `distribution` for the
last three), then the attribute `metadata`/`version`/`files`/`requires` of the result (1-4);
`from_name` raising (`ValueError`, `PackageNotFoundError` or whatever a finder raised)
propagates (5); the attribute raising propagates (6). -/
def ModRules : Prop :=
  (∀ (d : D S O) dc name (s s1 : S) dist, fromName d dc name s = (s1, .ok dist) →
    modMetadata d dc name s = d.getattr dist "metadata" s1) ∧
  (∀ (d : D S O) dc name (s s1 : S) dist, fromName d dc name s = (s1, .ok dist) →
    modVersion d dc name s = d.getattr dist "version" s1) ∧
  (∀ (d : D S O) dc name (s s1 : S) dist, fromName d dc name s = (s1, .ok dist) →
    modFiles d dc name s = d.getattr dist "files" s1) ∧
  (∀ (d : D S O) dc name (s s1 : S) dist, fromName d dc name s = (s1, .ok dist) →
    modRequires d dc name s = d.getattr dist "requires" s1) ∧
  (∀ (d : D S O) dc name (s s1 : S) e, fromName d dc name s = (s1, .error e) →
    modMetadata d dc name s = (s1, .error e) ∧ modVersion d dc name s = (s1, .error e) ∧
    modFiles d dc name s = (s1, .error e) ∧ modRequires d dc name s = (s1, .error e)) ∧
  (∀ (d : D S O) dc name (s s1 s2 : S) dist e, fromName d dc name s = (s1, .ok dist) →
    d.getattr dist "version" s1 = (s2, .error e) → modVersion d dc name s = (s2, .error e))

theorem modRules_proven : ModRules (S := S) (O := O) := by
  refine ⟨fun d dc name s s1 dist h => by simp [modMetadata, modAttr, h],
    fun d dc name s s1 dist h => by simp [modVersion, modAttr, h],
    fun d dc name s s1 dist h => by simp [modFiles, modAttr, h],
    fun d dc name s s1 dist h => by simp [modRequires, modAttr, h],
    fun d dc name s s1 e h => ⟨by simp [modMetadata, modAttr, h], by simp [modVersion, modAttr, h],
      by simp [modFiles, modAttr, h], by simp [modRequires, modAttr, h]⟩,
    fun d dc name s s1 s2 dist e h h2 => by simp [modVersion, modAttr, h, h2]⟩

/-! ### The helper modules -/

/-- `_itertools.unique_everseen` (`_itertools.py:5-20`), the generator (`ueNext`) resumed: with
the frame suspended at its `yield` (`it`, `seen`), `next()` marks it running and runs `ueRun` from
there; its outcome decides: an exception finishes the generator and propagates (`pep479`), the
loop's end finishes it and is the end, a yielded element suspends it with the new `seen` (1).
Without a key, `filterfalse(seen.__contains__, it)`'s `next`: the source's end is the end (2), the
source raising propagates (3), an item already seen is skipped (4), a new one returned (5), the
membership test raising propagates (6); the body: that `next` raising (not `StopIteration`)
propagates (7), `seen.add` raising propagates (8). With a key: the source's end ends it (9), the
source raising propagates (10), `k not in seen` raising propagates (11), `seen.add(k)` raising
propagates (12).
`always_iterable(obj, base_type)` (`_itertools.py:24-74`), the default `base_type=(str, bytes)`
case: `isinstance` raising propagates (13); for a non-instance, `iter(obj)` raising `TypeError`
gives the one-item iterable (`always_iterable(1) == [1]`) (14), another exception propagates
(15). -/
def ItertoolsRules : Prop :=
  (∀ (d : D S O) (M : MM S O) (L : Lens S (UeSt O)) key iterable fuel (s s1 : S) it seen r,
    L.get s = { gen := .ready, frame := some (it, seen) } →
    ueRun d M key it fuel seen (L.set s { gen := .running, frame := some (it, seen) }) = (s1, r) →
    ueNext d M L key iterable fuel s = (match r with
      | .error e => (L.set s1 { gen := .done, frame := none }, .error (pep479 e))
      | .ok none => (L.set s1 { gen := .done, frame := none }, .ok none)
      | .ok (some (x, seen1)) => (L.set s1 { gen := .ready, frame := some (it, seen1) }, .ok (some x)))) ∧
  (∀ (d : D S O) (M : MM S O) seen it n (s s1 : S), d.next it s = (s1, .ok none) → ffNext d M seen it (n + 1) s = (s1, .ok none)) ∧
  (∀ (d : D S O) (M : MM S O) seen it n (s s1 : S) e, d.next it s = (s1, .error e) → ffNext d M seen it (n + 1) s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) seen it n (s s1 s2 : S) x, d.next it s = (s1, .ok (some x)) → M.setHas seen x s1 = (s2, .ok true) →
    ffNext d M seen it (n + 1) s = ffNext d M seen it n s2) ∧
  (∀ (d : D S O) (M : MM S O) seen it n (s s1 s2 : S) x, d.next it s = (s1, .ok (some x)) → M.setHas seen x s1 = (s2, .ok false) →
    ffNext d M seen it (n + 1) s = (s2, .ok (some x))) ∧
  (∀ (d : D S O) (M : MM S O) seen it n (s s1 s2 : S) x e, d.next it s = (s1, .ok (some x)) → M.setHas seen x s1 = (s2, .error e) →
    ffNext d M seen it (n + 1) s = (s2, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) it n seen (s s1 : S) e, ffNext d M seen it (n + 1) s = (s1, .error e) →
    e.isA "StopIteration" = false → ueRun d M .none it (n + 1) seen s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) it n seen (s s1 s2 : S) x e, ffNext d M seen it (n + 1) s = (s1, .ok (some x)) →
    M.setAdd seen x s1 = (s2, .error e) → ueRun d M .none it (n + 1) seen s = (s2, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 : S), k ≠ .none → d.next it s = (s1, .ok none) →
    ueRun d M k it (n + 1) seen s = (s1, .ok none)) ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 : S) e, k ≠ .none → d.next it s = (s1, .error e) →
    e.isA "StopIteration" = false → ueRun d M k it (n + 1) seen s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 s2 s3 : S) x kv e, k ≠ .none → d.next it s = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .ok kv) → M.setHas seen kv s2 = (s3, .error e) →
    ueRun d M k it (n + 1) seen s = (s3, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 s2 s3 s4 : S) x kv e, k ≠ .none → d.next it s = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .ok kv) → M.setHas seen kv s2 = (s3, .ok false) → M.setAdd seen kv s3 = (s4, .error e) →
    ueRun d M k it (n + 1) seen s = (s4, .error e)) ∧
  (∀ (d : D S O) isinst obj bt (s s1 : S) e, obj ≠ .none → bt ≠ .none → isinst obj bt s = (s1, .error e) →
    alwaysIterable d isinst obj bt s = (s1, .error e)) ∧
  (∀ (d : D S O) isinst obj bt (s s1 s2 : S) e, obj ≠ .none → bt ≠ .none → isinst obj bt s = (s1, .ok false) →
    d.iter obj s1 = (s2, .error e) → e.isA "TypeError" = true → alwaysIterable d isinst obj bt s = (s2, .ok (.single obj))) ∧
  (∀ (d : D S O) isinst obj bt (s s1 s2 : S) e, obj ≠ .none → bt ≠ .none → isinst obj bt s = (s1, .ok false) →
    d.iter obj s1 = (s2, .error e) → e.isA "TypeError" = false → alwaysIterable d isinst obj bt s = (s2, .error e))

theorem alwaysIterable_eq (d : D S O) (isinst : V O → V O → R S O Bool) (obj bt : V O)
    (ho : obj ≠ .none) (hb : bt ≠ .none) :
    alwaysIterable d isinst obj bt = (do
      let inst ← isinst obj bt
      if inst then pure (.single obj)
      else catchC "TypeError" (do let it ← d.iter obj; pure (AIt.of it)) (fun _ => pure (.single obj))) := by
  unfold alwaysIterable
  split
  · contradiction
  · split
    · contradiction
    · rfl

theorem itertoolsRules_proven : ItertoolsRules (S := S) (O := O) := by
  refine ⟨fun d M L key iterable fuel s s1 it seen r hs h => ?_,
    fun d M seen it n s s1 h => by simp [ffNext, h],
    fun d M seen it n s s1 e h => by simp [ffNext, h],
    fun d M seen it n s s1 s2 x h h2 => by simp [ffNext, h, h2],
    fun d M seen it n s s1 s2 x h h2 => by simp [ffNext, h, h2],
    fun d M seen it n s s1 s2 x e h h2 => by simp [ffNext, h, h2],
    fun d M it n seen s s1 e h he => by simp [ueRun, pyNext, catchC, h, he],
    fun d M it n seen s s1 s2 x e h h2 => by simp [ueRun, pyNext, catchC, h, h2],
    fun d M k it n seen s s1 hk h => ?_,
    fun d M k it n seen s s1 e hk h he => ?_,
    fun d M k it n seen s s1 s2 s3 x kv e hk h h2 h3 => ?_,
    fun d M k it n seen s s1 s2 s3 s4 x kv e hk h h2 h3 h4 => ?_,
    fun d isinst obj bt s s1 e ho hb h => ?_,
    fun d isinst obj bt s s1 s2 e ho hb h h2 he => ?_,
    fun d isinst obj bt s s1 s2 e ho hb h h2 he => ?_⟩
  · rcases r with e | _ | ⟨x, seen1⟩ <;> simp [ueNext, rdL, wrL, tryRL, hs, h]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, he]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, h2, h3]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, h2, h3, h4]
  · rw [alwaysIterable_eq d isinst obj bt ho hb]; simp [h]
  · rw [alwaysIterable_eq d isinst obj bt ho hb]; simp [catchC, h, h2, he]
  · rw [alwaysIterable_eq d isinst obj bt ho hb]; simp [catchC, h, h2, he]

/-- `_collections.FreezableDefaultDict.__missing__` (`_collections.py:21-22`) before `freeze`:
`self[key] = value` raising (unhashable key, a `__hash__`/`__eq__` raising) propagates (1).
`_context.ExceptionTrap` (`_context.py:44-118`): `type` is `exc_info[0]` (2), `value`
`exc_info[1]` (3), `tb` `exc_info[2]` (4), each `IndexError` on a shorter `exc_info` (5);
`__exit__`: `issubclass` raising (`__exit__(5)`: `TypeError`) propagates (6), the truth test of
the type raising propagates (7); `raises(func)`'s wrapper (`_test=bool`): a trapped exception is
`True` (8), a normal return `False` (9), another exception propagates (10); `passes(func)`
(`_test=operator.not_`): a trapped exception is `False` (11), a normal return `True` (12),
another exception propagates (13). -/
def ContextRules : Prop :=
  (∀ (d : D S O) dset items f key (s s1 s2 : S) v e, f ≠ .none → d.call f [] [] s = (s1, .ok v) →
    dset items key v s1 = (s2, .error e) → fddMissing d dset { items := items, factory := f } key s = (s2, .error e)) ∧
  (∀ (a : V O) rest (s : S), etType (a :: rest) s = (s, .ok a)) ∧
  (∀ (a b : V O) rest (s : S), etValue (a :: b :: rest) s = (s, .ok b)) ∧
  (∀ (a b c : V O) rest (s : S), etTb (a :: b :: c :: rest) s = (s, .ok c)) ∧
  (∀ (s : S), etType (O := O) [] s = (s, .error (mkE "IndexError" "tuple index out of range")) ∧
    ∀ a : V O, etValue [a] s = (s, .error (mkE "IndexError" "tuple index out of range")) ∧
    ∀ b : V O, etTb [a, b] s = (s, .error (mkE "IndexError" "tuple index out of range"))) ∧
  (∀ (d : D S O) issub excs ty rest cur (s s1 s2 : S) e, d.truth ty s = (s1, .ok true) → issub ty excs s1 = (s2, .error e) →
    etExit d issub excs (ty :: rest) cur s = (s2, .error e)) ∧
  (∀ (d : D S O) issub excs ty rest cur (s s1 : S) e, d.truth ty s = (s1, .error e) →
    etExit d issub excs (ty :: rest) cur s = (s1, .error e)) ∧
  (∀ (d : D S O) excs f args kw (s s1 : S) e, d.call f args kw s = (s1, .error e) → excs.any e.isA = true →
    etRaisesW d excs f args kw s = (s1, .ok true)) ∧
  (∀ (d : D S O) excs f args kw (s s1 : S) r, d.call f args kw s = (s1, .ok r) → etRaisesW d excs f args kw s = (s1, .ok false)) ∧
  (∀ (d : D S O) excs f args kw (s s1 : S) e, d.call f args kw s = (s1, .error e) → excs.any e.isA = false →
    etRaisesW d excs f args kw s = (s1, .error e)) ∧
  (∀ (d : D S O) excs f args kw (s s1 : S) e, d.call f args kw s = (s1, .error e) → excs.any e.isA = true →
    etPasses d excs f args kw s = (s1, .ok false)) ∧
  (∀ (d : D S O) excs f args kw (s s1 : S) r, d.call f args kw s = (s1, .ok r) → etPasses d excs f args kw s = (s1, .ok true)) ∧
  (∀ (d : D S O) excs f args kw (s s1 : S) e, d.call f args kw s = (s1, .error e) → excs.any e.isA = false →
    etPasses d excs f args kw s = (s1, .error e))

theorem contextRules_proven : ContextRules (S := S) (O := O) := by
  refine ⟨fun d dset items f key s s1 s2 v e hf h h2 => ?_,
    fun a rest s => rfl, fun a b rest s => rfl, fun a b c rest s => rfl,
    fun s => ⟨rfl, fun a => ⟨rfl, fun b => rfl⟩⟩,
    fun d issub excs ty rest cur s s1 s2 e h h2 => by simp [etExit, h, h2],
    fun d issub excs ty rest cur s s1 e h => by simp [etExit, h],
    fun d excs f args kw s s1 e h he => by simp [etRaisesW, etRaises, h, he],
    fun d excs f args kw s s1 r h => by simp [etRaisesW, etRaises, h],
    fun d excs f args kw s s1 e h he => by simp [etRaisesW, etRaises, h, he],
    fun d excs f args kw s s1 e h he => by simp [etPasses, etRaises, h, he],
    fun d excs f args kw s s1 r h => by simp [etPasses, etRaises, h],
    fun d excs f args kw s s1 e h he => by simp [etPasses, etRaises, h, he]⟩
  cases f with
  | none => exact absurd rfl hf
  | _ => simp [fddMissing, h, h2]

/-- `_text.FoldedCase` (`_text.py:67-95`), the operators and paths review found unstated:
`__gt__` is `self.lower() > other.lower()` (1), `__ne__` `self.lower() != other.lower()` (2),
`__lt__` `<` (3), `__eq__` `==` (4), `other.lower()` raising propagating from each (5).
`__contains__`: a `str` subclass result of `other.lower()` is tested on its code points (6),
`None` or another non-`str` value is `TypeError` naming its type (7).
`index`: `sub.lower()` raising propagates (8); a `str` subclass result is searched on its code
points (9); another object is `TypeError('index() argument 1 must be str, not <tp_name>')` (10),
`None` `'... not None'` (11).
`_adapters.Message.json` (`_adapters.py:122-136`): the keys' end gives the dictionary built (12);
`get_all` of a multiple-use key raising propagates (13); a `Keywords` value that `re` refuses
propagates `re`'s exception (14); a later equal key replaces the earlier value in place (15). -/
def FoldedCaseRules : Prop :=
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) b, callm d other "lower" [] [] s = (s1, .ok b) →
    fcGt d M self other s = M.cmp ">" (.str (lowerS self)) b s1) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) b, callm d other "lower" [] [] s = (s1, .ok b) →
    fcNe d M self other s = M.cmp "!=" (.str (lowerS self)) b s1) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) b, callm d other "lower" [] [] s = (s1, .ok b) →
    fcLt d M self other s = M.lt (.str (lowerS self)) b s1) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) b, callm d other "lower" [] [] s = (s1, .ok b) →
    fcEq d M self other s = d.eq (.str (lowerS self)) b s1) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) e, callm d other "lower" [] [] s = (s1, .error e) →
    fcGt d M self other s = (s1, .error e) ∧ fcNe d M self other s = (s1, .error e) ∧
    fcLt d M self other s = (s1, .error e) ∧ fcEq d M self other s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) o t, M.strSub o = some t → callm d other "lower" [] [] s = (s1, .ok (.obj o)) →
    fcContains d M self other s = (s1, .ok (strIn t (lowerS self)))) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) b, (∀ t, b ≠ .str t) → (∀ o, b ≠ .obj o) →
    callm d other "lower" [] [] s = (s1, .ok b) →
    fcContains d M self other s = (s1, .error (mkE "TypeError" ("'in <string>' requires string as left operand, not " ++ b.tname)))) ∧
  (∀ (d : D S O) (M : MM S O) self sub (s s1 : S) e, callm d sub "lower" [] [] s = (s1, .error e) → fcIndex d M self sub s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self sub (s s1 : S) o t i, M.strSub o = some t → callm d sub "lower" [] [] s = (s1, .ok (.obj o)) →
    strFind (lowerS self) t = some i → fcIndex d M self sub s = (s1, .ok i)) ∧
  (∀ (d : D S O) (M : MM S O) self sub (s s1 : S) o, M.strSub o = none → callm d sub "lower" [] [] s = (s1, .ok (.obj o)) →
    fcIndex d M self sub s = (s1, .error (mkE "TypeError" ("index() argument 1 must be str, not " ++ M.tpName o)))) ∧
  (∀ (d : D S O) (M : MM S O) self sub (s s1 : S), callm d sub "lower" [] [] s = (s1, .ok .none) →
    fcIndex d M self sub s = (s1, .error (mkE "TypeError" "index() argument 1 must be str, not None"))) ∧
  (∀ (M : MM S O) (getAll get : V O → R S O (V O)) acc (s : S), msgJson M getAll get [] acc s = (s, .ok acc)) ∧
  (∀ (M : MM S O) (getAll get : V O → R S O (V O)) k ks acc (s s1 : S) e, multipleUseLower.contains (lowerS k) = true →
    getAll (.str k) s = (s1, .error e) → msgJson M getAll get (k :: ks) acc s = (s1, .error e)) ∧
  (∀ (M : MM S O) (getAll get : V O → R S O (V O)) k ks acc (s s1 s2 : S) v e, multipleUseLower.contains (lowerS k) = false →
    lowerS k = u "keywords" → msgGetitem get (.str k) s = (s1, .ok v) → reText M v s1 = (s2, .error e) →
    msgJson M getAll get (k :: ks) acc s = (s2, .error e)) ∧
  (∀ (acc : List (UStr × V O)) k v, acc.any (·.1 == k) = true →
    dictPut acc k v = acc.map fun p => if p.1 == k then (k, v) else p)

theorem foldedCaseRules_proven : FoldedCaseRules (S := S) (O := O) := by
  refine ⟨fun d M self other s s1 b h => ?_, fun d M self other s s1 b h => ?_,
    fun d M self other s s1 b h => by simp [fcLt, fcCmp, otherLower, h],
    fun d M self other s s1 b h => by simp [fcEq, fcCmp, otherLower, h],
    fun d M self other s s1 e h => ⟨by simp [fcGt, fcCmp, otherLower, h], by simp [fcNe, fcCmp, otherLower, h],
      by simp [fcLt, fcCmp, otherLower, h], by simp [fcEq, fcCmp, otherLower, h]⟩,
    fun d M self other s s1 o t ho h => by simp [fcContains, otherLower, h, strContainsV, ho],
    fun d M self other s s1 b h1 h2 h => ?_,
    fun d M self sub s s1 e h => by simp [fcIndex, otherLower, h],
    fun d M self sub s s1 o t i ho h h2 => by simp [fcIndex, otherLower, h, strIndexV, ho, h2],
    fun d M self sub s s1 o ho h => by simp [fcIndex, otherLower, h, strIndexV, ho],
    fun d M self sub s s1 h => by simp [fcIndex, otherLower, h, strIndexV],
    fun M getAll get acc s => rfl,
    fun M getAll get k ks acc s s1 e h1 h2 => by
      have h1' : lowerS k ∈ multipleUseLower := by simpa using h1
      simp [msgJson, h1', h2],
    fun M getAll get k ks acc s s1 s2 v e h1 h2 h3 h4 => by
      have h1' : lowerS k ∉ multipleUseLower := by simpa using h1
      rw [h2] at h1'
      simp [msgJson, h1', h2, h3, h4],
    fun acc k v h => by simp [dictPut, h]⟩
  · simp only [fcGt, fcCmp, otherLower, RE.bind_apply, h]; rfl
  · simp only [fcNe, fcCmp, otherLower, RE.bind_apply, h]; rfl
  · simp only [fcContains, otherLower, RE.bind_apply, h]
    cases b with
    | str t => exact absurd rfl (h1 t)
    | obj o => exact absurd rfl (h2 o)
    | _ => rfl

end PyLean.ImportSys.Meta
