import PyLean.ImportSys.MetaProps

/-!
Properties of `Distribution`'s bodies, `discover`, `Prepared`, `Lookup`, `PathDistribution`,
`PackagePath` and the helper modules of `importlib.metadata` (CPython 3.15.2), for every dispatcher
and state. Each docstring lists the branches of the body and the clause that fixes each.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `Distribution` (`__init__.py:399-739`), per body:
`metadata`: `read_text('METADATA')` raising (1); its result true is used (2); else
`read_text('PKG-INFO')`, true used (3); else `read_text('')` as it is (4); `_ensure_metadata_present`:
`None` is `MetadataNotFound('No package metadata was found.')` (5), anything else passes (6);
`name`/`version`: `self.metadata` raising (7), else `metadata[key]` (8);
`_read_dist_info_reqs`: `self.metadata.get_all('Requires-Dist')` (9);
`requires`: a true dist-info result whose second truth test is true is drained (10), its second
truth false gives `None` (11); a false one reads `requires.txt`: `None` gives `None` (12), a text
its converted lines (13); `_deps_from_requires_text`: `Sectioned.read` of the source with no
filter, then the conversion (14);
`_read_files_distinfo`: a false `RECORD` gives `None` (15), a `str` its lines (16);
`_read_files_egginfo_sources`: a false text `None` (17), a `str` its lines quoted (18);
`entry_points`: `read_text('entry_points.txt')` raising (19), else `_from_text_for(text, self)`
(20). -/
def DistRules : Prop :=
  (∀ (d : D S O) (M : MM S O) self (s s1 : S) e, readText d self "METADATA" s = (s1, .error e) →
    distMetadata d M self s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 : S) t, readText d self "METADATA" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok true) → distMetadata d M self s = (do let t ← ensureMetadata t; M.assemble t) s2) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 s3 s4 : S) t t2, readText d self "METADATA" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok false) → readText d self "PKG-INFO" s2 = (s3, .ok t2) → d.truth t2 s3 = (s4, .ok true) →
    distMetadata d M self s = (do let t ← ensureMetadata t2; M.assemble t) s4) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 s3 s4 s5 : S) t t2 t3, readText d self "METADATA" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok false) → readText d self "PKG-INFO" s2 = (s3, .ok t2) → d.truth t2 s3 = (s4, .ok false) →
    readText d self "" s4 = (s5, .ok t3) →
    distMetadata d M self s = (do let t ← ensureMetadata t3; M.assemble t) s5) ∧
  (∀ (s : S), ensureMetadata (O := O) .none s = (s, .error (mkMNF "No package metadata was found."))) ∧
  (∀ (t : V O) (s : S), t ≠ .none → ensureMetadata t s = (s, .ok t)) ∧
  (∀ (d : D S O) (X : Ext S O) self key (s s1 : S) e, d.getattr self "metadata" s = (s1, .error e) →
    distKey d X self key s = (s1, .error e)) ∧
  (∀ (d : D S O) (X : Ext S O) self key (s s1 : S) md, d.getattr self "metadata" s = (s1, .ok md) →
    distKey d X self key s = X.getitem md (.str (u key)) s1) ∧
  (∀ (d : D S O) self (s s1 : S) md, d.getattr self "metadata" s = (s1, .ok md) →
    readDistInfoReqs d self s = callm d md "get_all" [.str (u "Requires-Dist")] [] s1) ∧
  (∀ (d : D S O) (M : MM S O) fuel self (s s1 s2 s3 : S) r, readDistInfoReqs d self s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok true) → d.truth r s2 = (s3, .ok true) →
    distRequires d M fuel self s = (do let xs ← drainV d fuel r; pure (Sum.inr xs : V O ⊕ List (V O))) s3) ∧
  (∀ (d : D S O) (M : MM S O) fuel self (s s1 s2 s3 : S) r, readDistInfoReqs d self s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok true) → d.truth r s2 = (s3, .ok false) → distRequires d M fuel self s = (s3, .ok (.inl r))) ∧
  (∀ (d : D S O) (M : MM S O) fuel self (s s1 s2 s3 : S) r, readDistInfoReqs d self s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok false) → readText d self "requires.txt" s2 = (s3, .ok .none) →
    distRequires d M fuel self s = (s3, .ok (.inl .none))) ∧
  (∀ (d : D S O) (M : MM S O) fuel self (s s1 s2 s3 : S) r t, readDistInfoReqs d self s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok false) → readText d self "requires.txt" s2 = (s3, .ok (.str t)) →
    distRequires d M fuel self s = (s3, .ok (.inr ((convertReqs ((readLoop d none (splitlinesS t) none [] s3).2.toOption.getD [])).map .str)))) ∧
  (∀ (d : D S O) (M : MM S O) (t : UStr) (s : S),
    depsFromRequires d M (.str t) s = (s, .ok (convertReqs ((readLoop d none (splitlinesS t) none [] s).2.toOption.getD [])))) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 : S) t, readText d self "RECORD" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok false) → readFilesDistinfo d M self s = (s2, .ok (.inl t))) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 : S) t, readText d self "RECORD" s = (s1, .ok (.str t)) →
    d.truth (.str t) s1 = (s2, .ok true) → readFilesDistinfo d M self s = (s2, .ok (.inr (splitlinesS t)))) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 : S) t, readText d self "SOURCES.txt" s = (s1, .ok t) →
    d.truth t s1 = (s2, .ok false) → readFilesSources d M self s = (s2, .ok (.inl t))) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 s2 : S) t, readText d self "SOURCES.txt" s = (s1, .ok (.str t)) →
    d.truth (.str t) s1 = (s2, .ok true) →
    readFilesSources d M self s = (s2, .ok (.inr ((splitlinesS t).map fun l => [34] ++ l ++ [34])))) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 : S) e, readText d self "entry_points.txt" s = (s1, .error e) →
    distEntryPoints d M self s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self (s s1 : S) t, readText d self "entry_points.txt" s = (s1, .ok t) →
    distEntryPoints d M self s = epsFromTextFor d M t self s1)

/-- `readLoop` with no filter runs no user code. -/
theorem readLoop_none_pure (d : D S O) : ∀ (ls : List UStr) name acc (s : S),
    readLoop d none ls name acc s = (s, .ok ((readLoop d none ls name acc s).2.toOption.getD []))
  | [], _, _, _ => by simp [readLoop, Except.toOption]
  | l :: ls, name, acc, s => by
    have ih := fun n a => readLoop_none_pure d ls n a s
    simp only [readLoop, pyNext, catchC, keepLine, RE.bind_apply, RE.catchIf_apply, RE.pure_apply]
    by_cases h : stripS l = []
    · simp only [h, ne_eq, not_true_eq_false, decide_false]; exact ih _ _
    · simp only [h, ne_eq, not_false_eq_true, decide_true]
      split
      · exact ih _ _
      · exact ih _ _

theorem distRules_proven : DistRules (S := S) (O := O) := by
  refine ⟨fun d M self s s1 e h => by simp [distMetadata, h],
    fun d M self s s1 s2 t h h2 => by simp [distMetadata, h, h2],
    fun d M self s s1 s2 s3 s4 t t2 h h2 h3 h4 => by simp [distMetadata, h, h2, h3, h4],
    fun d M self s s1 s2 s3 s4 s5 t t2 t3 h h2 h3 h4 h5 => by simp [distMetadata, h, h2, h3, h4, h5],
    fun s => rfl, fun t s ht => ?_,
    fun d X self key s s1 e h => by simp [distKey, h],
    fun d X self key s s1 md h => by simp [distKey, h],
    fun d self s s1 md h => by simp [readDistInfoReqs, h],
    fun d M fuel self s s1 s2 s3 r h h2 h3 => by simp [distRequires, h, h2, h3],
    fun d M fuel self s s1 s2 s3 r h h2 h3 => by simp [distRequires, h, h2, h3],
    fun d M fuel self s s1 s2 s3 r h h2 h3 => by simp [distRequires, readEggInfoReqs, h, h2, h3],
    fun d M fuel self s s1 s2 s3 r t h h2 h3 => ?_,
    fun d M t s => ?_,
    fun d M self s s1 s2 t h h2 => by simp [readFilesDistinfo, h, h2],
    fun d M self s s1 s2 t h h2 => by simp [readFilesDistinfo, h, h2],
    fun d M self s s1 s2 t h h2 => by simp [readFilesSources, h, h2],
    fun d M self s s1 s2 t h h2 => by simp [readFilesSources, h, h2],
    fun d M self s s1 e h => by simp [distEntryPoints, h],
    fun d M self s s1 t h => by simp [distEntryPoints, h]⟩
  · cases t with
    | none => exact absurd rfl ht
    | _ => rfl
  · simp only [distRequires, readEggInfoReqs, RE.bind_apply, h, h2, Bool.false_eq_true, ↓reduceIte, h3]
    simp only [depsFromRequires, RE.bind_apply, RE.pure_apply]
    rw [readLoop_none_pure d (splitlinesS t) none [] s3]; rfl
  · simp only [depsFromRequires, RE.bind_apply, RE.pure_apply]
    rw [readLoop_none_pure d (splitlinesS t) none [] s]; rfl

/-- `from_name`, `discover`, `_discover_resolvers`, `Context` (`__init__.py:452-519`, `:779-791`):
`from_name`: a false name is `ValueError('A distribution name is required.')` before anything
else (1); a `StopIteration` from anywhere in `next(iter(cls._prefer_valid(cls.discover(name=
name))))` (an empty result too) is `PackageNotFoundError(name)` (2, 3); another exception
propagates (4); the first item is returned (5), after the lookup of `cls._prefer_valid`, then
`cls.discover(name=name)`, then the call of `_prefer_valid`, `iter`, `next`, in that order.
`discover`: a true context with keyword arguments is `ValueError('cannot accept context and
kwargs')` (6); otherwise the context's truth is taken again: true keeps it, false builds
`Context(**kwargs)` (7, 8), then `cls._discover_resolvers()` and `iter()` of it; nothing is
called on a resolver yet (9).
The chain's `next` (with the chain after the call): an item of the current sub-iterator (10); its
end moves to the next resolver (11); the resolvers' end ends the chain (12); a resolver's call
raising propagates (`StopIteration` as `RuntimeError`) and clears the source (13); `iter()` of
its result raising propagates and clears the source (14). The other steps: `MetaFix`.
`_discover_resolvers`' filter: a finder without `find_distributions` or with a false one is
skipped (15), a true one returned (16), `getattr` raising other than `AttributeError` propagates
(`StopIteration` as `RuntimeError`) (17).
`Context.path`: the `path` keyword (18), else `sys.path` (19). -/
def DiscoverRules : Prop :=
  (∀ (d : D S O) cls name (s s1 : S), d.truth name s = (s1, .ok false) →
    fromName d cls name s = (s1, .error (mkE "ValueError" "A distribution name is required."))) ∧
  (∀ (d : D S O) cls name (s s1 s2 : S), d.truth name s = (s1, .ok true) → fromNameBody d cls name s1 = (s2, .ok .none) →
    fromName d cls name s = (s2, .ok .none)) ∧
  (∀ (d : D S O) cls name (s s1 s2 : S) e, d.truth name s = (s1, .ok true) → fromNameBody d cls name s1 = (s2, .error e) →
    e.isA "StopIteration" = true → fromName d cls name s = (s2, .error (mkPNF name))) ∧
  (∀ (d : D S O) cls name (s s1 s2 : S) e, d.truth name s = (s1, .ok true) → fromNameBody d cls name s1 = (s2, .error e) →
    e.isA "StopIteration" = false → fromName d cls name s = (s2, .error e)) ∧
  (∀ (d : D S O) cls name (s s0 s1 s2 s3 s4 : S) f ds pv it, d.getattr cls "_prefer_valid" s = (s0, .ok f) →
    callm d cls "discover" [] [("name", name)] s0 = (s1, .ok ds) → d.call f [ds] [] s1 = (s2, .ok pv) →
    d.iter pv s2 = (s3, .ok it) →
    (∀ x, d.next it s3 = (s4, .ok (some x)) → fromNameBody d cls name s = (s4, .ok x)) ∧
    (d.next it s3 = (s4, .ok none) → fromNameBody d cls name s = (s4, .error (mkE0 "StopIteration")))) ∧
  (∀ (d : D S O) (M : MM S O) cls ctx kw (s s1 : S), d.truth ctx s = (s1, .ok true) → kw ≠ [] →
    discover d M cls ctx kw s = (s1, .error (mkE "ValueError" "cannot accept context and kwargs"))) ∧
  (∀ (d : D S O) (M : MM S O) cls ctx kw (s s1 s2 : S), d.truth ctx s = (s1, .ok true) → kw = [] →
    d.truth ctx s1 = (s2, .ok true) →
    discover d M cls ctx kw s = (do
        let rs ← callm d cls "_discover_resolvers" []
        let it ← d.iter rs
        pure ({ ctx := ctx, src := it } : Chain O)) s2) ∧
  (∀ (d : D S O) (M : MM S O) cls ctx kw (s s1 s2 : S), d.truth ctx s = (s1, .ok false) → d.truth ctx s1 = (s2, .ok false) →
    discover d M cls ctx kw s = (do
        let rs ← callm d cls "_discover_resolvers" []
        let it ← d.iter rs
        pure ({ ctx := M.mkContext kw, src := it } : Chain O)) s2) ∧
  (∀ (d : D S O) (M : MM S O) cls ctx kw (s s1 s2 s3 : S) e, d.truth ctx s = (s1, .ok false) → d.truth ctx s1 = (s2, .ok false) →
    callm d cls "_discover_resolvers" [] [] s2 = (s3, .error e) → discover d M cls ctx kw s = (s3, .error e)) ∧
  (∀ (d : D S O) n (c : Chain O) it (s s1 : S) x, c.done = false → c.cur = some it → d.next it s = (s1, .ok (some x)) →
    chainNext d (n + 1) c s = (s1, .ok (.ok (some x), c))) ∧
  (∀ (d : D S O) n (c : Chain O) it (s s1 : S), c.done = false → c.cur = some it → d.next it s = (s1, .ok none) →
    chainNext d (n + 1) c s = chainNext d n { c with cur := none } s1) ∧
  (∀ (d : D S O) n (c : Chain O) (s s1 : S), c.done = false → c.cur = none → d.next c.src s = (s1, .ok none) →
    chainNext d (n + 1) c s = (s1, .ok (.ok none, { c with done := true }))) ∧
  (∀ (d : D S O) n (c : Chain O) (s s1 s2 : S) r e, c.done = false → c.cur = none → d.next c.src s = (s1, .ok (some r)) →
    d.call r [c.ctx] [] s1 = (s2, .error e) →
    chainNext d (n + 1) c s = (s2, .ok (.error (if e.isA "StopIteration" then
      mkE "RuntimeError" "generator raised StopIteration" else e), { c with done := true }))) ∧
  (∀ (d : D S O) n (c : Chain O) (s s1 s2 s3 : S) r res e, c.done = false → c.cur = none →
    d.next c.src s = (s1, .ok (some r)) → d.call r [c.ctx] [] s1 = (s2, .ok res) → d.iter res s2 = (s3, .error e) →
    chainNext d (n + 1) c s = (s3, .ok (.error e, { c with done := true }))) ∧
  (∀ (d : D S O) it n (s s1 s2 s3 : S) f r, d.next it s = (s1, .ok (some f)) →
    getattrDflt d f "find_distributions" s1 = (s2, .ok r) → d.truth r s2 = (s3, .ok false) →
    resolversNext d it (n + 1) s = resolversNext d it n s3) ∧
  (∀ (d : D S O) it n (s s1 s2 s3 : S) f r, d.next it s = (s1, .ok (some f)) →
    getattrDflt d f "find_distributions" s1 = (s2, .ok r) → d.truth r s2 = (s3, .ok true) →
    resolversNext d it (n + 1) s = (s3, .ok (some r))) ∧
  (∀ (d : D S O) it n (s s1 s2 : S) f e, d.next it s = (s1, .ok (some f)) →
    d.getattr f "find_distributions" s1 = (s2, .error e) → e.isA "AttributeError" = false →
    resolversNext d it (n + 1) s = (s2, .error (if e.isA "StopIteration" then
      mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ (kw : List (String × V O)) p sp, kw.find? (·.1 == "path") = some ("path", p) → ctxPath kw sp = p) ∧
  (∀ (kw : List (String × V O)) sp, (∀ x ∈ kw, x.1 ≠ "path") → ctxPath kw sp = sp)

theorem discoverRules_proven : DiscoverRules (S := S) (O := O) := by
  refine ⟨fun d cls name s s1 h => by simp [fromName, h],
    fun d cls name s s1 s2 h h2 => by simp [fromName, catchC, h, h2],
    fun d cls name s s1 s2 e h h2 he => by simp [fromName, catchC, h, h2, he],
    fun d cls name s s1 s2 e h h2 he => by simp [fromName, catchC, h, h2, he],
    fun d cls name s s0 s1 s2 s3 s4 f ds pv it h0 h h2 h3 =>
      ⟨fun x h4 => by simp [fromNameBody, h0, h, h2, h3, h4], fun h4 => by simp [fromNameBody, h0, h, h2, h3, h4]⟩,
    fun d M cls ctx kw s s1 h hk => by simp [discover, h, hk],
    fun d M cls ctx kw s s1 s2 h hk h2 => by simp [discover, h, hk, h2],
    fun d M cls ctx kw s s1 s2 h h2 => by simp [discover, h, h2],
    fun d M cls ctx kw s s1 s2 s3 e h h2 h3 => by simp [discover, h, h2, h3],
    fun d n c it s s1 x hd hc h => by simp [chainNext, tryR, hd, hc, pyNext, catchC, h],
    fun d n c it s s1 hd hc h => by simp [chainNext, tryR, hd, hc, pyNext, catchC, h],
    fun d n c s s1 hd hc h => by simp [chainNext, tryR, hd, hc, pyNext, catchC, h],
    fun d n c s s1 s2 r e hd hc h h2 => by
      by_cases he : e.isA "StopIteration" = true
      · simp [chainNext, tryR, hd, hc, pyNext, catchC, genGuard, h, h2, he]
      · simp at he; simp [chainNext, tryR, hd, hc, pyNext, catchC, genGuard, h, h2, he],
    fun d n c s s1 s2 s3 r res e hd hc h h2 h3 => by simp [chainNext, tryR, hd, hc, pyNext, catchC, genGuard, h, h2, h3],
    fun d it n s s1 s2 s3 f r h h2 h3 => by simp [resolversNext, pyNext, catchC, genGuard, h, h2, h3],
    fun d it n s s1 s2 s3 f r h h2 h3 => by simp [resolversNext, pyNext, catchC, genGuard, h, h2, h3],
    fun d it n s s1 s2 f e h h2 he => ?_,
    fun kw p sp h => by simp [ctxPath, h],
    fun kw sp h => ?_⟩
  · by_cases hs : e.isA "StopIteration" = true
    · simp [resolversNext, pyNext, catchC, genGuard, getattrDflt, h, h2, he, hs]
    · simp at hs; simp [resolversNext, pyNext, catchC, genGuard, getattrDflt, h, h2, he, hs]
  · have : kw.find? (·.1 == "path") = none := by
      rw [List.find?_eq_none]; intro x hx; simpa using h x hx
    simp [ctxPath, this]

/-- `Prepared` (`__init__.py:950-980`): `None` keeps both normalizations `None` (1), a name gets
`normalize` and `legacy_normalize` (2); `__bool__` is false for `None` and `''`, true otherwise
(3, 4). `Lookup` (`:881-924`): the loop's branches: a `.dist-info`/`.egg-info` child (any case)
is joined and appended under `normalize` of the part of its stem before the first `-` (5); in a
`.egg` root an `egg-info` child under `legacy_normalize` of the root's stem (6); others skipped
(7); `joinpath` raising propagates (8); `search` with a true query takes the two keyed lists (a
missing key is empty) (9), with a false one every list in insertion order, infos first (10). -/
def PreparedLookupRules : Prop :=
  preparedInit none = none ∧
  (∀ n : UStr, preparedInit (some n) = some (normalize n, legacyNormalize n)) ∧
  preparedBool none = false ∧ preparedBool (some []) = false ∧ (∀ c t, preparedBool (some (c :: t)) = true) ∧
  (∀ (d : D S O) path base child cs infos eggs (s s1 : S) j,
    (endsWith (lowerS child) (u ".dist-info") || endsWith (lowerS child) (u ".egg-info")) = true →
    callm d path "joinpath" [.str child] [] s = (s1, .ok j) →
    lookupLoop d path base (child :: cs) (infos, eggs) s =
      lookupLoop d path base cs (ddAppend infos (normalize (partitionS (rpartHead (lowerS child)) (u "-")).1) j, eggs) s1) ∧
  (∀ (d : D S O) path base child cs infos eggs (s s1 : S) j,
    (endsWith (lowerS child) (u ".dist-info") || endsWith (lowerS child) (u ".egg-info")) = false →
    endsWith base (u ".egg") = true → lowerS child = u "egg-info" →
    callm d path "joinpath" [.str child] [] s = (s1, .ok j) →
    lookupLoop d path base (child :: cs) (infos, eggs) s =
      lookupLoop d path base cs (infos, ddAppend eggs (legacyNormalize (partitionS (rpartHead base) (u "-")).1) j) s1) ∧
  (∀ (d : D S O) path base child cs acc (s : S),
    (endsWith (lowerS child) (u ".dist-info") || endsWith (lowerS child) (u ".egg-info")) = false →
    (endsWith base (u ".egg") && lowerS child == u "egg-info") = false →
    lookupLoop d path base (child :: cs) acc s = lookupLoop d path base cs acc s) ∧
  (∀ (d : D S O) path base child cs infos eggs (s s1 : S) e,
    (endsWith (lowerS child) (u ".dist-info") || endsWith (lowerS child) (u ".egg-info")) = true →
    callm d path "joinpath" [.str child] [] s = (s1, .error e) →
    lookupLoop d path base (child :: cs) (infos, eggs) s = (s1, .error e)) ∧
  (∀ (infos eggs : List (UStr × List (V O))) c t, lookupSearch infos eggs (some (c :: t)) =
    ddGet infos (normalize (c :: t)) ++ ddGet eggs (legacyNormalize (c :: t))) ∧
  (∀ (infos eggs : List (UStr × List (V O))) q, preparedBool q = false →
    lookupSearch infos eggs q = infos.flatMap (·.2) ++ eggs.flatMap (·.2))

theorem preparedLookupRules_proven : PreparedLookupRules (S := S) (O := O) := by
  refine ⟨rfl, fun n => rfl, rfl, by decide, fun c t => by simp [preparedBool],
    fun d path base child cs infos eggs s s1 j h h2 => by simp [lookupLoop, h, h2],
    fun d path base child cs infos eggs s s1 j h h2 h3 h4 => by
      simp only [lookupLoop, h, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp [h2, h3])]; simp [h4, h3],
    fun d path base child cs acc s h h2 => ?_,
    fun d path base child cs infos eggs s s1 e h h2 => by simp [lookupLoop, h, h2],
    fun infos eggs c t => by simp [lookupSearch, preparedInit, preparedBool],
    fun infos eggs q h => ?_⟩
  · obtain ⟨infos, eggs⟩ := acc
    simp only [lookupLoop, h, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (by simpa using h2)]
  · cases q with
    | none => rfl
    | some n => simp [lookupSearch, preparedInit, h]

/-- `PathDistribution.read_text` (`__init__.py:1020-1030`): the joined path's `read_text(encoding=
'utf-8')` (1), its `FileNotFoundError`, `IsADirectoryError`, `KeyError`, `NotADirectoryError` or
`PermissionError` (or a subclass) giving `None` (2), any other exception propagating (3);
`locate_file` (`:1034-1035`): `self._path.parent / path` (4); `PackagePath.locate` (`:386-388`):
`self.dist.locate_file(self)` (5), `read_text`/`read_binary` (`:380-384`) of the located path
(6, 7); `MetadataPathFinder.find_distributions` (`:985-997`): the lookup of `cls._search_paths`,
then `context.name`, then `context.path`, then the call (8); the module functions `distribution`/`metadata`/
`version`/`files`/`requires` (`:1067-1144`) are `from_name` then the attribute (9), its error
propagating (10); `_top_level_declared` (`:1164-1165`): a false text gives `[]` (11), a `str` its
whitespace-separated words (12). -/
def PathDistRules : Prop :=
  (∀ (d : D S O) path fn (s s1 s2 : S) p r, callm d path "joinpath" [fn] [] s = (s1, .ok p) →
    callm d p "read_text" [] [("encoding", .str (u "utf-8"))] s1 = (s2, .ok r) → pdReadText d path fn s = (s2, .ok r)) ∧
  (∀ (d : D S O) path fn (s s1 : S) e, callm d path "joinpath" [fn] [] s = (s1, .error e) →
    ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"].any e.isA = true →
    pdReadText d path fn s = (s1, .ok .none)) ∧
  (∀ (d : D S O) path fn (s s1 : S) e, callm d path "joinpath" [fn] [] s = (s1, .error e) →
    ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"].any e.isA = false →
    e.isA "BaseExceptionGroup" = false → pdReadText d path fn s = (s1, .error e)) ∧
  (∀ (d : D S O) (X : Ext S O) path p (s s1 : S) par, d.getattr path "parent" s = (s1, .ok par) →
    pdLocateFile d X path p s = X.binop "/" par p s1) ∧
  (∀ (d : D S O) self (s s1 : S) dist, d.getattr self "dist" s = (s1, .ok dist) →
    ppLocate d self s = callm d dist "locate_file" [self] [] s1) ∧
  (∀ (d : D S O) self enc (s s1 : S) p, ppLocate d self s = (s1, .ok p) →
    ppReadText d self enc s = callm d p "read_text" [] [("encoding", enc)] s1) ∧
  (∀ (d : D S O) self (s s1 : S) p, ppLocate d self s = (s1, .ok p) → ppReadBinary d self s = callm d p "read_bytes" [] [] s1) ∧
  (∀ (d : D S O) cls ctx (s s0 s1 s2 : S) g n p, d.getattr cls "_search_paths" s = (s0, .ok g) →
    d.getattr ctx "name" s0 = (s1, .ok n) → d.getattr ctx "path" s1 = (s2, .ok p) →
    mpfFind d cls ctx s = (do let f ← d.call g [n, p] []; let it ← d.iter f; pure (⟨it⟩ : PDMap O)) s2) ∧
  (∀ (d : D S O) dc name attr (s s1 : S) dist, fromName d dc name s = (s1, .ok dist) → modAttr d dc name attr s = d.getattr dist attr s1) ∧
  (∀ (d : D S O) dc name attr (s s1 : S) e, fromName d dc name s = (s1, .error e) → modAttr d dc name attr s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) dist (s s1 s2 : S) t, readText d dist "top_level.txt" s = (s1, .ok t) → d.truth t s1 = (s2, .ok false) →
    topLevelDeclared d M dist s = (s2, .ok [])) ∧
  (∀ (d : D S O) (M : MM S O) dist (s s1 s2 : S) t, readText d dist "top_level.txt" s = (s1, .ok (.str t)) →
    d.truth (.str t) s1 = (s2, .ok true) → topLevelDeclared d M dist s = (s2, .ok (splitWs t)))

theorem pathDistRules_proven : PathDistRules (S := S) (O := O) := by
  refine ⟨fun d path fn s s1 s2 p r h h2 => by simp [pdReadText, suppressC, h, h2],
    fun d path fn s s1 e h h2 => by simp [pdReadText, suppressC, suppressExit, h, h2],
    fun d path fn s s1 e h h2 h3 => by simp [pdReadText, suppressC, suppressExit, h, h2, h3],
    fun d X path p s s1 par h => by simp [pdLocateFile, h],
    fun d self s s1 dist h => by simp [ppLocate, h],
    fun d self enc s s1 p h => by simp [ppReadText, h],
    fun d self s s1 p h => by simp [ppReadBinary, h],
    fun d cls ctx s s0 s1 s2 g n p h0 h h2 => by simp [mpfFind, h0, h, h2],
    fun d dc name attr s s1 dist h => by simp [modAttr, h],
    fun d dc name attr s s1 e h => by simp [modAttr, h],
    fun d M dist s s1 s2 t h h2 => by simp [topLevelDeclared, h, h2],
    fun d M dist s s1 s2 t h h2 => by simp [topLevelDeclared, h, h2]⟩

/-- The helper modules:
`pass_none`'s wrapper: `None` gives `None` without calling (1), anything else calls `func` with it
first, the call's outcome (value or exception) as it is (2); `passthrough`'s wrapper: the call
raising propagates (3), else `first` (4);
`unique_everseen` (the generator, `ueNext`/`ueRun`): at the first `next()`, `iter()` raising
finishes the generator and propagates (as `RuntimeError` for `StopIteration`) (5); in the body,
with a key, an item's key raising propagates (6), a seen key skipping the item and reading the next
(7), a new one yielding it with the key added, nothing read after it (8); without a key, a new
item yielded and added (9), the source's end ending the loop (10);
`always_iterable`: `None` empty (11), an instance of `base_type` one item (12), `base_type`
`None` skipping the test (13), `iter(obj)` raising `TypeError` one item (14), another exception
propagating (15), else the iterator (16);
`ExceptionTrap`: `__exit__` with a false type returns it and keeps `exc_info` (17), a true one
returns the subclass test and stores `exc_info` exactly when it holds (18), no arguments is
`IndexError` (19); `type`/`value`/`tb` index `exc_info` (20); `raises`' wrapper: a trapped
exception gives `True` (`passes`: `False`) (21), an untrapped one propagates (22), a normal return
gives `False` (`passes`: `True`) (23);
`FreezableDefaultDict.__missing__`: before `freeze` a `None` factory is `KeyError(key)` (24), else
the factory's value, stored (25), the factory raising propagating (26); after `freeze` the
factory's value, not stored (27), a `None` factory `TypeError` (28). -/
def HelperRules : Prop :=
  (∀ (d : D S O) f args kw (s : S), passNone d f .none args kw s = (s, .ok .none)) ∧
  (∀ (d : D S O) f p args kw (s : S), p ≠ .none → passNone d f p args kw s = d.call f (p :: args) kw s) ∧
  (∀ (d : D S O) f x args kw (s s1 : S) e, d.call f (x :: args) kw s = (s1, .error e) → passthrough d f x args kw s = (s1, .error e)) ∧
  (∀ (d : D S O) f x args kw (s s1 : S) r, d.call f (x :: args) kw s = (s1, .ok r) → passthrough d f x args kw s = (s1, .ok x)) ∧
  (∀ (d : D S O) (M : MM S O) (L : Lens S (UeSt O)) key iterable fuel (s s1 : S) e,
    L.get s = { gen := .ready, frame := none } → d.iter iterable (L.set s { gen := .running, frame := none }) = (s1, .error e) →
    ueNext d M L key iterable fuel s = (L.set s1 { gen := .done, frame := none }, .error (if e.isA "StopIteration" then
      mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 s2 : S) x e, k ≠ .none → d.next it s = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .error e) → ueRun d M k it (n + 1) seen s = (s2, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 s2 s3 : S) x kv, k ≠ .none → d.next it s = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .ok kv) → M.setHas seen kv s2 = (s3, .ok true) →
    ueRun d M k it (n + 1) seen s = ueRun d M k it n seen s3) ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 s2 s3 s4 : S) x kv seen1, k ≠ .none → d.next it s = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .ok kv) → M.setHas seen kv s2 = (s3, .ok false) → M.setAdd seen kv s3 = (s4, .ok seen1) →
    ueRun d M k it (n + 1) seen s = (s4, .ok (some (x, seen1)))) ∧
  (∀ (d : D S O) (M : MM S O) it n seen (s s1 s2 : S) x seen1, ffNext d M seen it (n + 1) s = (s1, .ok (some x)) →
    M.setAdd seen x s1 = (s2, .ok seen1) → ueRun d M .none it (n + 1) seen s = (s2, .ok (some (x, seen1)))) ∧
  (∀ (d : D S O) (M : MM S O) it n seen (s s1 : S), ffNext d M seen it (n + 1) s = (s1, .ok none) →
    ueRun d M .none it (n + 1) seen s = (s1, .ok none)) ∧
  (∀ (d : D S O) isinst bt (s : S), alwaysIterable d isinst .none bt s = (s, .ok .empty)) ∧
  (∀ (d : D S O) isinst obj bt (s s1 : S), obj ≠ .none → bt ≠ .none → isinst obj bt s = (s1, .ok true) →
    alwaysIterable d isinst obj bt s = (s1, .ok (.single obj))) ∧
  (∀ (d : D S O) isinst obj (s s1 : S) it, obj ≠ .none → d.iter obj s = (s1, .ok it) →
    alwaysIterable d isinst obj .none s = (s1, .ok (.of it))) ∧
  (∀ (d : D S O) isinst obj (s s1 : S) e, obj ≠ .none → d.iter obj s = (s1, .error e) → e.isA "TypeError" = true →
    alwaysIterable d isinst obj .none s = (s1, .ok (.single obj))) ∧
  (∀ (d : D S O) isinst obj (s s1 : S) e, obj ≠ .none → d.iter obj s = (s1, .error e) → e.isA "TypeError" = false →
    alwaysIterable d isinst obj .none s = (s1, .error e)) ∧
  (∀ (d : D S O) isinst obj bt (s s1 s2 : S) it, obj ≠ .none → bt ≠ .none → isinst obj bt s = (s1, .ok false) →
    d.iter obj s1 = (s2, .ok it) → alwaysIterable d isinst obj bt s = (s2, .ok (.of it))) ∧
  (∀ (d : D S O) issub excs ty rest cur (s s1 s2 : S), d.truth ty s = (s1, .ok false) → d.truth ty s1 = (s2, .ok false) →
    etExit d issub excs (ty :: rest) cur s = (s2, .ok (ty, cur))) ∧
  (∀ (d : D S O) issub excs ty rest cur (s s1 s2 : S) b, d.truth ty s = (s1, .ok true) → issub ty excs s1 = (s2, .ok b) →
    etExit d issub excs (ty :: rest) cur s = (s2, .ok (.bool b, if b then ty :: rest else cur))) ∧
  (∀ (d : D S O) issub excs cur (s : S), etExit d issub excs [] cur s = (s, .error (mkE "IndexError" "tuple index out of range"))) ∧
  (∀ (info : List (V O)) i (s : S), (∀ v, info[i]? = some v → etField info i s = (s, .ok v)) ∧
    (info[i]? = none → etField info i s = (s, .error (mkE "IndexError" "tuple index out of range")))) ∧
  (∀ (d : D S O) excs neg f args kw (s s1 : S) e, d.call f args kw s = (s1, .error e) → excs.any e.isA = true →
    etRaises d excs neg f args kw s = (s1, .ok (!neg))) ∧
  (∀ (d : D S O) excs neg f args kw (s s1 : S) e, d.call f args kw s = (s1, .error e) → excs.any e.isA = false →
    etRaises d excs neg f args kw s = (s1, .error e)) ∧
  (∀ (d : D S O) excs neg f args kw (s s1 : S) r, d.call f args kw s = (s1, .ok r) →
    etRaises d excs neg f args kw s = (s1, .ok neg)) ∧
  (∀ (d : D S O) dset items key (s : S), fddMissing d dset { items := items, factory := .none } key s =
    (s, .error (mkEA "KeyError" [key]))) ∧
  (∀ (d : D S O) dset items f key (s s1 s2 : S) v items2, f ≠ .none → d.call f [] [] s = (s1, .ok v) →
    dset items key v s1 = (s2, .ok items2) →
    fddMissing d dset { items := items, factory := f } key s = (s2, .ok (v, { items := items2, factory := f }))) ∧
  (∀ (d : D S O) dset (dd : FDD O) key (s s1 : S) e, dd.factory ≠ .none → d.call dd.factory [] [] s = (s1, .error e) →
    fddMissing d dset dd key s = (s1, .error e)) ∧
  (∀ (d : D S O) dset items f key (s s1 : S) v, f ≠ .none → d.call f [] [] s = (s1, .ok v) →
    fddMissing d dset (fddFreeze { items := items, factory := f }) key s =
      (s1, .ok (v, { items := items, factory := f, frozen := true }))) ∧
  (∀ (d : D S O) dset items key (s : S), fddMissing d dset (fddFreeze { items := items, factory := .none }) key s =
    (s, .error (mkE "TypeError" "'NoneType' object is not callable")))

theorem helperRules_proven : HelperRules (S := S) (O := O) := by
  refine ⟨fun d f args kw s => rfl, fun d f p args kw s hp => ?_,
    fun d f x args kw s s1 e h => by simp [passthrough, h],
    fun d f x args kw s s1 r h => by simp [passthrough, h],
    fun d M L key iterable fuel s s1 e hs h => ?_,
    fun d M k it n seen s s1 s2 x e hk h h2 => ?_,
    fun d M k it n seen s s1 s2 s3 x kv hk h h2 h3 => ?_,
    fun d M k it n seen s s1 s2 s3 s4 x kv seen1 hk h h2 h3 h4 => ?_,
    fun d M it n seen s s1 s2 x seen1 h h2 => by simp [ueRun, pyNext, catchC, h, h2],
    fun d M it n seen s s1 h => by simp [ueRun, pyNext, catchC, h],
    fun d isinst bt s => rfl,
    fun d isinst obj bt s s1 ho hb h => ?_,
    fun d isinst obj s s1 it ho h => ?_,
    fun d isinst obj s s1 e ho h he => ?_,
    fun d isinst obj s s1 e ho h he => ?_,
    fun d isinst obj bt s s1 s2 it ho hb h h2 => ?_,
    fun d issub excs ty rest cur s s1 s2 h h2 => by simp [etExit, h, h2],
    fun d issub excs ty rest cur s s1 s2 b h h2 => by simp [etExit, h, h2],
    fun d issub excs cur s => rfl,
    fun info i s => ⟨fun v h => by simp [etField, h], fun h => by simp [etField, h]⟩,
    fun d excs neg f args kw s s1 e h he => by simp [etRaises, h, he],
    fun d excs neg f args kw s s1 e h he => by simp [etRaises, h, he],
    fun d excs neg f args kw s s1 r h => by simp [etRaises, h],
    fun d dset items key s => rfl,
    fun d dset items f key s s1 s2 v items2 hf h h2 => ?_,
    fun d dset dd key s s1 e hf h => ?_,
    fun d dset items f key s s1 v hf h => ?_,
    fun d dset items key s => rfl⟩
  · cases p with
    | none => exact absurd rfl hp
    | _ => rfl
  · simp [ueNext, rdL, wrL, tryRL, hs, h, pep479]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, h2]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, h2, h3]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, h2, h3, h4]
  · cases obj with
    | none => exact absurd rfl ho
    | _ => cases bt with
      | none => exact absurd rfl hb
      | _ => simp [alwaysIterable, h]
  · cases obj with
    | none => exact absurd rfl ho
    | _ => simp [alwaysIterable, catchC, h]
  · cases obj with
    | none => exact absurd rfl ho
    | _ => simp [alwaysIterable, catchC, h, he]
  · cases obj with
    | none => exact absurd rfl ho
    | _ => simp [alwaysIterable, catchC, h, he]
  · cases obj with
    | none => exact absurd rfl ho
    | _ => cases bt with
      | none => exact absurd rfl hb
      | _ => simp [alwaysIterable, catchC, h, h2]
  · cases f with
    | none => exact absurd rfl hf
    | _ => simp [fddMissing, h, h2]
  · obtain ⟨items, fac, fr⟩ := dd
    simp only at hf h
    cases fac with
    | none => exact absurd rfl hf
    | _ => cases fr <;> simp [fddMissing, h]
  · cases f with
    | none => exact absurd rfl hf
    | _ => simp [fddMissing, fddFreeze, h]

/-- `_text.FoldedCase` (`_text.py:67-95`) and `_adapters.Message` (`_adapters.py:90-136`):
the comparisons call `other.lower()` (raising propagates: 1) and compare `self.lower()` with its
result: `<` (2), `==` (3), any other operator through its rich comparison (4); `__hash__` hashes
`self.lower()` (5); `__contains__`: `other.lower()` raising (6), a `str` result tested as a
substring of `self.lower()` (7), an object that is not a `str` (subclass) `TypeError` naming its
type (8; `str` subclasses and the other values: `MetaFix`); `in_`: `str(other)` raising (9), else
`self.lower()` in its `lower()` (10); `index`: the first position of `sub.lower()` in
`self.lower()` (11), `ValueError('substring not found')` when absent (12).
`Message.__getitem__`: the parent lookup raising (13), `None` is `KeyError(item)` (14), a value as
it is (15). `Message.json`: a multiple-use key (case-insensitively) reads `get_all` (16), another
`self[key]` (17); `Keywords` (any case) is split on `\s+` (18); a lookup raising propagates (19);
the stored key is lower-cased with `-` as `_`, appended when new (20). -/
def TextAdapterRules : Prop :=
  (∀ (d : D S O) (M : MM S O) op self other (s s1 : S) e, callm d other "lower" [] [] s = (s1, .error e) →
    fcCmp d M op self other s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) b, callm d other "lower" [] [] s = (s1, .ok b) →
    fcCmp d M "<" self other s = M.lt (.str (lowerS self)) b s1) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) b, callm d other "lower" [] [] s = (s1, .ok b) →
    fcCmp d M "==" self other s = d.eq (.str (lowerS self)) b s1) ∧
  (∀ (d : D S O) (M : MM S O) op self other (s s1 : S) b, op ≠ "<" → op ≠ "==" → callm d other "lower" [] [] s = (s1, .ok b) →
    fcCmp d M op self other s = M.cmp op (.str (lowerS self)) b s1) ∧
  (∀ (M : MM S O) self (s : S), fcHash M self s = M.hash (.str (lowerS self)) s) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) e, callm d other "lower" [] [] s = (s1, .error e) → fcContains d M self other s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) t, callm d other "lower" [] [] s = (s1, .ok (.str t)) →
    fcContains d M self other s = (s1, .ok (strIn t (lowerS self)))) ∧
  (∀ (d : D S O) (M : MM S O) self other (s s1 : S) o, M.strSub o = none → callm d other "lower" [] [] s = (s1, .ok (.obj o)) →
    fcContains d M self other s = (s1, .error (mkE "TypeError" ("'in <string>' requires string as left operand, not " ++ M.tpName o)))) ∧
  (∀ (X : Ext S O) self other (s s1 : S) e, X.strOf other s = (s1, .error e) → fcIn X self other s = (s1, .error e)) ∧
  (∀ (X : Ext S O) self other (s s1 : S) t, X.strOf other s = (s1, .ok t) → fcIn X self other s = (s1, .ok (strIn (lowerS self) (lowerS t)))) ∧
  (∀ (d : D S O) (M : MM S O) self sub (s s1 : S) t i, callm d sub "lower" [] [] s = (s1, .ok (.str t)) →
    (List.range ((lowerS self).length + 1)).find? (fun i => t.isPrefixOf ((lowerS self).drop i)) = some i →
    fcIndex d M self sub s = (s1, .ok i)) ∧
  (∀ (d : D S O) (M : MM S O) self sub (s s1 : S) t, callm d sub "lower" [] [] s = (s1, .ok (.str t)) →
    (List.range ((lowerS self).length + 1)).find? (fun i => t.isPrefixOf ((lowerS self).drop i)) = none →
    fcIndex d M self sub s = (s1, .error (mkE "ValueError" "substring not found"))) ∧
  (∀ (get : V O → R S O (V O)) item (s s1 : S) e, get item s = (s1, .error e) → msgGetitem get item s = (s1, .error e)) ∧
  (∀ (get : V O → R S O (V O)) item (s s1 : S), get item s = (s1, .ok .none) → msgGetitem get item s = (s1, .error (mkEA "KeyError" [item]))) ∧
  (∀ (get : V O → R S O (V O)) item (s s1 : S) r, r ≠ .none → get item s = (s1, .ok r) → msgGetitem get item s = (s1, .ok r)) ∧
  (∀ (M : MM S O) (getAll get : V O → R S O (V O)) k ks acc (s s1 : S) v, multipleUseLower.contains (lowerS k) = true →
    lowerS k ≠ u "keywords" → getAll (.str k) s = (s1, .ok v) →
    msgJson M getAll get (k :: ks) acc s = msgJson M getAll get ks (dictPut acc (replaceCh 45 95 (lowerS k)) v) s1) ∧
  (∀ (M : MM S O) (getAll get : V O → R S O (V O)) k ks acc (s s1 : S) v, multipleUseLower.contains (lowerS k) = false →
    lowerS k ≠ u "keywords" → msgGetitem get (.str k) s = (s1, .ok v) →
    msgJson M getAll get (k :: ks) acc s = msgJson M getAll get ks (dictPut acc (replaceCh 45 95 (lowerS k)) v) s1) ∧
  (∀ (M : MM S O) (getAll get : V O → R S O (V O)) k ks acc (s s1 s2 : S) t l, multipleUseLower.contains (lowerS k) = false →
    lowerS k = u "keywords" → msgGetitem get (.str k) s = (s1, .ok (.str t)) → M.mkList ((splitSpaceRe t).map .str) s1 = (s2, .ok l) →
    msgJson M getAll get (k :: ks) acc s = msgJson M getAll get ks (dictPut acc (replaceCh 45 95 (lowerS k)) l) s2) ∧
  (∀ (M : MM S O) (getAll get : V O → R S O (V O)) k ks acc (s s1 : S) e, multipleUseLower.contains (lowerS k) = false →
    msgGetitem get (.str k) s = (s1, .error e) → msgJson M getAll get (k :: ks) acc s = (s1, .error e)) ∧
  (∀ (acc : List (UStr × V O)) k v, (∀ p ∈ acc, p.1 ≠ k) → dictPut acc k v = acc ++ [(k, v)])

theorem textAdapterRules_proven : TextAdapterRules (S := S) (O := O) := by
  refine ⟨fun d M op self other s s1 e h => by simp [fcCmp, otherLower, h],
    fun d M self other s s1 b h => by simp [fcCmp, otherLower, h],
    fun d M self other s s1 b h => by simp [fcCmp, otherLower, h],
    fun d M op self other s s1 b h1 h2 h => ?_,
    fun M self s => rfl,
    fun d M self other s s1 e h => by simp [fcContains, otherLower, h],
    fun d M self other s s1 t h => by simp [fcContains, otherLower, h, strContainsV],
    fun d M self other s s1 o ho h => by simp [fcContains, otherLower, h, strContainsV, ho],
    fun X self other s s1 e h => by simp [fcIn, h],
    fun X self other s s1 t h => by simp [fcIn, h],
    fun d M self sub s s1 t i h h2 => by simp [fcIndex, otherLower, h, strIndexV, strFind, h2],
    fun d M self sub s s1 t h h2 => by simp [fcIndex, otherLower, h, strIndexV, strFind, h2],
    fun get item s s1 e h => by simp [msgGetitem, h],
    fun get item s s1 h => by simp [msgGetitem, h],
    fun get item s s1 r hr h => ?_,
    fun M getAll get k ks acc s s1 v h1 h2 h3 => by
      have h1' : lowerS k ∈ multipleUseLower := by simpa using h1
      simp [msgJson, h1', h2, h3],
    fun M getAll get k ks acc s s1 v h1 h2 h3 => by
      have h1' : lowerS k ∉ multipleUseLower := by simpa using h1
      simp [msgJson, h1', h2, h3],
    fun M getAll get k ks acc s s1 s2 t l h1 h2 h3 h4 => by
      have h1' : lowerS k ∉ multipleUseLower := by simpa using h1
      rw [h2] at h1'
      simp [msgJson, reText, h1', h2, h3, h4],
    fun M getAll get k ks acc s s1 e h1 h3 => by
      have h1' : lowerS k ∉ multipleUseLower := by simpa using h1
      simp [msgJson, h1', h3],
    fun acc k v h => ?_⟩
  · simp only [fcCmp, otherLower, RE.bind_apply, h]
    try (split <;> simp_all)
  · simp only [msgGetitem, RE.bind_apply, h]
    cases r with
    | none => exact absurd rfl hr
    | _ => rfl
  · have : acc.any (·.1 == k) = false := by
      simp only [List.any_eq_false, beq_iff_eq]; intro p hp; exact h p hp
    simp [dictPut, this]

end PyLean.ImportSys.Meta
