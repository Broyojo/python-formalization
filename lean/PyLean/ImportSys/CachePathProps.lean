import PyLean.ImportSys.CachePath

/-!
Properties of the PEP 3147 cache-path functions (`ImportSys/CachePath.lean`, POSIX).
-/

namespace PyLean.ImportSys.CachePath

open PyLean.ImportSys

@[simp] theorem throw_eq {α : Type} (e : Exc) : (throw e : PyE α) = .error e := rfl
@[simp] theorem pure_eq {α : Type} (a : α) : (pure a : PyE α) = .ok a := rfl
@[simp] theorem bind_ok {α β : Type} (a : α) (f : α → PyE β) :
    (Except.ok a >>= f : PyE β) = f a := rfl
@[simp] theorem bind_error {α β : Type} (e : Exc) (f : α → PyE β) :
    (Except.error e >>= f : PyE β) = .error e := rfl

/-! ### `cache_from_source`: failure order and result -/

/-- `cache_from_source(path, optimization=opt)`, `Lib/importlib/_bootstrap_external.py:239-296`
(POSIX), for every interpreter state `E`, path and optimization: a `bytes` path fails in
`_path_split` and a non-path in `os.fspath`, before `cache_tag` is read; then
`NotImplementedError` when `cache_tag` is `None`; then `str(optimization)`'s exception; then
`ValueError('O is not alphanumeric')` for a non-empty `O = str(optimization)` (default: `''` at
`-O0`, else `str(sys.flags.optimize)`) that is not `str.isalnum()`. Otherwise, with
`head, tail = _path_split(path)` and `base, sep, rest = tail.rpartition('.')`, the file name is
`(base or rest) + sep + tag [+ '.opt-' + O] + '.pyc'`, and the result is
`_path_join(head, '__pycache__', name)`, or with `sys.pycache_prefix` set
`_path_join(prefix, abspath(head) without a drive, lstripped of '/', name)`, where an
`os.getcwd()` failure propagates. -/
def CacheFromSourceRules : Prop :=
  ∀ (E : Env) (opt : OptArg),
    cacheFromSource E .bytes opt =
      .error (.typeError "argument should be integer or bytes-like object, not 'str'") ∧
    (∀ tp, cacheFromSource E (.other tp) opt =
      .error (.typeError s!"expected str, bytes or os.PathLike object, not {NameCut.cut200 (NameCut.short tp)}")) ∧
    ∀ p : UStr,
      (E.tag = none → cacheFromSource E (.str p) opt = .error Exc.notImpl) ∧
      ∀ t, E.tag = some t →
        let H := (pathSplit p).1
        let r := rpartitionDot (pathSplit p).2
        let stem := (if r.1 ≠ [] then r.1 else r.2.2) ++ r.2.1 ++ t
        (∀ e, opt = .obj (.error e) → cacheFromSource E (.str p) opt = .error e) ∧
        ∀ o, (opt = .obj (.ok o) ∨
              (opt = .none ∧ o = if E.optimize = 0 then [] else natStr E.optimize)) →
          (o ≠ [] → isAlnum o = false → cacheFromSource E (.str p) opt =
            .error (valueErr (reprU o ++ u " is not alphanumeric"))) ∧
          ((o = [] ∨ isAlnum o = true) →
            let fname := stem ++ (if o = [] then [] else [DOT] ++ u "opt-" ++ o) ++ u ".pyc"
            (E.pfx = none →
              cacheFromSource E (.str p) opt = .ok (pathJoin [H, u "__pycache__", fname])) ∧
            (∀ pfx, E.pfx = some pfx → cacheFromSource E (.str p) opt =
              (fun h => pathJoin [pfx, lstripSep (driveStrip h), fname]) <$> pathAbspath E H))

theorem cacheFromSourceRules_proven : CacheFromSourceRules := by
  intro E opt
  refine ⟨rfl, fun tp => rfl, fun p => ⟨fun ht => ?_, fun t ht => ?_⟩⟩
  · simp [cacheFromSource, fspathSplit, ht]
  · refine ⟨fun e he => ?_, fun o ho => ?_⟩
    · subst he; simp [cacheFromSource, fspathSplit, ht, optStr]
    · have key : optStr E opt = .ok o := by
        rcases ho with rfl | ⟨rfl, rfl⟩ <;> rfl
      refine ⟨fun hne hal => ?_, fun hok => ⟨fun hp => ?_, fun pfx hp => ?_⟩⟩
      · simp only [cacheFromSource, fspathSplit, ht, key, bind_ok, pure_eq]
        simp [hne, hal]
      · simp only [cacheFromSource, fspathSplit, ht, key, bind_ok, pure_eq]
        by_cases hne : o = []
        · simp [hne, hp]
        · have h1 : isAlnum o = true := hok.resolve_left hne
          simp [hne, h1, hp, List.append_assoc]
      · simp only [cacheFromSource, fspathSplit, ht, key, bind_ok, pure_eq]
        by_cases hne : o = []
        · simp [hne, hp]
          cases pathAbspath E _ <;> rfl
        · have h1 : isAlnum o = true := hok.resolve_left hne
          simp [hne, h1, hp, List.append_assoc]
          cases pathAbspath E _ <;> rfl


/-! ### `source_from_cache`: validation order and messages -/

/-- `source_from_cache(path)`, `Lib/importlib/_bootstrap_external.py:299-336` (POSIX), for every
interpreter state and path: `NotImplementedError` when `cache_tag` is `None`, before the path is
looked at; a `bytes` path or non-path fails next. With `head, name = _path_split(path)`: a `head`
under `sys.pycache_prefix` (`rstrip('/')` plus `/`) gives the directory `head` minus that prefix;
otherwise `head` must end in a `__pycache__` component, else
`ValueError('__pycache__ not bottom-level directory in PATH')`, and the directory is its parent.
Then the name is checked: a dot count other than 2 or 3 raises `ValueError('expected only 2 or 3
dots in NAME')`; with 3 dots the part between the last two must start with `opt-` and the rest
of it be `str.isalnum()`, in that order, each with its own `ValueError`; the result is
`_path_join(directory, name.partition('.')[0] + '.py')`. -/
def SourceFromCacheRules : Prop :=
  ∀ (E : Env),
    (E.tag = none → ∀ path, sourceFromCache E path = .error Exc.notImpl) ∧
    (∀ t, E.tag = some t →
      sourceFromCache E .bytes =
        .error (.typeError "argument should be integer or bytes-like object, not 'str'") ∧
      (∀ tp, sourceFromCache E (.other tp) =
        .error (.typeError s!"expected str, bytes or os.PathLike object, not {NameCut.cut200 (NameCut.short tp)}")) ∧
      ∀ p : UStr,
        let H := (pathSplit p).1
        let F := (pathSplit p).2
        (∀ pfx, E.pfx = some pfx → (rstripSep pfx ++ [SEP]).isPrefixOf H = true →
          sourceFromCache E (.str p) = sfcFinish (H.drop (rstripSep pfx).length) F) ∧
        ((E.pfx = none ∨ ∃ pfx, E.pfx = some pfx ∧ (rstripSep pfx ++ [SEP]).isPrefixOf H = false) →
          ((pathSplit H).2 ≠ u "__pycache__" → sourceFromCache E (.str p) =
              .error (valueErr (u "__pycache__ not bottom-level directory in " ++ reprU p))) ∧
          ((pathSplit H).2 = u "__pycache__" →
            sourceFromCache E (.str p) = sfcFinish (pathSplit H).1 F))) ∧
    ∀ D F : UStr,
      (countDot F ≠ 2 → countDot F ≠ 3 → sfcFinish D F =
        .error (valueErr (u "expected only 2 or 3 dots in " ++ reprU F))) ∧
      (countDot F = 2 → sfcFinish D F = .ok (pathJoin [D, partition0 F ++ u ".py"])) ∧
      (countDot F = 3 → (u "opt-").isPrefixOf (rsplit2Mid F) = false → sfcFinish D F =
        .error (valueErr (u "optimization portion of filename does not start with 'opt-'"))) ∧
      (countDot F = 3 → (u "opt-").isPrefixOf (rsplit2Mid F) = true →
        isAlnum ((rsplit2Mid F).drop 4) = false → sfcFinish D F =
        .error (valueErr (u "optimization level " ++ reprU (rsplit2Mid F) ++
          u " is not an alphanumeric value"))) ∧
      (countDot F = 3 → (u "opt-").isPrefixOf (rsplit2Mid F) = true →
        isAlnum ((rsplit2Mid F).drop 4) = true →
        sfcFinish D F = .ok (pathJoin [D, partition0 F ++ u ".py"]))

theorem sourceFromCacheRules_proven : SourceFromCacheRules := by
  intro E
  refine ⟨fun ht path => ?_, fun t ht => ⟨?_, fun tp => ?_, fun p => ⟨fun pfx hp hpre => ?_,
    fun hnf => ⟨fun hpc => ?_, fun hpc => ?_⟩⟩⟩, fun D F => ⟨fun h2 h3 => ?_, fun h2 => ?_,
    fun h3 hp => ?_, fun h3 hp ha => ?_, fun h3 hp ha => ?_⟩⟩
  · simp [sourceFromCache, ht]
  · simp [sourceFromCache, ht, fspathSplit]
  · simp [sourceFromCache, ht, fspathSplit]
  · have hpre' := List.isPrefixOf_iff_prefix.mp hpre
    simp [sourceFromCache, ht, fspathSplit, hp, hpre']
  · rcases hnf with hn | ⟨pfx, hp, hpre⟩
    · simp [sourceFromCache, ht, fspathSplit, hn, hpc]
    · have hpre' : ¬ (rstripSep pfx ++ [SEP] <+: (pathSplit p).1) := by
        rw [← List.isPrefixOf_iff_prefix]; simp [hpre]
      simp [sourceFromCache, ht, fspathSplit, hp, hpre', hpc]
  · rcases hnf with hn | ⟨pfx, hp, hpre⟩
    · simp [sourceFromCache, ht, fspathSplit, hn, hpc]
    · have hpre' : ¬ (rstripSep pfx ++ [SEP] <+: (pathSplit p).1) := by
        rw [← List.isPrefixOf_iff_prefix]; simp [hpre]
      simp [sourceFromCache, ht, fspathSplit, hp, hpre', hpc]
  · simp [sfcFinish, h2, h3]
  · simp [sfcFinish, h2]
  · simp [sfcFinish, h3, hp]
  · simp [sfcFinish, h3, hp, ha]
  · simp [sfcFinish, h3, hp, ha]

/-- The default interpreter state used by the counterexamples: tag `cpython-315`, `-O0`, no
`sys.pycache_prefix`, cwd `/`. -/
def E0 : Env := ⟨some (u "cpython-315"), 0, none, .ok (u "/")⟩

/-! ### `_get_sourcefile`, `_get_cached` and `ModuleSpec.cached` -/

/-- `_get_sourcefile(bytecode_path)`, `Lib/importlib/_bootstrap_external.py:339-355`, for every
interpreter state, `_path_isfile` oracle and `str` path: `''` gives `None`; a path with no `.`
before its last part, or whose lowered extension's `[-3:-1]` is not `py`, is returned unchanged;
otherwise the source path is `source_from_cache(path)`, or `path[:-1]` when that raises
`NotImplementedError` or `ValueError` (any other exception propagates), and it is returned if
`_path_isfile` says so (its exception propagates), else the bytecode path. -/
def GetSourcefileRules : Prop :=
  ∀ (E : Env) (isFile : UStr → PyE Bool) (bp : UStr),
    (bp = [] → getSourcefile E isFile bp = .ok none) ∧
    (bp ≠ [] → ∀ low, lower (rpartitionDot bp).2.2 = .ok low →
      ((rpartitionDot bp).1 = [] ∨ sliceM3M1 low ≠ u "py" →
        getSourcefile E isFile bp = .ok (some bp)) ∧
      ((rpartitionDot bp).1 ≠ [] → sliceM3M1 low = u "py" →
        (∀ sp, (sourceFromCache E (.str bp) = .ok sp ∨
            (∃ e, sourceFromCache E (.str bp) = .error e ∧
              (e.cls = "NotImplementedError" ∨ e.cls = "ValueError") ∧ sp = bp.dropLast)) →
          getSourcefile E isFile bp = (fun f => some (if f then sp else bp)) <$> isFile sp) ∧
        (∀ e, sourceFromCache E (.str bp) = .error e → e.cls ≠ "NotImplementedError" →
          e.cls ≠ "ValueError" → getSourcefile E isFile bp = .error e)))

theorem getSourcefileRules_proven : GetSourcefileRules := by
  intro E isFile bp
  refine ⟨fun h => by subst h; rfl, fun hne low hl => ⟨fun hc => ?_, fun hr hpy => ⟨?_, ?_⟩⟩⟩
  · have hl0 : bp.length ≠ 0 := by simpa using hne
    rcases hc with hc | hc
    · simp [getSourcefile, hl0, hl, hc]
    · simp [getSourcefile, hl0, hl, hc]
  · have hl0 : bp.length ≠ 0 := by simpa using hne
    intro sp hsp
    rcases hsp with hs | ⟨e, hs, hc, rfl⟩
    · simp [getSourcefile, hl0, hl, hr, hpy, hs]
      cases isFile sp <;> rfl
    · rcases hc with hc | hc
      · simp [getSourcefile, hl0, hl, hr, hpy, hs, hc]
        cases isFile bp.dropLast <;> rfl
      · simp [getSourcefile, hl0, hl, hr, hpy, hs, hc]
        cases isFile bp.dropLast <;> rfl
  · have hl0 : bp.length ≠ 0 := by simpa using hne
    intro e hs h1 h2
    simp [getSourcefile, hl0, hl, hr, hpy, hs, h1, h2]

/-- `_get_cached(filename)`, `:358-367`, and the `ModuleSpec.cached` getter,
`Lib/importlib/_bootstrap.py:616-623` (POSIX, after `_setup`): a name ending in `.py` gives
`cache_from_source(filename)` with its `NotImplementedError` mapped to `None` and any other
exception propagating; one ending in `.pyc` is returned; anything else gives `None`. The getter
returns a set `_cached` (any object but `None`) unchanged; otherwise, with `_set_fileattr` and an
origin that is not `None`, it computes, stores and returns `_get_cached(origin)`, which for a
non-`str` origin calls `origin.endswith(('.py',))` and then `origin.endswith(('.pyc',))` on the
object (either may raise: no such method, `bytes`, a user method), runs `cache_from_source(origin)`
for a source suffix and returns the origin object itself for a bytecode one; without
`_set_fileattr` or an origin it returns `None` without storing. -/
def GetCachedRules : Prop :=
  ∀ (E : Env) (f : UStr),
    (endsWith f (u ".py") = true →
      (∀ v, cacheFromSource E (.str f) .none = .ok v → getCached E f = .ok (some v)) ∧
      (E.tag = none → getCached E f = .ok none) ∧
      (∀ e, cacheFromSource E (.str f) .none = .error e → e.cls ≠ "NotImplementedError" →
        getCached E f = .error e)) ∧
    (endsWith f (u ".py") = false → endsWith f (u ".pyc") = true → getCached E f = .ok (some f)) ∧
    (endsWith f (u ".py") = false → endsWith f (u ".pyc") = false → getCached E f = .ok none) ∧
    (∀ c origin fa, c ≠ .none → specCachedGet E c origin fa = .ok (c, c)) ∧
    (specCachedGet E .none (.str f) true =
      (fun v => (CV.ofOpt v, CV.ofOpt v)) <$> getCached E f) ∧
    (specCachedGet E .none (.str f) false = .ok (.none, .none)) ∧
    (∀ fa, specCachedGet E .none .none fa = .ok (.none, .none)) ∧
    (∀ p ends, specCachedGet E .none (.other p ends) false = .ok (.none, .none)) ∧
    ∀ p ends,
      (∀ e, ends [".py"] = .error e → specCachedGet E .none (.other p ends) true = .error e) ∧
      (ends [".py"] = .ok true →
        (∀ v, cacheFromSource E p .none = .ok v →
          specCachedGet E .none (.other p ends) true = .ok (.str v, .str v)) ∧
        (∀ e, cacheFromSource E p .none = .error e → e.cls = "NotImplementedError" →
          specCachedGet E .none (.other p ends) true = .ok (.none, .none)) ∧
        (∀ e, cacheFromSource E p .none = .error e → e.cls ≠ "NotImplementedError" →
          specCachedGet E .none (.other p ends) true = .error e)) ∧
      (ends [".py"] = .ok false →
        (∀ e, ends [".pyc"] = .error e → specCachedGet E .none (.other p ends) true = .error e) ∧
        (ends [".pyc"] = .ok true →
          specCachedGet E .none (.other p ends) true = .ok (.origin, .origin)) ∧
        (ends [".pyc"] = .ok false →
          specCachedGet E .none (.other p ends) true = .ok (.none, .none)))

theorem getCachedRules_proven : GetCachedRules := by
  intro E f
  refine ⟨fun hpy => ⟨fun v hv => ?_, fun ht => ?_, fun e he hn => ?_⟩, fun h1 h2 => ?_,
    fun h1 h2 => ?_, fun c _ _ hc => ?_, ?_, rfl, fun _ => rfl, fun _ _ => rfl, fun p ends => ?_⟩
  · simp [getCached, hpy, hv]
  · have : cacheFromSource E (.str f) .none = .error Exc.notImpl :=
      (cacheFromSourceRules_proven E .none).2.2 f |>.1 ht
    simp [getCached, hpy, this, Exc.notImpl]
  · simp [getCached, hpy, he, hn]
  · simp [getCached, h1, h2]
  · simp [getCached, h1, h2]
  · cases c <;> first | exact absurd rfl hc | rfl
  · simp only [specCachedGet, if_true]
    cases getCached E f <;> rfl
  · refine ⟨fun e he => ?_, fun ht => ⟨fun v hv => ?_, fun e he hn => ?_, fun e he hn => ?_⟩,
      fun hf => ⟨fun e he => ?_, fun ht => ?_, fun ht => ?_⟩⟩
    all_goals simp_all [specCachedGet, getCachedObj, bind, Except.bind, pure, Except.pure]

/-! ### The round trip `source_from_cache(cache_from_source(p)) == p` -/

/-- Round trip, as PEP 3147 and the `source_from_cache` docstring describe it ("given the path to
a .pyc file, return the path to its .py file"): with the default `sys.implementation` tag, no
`sys.pycache_prefix`, `-O0`, and a source path `D/S.py` whose stem `S` is a non-empty
dot-free name, mapping it to its cache path and back gives the path again. -/
def CacheRoundtrip : Prop :=
  ∀ (E : Env) (D S : UStr), E.tag = some (u "cpython-315") → E.pfx = none → E.optimize = 0 →
    S ≠ [] → DOT ∉ S → SEP ∉ S →
    (cacheFromSource E (.str (D ++ [SEP] ++ S ++ u ".py")) .none >>= fun c =>
      sourceFromCache E (.str c)) = .ok (D ++ [SEP] ++ S ++ u ".py")

/-- Refuted: for `/b.py` (`D = ''`), `cache_from_source` returns `'__pycache__/b.cpython-315.pyc'`
(`_path_split('/b.py')` gives head `''`, and `_path_join('', ...)` drops the root), and
`source_from_cache` of that is `'b.py'`, a relative path. -/
theorem cacheRoundtrip_refuted : ¬CacheRoundtrip := by
  intro h
  have := h E0
    [] (u "b") rfl rfl rfl (by decide) (by decide) (by decide)
  have hv : (cacheFromSource E0 (.str ([] ++ [SEP] ++ u "b" ++ u ".py")) .none >>= fun c =>
      sourceFromCache E0 (.str c)) = .ok (u "b.py") := rfl
  rw [hv] at this
  have h2 : u "b.py" = [] ++ [SEP] ++ u "b" ++ u ".py" := Except.ok.inj this
  exact absurd h2 (by decide)

/-- Round trip for a dotted stem, which `cache_from_source` accepts since bpo-22966: `S` may
contain `.` (as `a.b.py` does). -/
def CacheRoundtripDotted : Prop :=
  ∀ (E : Env) (D S : UStr), E.tag = some (u "cpython-315") → E.pfx = none → E.optimize = 0 →
    D ≠ [] → S ≠ [] → SEP ∉ S →
    (cacheFromSource E (.str (D ++ [SEP] ++ S ++ u ".py")) .none >>= fun c =>
      sourceFromCache E (.str c)) = .ok (D ++ [SEP] ++ S ++ u ".py")

/-- Refuted: `cache_from_source('d/a.b.py')` is `'d/__pycache__/a.b.cpython-315.pyc'`, which has
three dots, so `source_from_cache` reads `cpython-315` as an optimization tag and raises
`ValueError("optimization portion of filename does not start with 'opt-'")`. -/
theorem cacheRoundtripDotted_refuted : ¬CacheRoundtripDotted := by
  intro h
  have := h E0
    (u "d") (u "a.b") rfl rfl rfl (by decide) (by decide) (by decide)
  have hv : (cacheFromSource E0 (.str (u "d" ++ [SEP] ++ u "a.b" ++ u ".py")) .none >>= fun c =>
      sourceFromCache E0 (.str c)) =
      .error (valueErr (u "optimization portion of filename does not start with 'opt-'")) := rfl
  rw [hv] at this
  cases this

/-- **`os.fspath` of a user `PathLike`** in `cache_from_source` and `source_from_cache`
(`Lib/importlib/_bootstrap_external.py:253-254, :308-310`; `PyOS_FSPath`,
`Modules/posixmodule.c:17371-17406`). `cache_from_source` calls `fspath` before anything else, so
`__fspath__`'s exception propagates, a non-str/bytes result is
`TypeError('expected P.__fspath__() to return str or bytes, not T')`, and a `str` or `bytes` result
behaves exactly as that `str` or `bytes` passed directly. `source_from_cache` first raises
`NotImplementedError` when `cache_tag` is `None` (before calling `__fspath__`), and otherwise does
the same. -/
def FspathPathlike : Prop :=
  ∀ (E : Env) (opt : OptArg) (tp : String) (r : PyE FsRet),
    let viaPath : (PathArg → PyE UStr) → PyE UStr := fun f => match r with
      | .error e => .error e
      | .ok (.str s) => f (.str s)
      | .ok .bytes => f .bytes
      | .ok (.other rtp) =>
        .error (.typeError s!"expected {NameCut.cut200 (NameCut.short tp)}.__fspath__() to return str or bytes, not {NameCut.cut200 (NameCut.short rtp)}")
    cacheFromSource E (.pathlike tp r) opt = viaPath (fun p => cacheFromSource E p opt) ∧
    (E.tag = none → sourceFromCache E (.pathlike tp r) = .error Exc.notImpl) ∧
    (E.tag ≠ none → sourceFromCache E (.pathlike tp r) = viaPath (sourceFromCache E))

theorem fspathPathlike_proven : FspathPathlike := by
  intro E opt tp r
  refine ⟨?_, fun ht => by simp [sourceFromCache, ht], fun ht => ?_⟩
  · rcases r with e | (s | _ | rtp) <;> rfl
  · obtain ⟨t, ht'⟩ := Option.ne_none_iff_exists'.mp ht
    rcases r with e | (s | _ | rtp) <;> simp [sourceFromCache, ht', fspathSplit, bind, Except.bind]

end PyLean.ImportSys.CachePath
