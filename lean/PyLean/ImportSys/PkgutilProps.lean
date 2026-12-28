import PyLean.ImportSys.RunpyPath

/-!
`Lib/pkgutil.py` (CPython 3.15.2), clause by clause, for every callback, consumer and state:
`get_importer`, `iter_importers`, `iter_modules`, `iter_importer_modules`,
`_iter_file_finder_modules`, `iter_zipimport_modules`, `walk_packages`, `extend_path`,
`get_data` (`read_code` is in `RunpyPath.lean`). A generator is run with its consumer `k`
(`ImportSys/Pkgutil.lean`), which may raise and change the whole state at each `yield`; every
clause holds for every `k`. The comment above each statement lists the branches of the body and
the clause fixing each.
-/

namespace PyLean.ImportSys.Run

variable {U σ : Type}

/-- The `for x in src` loop (`forSrc`) the functions share, for every source and body: fuel out
is not Python behaviour (clause 1); `next()` raising propagates (2); exhaustion returns the
carried value (3); otherwise the body runs on the value, its exception propagating, and the loop
goes on from the next index in the body's state (4). A list source re-reads the list at each
step (`srcItem`), as a `list_iterator` does. -/
def ForSrcRules : Prop :=
  ∀ (U σ : Type) (O : Ops U) (src : Src) (body : σ → Obj → RM U σ) (f n : Nat) (acc : σ) (s : St U),
    forSrc O src body 0 n acc s = (s, .error fuelE) ∧
    (∀ s1 e, srcItem O src n s = (s1, .error e) → forSrc O src body (f + 1) n acc s = (s1, .error e)) ∧
    (∀ s1, srcItem O src n s = (s1, .ok none) → forSrc O src body (f + 1) n acc s = (s1, .ok acc)) ∧
    (∀ s1 v, srcItem O src n s = (s1, .ok (some v)) →
      forSrc O src body (f + 1) n acc s = match body acc v s1 with
        | (s2, .ok a) => forSrc O src body f (n + 1) a s2
        | (s2, .error e) => (s2, .error e))

theorem forSrcRules_proven : ForSrcRules := by
  intro U σ O src body f n acc s
  refine ⟨rfl, fun s1 e h => ?_, fun s1 h => ?_, fun s1 v h => ?_⟩
  · simp [forSrc, h]
  · simp [forSrc, h]
  · simp only [forSrc, bind_run, h]
    rcases body acc v s1 with ⟨s2, _ | _⟩ <;> rfl

/-- `get_importer(path_item)`, `Lib/pkgutil.py:213-235`. Branches: `os.fsdecode` raising
propagates (1); a key of `sys.path_importer_cache` returns its value, even `None`, nothing
called (2); otherwise the `for path_hook in sys.path_hooks` loop (3), which re-reads the live
list: past its end `None` (4, the `else`); a hook returning `imp` stores it with `setdefault`
(a value the hook itself stored stays) and `imp` is returned (5); a hook's `ImportError` goes on
to the next hook (6); another exception propagates (7). -/
def GetImporterRules : Prop :=
  ∀ (U : Type) (O : Ops U) (fuel : Nat) (item : Obj) (s : St U),
    (∀ s1 e, O.fsdecode item s = (s1, .error e) → getImporter O fuel item s = (s1, .error e)) ∧
    (∀ s1 p imp, O.fsdecode item s = (s1, .ok p) → lk p s1.pic = some imp →
      getImporter O fuel item s = (s1, .ok imp)) ∧
    (∀ s1 p, O.fsdecode item s = (s1, .ok p) → lk p s1.pic = none →
      getImporter O fuel item s = hookLoop O p fuel 0 s1) ∧
    (∀ p f n, s.hooks[n]? = none → hookLoop O p (f + 1) n s = (s, .ok .none)) ∧
    (∀ p f n h s1 imp, s.hooks[n]? = some h → O.call h [.str p] s = (s1, .ok imp) →
      hookLoop O p (f + 1) n s =
        ({ s1 with pic := if (lk p s1.pic).isSome then s1.pic else setK p imp s1.pic }, .ok imp)) ∧
    (∀ p f n h s1 e, s.hooks[n]? = some h → O.call h [.str p] s = (s1, .error e) →
      e.isA "ImportError" = true → hookLoop O p (f + 1) n s = hookLoop O p f (n + 1) s1) ∧
    (∀ p f n h s1 e, s.hooks[n]? = some h → O.call h [.str p] s = (s1, .error e) →
      e.isA "ImportError" = false → hookLoop O p (f + 1) n s = (s1, .error e))

theorem getImporterRules_proven : GetImporterRules := by
  intro U O fuel item s
  refine ⟨fun s1 e h => ?_, fun s1 p imp h hp => ?_, fun s1 p h hp => ?_, fun p f n hn => ?_,
    fun p f n h s1 imp hh hc => ?_, fun p f n h s1 e hh hc he => ?_, fun p f n h s1 e hh hc he => ?_⟩
  · simp [getImporter, h]
  · simp [getImporter, h, picGet, hp]
  · simp [getImporter, h, picGet, hp]
  · simp [hookLoop, hn]
  · simp [hookLoop, hh, hc]
  · simp [hookLoop, hh, hc, he]
  · simp [hookLoop, hh, hc, he]

/-- `iter_importers(fullname)`, `Lib/pkgutil.py:238-264`, with consumer `k`. Branches: a name
starting with `.` raises `ImportError("Relative module name {fullname!r} not supported")`
before anything runs (1); a dotted name imports `fullname.rpartition('.')[0]` with
`importlib.import_module` (its exception propagating, 2), reads `__path__` with a `None` default
(an exception other than `AttributeError` propagating, 3), returns at once for `None` (4), and
otherwise yields `get_importer(item)` for each item of it (5); an undotted name yields every
`sys.meta_path` entry as is and then `get_importer(item)` for each `sys.path` item, both lists
read live (6). -/
def IterImportersRules : Prop :=
  ∀ (U σ : Type) (O : Ops U) (fuel : Nat) (fn : String) (k : σ → Obj → RM U σ) (acc : σ) (s : St U),
    (startsWith fn "." = true → iterImporters O fuel fn k acc s =
      (s, .error (mkE "ImportError" s!"Relative module name {pyRepr fn} not supported"))) ∧
    (startsWith fn "." = false → containsC fn '.' = true →
      (∀ s1 e, O.importModule (rpartition0 fn) s = (s1, .error e) → iterImporters O fuel fn k acc s = (s1, .error e)) ∧
      (∀ s1 pkg, O.importModule (rpartition0 fn) s = (s1, .ok pkg) →
        (∀ s2 e, getattrD O pkg "__path__" .none s1 = (s2, .error e) → iterImporters O fuel fn k acc s = (s2, .error e)) ∧
        (∀ s2, getattrD O pkg "__path__" .none s1 = (s2, .ok .none) → iterImporters O fuel fn k acc s = (s2, .ok acc)) ∧
        (∀ s2 p, getattrD O pkg "__path__" .none s1 = (s2, .ok p) → p ≠ .none →
          iterImporters O fuel fn k acc s =
            forSrc O (.obj p) (fun a item => do let i ← getImporter O fuel item; k a i) fuel 0 acc s2))) ∧
    (startsWith fn "." = false → containsC fn '.' = false →
      iterImporters O fuel fn k acc s = match forSrc O .sysMeta k fuel 0 acc s with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok a) => forSrc O .sysPath (fun a item => do let i ← getImporter O fuel item; k a i) fuel 0 a s1)

theorem iterImportersRules_proven : IterImportersRules := by
  intro U σ O fuel fn k acc s
  refine ⟨fun h => ?_, fun h hd => ⟨fun s1 e hi => ?_, fun s1 pkg hi => ⟨fun s2 e hp => ?_,
    fun s2 hp => ?_, fun s2 p hp hn => ?_⟩⟩, fun h hd => ?_⟩
  · simp [iterImporters, h]
  · simp [iterImporters, h, hd, hi]
  · simp [iterImporters, h, hd, hi, hp]
  · simp [iterImporters, h, hd, hi, hp]
  · simp [iterImporters, h, hd, hi, hp, hn]
  · simp only [iterImporters, h, hd, Bool.false_eq_true, if_false, bind_run]
    rcases forSrc O .sysMeta k fuel 0 acc s with ⟨s1, _ | _⟩ <;> rfl

/-- `iter_modules(path, prefix)`, `Lib/pkgutil.py:97-120`, with consumer `k`. Branches: `None`
takes the importers of `iter_importers()` (1); a `str` raises `ValueError` before anything runs
(2); any other `path` maps `get_importer` over it lazily, one item at a time (3: a list, read
live; 4: another iterable). For each importer `i`, `iter_importer_modules(i, prefix)` runs with
the body `imStep` (5-6): a name already in `yielded` is skipped with nothing called (5);
otherwise `k` gets `ModuleInfo(i, name, ispkg)` and, when it returns, the name is recorded (6;
its exception propagates, nothing recorded). `yielded` starts empty in each call. -/
def IterModulesRules : Prop :=
  ∀ (U σ : Type) (O : Ops U) (fuel : Nat) (pre : String) (k : σ → ModInfo → RM U σ) (acc : σ) (s : St U),
    let fin := fun (r : St U × Except PExc (List String × σ)) => match r with
      | (s1, .ok st) => (s1, .ok st.2)
      | (s1, .error e) => (s1, .error e)
    iterModules O fuel .none pre k acc s = fin (iterImporters O fuel "" (imBody O fuel pre k) ([], acc) s) ∧
    (∀ p, iterModules O fuel (.str p) pre k acc s =
      (s, .error (mkE "ValueError" "path must be None or list of paths to look for modules in"))) ∧
    (∀ l, iterModules O fuel (.list l) pre k acc s = fin (forSrc O (.list l)
      (fun st item => do let i ← getImporter O fuel item; imBody O fuel pre k st i) fuel 0 ([], acc) s)) ∧
    (∀ o, iterModules O fuel (.obj o) pre k acc s = fin (forSrc O (.obj o)
      (fun st item => do let i ← getImporter O fuel item; imBody O fuel pre k st i) fuel 0 ([], acc) s)) ∧
    (∀ i st, imBody O fuel pre k st i = iterImporterModules O fuel i pre (imStep k i) st) ∧
    (∀ i ys a np, np.1 ∈ ys → imStep k i (ys, a) np s = (s, .ok (ys, a))) ∧
    (∀ i ys a np, np.1 ∉ ys → imStep k i (ys, a) np s =
      match k a { finder := i, name := np.1, ispkg := np.2 } s with
      | (s1, .ok a') => (s1, .ok (ys ++ [np.1], a'))
      | (s1, .error e) => (s1, .error e))

theorem iterModulesRules_proven : IterModulesRules := by
  intro U σ O fuel pre k acc s fin
  refine ⟨?_, fun p => ?_, fun l => ?_, fun o => ?_, fun i st => rfl, fun i ys a np h => ?_,
    fun i ys a np h => ?_⟩
  · simp only [iterModules, bind_run, fin]; rcases iterImporters O fuel "" _ ([], acc) s with ⟨s1, _ | _⟩ <;> rfl
  · rfl
  · simp only [iterModules, bind_run, fin]; rcases forSrc O (.list l) _ fuel 0 ([], acc) s with ⟨s1, _ | _⟩ <;> rfl
  · simp only [iterModules, bind_run, fin]; rcases forSrc O (.obj o) _ fuel 0 ([], acc) s with ⟨s1, _ | _⟩ <;> rfl
  · simp [imStep, h]
  · have : ys.contains np.1 = false := by simpa using h
    simp only [imStep, this, Bool.false_eq_true, if_false, bind_run]
    rcases k a _ s with ⟨s1, _ | _⟩ <;> rfl

/-- `iter_importer_modules(importer, prefix)`, `Lib/pkgutil.py:123-127` and the registrations
`:171-172`, `:207`: a `FileFinder` goes to `_iter_file_finder_modules` (1), a `zipimporter` to
`iter_zipimport_modules` (2); any other importer: `hasattr(importer, 'iter_modules')` raising
propagates (3), false yields nothing (4), true calls `importer.iter_modules(prefix)` (its
exception propagating, 5) and iterates the result (6), each value unpacked into `name, ispkg`
(the unpacking's exception propagating, 7) and given to `k` (8). -/
def IterImporterModulesRulesOf (iterImporterModules : ∀ {U σ : Type}, Ops U → Nat → Obj → String → (σ → NP → RM U σ) → σ → RM U σ) :
    Prop :=
  ∀ (U σ : Type) (O : Ops U) (fuel : Nat) (imp : Obj) (pre : String) (k : σ → NP → RM U σ) (acc : σ) (s : St U),
    (O.kindOf imp = .fileFinder → iterImporterModules O fuel imp pre k acc s = iterFileFinder O imp pre k acc s) ∧
    (O.kindOf imp = .zip → iterImporterModules O fuel imp pre k acc s = iterZip O imp pre k acc s) ∧
    (O.kindOf imp = .other →
      (∀ s1 e, hasattrM O imp "iter_modules" s = (s1, .error e) → iterImporterModules O fuel imp pre k acc s = (s1, .error e)) ∧
      (∀ s1, hasattrM O imp "iter_modules" s = (s1, .ok false) → iterImporterModules O fuel imp pre k acc s = (s1, .ok acc)) ∧
      (∀ s1, hasattrM O imp "iter_modules" s = (s1, .ok true) →
        (∀ s2 e, callM O imp "iter_modules" [.str pre] s1 = (s2, .error e) →
          iterImporterModules O fuel imp pre k acc s = (s2, .error e)) ∧
        (∀ s2 it, callM O imp "iter_modules" [.str pre] s1 = (s2, .ok it) →
          iterImporterModules O fuel imp pre k acc s = forSrc O (.obj it) (fun a x => do
            let (n, ispkg) ← O.unpack2 x
            match n with
            | .str n => k a (n, ispkg)
            | _ => raise (scopeE "module name not a str")) fuel 0 acc s2))) ∧
    (∀ a x s1 e, O.unpack2 x s = (s1, .error e) → (do
      let (n, ispkg) ← O.unpack2 x
      match n with
      | .str n => k a (n, ispkg)
      | _ => raise (scopeE "module name not a str") : RM U σ) s = (s1, .error e)) ∧
    (∀ a x s1 n ispkg, O.unpack2 x s = (s1, .ok (.str n, ispkg)) → (do
      let (n, ispkg) ← O.unpack2 x
      match n with
      | .str n => k a (n, ispkg)
      | _ => raise (scopeE "module name not a str") : RM U σ) s = k a (n, ispkg) s1)

/-- `IterImporterModulesRulesOf` of the mirrored body. -/
def IterImporterModulesRules : Prop := IterImporterModulesRulesOf @iterImporterModules

theorem iterImporterModulesRules_proven : IterImporterModulesRules := by
  intro U σ O fuel imp pre k acc s
  refine ⟨fun h => by simp [iterImporterModules, h], fun h => by simp [iterImporterModules, h],
    fun h => ⟨fun s1 e hh => ?_, fun s1 hh => ?_, fun s1 hh => ⟨fun s2 e hc => ?_, fun s2 it hc => ?_⟩⟩,
    fun a x s1 e hu => ?_, fun a x s1 n ispkg hu => ?_⟩
  · simp [iterImporterModules, h, iterGeneric, hh]
  · simp [iterImporterModules, h, iterGeneric, hh]
  · simp [iterImporterModules, h, iterGeneric, hh, hc]
  · simp [iterImporterModules, h, iterGeneric, hh, hc]
    rfl
  · simp [hu]
  · simp [hu]

/-- `_iter_file_finder_modules(importer, prefix)`, `Lib/pkgutil.py:131-169`. Entry: reading
`importer.path` raising propagates (1); `None` yields nothing (2); `os.path.isdir(path)` raising
propagates (3), false yields nothing (4); `os.listdir(path)`'s `OSError` is no names, another
exception propagates (5, 6); the names are sorted and walked by `ffLoop` (7). The loop, for a
name `fn` with `modname = inspect.getmodulename(fn)` and `yielded` (8-14): no names left: done
(8); `modname == '__init__'` or already yielded: skipped (9); `modname` falsy (no suffix, or an
empty stem; `yielded` never holds `''`, a loop invariant stated as a hypothesis):
`os.path.isdir(join(path, fn))` raising propagates (10); a directory without `.` in
its name whose listing (an `OSError` read as empty, other exceptions propagating, 11) has an
entry named `__init__` by `getmodulename` yields `(prefix + fn, True)` (12), one without such an
entry is skipped (13); otherwise a non-empty `modname` without a dot yields `(prefix + modname,
False)` and is recorded (14), anything else is skipped (15). -/
def FileFinderRules : Prop :=
  ∀ (U σ : Type) (O : Ops U) (imp : Obj) (pre : String) (k : σ → NP → RM U σ) (acc : σ) (s : St U),
    (∀ s1 e, O.getAttr imp "path" s = (s1, .error e) → iterFileFinder O imp pre k acc s = (s1, .error e)) ∧
    (∀ s1, O.getAttr imp "path" s = (s1, .ok .none) → iterFileFinder O imp pre k acc s = (s1, .ok acc)) ∧
    (∀ s1 dir, O.getAttr imp "path" s = (s1, .ok (.str dir)) →
      (∀ s2 e, O.isdir dir s1 = (s2, .error e) → iterFileFinder O imp pre k acc s = (s2, .error e)) ∧
      (∀ s2, O.isdir dir s1 = (s2, .ok false) → iterFileFinder O imp pre k acc s = (s2, .ok acc)) ∧
      (∀ s2, O.isdir dir s1 = (s2, .ok true) →
        (∀ s3 e, O.listdir dir s2 = (s3, .error e) → e.isA "OSError" = true →
          iterFileFinder O imp pre k acc s = (s3, .ok acc)) ∧
        (∀ s3 e, O.listdir dir s2 = (s3, .error e) → e.isA "OSError" = false →
          iterFileFinder O imp pre k acc s = (s3, .error e)) ∧
        (∀ s3 fns, O.listdir dir s2 = (s3, .ok fns) →
          iterFileFinder O imp pre k acc s = ffLoop O dir pre k (sortBy strLt fns) [] acc s3))) ∧
    (∀ dir y, ffLoop O dir pre k [] y acc s = (s, .ok acc)) ∧
    (∀ dir fn rest y, (getmodulename O.suffixes fn = some "__init__" ∨
        ∃ m, getmodulename O.suffixes fn = some m ∧ m ∈ y) →
      ffLoop O dir pre k (fn :: rest) y acc s = ffLoop O dir pre k rest y acc s) ∧
    (∀ dir fn rest y, (getmodulename O.suffixes fn = none ∨ getmodulename O.suffixes fn = some "") → "" ∉ y →
      (∀ s1 e, O.isdir (joinAll dir [fn]) s = (s1, .error e) →
        ffLoop O dir pre k (fn :: rest) y acc s = (s1, .error e)) ∧
      (∀ s1, O.isdir (joinAll dir [fn]) s = (s1, .ok true) → containsC fn '.' = false →
        (∀ s2 e, O.listdir (joinAll dir [fn]) s1 = (s2, .error e) →
          ffLoop O dir pre k (fn :: rest) y acc s =
            if e.isA "OSError" then ffLoop O dir pre k rest y acc s2 else (s2, .error e)) ∧
        (∀ s2 dc, O.listdir (joinAll dir [fn]) s1 = (s2, .ok dc) →
          (dc.any (fun f => getmodulename O.suffixes f = some "__init__") = true → fn ≠ "" →
            ffLoop O dir pre k (fn :: rest) y acc s = match k acc (pre ++ fn, .bool true) s2 with
              | (s3, .ok a) => ffLoop O dir pre k rest (y ++ [fn]) a s3
              | (s3, .error e) => (s3, .error e)) ∧
          (dc.any (fun f => getmodulename O.suffixes f = some "__init__") = false →
            ffLoop O dir pre k (fn :: rest) y acc s = ffLoop O dir pre k rest y acc s2))) ∧
      (∀ s1 d, O.isdir (joinAll dir [fn]) s = (s1, .ok d) → (d = false ∨ containsC fn '.' = true) →
        ffLoop O dir pre k (fn :: rest) y acc s = ffLoop O dir pre k rest y acc s1)) ∧
    (∀ dir fn rest y m, getmodulename O.suffixes fn = some m → m ≠ "__init__" → m ∉ y → m ≠ "" →
      (containsC m '.' = false → ffLoop O dir pre k (fn :: rest) y acc s = match k acc (pre ++ m, .bool false) s with
        | (s1, .ok a) => ffLoop O dir pre k rest (y ++ [m]) a s1
        | (s1, .error e) => (s1, .error e)) ∧
      (containsC m '.' = true → ffLoop O dir pre k (fn :: rest) y acc s = ffLoop O dir pre k rest y acc s))

theorem isEmpty_iff' (t : String) : t.isEmpty = true ↔ t = "" := by
  constructor
  · intro h; exact String.isEmpty_iff.mp h
  · intro h; subst h; rfl

theorem fileFinderRules_proven : FileFinderRules := by
  intro U σ O imp pre k acc s
  refine ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 dir h => ⟨fun s2 e hd => ?_, fun s2 hd => ?_,
    fun s2 hd => ⟨fun s3 e hl he => ?_, fun s3 e hl he => ?_, fun s3 fns hl => ?_⟩⟩,
    fun dir y => rfl, fun dir fn rest y hm => ?_, fun dir fn rest y hm hy0 => ⟨fun s1 e hd => ?_,
      fun s1 hd hc => ⟨fun s2 e hl => ?_, fun s2 dc hl => ⟨fun ha hne => ?_, fun ha => ?_⟩⟩,
      fun s1 d hd hc => ?_⟩, fun dir fn rest y m hm h1 h2 h3 => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · simp [iterFileFinder, h]
  · simp [iterFileFinder, h]
  · simp [iterFileFinder, h, hd]
  · simp [iterFileFinder, h, hd]
  · simp [iterFileFinder, h, hd, hl, he, sortBy, ffLoop]
  · simp [iterFileFinder, h, hd, hl, he]
  · simp [iterFileFinder, h, hd, hl]
  · rcases hm with hm | ⟨m, hm, hy⟩
    · simp [ffLoop, hm]
    · simp [ffLoop, hm, hy]
  · rcases hm with hm | hm <;> simp [ffLoop, hm, hy0, hd]
  · have hc' : '.' ∉ fn.toList := by simpa [containsC] using hc
    rcases hm with hm | hm <;> by_cases he : e.isA "OSError" = true <;>
      simp [ffLoop, hm, hy0, hd, hc, hc', hl, he]
  · have hc' : '.' ∉ fn.toList := by simpa [containsC] using hc
    have ha' : ∃ x, x ∈ dc ∧ getmodulename O.suffixes x = some "__init__" := by simpa using ha
    rcases hm with hm | hm <;>
      (rcases hk : k acc (pre ++ fn, .bool true) s2 with ⟨s3, _ | a⟩ <;>
        simp [ffLoop, hm, hy0, hd, hc, hc', hl, ha', hne, hk])
  · have hc' : '.' ∉ fn.toList := by simpa [containsC] using hc
    have ha' : ∀ x, x ∈ dc → getmodulename O.suffixes x ≠ some "__init__" := by simpa using ha
    have ha'' : ¬ ∃ x, x ∈ dc ∧ getmodulename O.suffixes x = some "__init__" :=
      fun ⟨x, hx, h⟩ => ha' x hx h
    rcases hm with hm | hm <;> simp [ffLoop, hm, hy0, hd, hc, hc', hl, ha'']
  · rcases hc with hc | hc
    · subst hc; rcases hm with hm | hm <;> simp [ffLoop, hm, hy0, hd]
    · have hc' : '.' ∈ fn.toList := by simpa [containsC] using hc
      rcases hm with hm | hm <;> simp [ffLoop, hm, hy0, hd, hc, hc']
  · have hc' : '.' ∉ m.toList := by simpa [containsC] using hc
    rcases hk : k acc (pre ++ m, .bool false) s with ⟨s1, _ | a⟩ <;>
      simp [ffLoop, hm, h1, h2, h3, hc, hc', hk]
  · have hc' : '.' ∈ m.toList := by simpa [containsC] using hc
    simp [ffLoop, hm, h1, h2, h3, hc, hc']

/-- `iter_zipimport_modules(importer, prefix)`, `Lib/pkgutil.py:179-205`. Entry: reading
`importer.archive` raising propagates (1); `zipimport._zip_directory_cache[archive]` raising
(`KeyError` for an archive not cached) propagates (2); reading `importer.prefix` raising
propagates (3); the sorted keys are walked by `zipLoop` (4). The loop, for a key `fn` and
`yielded` (5-12): no keys left: done (5); a key not starting with the prefix is skipped (6); its
rest split at `/` into exactly two parts `[a, b]` with `b` starting with `__init__.py` and `a`
not yet yielded yields `(prefix + a, True)` and records `a` (7), other two-part keys are skipped
(8); one part `p`: `getmodulename(p)` `None` or `'__init__'` is skipped (9); a non-empty name
without a dot not yet yielded yields `(prefix + m, False)` and records it (10), otherwise
skipped (11); any other number of parts is skipped (12). -/
def ZipModulesRules : Prop :=
  ∀ (U σ : Type) (O : Ops U) (imp : Obj) (pre : String) (k : σ → NP → RM U σ) (acc : σ) (s : St U),
    (∀ s1 e, O.getAttr imp "archive" s = (s1, .error e) → iterZip O imp pre k acc s = (s1, .error e)) ∧
    (∀ s1 arch, O.getAttr imp "archive" s = (s1, .ok (.str arch)) →
      (∀ s2 e, O.zipKeys arch s1 = (s2, .error e) → iterZip O imp pre k acc s = (s2, .error e)) ∧
      (∀ s2 keys, O.zipKeys arch s1 = (s2, .ok keys) →
        (∀ s3 e, O.getAttr imp "prefix" s2 = (s3, .error e) → iterZip O imp pre k acc s = (s3, .error e)) ∧
        (∀ s3 pfx, O.getAttr imp "prefix" s2 = (s3, .ok (.str pfx)) →
          iterZip O imp pre k acc s = zipLoop O pfx pre k (sortBy strLt keys) [] acc s3))) ∧
    (∀ pfx y, zipLoop O pfx pre k [] y acc s = (s, .ok acc)) ∧
    (∀ pfx fn rest y, startsWith fn pfx = false →
      zipLoop O pfx pre k (fn :: rest) y acc s = zipLoop O pfx pre k rest y acc s) ∧
    (∀ pfx fn rest y a b, startsWith fn pfx = true →
      splitStr '/' (String.ofList (fn.toList.drop pfx.length)) = [a, b] →
      (startsWith b "__init__.py" = true → a ∉ y →
        zipLoop O pfx pre k (fn :: rest) y acc s = match k acc (pre ++ a, .bool true) s with
          | (s1, .ok a') => zipLoop O pfx pre k rest (y ++ [a]) a' s1
          | (s1, .error e) => (s1, .error e)) ∧
      ((startsWith b "__init__.py" = false ∨ a ∈ y) →
        zipLoop O pfx pre k (fn :: rest) y acc s = zipLoop O pfx pre k rest y acc s)) ∧
    (∀ pfx fn rest y p, startsWith fn pfx = true →
      splitStr '/' (String.ofList (fn.toList.drop pfx.length)) = [p] →
      ((getmodulename O.suffixes p = none ∨ getmodulename O.suffixes p = some "__init__") →
        zipLoop O pfx pre k (fn :: rest) y acc s = zipLoop O pfx pre k rest y acc s) ∧
      (∀ m, getmodulename O.suffixes p = some m → m ≠ "__init__" →
        (m ≠ "" → containsC m '.' = false → m ∉ y →
          zipLoop O pfx pre k (fn :: rest) y acc s = match k acc (pre ++ m, .bool false) s with
            | (s1, .ok a') => zipLoop O pfx pre k rest (y ++ [m]) a' s1
            | (s1, .error e) => (s1, .error e)) ∧
        ((m = "" ∨ containsC m '.' = true ∨ m ∈ y) →
          zipLoop O pfx pre k (fn :: rest) y acc s = zipLoop O pfx pre k rest y acc s))) ∧
    (∀ pfx fn rest y, startsWith fn pfx = true →
      (splitStr '/' (String.ofList (fn.toList.drop pfx.length))).length ≠ 1 →
      (splitStr '/' (String.ofList (fn.toList.drop pfx.length))).length ≠ 2 →
      zipLoop O pfx pre k (fn :: rest) y acc s = zipLoop O pfx pre k rest y acc s)

theorem zipModulesRules_proven : ZipModulesRules := by
  intro U σ O imp pre k acc s
  refine ⟨fun s1 e h => ?_, fun s1 arch h => ⟨fun s2 e hk => ?_, fun s2 keys hk =>
    ⟨fun s3 e hp => ?_, fun s3 pfx hp => ?_⟩⟩, fun pfx y => rfl, fun pfx fn rest y h => ?_,
    fun pfx fn rest y a b h hs => ⟨fun hb ha => ?_, fun hb => ?_⟩,
    fun pfx fn rest y p h hs => ⟨fun hm => ?_, fun m hm h1 => ⟨fun h2 h3 h4 => ?_, fun h2 => ?_⟩⟩,
    fun pfx fn rest y h h1 h2 => ?_⟩
  · simp [iterZip, h]
  · simp [iterZip, h, hk]
  · simp [iterZip, h, hk, hp]
  · simp [iterZip, h, hk, hp]
  · simp [zipLoop, h]
  · rcases hk : k acc (pre ++ a, .bool true) s with ⟨s1, _ | a'⟩ <;> simp [zipLoop, h, hs, hb, ha, hk]
  · rcases hb with hb | hb <;> simp [zipLoop, h, hs, hb]
  · rcases hm with hm | hm <;> simp [zipLoop, h, hs, hm]
  · have hc' : '.' ∉ m.toList := by simpa [containsC] using h3
    rcases hk : k acc (pre ++ m, .bool false) s with ⟨s1, _ | a'⟩ <;>
      simp [zipLoop, h, hs, hm, h1, h2, h3, hc', h4, hk]
  · rcases h2 with h2 | h2 | h2
    · subst h2; simp [zipLoop, h, hs, hm, h1]
    · have hc' : '.' ∈ m.toList := by simpa [containsC] using h2
      simp [zipLoop, h, hs, hm, h1, h2, hc']
    · simp [zipLoop, h, hs, hm, h1, h2]
  · rcases hq : splitStr '/' (String.ofList (fn.toList.drop pfx.length)) with _ | ⟨x, _ | ⟨x2, _ | ⟨x3, r⟩⟩⟩
    · simp [zipLoop, h, hq]
    · simp [hq] at h1
    · simp [hq] at h2
    · simp [zipLoop, h, hq]


/-- `[p for p in path if not seen(p)]`, `:92` (`unseen`), from item `n` with this call's `seen`
items: fuel out is not Python (1); `next()` raising propagates (2); exhaustion returns `seen` and
the kept items (3); an item already seen is dropped (4); a new one is marked seen and kept (5). -/
def UnseenRulesOf (unseen : ∀ {U : Type}, Ops U → Src → Nat → Nat → List Obj → List Obj → RM U (List Obj × List Obj)) :
    Prop :=
  ∀ (U : Type) (O : Ops U) (src : Src) (f n : Nat) (seen out : List Obj) (s : St U),
    unseen O src 0 n seen out s = (s, .error fuelE) ∧
    (∀ s1 e, srcItem O src n s = (s1, .error e) → unseen O src (f + 1) n seen out s = (s1, .error e)) ∧
    (∀ s1, srcItem O src n s = (s1, .ok none) → unseen O src (f + 1) n seen out s = (s1, .ok (seen, out))) ∧
    (∀ s1 p, srcItem O src n s = (s1, .ok (some p)) → p ∈ seen →
      unseen O src (f + 1) n seen out s = unseen O src f (n + 1) seen out s1) ∧
    (∀ s1 p, srcItem O src n s = (s1, .ok (some p)) → p ∉ seen →
      unseen O src (f + 1) n seen out s = unseen O src f (n + 1) (seen ++ [p]) (out ++ [p]) s1)

/-- `UnseenRulesOf` of the mirrored body. -/
def UnseenRules : Prop := UnseenRulesOf @unseen

theorem unseenRules_proven : UnseenRules := by
  intro U O src f n seen out s
  refine ⟨rfl, fun s1 e h => ?_, fun s1 h => ?_, fun s1 p h hp => ?_, fun s1 p h hp => ?_⟩
  · simp [unseen, h]
  · simp [unseen, h]
  · simp [unseen, h, hp]
  · simp [unseen, h, hp]

/-- The `try: __import__(info.name)` of `walk_packages`, `Lib/pkgutil.py:75-85` (`walkImport`):
success is `True` (1); an `ImportError` without `onerror` is `False` (2), with `onerror` calls
`onerror(info.name)` (its exception propagating) and is `False` (3); another `Exception`
propagates without `onerror` (4), and with it calls `onerror(info.name)` and is `False` (5); an
exception that is not an `Exception` (`KeyboardInterrupt`, `SystemExit`) propagates, `onerror`
not called (6). -/
def WalkImportRulesOf (walkImport : ∀ {U : Type}, Ops U → Obj → String → RM U Bool) :
    Prop :=
  ∀ (U : Type) (O : Ops U) (onerror : Obj) (name : String) (s : St U),
    (∀ s1, O.import_ name s = (s1, .ok ()) → walkImport O onerror name s = (s1, .ok true)) ∧
    (∀ s1 e, O.import_ name s = (s1, .error e) → e.isA "ImportError" = true →
      (onerror = .none → walkImport O onerror name s = (s1, .ok false)) ∧
      (onerror ≠ .none → walkImport O onerror name s = match O.call onerror [.str name] s1 with
        | (s2, .ok _) => (s2, .ok false)
        | (s2, .error x) => (s2, .error x))) ∧
    (∀ s1 e, O.import_ name s = (s1, .error e) → e.isA "ImportError" = false → e.isA "Exception" = true →
      (onerror = .none → walkImport O onerror name s = (s1, .error e)) ∧
      (onerror ≠ .none → walkImport O onerror name s = match O.call onerror [.str name] s1 with
        | (s2, .ok _) => (s2, .ok false)
        | (s2, .error x) => (s2, .error x))) ∧
    (∀ s1 e, O.import_ name s = (s1, .error e) → e.isA "ImportError" = false → e.isA "Exception" = false →
      walkImport O onerror name s = (s1, .error e))

/-- `WalkImportRulesOf` of the mirrored body. -/
def WalkImportRules : Prop := WalkImportRulesOf @walkImport

theorem walkImportRules_proven : WalkImportRules := by
  intro U O onerror name s
  refine ⟨fun s1 h => ?_, fun s1 e h he => ⟨fun ho => ?_, fun ho => ?_⟩,
    fun s1 e h he hx => ⟨fun ho => ?_, fun ho => ?_⟩, fun s1 e h he hx => ?_⟩
  · simp [walkImport, h]
  · simp [walkImport, h, he, ho]
  · simp only [walkImport, tryE_run, bind_run, h, he, if_true, if_neg ho]
    rcases O.call onerror [.str name] s1 with ⟨s2, _ | _⟩ <;> rfl
  · simp [walkImport, h, he, hx, ho]
  · simp only [walkImport, tryE_run, bind_run, h, he, hx, if_true, if_neg ho, Bool.false_eq_true, if_false]
    rcases O.call onerror [.str name] s1 with ⟨s2, _ | _⟩ <;> rfl
  · simp [walkImport, h, he, hx]

/-- `walk_packages(path, prefix, onerror)`, `Lib/pkgutil.py:40-94`, with consumer `k`. The
recursion is bounded by `depth` (0: not Python, 1). A call runs `iter_modules(path, prefix)` with
the body `walkStep`, `seen` starting empty in this call, the recursive call being
`walk_packages(l, info.name + '.', onerror)` with its own empty `seen` (2). `walkStep` for one
`info`, for every recursive call `rec` (3-11): the `yield` first, `k`'s exception propagating
(3); `bool(info.ispkg)` raising propagates (4); not a package: nothing more, `seen` unchanged
(5); a package: the import step (`WalkImportRules`) raising propagates (6), giving `False` ends
the step (7); otherwise `sys.modules[info.name]` absent raises `KeyError` (8);
`getattr(module, '__path__', None)` raising (other than `AttributeError`) or its truth test
raising propagates (9); a falsy `__path__` recurses on `[]` (10); a true one recurses on the
items not yet seen in this call, marking them seen, the item iteration's exception propagating
(11). -/
def WalkRules : Prop :=
  ∀ (U σ : Type) (O : Ops U) (fuel : Nat) (onerror : Obj) (k : σ → ModInfo → RM U σ) (pre : String)
    (path : PathArg) (acc : σ) (s : St U),
    walk O fuel onerror k 0 path pre acc s = (s, .error fuelE) ∧
    (∀ d, walk O fuel onerror k (d + 1) path pre acc s =
      match iterModules O fuel path pre
        (walkStep O fuel onerror k (fun l pre acc => walk O fuel onerror k d (.list l) pre acc)) ([], acc) s with
      | (s1, .ok st) => (s1, .ok st.2)
      | (s1, .error e) => (s1, .error e)) ∧
    (∀ (rec : List Obj → String → σ → RM U σ) (seen : List Obj) (info : ModInfo),
      (∀ s1 e, k acc info s = (s1, .error e) → walkStep O fuel onerror k rec (seen, acc) info s = (s1, .error e)) ∧
      (∀ s1 a, k acc info s = (s1, .ok a) →
        (∀ s2 e, truthyM O info.ispkg s1 = (s2, .error e) →
          walkStep O fuel onerror k rec (seen, acc) info s = (s2, .error e)) ∧
        (∀ s2, truthyM O info.ispkg s1 = (s2, .ok false) →
          walkStep O fuel onerror k rec (seen, acc) info s = (s2, .ok (seen, a))) ∧
        (∀ s2, truthyM O info.ispkg s1 = (s2, .ok true) →
          (∀ s3 e, walkImport O onerror info.name s2 = (s3, .error e) →
            walkStep O fuel onerror k rec (seen, acc) info s = (s3, .error e)) ∧
          (∀ s3, walkImport O onerror info.name s2 = (s3, .ok false) →
            walkStep O fuel onerror k rec (seen, acc) info s = (s3, .ok (seen, a))) ∧
          (∀ s3, walkImport O onerror info.name s2 = (s3, .ok true) →
            (lk info.name s3.modules = none →
              walkStep O fuel onerror k rec (seen, acc) info s = (s3, .error (keyErr info.name))) ∧
            (∀ m, lk info.name s3.modules = some m →
              (∀ s4 e, getattrD O m "__path__" .none s3 = (s4, .error e) →
                walkStep O fuel onerror k rec (seen, acc) info s = (s4, .error e)) ∧
              (∀ s4 p, getattrD O m "__path__" .none s3 = (s4, .ok p) →
                (∀ s5 e, truthyM O p s4 = (s5, .error e) →
                  walkStep O fuel onerror k rec (seen, acc) info s = (s5, .error e)) ∧
                (∀ s5, truthyM O p s4 = (s5, .ok false) →
                  walkStep O fuel onerror k rec (seen, acc) info s = match rec [] (info.name ++ ".") a s5 with
                    | (s6, .ok a') => (s6, .ok (seen, a'))
                    | (s6, .error e) => (s6, .error e)) ∧
                (∀ s5, truthyM O p s4 = (s5, .ok true) →
                  (∀ s6 e, unseen O (.obj p) fuel 0 seen [] s5 = (s6, .error e) →
                    walkStep O fuel onerror k rec (seen, acc) info s = (s6, .error e)) ∧
                  (∀ s6 seen' l, unseen O (.obj p) fuel 0 seen [] s5 = (s6, .ok (seen', l)) →
                    walkStep O fuel onerror k rec (seen, acc) info s = match rec l (info.name ++ ".") a s6 with
                      | (s7, .ok a') => (s7, .ok (seen', a'))
                      | (s7, .error e) => (s7, .error e)))))))))

theorem walkRules_proven : WalkRules := by
  intro U σ O fuel onerror k pre path acc s
  refine ⟨rfl, fun d => ?_, fun rec seen info => ⟨fun s1 e h => ?_, fun s1 a h => ⟨fun s2 e ht => ?_,
    fun s2 ht => ?_, fun s2 ht => ⟨fun s3 e hi => ?_, fun s3 hi => ?_, fun s3 hi => ⟨fun hm => ?_,
    fun m hm => ⟨fun s4 e hg => ?_, fun s4 p hg => ⟨fun s5 e hp => ?_, fun s5 hp => ?_,
    fun s5 hp => ⟨fun s6 e hu => ?_, fun s6 seen' l hu => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  · simp only [walk, bind_run]
    rcases iterModules O fuel path pre _ ([], acc) s with ⟨s1, _ | _⟩ <;> rfl
  · simp [walkStep, h]
  · simp [walkStep, h, ht]
  · simp [walkStep, h, ht]
  · simp [walkStep, h, ht, hi]
  · simp [walkStep, h, ht, hi]
  · simp [walkStep, h, ht, hi, hm]
  · simp [walkStep, h, ht, hi, hm, hg]
  · simp [walkStep, h, ht, hi, hm, hg, hp]
  · simp only [walkStep, bind_run, h, ht, hi, modItem_run, hm, hg, hp, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, if_false, pure_run]
    rcases rec [] (info.name ++ ".") a s5 with ⟨s6, _ | _⟩ <;> rfl
  · simp [walkStep, h, ht, hi, hm, hg, hp, hu]
  · simp only [walkStep, bind_run, h, ht, hi, modItem_run, hm, hg, hp, hu, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, pure_run]
    rcases rec l (info.name ++ ".") a s6 with ⟨s7, _ | _⟩ <;> rfl

/-- What `get_data` does once it has the module `mod`, `Lib/pkgutil.py:392-401`. -/
def getDataRest {U : Type} (O : Ops U) (ld : Obj) (resource : String) (mod : Obj) (t : St U) :
    St U × Except PExc Obj :=
  if mod = .none then (t, .ok .none) else
  match hasattrM O mod "__file__" t with
  | (t1, .error e) => (t1, .error e)
  | (t1, .ok false) => (t1, .ok .none)
  | (t1, .ok true) =>
    match O.getAttr mod "__file__" t1 with
    | (t2, .error e) => (t2, .error e)
    | (t2, .ok (.str f)) => callM O ld "get_data" [.str (joinAll (dirname f) (splitStr '/' resource))] t2
    | (t2, .ok o) => (t2, .error (mkE "TypeError" s!"expected str, bytes or os.PathLike object, not {NameCut.cut200 (NameCut.short o.tpName)}"))

/-- `get_data(package, resource)`, `Lib/pkgutil.py:361-401`. Branches: `find_spec(package)`
raising propagates (1), `None` gives `None` (2); `spec.loader` raising propagates (3), `None`
gives `None` (4); `hasattr(loader, 'get_data')` raising propagates (5), false gives `None` (6);
`sys.modules.get(package)` present: its truth test raising propagates (7), true makes it the
module (8), false loads with `importlib._bootstrap._load(spec)` (9); absent: `_load(spec)` (10),
its exception propagating. Then (`getDataRest`): `None` gives `None`; `hasattr(mod, '__file__')`
raising propagates, false gives `None`; `mod.__file__` raising propagates, a non-`str` is the
`TypeError` of `os.path.dirname`; otherwise `loader.get_data(os.path.join(dirname(file),
*resource.split('/')))`. -/
def GetDataRules : Prop :=
  ∀ (U : Type) (O : Ops U) (package resource : String) (s : St U),
    (∀ s1 e, O.findSpec package s = (s1, .error e) → getData O package resource s = (s1, .error e)) ∧
    (∀ s1, O.findSpec package s = (s1, .ok .none) → getData O package resource s = (s1, .ok .none)) ∧
    (∀ s1 spec, O.findSpec package s = (s1, .ok spec) → spec ≠ .none →
      (∀ s2 e, O.getAttr spec "loader" s1 = (s2, .error e) → getData O package resource s = (s2, .error e)) ∧
      (∀ s2, O.getAttr spec "loader" s1 = (s2, .ok .none) → getData O package resource s = (s2, .ok .none)) ∧
      (∀ s2 ld, O.getAttr spec "loader" s1 = (s2, .ok ld) → ld ≠ .none →
        (∀ s3 e, hasattrM O ld "get_data" s2 = (s3, .error e) → getData O package resource s = (s3, .error e)) ∧
        (∀ s3, hasattrM O ld "get_data" s2 = (s3, .ok false) → getData O package resource s = (s3, .ok .none)) ∧
        (∀ s3, hasattrM O ld "get_data" s2 = (s3, .ok true) →
          (∀ v, lk package s3.modules = some v →
            (∀ s4 e, truthyM O v s3 = (s4, .error e) → getData O package resource s = (s4, .error e)) ∧
            (∀ s4, truthyM O v s3 = (s4, .ok true) → getData O package resource s = getDataRest O ld resource v s4) ∧
            (∀ s4, truthyM O v s3 = (s4, .ok false) → getData O package resource s = match O.bootLoad spec s4 with
              | (s5, .ok mod) => getDataRest O ld resource mod s5
              | (s5, .error e) => (s5, .error e))) ∧
          (lk package s3.modules = none → getData O package resource s = match O.bootLoad spec s3 with
              | (s5, .ok mod) => getDataRest O ld resource mod s5
              | (s5, .error e) => (s5, .error e)))))

theorem getDataRules_proven : GetDataRules := by
  intro U O package resource s
  have hrest : ∀ ld mod (t : St U), (do
        if mod = .none then pure .none
        else do
          let hf ← hasattrM O mod "__file__"
          if !hf then pure .none
          else do
            let f ← O.getAttr mod "__file__"
            let d ← dirnameM f
            callM O ld "get_data" [.str (joinAll d (splitStr '/' resource))] : RM U Obj) t =
        getDataRest O ld resource mod t := by
    intro ld mod t
    by_cases hm : mod = .none
    · simp [getDataRest, hm]
    · simp only [getDataRest, hm, if_false, bind_run]
      rcases hasattrM O mod "__file__" t with ⟨t1, _ | _ | _⟩
      · rfl
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, bind_run]
        rcases O.getAttr mod "__file__" t1 with ⟨t2, _ | o⟩
        · rfl
        · cases o <;> simp [dirnameM]
  refine ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 spec h hs => ⟨fun s2 e hl => ?_, fun s2 hl => ?_,
    fun s2 ld hl hn => ⟨fun s3 e ha => ?_, fun s3 ha => ?_, fun s3 ha =>
      ⟨fun v hv => ⟨fun s4 e ht => ?_, fun s4 ht => ?_, fun s4 ht => ?_⟩, fun hv => ?_⟩⟩⟩⟩
  · simp [getData, h]
  · simp [getData, h]
  · simp [getData, h, hs, hl]
  · simp [getData, h, hs, hl]
  · simp [getData, h, hs, hl, hn, ha]
  · simp [getData, h, hs, hl, hn, ha]
  · simp [getData, h, hs, hl, hn, ha, modGet, hv, ht]
  · rw [← hrest]
    simp [getData, h, hs, hl, hn, ha, modGet, hv, ht]
  · simp only [getData, bind_run, h, hs, hl, hn, ha, modGet, hv, ht, if_false, Bool.not_true,
      Bool.false_eq_true, pure_run]
    rcases O.bootLoad spec s4 with ⟨s5, _ | mod⟩
    · rfl
    · exact hrest ld mod s5
  · simp only [getData, bind_run, h, hs, hl, hn, ha, modGet, hv, if_false, Bool.not_true,
      Bool.false_eq_true, pure_run]
    rcases O.bootLoad spec s3 with ⟨s5, _ | mod⟩
    · rfl
    · exact hrest ld mod s5

/-- `extend_path(path, name)`, `Lib/pkgutil.py:267-358`. Entry: a `path` that is not a list is
returned as is, nothing called (1); for a list, `sname = name + '.pkg'`, the copy `l`, and
`name.rpartition('.')`: no parent searches `sys.path` (live) with `extendDir` (2); a parent:
`sys.modules[parent]` absent returns the copy (3); `.__path__` raising `AttributeError` returns
the copy (4), raising `KeyError` (e.g. from a module `__getattr__`; the same `except (KeyError,
AttributeError)` of `:310-316` catches it) returns the copy (4b), another exception propagates
(5), otherwise its items are searched (6). The body's only other `except` is the `OSError` of
`open()` (19-20). One `dir`
(`extendDir`, 7-8): not a `str`: skipped (7); a `str`: `extendPortions` then `extendPkgFile`
(8). `extendPortions` (9-17): `get_importer(dir)` raising propagates (9); `None` adds nothing
(10); `hasattr(finder, 'find_spec')` raising propagates (11); true: `find_spec(final_name)`
raising propagates (12), `None` adds nothing (13), otherwise `spec.submodule_search_locations`
(its exception or its truth test's propagating) adds its items when true and nothing when false
(14); false: `hasattr(finder, 'find_loader')` true unpacks `find_loader(final_name)` (each
exception propagating) and adds the second item's items (15), false adds nothing (16); adding
appends each item not already in the list, in order (17). `extendPkgFile` (18-21):
`os.path.isfile(join(dir, sname))` raising propagates, false adds nothing (18); `open()`
raising `OSError` writes `"Can't open %s: %s\n"` to `sys.stderr` and adds nothing (19), another
exception propagates (20); an open file's lines are appended (each with the final `\n` stripped,
empty and `#` lines skipped) and the file closed, a close exception replacing the outcome (21). -/
def ExtendPathRules : Prop :=
  ∀ (U : Type) (O : Ops U) (fuel : Nat) (name : String) (s : St U),
    (∀ o, extendPath O fuel .none name s = (s, .ok (.same .none)) ∧
      extendPath O fuel (.str o) name s = (s, .ok (.same (.str o))) ∧
      ∀ ob, extendPath O fuel (.obj ob) name s = (s, .ok (.same ob))) ∧
    (∀ l, (rpartition0 name).isEmpty = true →
      extendPath O fuel (.list l) name s = match forSrc O .sysPath
          (extendDir O fuel (name ++ ".pkg") (rpartition2 name)) fuel 0 l s with
        | (s1, .ok r) => (s1, .ok (.list r))
        | (s1, .error e) => (s1, .error e)) ∧
    (∀ l, (rpartition0 name).isEmpty = false →
      (lk (rpartition0 name) s.modules = none → extendPath O fuel (.list l) name s = (s, .ok (.list l))) ∧
      (∀ m, lk (rpartition0 name) s.modules = some m →
        (∀ s1 e, O.getAttr m "__path__" s = (s1, .error e) → e.isA "AttributeError" = true →
          extendPath O fuel (.list l) name s = (s1, .ok (.list l))) ∧
        (∀ s1 e, O.getAttr m "__path__" s = (s1, .error e) → e.isA "KeyError" = true →
          extendPath O fuel (.list l) name s = (s1, .ok (.list l))) ∧
        (∀ s1 e, O.getAttr m "__path__" s = (s1, .error e) → e.isA "AttributeError" = false →
          e.isA "KeyError" = false → extendPath O fuel (.list l) name s = (s1, .error e)) ∧
        (∀ s1 p, O.getAttr m "__path__" s = (s1, .ok p) →
          extendPath O fuel (.list l) name s = match forSrc O (.obj p)
              (extendDir O fuel (name ++ ".pkg") (rpartition2 name)) fuel 0 l s1 with
            | (s2, .ok r) => (s2, .ok (.list r))
            | (s2, .error e) => (s2, .error e)))) ∧
    (∀ sname final path dir, (∀ d, dir ≠ .str d) → extendDir O fuel sname final path dir s = (s, .ok path)) ∧
    (∀ sname final path d, extendDir O fuel sname final path (.str d) s =
      match extendPortions O fuel final path d s with
      | (s1, .ok p) => extendPkgFile O fuel sname p d s1
      | (s1, .error e) => (s1, .error e)) ∧
    (∀ final path d,
      (∀ s1 e, getImporter O fuel (.str d) s = (s1, .error e) → extendPortions O fuel final path d s = (s1, .error e)) ∧
      (∀ s1, getImporter O fuel (.str d) s = (s1, .ok .none) → extendPortions O fuel final path d s = (s1, .ok path)) ∧
      (∀ s1 fi, getImporter O fuel (.str d) s = (s1, .ok fi) → fi ≠ .none →
        (∀ s2 e, hasattrM O fi "find_spec" s1 = (s2, .error e) → extendPortions O fuel final path d s = (s2, .error e)) ∧
        (∀ s2, hasattrM O fi "find_spec" s1 = (s2, .ok true) →
          (∀ s3 e, callM O fi "find_spec" [.str final] s2 = (s3, .error e) →
            extendPortions O fuel final path d s = (s3, .error e)) ∧
          (∀ s3, callM O fi "find_spec" [.str final] s2 = (s3, .ok .none) →
            extendPortions O fuel final path d s = (s3, .ok path)) ∧
          (∀ s3 spec, callM O fi "find_spec" [.str final] s2 = (s3, .ok spec) → spec ≠ .none →
            (∀ s4 e, O.getAttr spec "submodule_search_locations" s3 = (s4, .error e) →
              extendPortions O fuel final path d s = (s4, .error e)) ∧
            (∀ s4 ssl, O.getAttr spec "submodule_search_locations" s3 = (s4, .ok ssl) →
              (∀ s5 e, truthyM O ssl s4 = (s5, .error e) → extendPortions O fuel final path d s = (s5, .error e)) ∧
              (∀ s5, truthyM O ssl s4 = (s5, .ok false) → extendPortions O fuel final path d s = (s5, .ok path)) ∧
              (∀ s5, truthyM O ssl s4 = (s5, .ok true) →
                extendPortions O fuel final path d s = addPortions O fuel (some ssl) path s5)))) ∧
        (∀ s2, hasattrM O fi "find_spec" s1 = (s2, .ok false) →
          (∀ s3 e, hasattrM O fi "find_loader" s2 = (s3, .error e) →
            extendPortions O fuel final path d s = (s3, .error e)) ∧
          (∀ s3, hasattrM O fi "find_loader" s2 = (s3, .ok false) →
            extendPortions O fuel final path d s = (s3, .ok path)) ∧
          (∀ s3, hasattrM O fi "find_loader" s2 = (s3, .ok true) →
            (∀ s4 e, callM O fi "find_loader" [.str final] s3 = (s4, .error e) →
              extendPortions O fuel final path d s = (s4, .error e)) ∧
            (∀ s4 r, callM O fi "find_loader" [.str final] s3 = (s4, .ok r) →
              (∀ s5 e, O.unpack2 r s4 = (s5, .error e) → extendPortions O fuel final path d s = (s5, .error e)) ∧
              (∀ s5 a p, O.unpack2 r s4 = (s5, .ok (a, p)) →
                extendPortions O fuel final path d s = addPortions O fuel (some p) path s5)))))) ∧
    (∀ o path, addPortions O fuel (some o) path s =
      forSrc O (.obj o) (fun p x => pure (if p.contains x then p else p ++ [x])) fuel 0 path s) ∧
    (∀ sname path d,
      (∀ s1 e, O.isfile (joinAll d [sname]) s = (s1, .error e) → extendPkgFile O fuel sname path d s = (s1, .error e)) ∧
      (∀ s1, O.isfile (joinAll d [sname]) s = (s1, .ok false) → extendPkgFile O fuel sname path d s = (s1, .ok path)) ∧
      (∀ s1, O.isfile (joinAll d [sname]) s = (s1, .ok true) →
        (∀ s2 e, O.openText (joinAll d [sname]) s1 = (s2, .error e) → e.isA "OSError" = true →
          extendPkgFile O fuel sname path d s =
            ({ s2 with stderr := s2.stderr ++ s!"Can't open {joinAll d [sname]}: {e.msg}\n" }, .ok path)) ∧
        (∀ s2 e, O.openText (joinAll d [sname]) s1 = (s2, .error e) → e.isA "OSError" = false →
          extendPkgFile O fuel sname path d s = (s2, .error e)) ∧
        (∀ s2 f, O.openText (joinAll d [sname]) s1 = (s2, .ok f) →
          extendPkgFile O fuel sname path d s = match O.close f (pkgLines O fuel f path s2).1 with
            | (s3, .ok ()) => (s3, (pkgLines O fuel f path s2).2)
            | (s3, .error e) => (s3, .error e)))) ∧
    (∀ f path, pkgLines O fuel f path s = forSrc O (.obj f) (fun p line =>
      match line with
      | .str l =>
        let l := rstripC '\n' l
        pure (if l.isEmpty || startsWith l "#" then p else p ++ [.str l])
      | _ => raise (scopeE "a line not a str")) fuel 0 path s)

theorem extendPathRules_proven : ExtendPathRules := by
  intro U O fuel name s
  refine ⟨fun o => ⟨rfl, rfl, fun ob => rfl⟩, fun l hp => ?_, fun l hp => ⟨fun hm => ?_,
    fun m hm => ⟨fun s1 e hg he => ?_, fun s1 e hg hk => ?_, fun s1 e hg he hk => ?_, fun s1 p hg => ?_⟩⟩,
    fun sname final path dir hd => ?_, fun sname final path d => ?_,
    fun final path d => ⟨fun s1 e hi => ?_, fun s1 hi => ?_, fun s1 fi hi hn =>
      ⟨fun s2 e hs => ?_, fun s2 hs => ⟨fun s3 e hc => ?_, fun s3 hc => ?_, fun s3 spec hc hsn =>
        ⟨fun s4 e hg => ?_, fun s4 ssl hg => ⟨fun s5 e ht => ?_, fun s5 ht => ?_, fun s5 ht => ?_⟩⟩⟩,
      fun s2 hs => ⟨fun s3 e hl => ?_, fun s3 hl => ?_, fun s3 hl => ⟨fun s4 e hc => ?_,
        fun s4 r hc => ⟨fun s5 e hu => ?_, fun s5 a p hu => ?_⟩⟩⟩⟩⟩,
    fun o path => rfl,
    fun sname path d => ⟨fun s1 e hf => ?_, fun s1 hf => ?_, fun s1 hf => ⟨fun s2 e ho he => ?_,
      fun s2 e ho he => ?_, fun s2 f ho => ?_⟩⟩,
    fun f path => rfl⟩
  · simp only [extendPath, hp, if_true, pure_run, bind_run]
    rcases forSrc O .sysPath _ fuel 0 l s with ⟨s1, _ | _⟩ <;> rfl
  · simp [extendPath, hp, hm, keyErr, mkE, PExc.isA, mroOf]
  · simp [extendPath, hp, hm, hg, he]
  · simp [extendPath, hp, hm, hg, hk]
  · simp [extendPath, hp, hm, hg, he, hk]
  · simp only [extendPath, hp, Bool.false_eq_true, if_false, tryE_run, bind_run, modItem_run, hm, hg,
      pure_run]
    rcases forSrc O (.obj p) _ fuel 0 l s1 with ⟨s2, _ | _⟩ <;> rfl
  · cases dir with
    | str d => exact absurd rfl (hd d)
    | _ => rfl
  · simp only [extendDir, bind_run]
    rcases extendPortions O fuel final path d s with ⟨s1, _ | _⟩ <;> rfl
  · simp [extendPortions, hi]
  · simp [extendPortions, hi]
  · simp [extendPortions, hi, hn, hs]
  · simp [extendPortions, hi, hn, hs, hc]
  · simp [extendPortions, hi, hn, hs, hc, addPortions]
  · simp [extendPortions, hi, hn, hs, hc, hsn, hg]
  · simp [extendPortions, hi, hn, hs, hc, hsn, hg, ht]
  · simp [extendPortions, hi, hn, hs, hc, hsn, hg, ht, addPortions]
  · simp [extendPortions, hi, hn, hs, hc, hsn, hg, ht]
  · simp [extendPortions, hi, hn, hs, hl]
  · simp [extendPortions, hi, hn, hs, hl, addPortions]
  · simp [extendPortions, hi, hn, hs, hl, hc]
  · simp [extendPortions, hi, hn, hs, hl, hc, hu]
  · simp [extendPortions, hi, hn, hs, hl, hc, hu]
  · simp [extendPkgFile, hf]
  · simp [extendPkgFile, hf]
  · simp [extendPkgFile, hf, ho, he, writeErr]
  · simp [extendPkgFile, hf, ho, he]
  · simp [extendPkgFile, hf, ho]
    rcases O.close f (pkgLines O fuel f path s2).1 with ⟨s3, _ | _⟩ <;> rfl

end PyLean.ImportSys.Run
