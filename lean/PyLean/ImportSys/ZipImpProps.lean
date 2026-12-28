import PyLean.ImportSys.ZipImp
import PyLean.ImportSys.ZipProps

/-!
Properties of the `zipimporter` methods and the module helpers (`ImportSys/ZipImp.lean`), for
every behaviour of the callbacks and every state of the module globals.
-/

namespace PyLean.ImportSys.Zip

open PyLean.ImportSys PyLean.ImportSys.CachePath

section
variable {α β : Type}

@[simp] theorem zm_bind (x : ZM α) (f : α → ZM β) (s : ZState) :
    (x >>= f) s = match x s with
      | (s', .ok a) => f a s'
      | (s', .error e) => (s', .error e) := rfl
@[simp] theorem zm_pure (a : α) (s : ZState) : (pure a : ZM α) s = (s, .ok a) := rfl
@[simp] theorem zthrow_apply (e : Exc) (s : ZState) : (zthrow e : ZM α) s = (s, .error e) := rfl
@[simp] theorem zlift_apply (r : PyE α) (s : ZState) : (zlift r : ZM α) s = (s, r) := rfl
@[simp] theorem zget_apply (s : ZState) : zget s = (s, .ok s) := rfl
@[simp] theorem zset_apply (s s' : ZState) : zset s' s = (s', .ok ()) := rfl
@[simp] theorem ite_zm {c : Prop} [Decidable c] (f g : ZM α) (s : ZState) :
    (if c then f else g) s = if c then f s else g s := by split <;> rfl
@[simp] theorem zm_map (f : α → β) (x : ZM α) (s : ZState) :
    (f <$> x) s = match x s with
      | (s', .ok a) => (s', .ok (f a))
      | (s', .error e) => (s', .error e) := by
  show (x >>= fun a => pure (f a)) s = _
  simp only [zm_bind, zm_pure]
theorem zcatch_apply (x : ZM α) (k : Exc → ZM α) (s : ZState) :
    zcatch x k s = match x s with
      | (s', .ok a) => (s', .ok a)
      | (s', .error e) => k e s' := rfl
end

variable {S R : Type}

/-! ### `_get_files`, `invalidate_caches` -/

theorem cacheSet_same (k : UStr) (f : Files) : ∀ c : List (UStr × Files),
    (cacheSet k f c).lookup k = some f := by
  intro c
  induction c with
  | nil => simp [cacheSet, List.lookup]
  | cons kv r ih =>
    obtain ⟨k1, w⟩ := kv
    by_cases h : k1 = k
    · subst h; simp [cacheSet, List.lookup]
    · have : (k == k1) = false := by simpa using Ne.symm h
      simp [cacheSet, h, List.lookup, this, ih]

theorem cacheSet_other (k k' : UStr) (f : Files) (h : k' ≠ k) : ∀ c : List (UStr × Files),
    (cacheSet k f c).lookup k' = c.lookup k' := by
  intro c
  induction c with
  | nil =>
    have : (k' == k) = false := by simpa using h
    simp [cacheSet, List.lookup, this]
  | cons kv r ih =>
    obtain ⟨k1, w⟩ := kv
    by_cases hk : k1 = k
    · subst hk
      have : (k' == k1) = false := by simpa using h
      simp [cacheSet, List.lookup, this]
    · simp only [cacheSet, hk, ite_false]
      by_cases hk' : k' = k1
      · subst hk'; simp [List.lookup]
      · have : (k' == k1) = false := by simpa using hk'
        simp [List.lookup, this, ih]

/-- `zipimporter._get_files()`, `:216-226`, in every state:
* the archive is in `_zip_directory_cache`: that dict, nothing changes (clause 1);
* it is not: `_read_directory(self.archive)` (called with this importer's archive); its dict is
  stored under the archive and returned (clause 2); its `ZipImportError` gives `{}` and stores
  nothing (clause 3); any other exception (`EOFError`, `IndexError`, `OSError` ...) propagates
  (clause 4).
The cache is a dict: the stored entry is found again (clause 5), others are untouched
(clause 6). -/
def GetFilesRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (s : ZState),
    (∀ f, s.cache.lookup z.archive = some f → getFiles E z s = (s, .ok f)) ∧
    (s.cache.lookup z.archive = none → ∀ f, readDirectory E.toZEnv z.archive = .ok f →
      getFiles E z s = ({ s with cache := cacheSet z.archive f s.cache }, .ok f)) ∧
    (s.cache.lookup z.archive = none → ∀ e, readDirectory E.toZEnv z.archive = .error e →
      e.cls = "ZipImportError" → getFiles E z s = (s, .ok [])) ∧
    (s.cache.lookup z.archive = none → ∀ e, readDirectory E.toZEnv z.archive = .error e →
      e.cls ≠ "ZipImportError" → getFiles E z s = (s, .error e)) ∧
    (∀ k f (c : List (UStr × Files)), (cacheSet k f c).lookup k = some f) ∧
    (∀ k k' f (c : List (UStr × Files)), k' ≠ k → (cacheSet k f c).lookup k' = c.lookup k')

theorem getFilesRules_proven : GetFilesRules := by
  intro S R E z s
  refine ⟨fun f h => by simp [getFiles, h], fun h f hr => by simp [getFiles, h, hr],
    fun h e hr hc => by simp [getFiles, h, hr, hc], fun h e hr hc => by simp [getFiles, h, hr, hc],
    fun k f c => cacheSet_same k f c, fun k k' f c h => cacheSet_other k k' f h c⟩

/-- `zipimporter.invalidate_caches()`, `:229-231`: it returns `None`, drops this archive's
cache entry, keeps every other archive's entry and the other globals (clause 1), so the next
`_get_files` reads the archive again: its dict when `_read_directory` succeeds (clause 2). -/
def InvalidateCachesSpec (invalidateCaches : Zimp → ZM Unit) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (s : ZState),
    ((invalidateCaches z s).2 = .ok () ∧ (invalidateCaches z s).1.cache.lookup z.archive = none ∧
      (∀ k, k ≠ z.archive → (invalidateCaches z s).1.cache.lookup k = s.cache.lookup k) ∧
      { (invalidateCaches z s).1 with cache := s.cache } = s) ∧
    (∀ f, readDirectory E.toZEnv z.archive = .ok f → (getFiles E z (invalidateCaches z s).1).2 = .ok f)

/-- `InvalidateCachesSpec` of the mirrored body. -/
def InvalidateCachesRules : Prop := InvalidateCachesSpec invalidateCaches

theorem clookup_cons (x k : UStr) (v : Files) (r : List (UStr × Files)) :
    List.lookup x ((k, v) :: r) = if x = k then some v else List.lookup x r := by
  by_cases h : x = k
  · subst h; simp [List.lookup]
  · have : (x == k) = false := by simpa using h
    simp [List.lookup, this, h]

theorem lookup_dropKey (a : UStr) : ∀ (c : List (UStr × Files)),
    (dropKey a c).lookup a = none ∧ ∀ k, k ≠ a → (dropKey a c).lookup k = c.lookup k := by
  intro c
  induction c with
  | nil => simp [dropKey, List.lookup]
  | cons kv r ih =>
    obtain ⟨k1, w⟩ := kv
    obtain ⟨ih1, ih2⟩ := ih
    by_cases h : k1 = a
    · subst h
      refine ⟨by simpa [dropKey] using ih1, fun k hk => ?_⟩
      simp [dropKey, clookup_cons, hk, ih2 k hk]
    · refine ⟨?_, fun k hk => ?_⟩
      · simp [dropKey, h, clookup_cons, Ne.symm h, ih1]
      · simp only [dropKey, h, ite_false, clookup_cons, ih2 k hk]

theorem invalidateCachesRules_proven : InvalidateCachesRules := by
  intro S R E z s
  obtain ⟨h1, h2⟩ := lookup_dropKey z.archive s.cache
  refine ⟨⟨rfl, h1, h2, rfl⟩, fun f hr => ?_⟩
  simp [getFiles, invalidateCaches, h1, hr]

/-! ### Module lookup -/

/-- The search order `_get_module_info` and `_get_module_code` try, `:243-248`. -/
def hitInfo (f : Files) (p : UStr) : Option Bool :=
  if (dget (p ++ u "/__init__.pyc") f).isSome || (dget (p ++ u "/__init__.py") f).isSome then
    some true
  else if (dget (p ++ u ".pyc") f).isSome || (dget (p ++ u ".py") f).isSome then some false
  else none

/-- `_get_module_path`, `:252-253`: the prefix and the last dotted component of the name
(clause 1: a name without `.` is used whole; clause 2: after the last `.`).
`_get_module_info`, `:265-271`, with the archive cached as `f`: `True` when the module path plus
`/__init__.pyc` or `/__init__.py` is a key, else `False` when plus `.pyc` or `.py` is, else
`None`; no state change (clause 3). Not cached: when `_read_directory` gives `f` it is stored by
the first `_get_files` and the answer is the same (clause 4); its `ZipImportError` makes every
lookup see `{}`, so `None` (clause 5); another exception propagates (clause 6).
`_is_dir`, `:256-262`, in every cache state: it calls `_get_files` and tests whether the path
plus `/` is a key: cached as `f`, no state change (clause 7); not cached and `_read_directory`
gives `f`, which is stored (clause 8); its `ZipImportError` gives `False`, nothing stored
(clause 9); another exception propagates (clause 10). -/
def ModuleInfoRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (s : ZState) (fn : UStr),
    ((∀ c, c ∈ fn → c ≠ DOT) → getModulePath z fn = z.pfx ++ fn) ∧
    (∀ a b, (∀ c, c ∈ b → c ≠ DOT) → fn = a ++ [DOT] ++ b → getModulePath z fn = z.pfx ++ b) ∧
    (∀ f, s.cache.lookup z.archive = some f →
      getModuleInfo E z fn s = (s, .ok (hitInfo f (getModulePath z fn)))) ∧
    (∀ f, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .ok f →
      getModuleInfo E z fn s =
        ({ s with cache := cacheSet z.archive f s.cache }, .ok (hitInfo f (getModulePath z fn)))) ∧
    (∀ e, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .error e →
      e.cls = "ZipImportError" → getModuleInfo E z fn s = (s, .ok none)) ∧
    (∀ e, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .error e →
      e.cls ≠ "ZipImportError" → getModuleInfo E z fn s = (s, .error e)) ∧
    (∀ f p, s.cache.lookup z.archive = some f → isDir E z p s = (s, .ok (dget (p ++ [SEP]) f).isSome)) ∧
    (∀ f p, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .ok f →
      isDir E z p s = ({ s with cache := cacheSet z.archive f s.cache }, .ok (dget (p ++ [SEP]) f).isSome)) ∧
    (∀ e p, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .error e →
      e.cls = "ZipImportError" → isDir E z p s = (s, .ok false)) ∧
    (∀ e p, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .error e →
      e.cls ≠ "ZipImportError" → isDir E z p s = (s, .error e))

theorem rfind_none_of (c : Nat) : ∀ (l : UStr), (∀ x, x ∈ l → x ≠ c) → rfind c l = none := by
  intro l h
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp [rfind, this, hx]

theorem rfind_append (c : Nat) : ∀ (a b : UStr), (∀ x, x ∈ b → x ≠ c) →
    rfind c (a ++ c :: b) = some a.length := by
  intro a b hb
  induction a with
  | nil => simp [rfind, rfind_none_of c b hb]
  | cons x xs ih => simp [rfind, ih]

theorem moduleInfoRules_proven : ModuleInfoRules := by
  intro S R E z s fn
  have hit : ∀ f, s.cache.lookup z.archive = some f →
      getModuleInfo E z fn s = (s, .ok (hitInfo f (getModulePath z fn))) := by
    intro f h
    simp only [getModuleInfo, searchOrder, moduleInfoLoop, zm_bind, getFiles, h, hitInfo]
    by_cases h1 : (dget (getModulePath z fn ++ u "/__init__.pyc") f).isSome <;>
    by_cases h2 : (dget (getModulePath z fn ++ u "/__init__.py") f).isSome <;>
    by_cases h3 : (dget (getModulePath z fn ++ u ".pyc") f).isSome <;>
    by_cases h4 : (dget (getModulePath z fn ++ u ".py") f).isSome <;>
    simp [h1, h2, h3, h4, getFiles, h]
  refine ⟨fun h => ?_, fun a b hb he => ?_, hit, fun f h hr => ?_, fun e h hr hc => ?_,
    fun e h hr hc => ?_, fun f p h => by simp [isDir, getFiles, h],
    fun f p h hr => by simp [isDir, getFiles, h, hr],
    fun e p h hr hc => by simp [isDir, getFiles, h, hr, hc, dget, List.lookup],
    fun e p h hr hc => by simp [isDir, getFiles, h, hr, hc]⟩
  · simp [getModulePath, rpartitionDot, rfind_none_of DOT fn h]
  · subst he
    simp [getModulePath, rpartitionDot, rfind_append DOT a b hb]
  · have h' : ({ s with cache := cacheSet z.archive f s.cache } : ZState).cache.lookup z.archive =
        some f := cacheSet_same _ _ _
    have := hit
    simp only [getModuleInfo, searchOrder, moduleInfoLoop, zm_bind]
    rw [show getFiles E z s = ({ s with cache := cacheSet z.archive f s.cache }, .ok f) by
      simp [getFiles, h, hr]]
    simp only [getFiles, h', hitInfo]
    by_cases h1 : (dget (getModulePath z fn ++ u "/__init__.pyc") f).isSome <;>
    by_cases h2 : (dget (getModulePath z fn ++ u "/__init__.py") f).isSome <;>
    by_cases h3 : (dget (getModulePath z fn ++ u ".pyc") f).isSome <;>
    by_cases h4 : (dget (getModulePath z fn ++ u ".py") f).isSome <;>
    simp [h1, h2, h3, h4, getFiles, h, h']
  · simp [getModuleInfo, searchOrder, moduleInfoLoop, getFiles, h, hr, hc, dget, List.lookup]
  · simp [getModuleInfo, searchOrder, moduleInfoLoop, getFiles, h, hr, hc]

/-- `zipimporter.is_package(fullname)`, `:197-206`, with the archive cached as `f`: `None`
from `_get_module_info` is `ZipImportError(f"can't find module {fullname!r}",
name=fullname)` (clause 1); otherwise its flag (clause 2). An exception of `_get_module_info`
propagates (clause 3). -/
def IsPackageSpec (isPackage : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM Bool) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (s : ZState) (fn : UStr),
    (∀ s', getModuleInfo E z fn s = (s', .ok none) →
      isPackage E z fn s = (s', .error (zie s!"can't find module {reprS fn}" (name := some fn)))) ∧
    (∀ s' b, getModuleInfo E z fn s = (s', .ok (some b)) → isPackage E z fn s = (s', .ok b)) ∧
    (∀ s' e, getModuleInfo E z fn s = (s', .error e) → isPackage E z fn s = (s', .error e))

/-- `IsPackageSpec` of the mirrored body. -/
def IsPackageRules : Prop := IsPackageSpec @isPackage

theorem isPackageRules_proven : IsPackageRules := by
  intro S R E z s fn
  refine ⟨fun s' h => ?_, fun s' b h => ?_, fun s' e h => ?_⟩ <;> simp [isPackage, h]

/-- `zipimporter.find_spec(fullname, target=None)`, `:98-123`, in every cache state. After
`_get_module_info` (state `s'`):
* it found the module: `spec_from_loader(fullname, self, is_package=ispkg)` with exactly these
  arguments, its outcome and state as they are (clause 1);
* it did not: `_is_dir(self, modpath)` runs from `s'` (calling `_get_files` again, so an archive
  that is not cached is read again); true: a namespace portion `ModuleSpec(fullname, None,
  is_package=True)` whose search locations are `[archive + '/' + modpath]` (clause 2); false:
  `None` (clause 3); its exception propagates (clause 4);
* its exception propagates, `spec_from_loader` not called (clause 5).
From the whole state, for an archive not cached (after `invalidate_caches`): `_read_directory`
raising `ZipImportError` (the archive is unreadable now) gives `None`, nothing cached
(clause 6), another exception propagates (clause 7); `_read_directory` giving `f` where no
module file is found gives the namespace spec exactly when `modpath + '/'` is a key of `f`,
else `None`, `f` cached either way (clause 8). -/
def FindSpecRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (s : ZState) (fn : UStr),
    (∀ s' b, getModuleInfo E z fn s = (s', .ok (some b)) →
      findSpec E z fn s = (match E.specFromLoader z fn b s' with
        | (s2, .ok v) => (s2, .ok (.loader v))
        | (s2, .error e) => (s2, .error e))) ∧
    (∀ s' s2, getModuleInfo E z fn s = (s', .ok none) → isDir E z (getModulePath z fn) s' = (s2, .ok true) →
      findSpec E z fn s = (s2, .ok (.ns fn (z.archive ++ [SEP] ++ getModulePath z fn)))) ∧
    (∀ s' s2, getModuleInfo E z fn s = (s', .ok none) → isDir E z (getModulePath z fn) s' = (s2, .ok false) →
      findSpec E z fn s = (s2, .ok .none)) ∧
    (∀ s' s2 e, getModuleInfo E z fn s = (s', .ok none) → isDir E z (getModulePath z fn) s' = (s2, .error e) →
      findSpec E z fn s = (s2, .error e)) ∧
    (∀ s' e, getModuleInfo E z fn s = (s', .error e) → findSpec E z fn s = (s', .error e)) ∧
    (∀ e, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .error e →
      e.cls = "ZipImportError" → findSpec E z fn s = (s, .ok .none)) ∧
    (∀ e, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .error e →
      e.cls ≠ "ZipImportError" → findSpec E z fn s = (s, .error e)) ∧
    (∀ f, s.cache.lookup z.archive = none → readDirectory E.toZEnv z.archive = .ok f →
      hitInfo f (getModulePath z fn) = none →
      findSpec E z fn s = ({ s with cache := cacheSet z.archive f s.cache },
        .ok (if (dget (getModulePath z fn ++ [SEP]) f).isSome
          then .ns fn (z.archive ++ [SEP] ++ getModulePath z fn) else .none)))

theorem findSpecRules_proven : FindSpecRules := by
  intro S R E z s fn
  have MI := moduleInfoRules_proven E z s fn
  refine ⟨fun s' b h => ?_, fun s' s2 h hd => ?_, fun s' s2 h hd => ?_, fun s' s2 e h hd => ?_,
    fun s' e h => ?_, fun e h hr hc => ?_, fun e h hr hc => ?_, fun f h hr hn => ?_⟩
  · simp only [findSpec, zm_bind, h, zm_map]
  · simp [findSpec, h, hd]
  · simp [findSpec, h, hd]
  · simp [findSpec, h, hd]
  · simp [findSpec, h]
  · have h1 := MI.2.2.2.2.1 e h hr hc
    have h2 := (moduleInfoRules_proven E z s fn).2.2.2.2.2.2.2.2.1 e (getModulePath z fn) h hr hc
    simp [findSpec, h1, h2]
  · have h1 := MI.2.2.2.2.2.1 e h hr hc
    simp [findSpec, h1]
  · have h1 := MI.2.2.2.1 f h hr
    rw [hn] at h1
    have hc' : ({ s with cache := cacheSet z.archive f s.cache } : ZState).cache.lookup z.archive =
        some f := cacheSet_same _ _ _
    have h2 := (moduleInfoRules_proven E z { s with cache := cacheSet z.archive f s.cache } fn).2.2.2.2.2.2.1
      f (getModulePath z fn) hc'
    cases hd : (dget (getModulePath z fn ++ [SEP]) f).isSome <;> simp_all [findSpec]

/-- `zipimporter.get_resource_reader(fullname)`, `:209-213`: the `from importlib.readers import
ZipReader` failing propagates and no reader is made (clause 1); otherwise `ZipReader(self,
fullname)` with exactly these arguments (clause 2). -/
def ResourceReaderSpec (getResourceReader : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → PyE R) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (z : Zimp) (fn : UStr),
    (∀ e, E.importReaders = .error e → getResourceReader E z fn = .error e) ∧
    (E.importReaders = .ok () → getResourceReader E z fn = E.zipReader z fn)

/-- `ResourceReaderSpec` of the mirrored body. -/
def ResourceReaderRules : Prop := ResourceReaderSpec @getResourceReader

theorem resourceReaderRules_proven : ResourceReaderRules := by
  intro S R E z fn
  refine ⟨fun e h => by simp [getResourceReader, h, bind, Except.bind],
    fun h => by simp [getResourceReader, h, bind, Except.bind]⟩

/-! ### `_get_data` -/

/-- The local-header read of `_get_data`, `:655-679` (the local header's name length at bytes
26-28 and extra length at 28-30, APPNOTE 4.3.7):
* `_io.open_code(archive)` raises: propagates, unwrapped (clause 1);
* `fp.seek(file_offset)` raises: wrapped by `except OSError` (clause 2);
* `fp.read(30)` raises: propagates (clause 3); fewer than 30 bytes: `EOFError` (clause 4);
* no `b'PK\x03\x04'`: `ZipImportError(f'bad local file header: {archive!r}')` (clause 5);
* `fp.seek(file_offset + 30 + name_size + extra_size)` raises: wrapped (clause 6);
* `fp.read(data_size)` raises: propagates (clause 7); short: `OSError("zipimport: can't read
  data")` (clause 8); else the bytes (clause 9). -/
def ReadLocalSpec (readLocal : ∀ {S R : Type}, ZImpEnv S R → UStr → Toc → PyE Bytes) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (a : UStr) (t : Toc),
    (∀ e, E.openCode a = .error e → readLocal E a t = .error e) ∧
    (∀ fp e, E.openCode a = .ok fp → fp.seek t.fileOffset = .error e →
      readLocal E a t = .error (if Ext.isOSError e then canRead a else e)) ∧
    (∀ fp e, E.openCode a = .ok fp → fp.seek t.fileOffset = .ok () →
      fp.read t.fileOffset 30 = .error e → readLocal E a t = .error e) ∧
    (∀ fp b, E.openCode a = .ok fp → fp.seek t.fileOffset = .ok () →
      fp.read t.fileOffset 30 = .ok b → b.length ≠ 30 → readLocal E a t = .error eofErr) ∧
    (∀ fp b, E.openCode a = .ok fp → fp.seek t.fileOffset = .ok () →
      fp.read t.fileOffset 30 = .ok b → b.length = 30 → b.take 4 ≠ LOCAL_SIG →
      readLocal E a t = .error (zie s!"bad local file header: {reprS a}" (some a))) ∧
    (∀ fp b, E.openCode a = .ok fp → fp.seek t.fileOffset = .ok () →
      fp.read t.fileOffset 30 = .ok b → b.length = 30 → b.take 4 = LOCAL_SIG →
      let off := t.fileOffset + (30 + Pyc.fromLE (slice b 26 28) + Pyc.fromLE (slice b 28 30))
      (∀ e, fp.seek off = .error e → readLocal E a t = .error (if Ext.isOSError e then canRead a else e)) ∧
      (∀ e, fp.seek off = .ok () → fp.read off t.dataSize = .error e → readLocal E a t = .error e) ∧
      (∀ raw, fp.seek off = .ok () → fp.read off t.dataSize = .ok raw → raw.length ≠ t.dataSize →
        readLocal E a t = .error { cls := "OSError", msg := "zipimport: can't read data" }) ∧
      (∀ raw, fp.seek off = .ok () → fp.read off t.dataSize = .ok raw → raw.length = t.dataSize →
        readLocal E a t = .ok raw))

/-- `ReadLocalSpec` of the mirrored body. -/
def ReadLocalRules : Prop := ReadLocalSpec @readLocal

theorem readLocalRules_proven : ReadLocalRules := by
  intro S R E a t
  have u30 : ∀ b : Bytes, b.length = 30 → ∀ i, i + 2 ≤ 30 →
      u16 b i = .ok (Pyc.fromLE (slice b i (i + 2))) := by
    intro b hb i hi
    have : (slice b i (i + 2)).length = 2 := by rw [len_slice]; omega
    simp [u16, Pyc.unpackUint16, Pyc.unpackUint, this, pure, Except.pure]
  refine ⟨fun e h => ?_, fun fp e h hs => ?_, fun fp e h hs hr => ?_, fun fp b h hs hr hl => ?_,
    fun fp b h hs hr hl hg => ?_, fun fp b h hs hr hl hg => ?_⟩
  · simp [readLocal, h, bind, Except.bind]
  · simp only [readLocal, h, hs, wrapOS_err, bind, Except.bind]
  · simp [readLocal, h, hs, hr, wrapOS_ok, bind, Except.bind]
  · simp [readLocal, h, hs, hr, hl, wrapOS_ok, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]
  · simp [readLocal, h, hs, hr, hl, hg, wrapOS_ok, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]
  · have h26 := u30 b hl 26 (by omega)
    have h28 := u30 b hl 28 (by omega)
    simp only
    refine ⟨fun e ho => ?_, fun e ho hr2 => ?_, fun raw ho hr2 hl2 => ?_, fun raw ho hr2 hl2 => ?_⟩
    · simp only [readLocal, h, hs, hr, hl, hg, h26, h28, wrapOS_ok, bind, Except.bind, ne_eq,
        not_true_eq_false, ite_false, ho, wrapOS_err]
    · simp [readLocal, h, hs, hr, hl, hg, h26, h28, wrapOS_ok, bind, Except.bind, ho, hr2]
    · simp [readLocal, h, hs, hr, hl, hg, h26, h28, wrapOS_ok, bind, Except.bind, ho, hr2, hl2,
        throw, throwThe, MonadExceptOf.throw]
    · simp [readLocal, h, hs, hr, hl, hg, h26, h28, wrapOS_ok, bind, Except.bind, ho, hr2, hl2,
        pure, Except.pure]

/-- `_get_zlib_decompress_func()`, `:566-588`: cached: nothing happens (clause 1); a zlib import
already running (re-entry from an archive holding `zlib.py`): `ZipImportError("can't decompress
data; zlib not available")`, the import not run again (clause 2); otherwise the import runs with
`_importing_zlib` set, the flag is cleared in every outcome (`finally`), and its `Exception`
becomes that `ZipImportError` (clause 3) while a `BaseException` such as `KeyboardInterrupt`
propagates (clause 4). The `_zstd` loader `_get_zstd_decompressor_class()`, `:597-622`, is the
same with both globals required (clauses 5-8). -/
def DecompressorSpec (getZlibDecompressFunc : ∀ {S R : Type}, ZImpEnv S R → ZM Unit) (getZstdDecompressorClass : ∀ {S R : Type}, ZImpEnv S R → ZM Unit) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (s : ZState),
    (s.zlibFn = true → getZlibDecompressFunc E s = (s, .ok ())) ∧
    (s.zlibFn = false → s.importingZlib = true →
      getZlibDecompressFunc E s = (s, .error (zie "can't decompress data; zlib not available"))) ∧
    (s.zlibFn = false → s.importingZlib = false → ∀ s1 r,
      E.importZlib { s with importingZlib := true } = (s1, r) →
      getZlibDecompressFunc E s = ({ s1 with importingZlib := false },
        match r with
        | .ok () => .ok ()
        | .error e => if isException e then .error (zie "can't decompress data; zlib not available")
          else .error e)) ∧
    (isException { cls := "KeyboardInterrupt", msg := "" } = false ∧
      isException { cls := "ValueError", msg := "" } = true ∧ isException Exc.fuel = false) ∧
    (s.zstdCls = true → s.zstdFs = true → getZstdDecompressorClass E s = (s, .ok ())) ∧
    ((s.zstdCls = false ∨ s.zstdFs = false) → s.importingZstd = true →
      getZstdDecompressorClass E s = (s, .error (zie "can't decompress data; zstd not available"))) ∧
    ((s.zstdCls = false ∨ s.zstdFs = false) → s.importingZstd = false → ∀ s1 r,
      E.importZstd { s with importingZstd := true } = (s1, r) →
      getZstdDecompressorClass E s = ({ s1 with importingZstd := false },
        match r with
        | .ok () => .ok ()
        | .error e => if isException e then .error (zie "can't decompress data; zstd not available")
          else .error e))

/-- `DecompressorSpec` of the mirrored bodies. -/
def DecompressorRules : Prop := DecompressorSpec @getZlibDecompressFunc @getZstdDecompressorClass

theorem decompressorRules_proven : DecompressorRules := by
  intro S R E s
  refine ⟨fun h => by simp [getZlibDecompressFunc, h], fun h1 h2 => by
      simp [getZlibDecompressFunc, h1, h2], fun h1 h2 s1 r hi => ?_, by decide,
    fun h1 h2 => by simp [getZstdDecompressorClass, h1, h2], fun h1 h2 => ?_,
    fun h1 h2 s1 r hi => ?_⟩
  · have c1 : ¬ (s.zlibFn = true) := by simp [h1]
    have c2 : ¬ (s.importingZlib = true) := by simp [h2]
    simp only [getZlibDecompressFunc]; rw [if_neg c1, if_neg c2, hi]
    cases r with
    | ok => rfl
    | error e => cases hx : isException e <;> simp [hx]
  · have : (s.zstdCls && s.zstdFs) = false := by cases h1 <;> simp [*]
    simp [getZstdDecompressorClass, this, h2]
  · have : (s.zstdCls && s.zstdFs) = false := by cases h1 <;> simp [*]
    have c1 : ¬ ((s.zstdCls && s.zstdFs) = true) := by simp [this]
    have c2 : ¬ (s.importingZstd = true) := by simp [h2]
    simp only [getZstdDecompressorClass]; rw [if_neg c1, if_neg c2, hi]
    cases r with
    | ok => rfl
    | error e => cases hx : isException e <;> simp [hx]

/-- `_zstd_decompress(data)`, `:625-646`: the class loader's exception propagates (clause 1);
empty data is `ZipImportError("zipimport: zstd compressed data ended before the end-of-stream
marker")` (clause 2); otherwise the frame loop (clause 3). The loop, `:634-645`: no data left:
the frames joined (clause 4); `get_frame_size`'s `Exception` is that `ZipImportError` (clause 5),
a `BaseException` propagates (clause 6); the decompressor's exception propagates (clause 7); a
frame that does not reach its end (`not decomp.eof`) is that `ZipImportError` (clause 8); else
the next frame starts `frame_size` bytes on (clause 9). -/
def ZstdSpec (zstdDecompress : ∀ {S R : Type}, ZImpEnv S R → Bytes → ZM Bytes) (zstdLoop : ∀ {S R : Type}, ZImpEnv S R → Nat → Bytes → List Bytes → PyE Bytes) :
    Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (s : ZState) (data : Bytes),
    (∀ s' e, getZstdDecompressorClass E s = (s', .error e) → zstdDecompress E data s = (s', .error e)) ∧
    (∀ s', getZstdDecompressorClass E s = (s', .ok ()) → data = [] →
      zstdDecompress E data s = (s', .error zstdEnded)) ∧
    (∀ s', getZstdDecompressorClass E s = (s', .ok ()) → data ≠ [] →
      zstdDecompress E data s = (s', zstdLoop E (data.length + 1) data [])) ∧
    (∀ fuel acc, zstdLoop E fuel [] acc = .ok acc.flatten) ∧
    (∀ fuel acc e, data ≠ [] → E.frameSize data = .error e → isException e = true →
      zstdLoop E (fuel + 1) data acc = .error zstdEnded) ∧
    (∀ fuel acc e, data ≠ [] → E.frameSize data = .error e → isException e = false →
      zstdLoop E (fuel + 1) data acc = .error e) ∧
    (∀ fuel acc n e, data ≠ [] → E.frameSize data = .ok n → E.zstdFrame (data.take n) = .error e →
      zstdLoop E (fuel + 1) data acc = .error e) ∧
    (∀ fuel acc n out, data ≠ [] → E.frameSize data = .ok n →
      E.zstdFrame (data.take n) = .ok (out, false) → zstdLoop E (fuel + 1) data acc = .error zstdEnded) ∧
    (∀ fuel acc n out, data ≠ [] → E.frameSize data = .ok n →
      E.zstdFrame (data.take n) = .ok (out, true) →
      zstdLoop E (fuel + 1) data acc = zstdLoop E fuel (data.drop n) (acc ++ [out]))

/-- `ZstdSpec` of the mirrored bodies. -/
def ZstdRules : Prop := ZstdSpec @zstdDecompress @zstdLoop

theorem zstdRules_proven : ZstdRules := by
  intro S R E s data
  obtain hd | ⟨x, xs, rfl⟩ : data = [] ∨ ∃ x xs, data = x :: xs := by
    cases data <;> simp
  · subst hd
    refine ⟨fun s' e h => by simp [zstdDecompress, h], fun s' h _ => by simp [zstdDecompress, h],
      fun s' h hn => absurd rfl hn, fun fuel acc => by cases fuel <;> rfl,
      fun _ _ _ hn => absurd rfl hn, fun _ _ _ hn => absurd rfl hn,
      fun _ _ _ _ hn => absurd rfl hn, fun _ _ _ _ hn => absurd rfl hn,
      fun _ _ _ _ hn => absurd rfl hn⟩
  · refine ⟨fun s' e h => by simp [zstdDecompress, h], fun s' h hn => by simp at hn,
      fun s' h _ => by simp [zstdDecompress, h], fun fuel acc => by cases fuel <;> rfl,
      fun fuel acc e _ h hx => ?_, fun fuel acc e _ h hx => ?_, fun fuel acc n e _ h hf => ?_,
      fun fuel acc n out _ h hf => ?_, fun fuel acc n out _ h hf => ?_⟩
    · simp [zstdLoop, h, hx, bind, Except.bind]
    · simp [zstdLoop, h, hx, bind, Except.bind]
    · simp [zstdLoop, h, hf, bind, Except.bind]
    · simp [zstdLoop, h, hf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · simp [zstdLoop, h, hf, bind, Except.bind, pure, Except.pure]

/-- `_get_data(archive, toc_entry)`, `:650-697`: a `None` entry fails the tuple unpacking
(clause 1); the local read's exception propagates (clause 2); then by compression method: 0
(stored) the raw bytes (clause 3); 8 (deflate) loads `zlib.decompress` (its failure, an
`Exception`, is `ZipImportError("can't decompress data; zlib not available")`, clause 4, a
`BaseException` propagates, clause 5) and returns `decompress(raw_data, -15)`, whose exception
(`zlib.error`) propagates (clause 6); 93 (zstd) `_zstd_decompress(raw_data)`, whose `Exception`
is `ZipImportError("could not decompress zstd data")` (clause 7) and whose `BaseException`
propagates (clause 8); any other method is `ZipImportError(f"zipimport: unsupported compression
{compress}")` (clause 9). -/
def GetDataZRules : Prop :=
  ∀ {S R : Type} (E : ZImpEnv S R) (a : UStr) (s : ZState),
    getDataZ E a none s = (s, .error (.typeError "cannot unpack non-iterable NoneType object")) ∧
    ∀ t : Toc,
    (∀ e, readLocal E a t = .error e → getDataZ E a (some t) s = (s, .error e)) ∧
    (∀ raw, readLocal E a t = .ok raw →
      (t.compress = 0 → getDataZ E a (some t) s = (s, .ok raw)) ∧
      (∀ s' e, t.compress = 8 → getZlibDecompressFunc E s = (s', .error e) → isException e = true →
        getDataZ E a (some t) s = (s', .error (zie "can't decompress data; zlib not available"))) ∧
      (∀ s' e, t.compress = 8 → getZlibDecompressFunc E s = (s', .error e) → isException e = false →
        getDataZ E a (some t) s = (s', .error e)) ∧
      (∀ s', t.compress = 8 → getZlibDecompressFunc E s = (s', .ok ()) →
        getDataZ E a (some t) s = (s', E.inflate raw)) ∧
      (∀ s' e, t.compress = 93 → zstdDecompress E raw s = (s', .error e) → isException e = true →
        getDataZ E a (some t) s = (s', .error (zie "could not decompress zstd data"))) ∧
      (∀ s' e, t.compress = 93 → zstdDecompress E raw s = (s', .error e) → isException e = false →
        getDataZ E a (some t) s = (s', .error e)) ∧
      (∀ s' b, t.compress = 93 → zstdDecompress E raw s = (s', .ok b) →
        getDataZ E a (some t) s = (s', .ok b)) ∧
      (t.compress ≠ 0 → t.compress ≠ 8 → t.compress ≠ 93 → getDataZ E a (some t) s =
        (s, .error (zie s!"zipimport: unsupported compression {t.compress}"))))

theorem getDataZRules_proven : GetDataZRules := by
  intro S R E a s
  refine ⟨rfl, fun t => ⟨fun e h => ?_, fun raw h => ⟨fun hc => ?_, fun s' e hc hz hx => ?_,
    fun s' e hc hz hx => ?_, fun s' hc hz => ?_, fun s' e hc hz hx => ?_, fun s' e hc hz hx => ?_,
    fun s' b hc hz => ?_, fun h0 h8 h93 => ?_⟩⟩⟩
  all_goals have hn : ¬ ((t.dataSize : Int) < 0) := by omega
  · simp [getDataZ, hn, h]
  all_goals simp only [getDataZ, hn, h, decompressZ, ite_false, zm_bind, zm_pure, zlift_apply]
  · simp [hc]
  · simp [hc, zcatch_apply, hz, hx]
  · simp [hc, zcatch_apply, hz, hx]
  · simp [hc, zcatch_apply, hz]
  · simp [hc, zcatch_apply, hz, hx]
  · simp [hc, zcatch_apply, hz, hx]
  · simp [hc, zcatch_apply, hz]
  · rfl

end PyLean.ImportSys.Zip
