import PyLean.ImportSys.ExtLoad
import PyLean.ImportSys.ExtFsProps

/-!
Properties of the loaders of `Lib/importlib/_bootstrap_external.py` (`ImportSys/ExtLoad.lean`).
The comment above each statement lists the branches of the body and the clause fixing each.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-! ### `rfind` -/

theorem rfind_none_iff (c : Nat) : ∀ s : UStr, rfind c s = none ↔ c ∉ s
  | [] => by simp [rfind]
  | x :: xs => by
    have ih := rfind_none_iff c xs
    simp only [rfind]
    cases hr : rfind c xs with
    | some j => simp [hr] at ih ⊢; exact fun _ => ih
    | none =>
      simp [hr] at ih ⊢
      constructor
      · intro h; exact ⟨fun hx => h hx.symm, ih⟩
      · intro h hx; exact h.1 hx.symm

theorem rfind_some_split (c : Nat) : ∀ (s : UStr) (i : Nat), rfind c s = some i →
    s = s.take i ++ c :: s.drop (i + 1) ∧ c ∉ s.drop (i + 1)
  | [], i, h => by simp [rfind] at h
  | x :: xs, i, h => by
    simp only [rfind] at h
    cases hr : rfind c xs with
    | some j =>
      rw [hr] at h; simp at h; subst h
      have ih := rfind_some_split c xs j hr
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact ⟨by rw [← ih.1], ih.2⟩
    | none =>
      rw [hr] at h; simp at h; obtain ⟨hx, rfl⟩ := h
      simp [hx, (rfind_none_iff c xs).mp hr]

theorem rfind_append (c : Nat) (a x : UStr) (hx : c ∉ x) : rfind c (a ++ c :: x) = some a.length := by
  induction a with
  | nil =>
    simp only [List.nil_append, rfind, (rfind_none_iff c x).mpr hx]; simp
  | cons y ys ih => simp [rfind, ih]

/-- `s.rsplit('.', 1)[0] == H`: `s` is `H` without a dot, or `H + '.' + x` with `x` dot-free. -/
theorem rsplit1Head_eq (s H : UStr) : rsplit1Head s = H ↔
    (DOT ∉ s ∧ s = H) ∨ (∃ x, DOT ∉ x ∧ s = H ++ DOT :: x) := by
  unfold rsplit1Head
  cases hr : rfind DOT s with
  | none =>
    have hn := (rfind_none_iff DOT s).mp hr
    simp only
    constructor
    · intro h; exact .inl ⟨hn, h⟩
    · rintro (⟨_, h⟩ | ⟨x, _, rfl⟩)
      · exact h
      · exact absurd (by simp) hn
  | some i =>
    obtain ⟨hs, hd⟩ := rfind_some_split DOT s i hr
    simp only
    constructor
    · intro h; subst h; exact .inr ⟨_, hd, hs⟩
    · rintro (⟨hn, _⟩ | ⟨x, hx, rfl⟩)
      · exact absurd (rfind_none_iff DOT s |>.mpr hn) (by simp [hr])
      · rw [rfind_append DOT H x hx] at hr; simp at hr; subst hr; simp

/-- `s.rpartition('.')[2] == T`: `s` is `T` without a dot, or `p + '.' + T` with `T` dot-free. -/
theorem rpartTail_eq (s T : UStr) : rpartTail s = T ↔
    (DOT ∉ s ∧ s = T) ∨ (DOT ∉ T ∧ ∃ p, s = p ++ DOT :: T) := by
  unfold rpartTail
  cases hr : rfind DOT s with
  | none =>
    have hn := (rfind_none_iff DOT s).mp hr
    simp only
    constructor
    · intro h; exact .inl ⟨hn, h⟩
    · rintro (⟨_, h⟩ | ⟨_, p, rfl⟩)
      · exact h
      · exact absurd (by simp) hn
    | some i =>
    obtain ⟨hs, hd⟩ := rfind_some_split DOT s i hr
    simp only
    constructor
    · intro h; subst h; exact .inr ⟨hd, _, hs⟩
    · rintro (⟨hn, _⟩ | ⟨hT, p, rfl⟩)
      · exact absurd (rfind_none_iff DOT s |>.mpr hn) (by simp [hr])
      · rw [rfind_append DOT p T hT] at hr; simp at hr; subst hr; simp

/-! ### `_check_name`, `get_filename` -/

/-- The `_check_name` wrapper (`:388-394`) and the two `get_filename` methods it wraps
(`FileLoader`, `:918-921`; `ExtensionFileLoader`, `:1055-1058`), for every pair of `self.name`
reads (each any value or exception, independently), `self.path` read, method and name.
Branches of the wrapper:
* `name is None` (`:389-390`): `self.name` is read, its exception propagating (clause 1), and
  the method gets it (clause 2);
* `name` given (`:391`): `self.name` is read, its exception propagating (clause 3); when
  `self.name != name` the message reads `self.name` again (`:393`), that read's exception
  propagating (clause 4), else `ImportError('loader for SELF cannot handle NAME', name=NAME)` is
  raised with SELF from the second read, without calling the method (clause 5); otherwise the
  method gets `name` (clause 6).
`get_filename` is the wrapper around `return self.path`: the same six outcomes with the method's
result being the `self.path` read, whatever name it was passed (clauses 7-12). -/
def CheckNameRules : Prop :=
  ∀ {α β : Type} (selfName selfName2 : PyE Val) (selfPath : PyE α) (method : Val → PyE β),
    (∀ e, selfName = .error e → checkName selfName selfName2 none method = .error e) ∧
    (∀ v, selfName = .ok v → checkName selfName selfName2 none method = method v) ∧
    (∀ n e, selfName = .error e → checkName selfName selfName2 (some n) method = .error e) ∧
    (∀ n v e, selfName = .ok v → v.pyEq (.str n) = false → selfName2 = .error e →
      checkName selfName selfName2 (some n) method = .error e) ∧
    (∀ n v v2, selfName = .ok v → v.pyEq (.str n) = false → selfName2 = .ok v2 →
      checkName selfName selfName2 (some n) method = .error (Exc.importError
        s!"loader for {v2.fmt} cannot handle {n}" (some n))) ∧
    (∀ n v, selfName = .ok v → v.pyEq (.str n) = true →
      checkName selfName selfName2 (some n) method = method (.str n)) ∧
    (∀ e, selfName = .error e → getFilename selfName selfName2 selfPath none = .error e) ∧
    (∀ v, selfName = .ok v → getFilename selfName selfName2 selfPath none = selfPath) ∧
    (∀ n e, selfName = .error e → getFilename selfName selfName2 selfPath (some n) = .error e) ∧
    (∀ n v e, selfName = .ok v → v.pyEq (.str n) = false → selfName2 = .error e →
      getFilename selfName selfName2 selfPath (some n) = .error e) ∧
    (∀ n v v2, selfName = .ok v → v.pyEq (.str n) = false → selfName2 = .ok v2 →
      getFilename selfName selfName2 selfPath (some n) = .error (Exc.importError
        s!"loader for {v2.fmt} cannot handle {n}" (some n))) ∧
    (∀ n v, selfName = .ok v → v.pyEq (.str n) = true →
      getFilename selfName selfName2 selfPath (some n) = selfPath)

theorem checkNameRules_proven : CheckNameRules := by
  intro α β selfName selfName2 selfPath method
  refine ⟨fun e h => ?_, fun v h => ?_, fun n e h => ?_, fun n v e h hn h2 => ?_,
    fun n v v2 h hn h2 => ?_, fun n v h hn => ?_, fun e h => ?_, fun v h => ?_, fun n e h => ?_,
    fun n v e h hn h2 => ?_, fun n v v2 h hn h2 => ?_, fun n v h hn => ?_⟩
  · simp [checkName, h]
  · simp [checkName, h]
  · simp [checkName, h]
  · simp [checkName, h, hn, h2]
  · simp [checkName, h, hn, h2, checkNameMsg]
  · simp [checkName, h, hn]
  · simp [getFilename, checkName, h]
  · simp [getFilename, checkName, h]
  · simp [getFilename, checkName, h]
  · simp [getFilename, checkName, h, hn, h2]
  · simp [getFilename, checkName, h, hn, h2, checkNameMsg]
  · simp [getFilename, checkName, h, hn]

/-! ### `is_package` -/

/-- `_LoaderBasics.is_package(fullname)`, `:734-740`, for every `get_filename` (fallible) and
str fullname. Branches: `self.get_filename(fullname)` raises, which propagates (clause 1); it
returns `f`, and with `F` the last `/`-component of `f`: the result is `True` exactly when `F` is
`__init__` or `__init__.X` for a dot-free `X` (`rsplit('.', 1)[0] == '__init__'`) and the last
dot-component of `fullname` is not `__init__` (clause 2). -/
def LbIsPackageRules : Prop :=
  ∀ (getFn : PyE UStr) (fullname : UStr),
    (∀ e, getFn = .error e → lbIsPackage getFn fullname = .error e) ∧
    (∀ f, getFn = .ok f → ∃ b, lbIsPackage getFn fullname = .ok b ∧
      (b = true ↔
        ((DOT ∉ (pathSplit f).2 ∧ (pathSplit f).2 = u "__init__") ∨
          (∃ x, DOT ∉ x ∧ (pathSplit f).2 = u "__init__" ++ DOT :: x)) ∧
        ¬ ((DOT ∉ fullname ∧ fullname = u "__init__") ∨
          (DOT ∉ u "__init__" ∧ ∃ p, fullname = p ++ DOT :: u "__init__"))))

theorem lbIsPackageRules_proven : LbIsPackageRules := by
  intro getFn fullname
  refine ⟨fun e h => by simp [lbIsPackage, h], fun f h => ?_⟩
  refine ⟨_, by simp [lbIsPackage, h]; rfl, ?_⟩
  rw [← rsplit1Head_eq, ← rpartTail_eq]
  simp

/-- `ExtensionFileLoader.is_package(fullname)`, `:1041-1045`, for every `self.path` read and
`EXTENSION_SUFFIXES`: the read's exception propagates (clause 1); otherwise the result is
`True` exactly when the last `/`-component of the path is `'__init__' + s` for a suffix `s`
(clause 2). `fullname` is not used (the model has no such argument). -/
def ExtIsPackageRules : Prop :=
  ∀ (selfPath : PyE UStr) (sfx : List UStr),
    (∀ e, selfPath = .error e → extIsPackage selfPath sfx = .error e) ∧
    (∀ p, selfPath = .ok p → ∃ b, extIsPackage selfPath sfx = .ok b ∧
      (b = true ↔ ∃ s ∈ sfx, (pathSplit p).2 = u "__init__" ++ s))

theorem extIsPackageRules_proven : ExtIsPackageRules := by
  intro selfPath sfx
  refine ⟨fun e h => by simp [extIsPackage, h], fun p h => ⟨_, by simp [extIsPackage, h]; rfl, ?_⟩⟩
  simp

/-! ### `_LoaderBasics.exec_module` -/

/-- `_LoaderBasics.exec_module(module)`, `:745-751`, for every pair of `module.__name__`
reads, `get_code`, `module.__dict__` read and `exec`. Branches: the first `__name__` read raises
(clause 1); `get_code(name)` raises, which propagates (clause 2); it returns `None`: `__name__`
is read again, its exception propagating (clause 3), else `ImportError("cannot load module
NAME when get_code() returns None")` with the `repr` of the second read, and `__dict__` is not
read (clause 4); it returns a code object: the `__dict__` read raising propagates (clause 5),
else `exec(code, dict)`'s outcome is the result (clause 6). -/
def LbExecModuleRules : Prop :=
  ∀ {C D : Type} (modName modName2 : PyE Val) (getCode : Val → PyE (Option C)) (modDict : PyE D)
    (exec : C → D → PyE Unit),
    (∀ e, modName = .error e → lbExecModule modName modName2 getCode modDict exec = .error e) ∧
    ∀ n, modName = .ok n →
      (∀ e, getCode n = .error e →
        lbExecModule modName modName2 getCode modDict exec = .error e) ∧
      (∀ e, getCode n = .ok none → modName2 = .error e →
        lbExecModule modName modName2 getCode modDict exec = .error e) ∧
      (∀ n2, getCode n = .ok none → modName2 = .ok n2 →
        lbExecModule modName modName2 getCode modDict exec = .error
          (Exc.importError s!"cannot load module {n2.repr} when get_code() returns None")) ∧
      (∀ c e, getCode n = .ok (some c) → modDict = .error e →
        lbExecModule modName modName2 getCode modDict exec = .error e) ∧
      (∀ c d, getCode n = .ok (some c) → modDict = .ok d →
        lbExecModule modName modName2 getCode modDict exec = exec c d)

theorem lbExecModuleRules_proven : LbExecModuleRules := by
  intro C D modName modName2 getCode modDict exec
  refine ⟨fun e h => by simp [lbExecModule, h], fun n h => ⟨fun e hc => ?_, fun e hc h2 => ?_,
    fun n2 hc h2 => ?_, fun c e hc hd => ?_, fun c d hc hd => ?_⟩⟩
  · simp [lbExecModule, h, hc]
  · simp [lbExecModule, h, hc, h2]
  · simp [lbExecModule, h, hc, h2]
  · simp [lbExecModule, h, hc, hd]
  · simp [lbExecModule, h, hc, hd]

/-! ### `SourceLoader` defaults, `_cache_bytecode`, `SourceFileLoader.path_stats` -/

/-- `SourceLoader.path_mtime` (`:756-762`) and `SourceLoader.path_stats` (`:764-776`):
`path_stats` with the default `path_mtime` raises `OSError()` (clause 1); with an overriding
`path_mtime` its exception propagates (clause 2) and its value `v` gives `{'mtime': v}`
(clause 3). `SourceFileLoader.path_stats` (`:942-945`): `_path_stat`'s exception propagates
(clause 4), else `{'mtime': st_mtime, 'size': st_size}` (clause 5). -/
def PathStatsRules : Prop :=
  slPathStats slPathMtime = .error { cls := "OSError", msg := "" } ∧
  (∀ {α : Type} (pm : PyE α) e, pm = .error e → slPathStats pm = .error e) ∧
  (∀ {α : Type} (pm : PyE α) v, pm = .ok v → slPathStats pm = .ok [("mtime", v)]) ∧
  (∀ (fs : FS) p e, fs.stat p = .error e → sflPathStats fs p = .error e) ∧
  (∀ (fs : FS) p st, fs.stat p = .ok st → sflPathStats fs p = .ok (st.mtime, st.size))

theorem pathStatsRules_proven : PathStatsRules := by
  refine ⟨rfl, fun pm e h => ?_, fun pm v h => ?_, fun fs p e h => ?_, fun fs p st h => ?_⟩ <;>
    simp [slPathStats, sflPathStats, pathStat, h]

/-- `SourceLoader._cache_bytecode` (`:778-786`) and `SourceFileLoader._cache_bytecode`
(`:947-950`), for every `set_data` and `_os`. The first is `self.set_data(cache_path, data)`:
its outcome, called with the cache path, not the source path (clause 1). The second calls
`_calc_mode(source_path)`: `stat` of the source path returning gives
`set_data(bytecode_path, data, _mode=st_mode | 0o200)` (clause 2), an `OSError` gives `_mode =
0o666` (clause 3), another exception propagates and `set_data` is not called (clause 4). -/
def CacheBytecodeRules : Prop :=
  (∀ {β : Type} (setData : UStr → Bytes → PyE β) sp cp data,
    slCacheBytecode setData sp cp data = setData cp data) ∧
  ∀ {β : Type} (fs : FS) (setData : UStr → Bytes → Nat → PyE β) sp bp data,
    (∀ st, fs.stat sp = .ok st →
      sflCacheBytecode fs setData sp bp data = setData bp data (st.mode ||| 0o200)) ∧
    (∀ e, fs.stat sp = .error e → isOSError e = true →
      sflCacheBytecode fs setData sp bp data = setData bp data 0o666) ∧
    (∀ e, fs.stat sp = .error e → isOSError e = false →
      sflCacheBytecode fs setData sp bp data = .error e)

theorem cacheBytecodeRules_proven : CacheBytecodeRules := by
  refine ⟨fun _ _ _ _ => rfl, fun fs setData sp bp data => ⟨fun st h => ?_, fun e h ho => ?_,
    fun e h ho => ?_⟩⟩
  · have := (calcMode_proven fs sp).1 st h; simp [sflCacheBytecode, this]
  · have := (calcMode_proven fs sp).2.1 e h ho; simp [sflCacheBytecode, this]
  · have := (calcMode_proven fs sp).2.2 e h ho; simp [sflCacheBytecode, this]

/-! ### `SourceFileLoader.set_data` -/

/-- `SourceFileLoader.set_data(path, data, *, _mode)`, `:952-980`, for every `_os` (`stat`,
`getcwd`, `mkdir`) and outcome of `_write_atomic`'s calls. Branches:
* the `while` loop (`:957-959`, `missingDirs`): an empty parent stops (clause 1); otherwise
  `_path_isdir(parent)` raising a non-`OSError` propagates (clause 2: `_path_isdir` turns
  `OSError` into `False`), `True` stops (clause 3), `False` splits off the last part and goes on
  with the shorter parent (clause 4);
* the `for` loop (`:961-972`, `makeDirs`) over the parts in reverse: no part left goes on to
  write (clause 5); `mkdir(_path_join(parent, part))` succeeding (clause 6) or raising
  `FileExistsError` (clause 7) goes on; another `OSError` returns `None` without writing
  (clause 8); another exception propagates (clause 9);
* `set_data` (`sflSetData`): the `while` loop's exception propagates with no call made
  (clause 10); the `for` loop's propagates (clause 11); its early return gives `None` and no
  write (clause 12); otherwise `_write_atomic(path, data, _mode)` runs with its calls logged after
  the `mkdir`s, an `OSError` from it is swallowed (`None`, clause 13), another exception
  propagates (clause 14), success gives `None` (clause 15). -/
def SetDataRules : Prop :=
  ∀ (fs : FS) (mkdir : UStr → PyE Unit) (w : WFS),
    (∀ parts, missingDirs fs [] parts = .ok ([], parts)) ∧
    (∀ p parts, p ≠ [] → ∀ e, pathIsdir fs p = .error e → missingDirs fs p parts = .error e) ∧
    (∀ p parts, p ≠ [] → pathIsdir fs p = .ok true → missingDirs fs p parts = .ok (p, parts)) ∧
    (∀ p parts, p ≠ [] → pathIsdir fs p = .ok false →
      missingDirs fs p parts = missingDirs fs (pathSplit p).1 (parts ++ [(pathSplit p).2])) ∧
    (∀ parent, makeDirs mkdir parent [] = ([], .ok (parent, true))) ∧
    (∀ parent part rest, mkdir (pathJoin [parent, part]) = .ok () →
      makeDirs mkdir parent (part :: rest) =
        (.mkdir (pathJoin [parent, part]) :: (makeDirs mkdir (pathJoin [parent, part]) rest).1,
         (makeDirs mkdir (pathJoin [parent, part]) rest).2)) ∧
    (∀ parent part rest e, mkdir (pathJoin [parent, part]) = .error e →
      e.cls = "FileExistsError" →
      makeDirs mkdir parent (part :: rest) =
        (.mkdir (pathJoin [parent, part]) :: (makeDirs mkdir (pathJoin [parent, part]) rest).1,
         (makeDirs mkdir (pathJoin [parent, part]) rest).2)) ∧
    (∀ parent part rest e, mkdir (pathJoin [parent, part]) = .error e →
      e.cls ≠ "FileExistsError" → isOSError e = true →
      makeDirs mkdir parent (part :: rest) =
        ([.mkdir (pathJoin [parent, part])], .ok (pathJoin [parent, part], false))) ∧
    (∀ parent part rest e, mkdir (pathJoin [parent, part]) = .error e →
      isOSError e = false →
      makeDirs mkdir parent (part :: rest) = ([.mkdir (pathJoin [parent, part])], .error e)) ∧
    ∀ path idp mode,
      (∀ e, missingDirs fs (pathSplit path).1 [] = .error e →
        sflSetData fs mkdir w path idp mode = ([], .error e)) ∧
      ∀ parent parts, missingDirs fs (pathSplit path).1 [] = .ok (parent, parts) →
        let L := (makeDirs mkdir parent parts.reverse).1
        (∀ e, (makeDirs mkdir parent parts.reverse).2 = .error e →
          sflSetData fs mkdir w path idp mode = (L, .error e)) ∧
        (∀ q, (makeDirs mkdir parent parts.reverse).2 = .ok (q, false) →
          sflSetData fs mkdir w path idp mode = (L, .ok ())) ∧
        ∀ q, (makeDirs mkdir parent parts.reverse).2 = .ok (q, true) →
          let W := (writeAtomic w path idp mode).1.map SOp.w
          (∀ e, (writeAtomic w path idp mode).2 = .error e → isOSError e = true →
            sflSetData fs mkdir w path idp mode = (L ++ W, .ok ())) ∧
          (∀ e, (writeAtomic w path idp mode).2 = .error e → isOSError e = false →
            sflSetData fs mkdir w path idp mode = (L ++ W, .error e)) ∧
          ((writeAtomic w path idp mode).2 = .ok () →
            sflSetData fs mkdir w path idp mode = (L ++ W, .ok ()))

theorem setDataRules_proven : SetDataRules := by
  intro fs mkdir w
  refine ⟨fun parts => ?_, fun p parts hp e h => ?_, fun p parts hp h => ?_,
    fun p parts hp h => ?_, fun parent => rfl, fun parent part rest h => ?_,
    fun parent part rest e h he => ?_, fun parent part rest e h he ho => ?_,
    fun parent part rest e h ho => ?_, fun path idp mode => ⟨fun e h => ?_, fun parent parts h => ?_⟩⟩
  · rw [missingDirs]; simp
  · rw [missingDirs]; simp [hp, h]
  · rw [missingDirs]; simp [hp, h]
  · rw [missingDirs]; simp [hp, h]
  · simp only [makeDirs, h]
  · simp only [makeDirs, h, he, ↓reduceIte]
  · simp only [makeDirs, h, he, ho, ↓reduceIte]
  · have : e.cls ≠ "FileExistsError" := by
      intro hc; simp [isOSError, osErrorNames, hc] at ho
    simp only [makeDirs, h, this, ho, ↓reduceIte, Bool.false_eq_true]
  · simp only [sflSetData, h]
  · refine ⟨fun e h1 => ?_, fun q h1 => ?_, fun q h1 => ⟨fun e h2 ho => ?_, fun e h2 ho => ?_,
      fun h2 => ?_⟩⟩
    · simp only [sflSetData, h]
      cases hm : makeDirs mkdir parent parts.reverse with
      | mk l r => rw [hm] at h1; simp only at h1; subst h1; rfl
    · simp only [sflSetData, h]
      cases hm : makeDirs mkdir parent parts.reverse with
      | mk l r => rw [hm] at h1; simp only at h1; subst h1; rfl
    all_goals
      simp only [sflSetData, h]
      cases hm : makeDirs mkdir parent parts.reverse with
      | mk l r =>
        rw [hm] at h1; simp only at h1; subst h1
        cases hw : writeAtomic w path idp mode with
        | mk l2 r2 => rw [hw] at h2; simp only at h2; subst h2; simp_all

/-! ### `SourceLoader.get_source` -/

/-- `SourceLoader.get_source(fullname)`, `:795-803`, for every `get_filename`, `get_data` and
`decode_source`. Branches: `get_filename` raises, which propagates (clause 1); `get_data(path)`
raises an `OSError`: `ImportError('source not available through get_data()', name=fullname)`
(clause 2); another exception propagates (clause 3); else `decode_source(source_bytes)`'s outcome
(clause 4). -/
def GetSourceRules : Prop :=
  ∀ {β : Type} (getFn : PyE UStr) (getData : UStr → PyE Bytes) (decode : Bytes → PyE β)
    (fullname : String),
    (∀ e, getFn = .error e → slGetSource getFn getData decode fullname = .error e) ∧
    ∀ p, getFn = .ok p →
      (∀ e, getData p = .error e → isOSError e = true →
        slGetSource getFn getData decode fullname =
          .error (Exc.importError "source not available through get_data()" (some fullname))) ∧
      (∀ e, getData p = .error e → isOSError e = false →
        slGetSource getFn getData decode fullname = .error e) ∧
      (∀ b, getData p = .ok b → slGetSource getFn getData decode fullname = decode b)

theorem getSourceRules_proven : GetSourceRules := by
  intro β getFn getData decode fullname
  refine ⟨fun e h => by simp [slGetSource, h], fun p h => ⟨fun e hd ho => ?_, fun e hd ho => ?_,
    fun b hd => ?_⟩⟩
  · simp [slGetSource, h, hd, ho]
  · simp [slGetSource, h, hd, ho]
  · simp [slGetSource, h, hd]

/-! ### `SourcelessFileLoader.get_code` -/

/-- `SourcelessFileLoader.get_code(fullname)`, `:987-1001`, for every `get_filename`,
`get_data` and `marshal.loads`. Branches: `get_filename` raises (clause 1); `get_data(path)`
raises (clause 2); `_classify_pyc(data, fullname, {'name': fullname, 'path': path})` raises (bad
magic `ImportError`, `EOFError` below 16 bytes, invalid flags; the `ImportError`'s `name` is
`fullname`), which propagates before `loads` runs
(clause 3); otherwise its flags are ignored, whatever they are, and the result is
`_compile_bytecode(data[16:], name=fullname, bytecode_path=path)` (clause 4). -/
def SlessGetCodeRules : Prop :=
  ∀ (getFn : PyE String) (getData : String → PyE Bytes) (loads : Bytes → PyE Pyc.Loaded)
    (fullname : String),
    (∀ e, getFn = .error e → slessGetCode getFn getData loads fullname = .error e) ∧
    ∀ path, getFn = .ok path →
      (∀ e, getData path = .error e → slessGetCode getFn getData loads fullname = .error e) ∧
      ∀ data, getData path = .ok data →
        (∀ e, Pyc.classifyPyc data fullname (some fullname) = .error e →
          slessGetCode getFn getData loads fullname = .error e) ∧
        (∀ fl, Pyc.classifyPyc data fullname (some fullname) = .ok fl →
          slessGetCode getFn getData loads fullname =
            Pyc.compileBytecode (loads (data.drop 16)) (some fullname) (some path) none)

theorem slessGetCodeRules_proven : SlessGetCodeRules := by
  intro getFn getData loads fullname
  refine ⟨fun e h => by simp [slessGetCode, h], fun path h => ⟨fun e hd => ?_, fun data hd =>
    ⟨fun e hc => ?_, fun fl hc => ?_⟩⟩⟩
  · simp [slessGetCode, h, hd]
  · simp [slessGetCode, h, hd, hc]
  · simp [slessGetCode, h, hd, hc]

/-! ### `FileLoader.get_data` -/

/-- `FileLoader.get_data(path)`, `:923-930`, for every `str()`, `_io.open_code` and
`_io.FileIO`. Branches: an instance of `SourceLoader`, `SourcelessFileLoader` or
`ExtensionFileLoader` calls `str(path)` (its exception propagating, clause 1) and reads
`_io.open_code` of that string (clause 2), so `FileIO` is never used; any other `FileLoader`
reads `_io.FileIO(path, 'r')` on the path object itself and never calls `str()` (clause 3). -/
def GetDataRules : Prop :=
  ∀ {P : Type} (strOf : P → PyE String) (openCode : String → PyE Bytes) (fileIO : P → PyE Bytes)
    (path : P),
    (∀ e, strOf path = .error e → flGetData true strOf openCode fileIO path = .error e) ∧
    (∀ s, strOf path = .ok s → flGetData true strOf openCode fileIO path = openCode s) ∧
    flGetData false strOf openCode fileIO path = fileIO path

theorem getDataRules_proven : GetDataRules := by
  intro P strOf openCode fileIO path
  refine ⟨fun e h => ?_, fun s h => ?_, rfl⟩ <;> simp [flGetData, h]

/-! ### `__init__`, `__eq__`, `__hash__` -/

theorem dictLookup_store_same (d : List (String × Val)) (k : String) (v : Val) :
    dictLookup (dictStore d k v) k = some v := by
  induction d with
  | nil => simp [dictStore, dictLookup]
  | cons p d ih => by_cases hp : p.1 = k <;> simp [dictStore, dictLookup, hp, ih]

theorem dictLookup_store_other (d : List (String × Val)) (k k' : String) (v : Val)
    (hk : k' ≠ k) : dictLookup (dictStore d k v) k' = dictLookup d k' := by
  induction d with
  | nil => simp [dictStore, dictLookup, Ne.symm hk]
  | cons p d ih =>
    by_cases hp : p.1 = k
    · have : p.1 ≠ k' := by rw [hp]; exact Ne.symm hk
      simp [dictStore, dictLookup, hp, Ne.symm hk, this]
    · by_cases hp' : p.1 = k'
      · rw [dictStore, if_neg hp, dictLookup, if_pos hp', dictLookup, if_pos hp']
      · rw [dictStore, if_neg hp, dictLookup, if_neg hp', dictLookup, if_neg hp', ih]

theorem dictGet_setAttr_same (o : LoaderObj) (k : String) (v : Val) :
    dictGet (setAttr o k v) k = some v := dictLookup_store_same _ _ _

theorem dictGet_setAttr_other (o : LoaderObj) (k k' : String) (v : Val) (hk : k' ≠ k) :
    dictGet (setAttr o k v) k' = dictGet o k' := dictLookup_store_other _ _ _ _ hk

/-- `FileLoader`/`ExtensionFileLoader` `__init__` (`:905-909`, `:1016-1018`), `__eq__`
(`:911-913`, `:1020-1022`) and `__hash__` (`:915-916`, `:1024-1025`).
`__init__` has no branch: two attribute stores, `self.name = <first argument>` then
`self.path = <second argument>`. On a fresh instance the `__dict__` is exactly
`{'name': name, 'path': path}` in that order (clause 1); on any instance (re-running `__init__`)
`self.name` reads the first argument, `self.path` the second, the class is kept and every other
attribute is untouched (clause 2).
`__eq__`: `self.__class__ == other.__class__` false gives `False` whatever the dicts (clause 3);
otherwise the result is `self.__dict__ == other.__dict__` for arbitrary dict contents (clause 4),
which (`dict_equal`, `Objects/dictobject.c`) is `False` for different sizes (clause 5), `False`
when a key of `self`'s dict is missing from `other`'s (clause 6) or maps to an unequal value
(clause 7), and `True` when the sizes agree and every key maps to an equal value (clause 8).
So two fresh loaders of a class are equal exactly when name and path are (clause 9), and a loader
with any extra attribute differs from a fresh one (clause 10).
`__hash__`: the `self.name` read (clause 11), `hash(name)` (clause 12), the `self.path` read
(clause 13) and `hash(path)` (clause 14) raise in that order, else `hash(name) ^ hash(path)`
(clause 15); so for a `hash` that respects `==`, equal fresh loaders hash equally (clause 16). -/
def LoaderEqHashRules : Prop :=
  (∀ c n p, (flInit c n p).dict = [("name", n), ("path", p)]) ∧
  (∀ (o : LoaderObj) n p, dictGet (flInitOn o n p) "name" = some n ∧
    dictGet (flInitOn o n p) "path" = some p ∧ (flInitOn o n p).cls = o.cls ∧
    ∀ k, k ≠ "name" → k ≠ "path" → dictGet (flInitOn o n p) k = dictGet o k) ∧
  (∀ a b : LoaderObj, a.cls ≠ b.cls → flEq a b = false) ∧
  (∀ a b : LoaderObj, a.cls = b.cls → flEq a b = dictEq a.dict b.dict) ∧
  (∀ d1 d2 : List (String × Val), d1.length ≠ d2.length → dictEq d1 d2 = false) ∧
  (∀ (d1 d2 : List (String × Val)) k v, (k, v) ∈ d1 → d2.find? (·.1 == k) = none →
    dictEq d1 d2 = false) ∧
  (∀ (d1 d2 : List (String × Val)) k v k' v2, (k, v) ∈ d1 → d2.find? (·.1 == k) = some (k', v2) →
    v.pyEq v2 = false → dictEq d1 d2 = false) ∧
  (∀ d1 d2 : List (String × Val), d1.length = d2.length →
    (∀ k v, (k, v) ∈ d1 → ∃ k' v2, d2.find? (·.1 == k) = some (k', v2) ∧ v.pyEq v2 = true) →
    dictEq d1 d2 = true) ∧
  (∀ c n p n' p', flEq (flInit c n p) (flInit c n' p') = (n.pyEq n' && p.pyEq p')) ∧
  (∀ c n p n' p' k v, k ≠ "name" → k ≠ "path" →
    flEq (setAttr (flInit c n p) k v) (flInit c n' p') = false) ∧
  ∀ (hash : Val → PyE Int) (selfName selfPath : PyE Val),
    (∀ e, selfName = .error e → flHash hash selfName selfPath = .error e) ∧
    (∀ n e, selfName = .ok n → hash n = .error e → flHash hash selfName selfPath = .error e) ∧
    (∀ n a e, selfName = .ok n → hash n = .ok a → selfPath = .error e →
      flHash hash selfName selfPath = .error e) ∧
    (∀ n a p e, selfName = .ok n → hash n = .ok a → selfPath = .ok p → hash p = .error e →
      flHash hash selfName selfPath = .error e) ∧
    (∀ n a p b, selfName = .ok n → hash n = .ok a → selfPath = .ok p → hash p = .ok b →
      flHash hash selfName selfPath = .ok (ixor a b)) ∧
    ((∀ v w, v.pyEq w = true → hash v = hash w) → ∀ c n p n' p',
      flEq (flInit c n p) (flInit c n' p') = true →
      flHash hash (.ok n) (.ok p) = flHash hash (.ok n') (.ok p'))

theorem loaderEqHashRules_proven : LoaderEqHashRules := by
  refine ⟨fun c n p => ?_, fun o n p => ⟨?_, ?_, rfl, fun k h1 h2 => ?_⟩, fun a b h => by simp [flEq, h],
    fun a b h => by simp [flEq, h], fun d1 d2 h => by simp [dictEq, h],
    fun d1 d2 k v hm hf => ?_, fun d1 d2 k v k' v2 hm hf hv => ?_, fun d1 d2 hl hall => ?_,
    fun c n p n' p' => ?_, fun c n p n' p' k v h1 h2 => ?_, fun hash selfName selfPath =>
    ⟨fun e h => ?_, fun n e h hn => ?_, fun n a e h hn hp => ?_, fun n a p e h hn hp hh => ?_,
     fun n a p b h hn hp hh => ?_, fun hh c n p n' p' he => ?_⟩⟩
  · simp [flInit, flInitOn, setAttr, dictStore]
  · simp only [flInitOn]; rw [dictGet_setAttr_other _ _ _ _ (by decide), dictGet_setAttr_same]
  · simp only [flInitOn]; rw [dictGet_setAttr_same]
  · simp only [flInitOn]; rw [dictGet_setAttr_other _ _ _ _ h2, dictGet_setAttr_other _ _ _ _ h1]
  · simp only [dictEq, Bool.and_eq_false_iff]; right
    simp only [List.all_eq_false]; exact ⟨(k, v), hm, by simp [hf]⟩
  · simp only [dictEq, Bool.and_eq_false_iff]; right
    simp only [List.all_eq_false]; exact ⟨(k, v), hm, by simp [hf, hv]⟩
  · simp only [dictEq, hl, beq_self_eq_true, Bool.true_and, List.all_eq_true]
    intro x hx
    obtain ⟨k', v2, hf, hv⟩ := hall x.1 x.2 hx
    simp [hf, hv]
  · simp [flEq, flInit, flInitOn, setAttr, dictStore, dictEq]
  · simp [flEq, flInit, flInitOn, setAttr, dictStore, dictEq, Ne.symm h1, Ne.symm h2]
  · simp [flHash, h]
  · simp [flHash, h, hn]
  · simp [flHash, h, hn, hp]
  · simp [flHash, h, hn, hp, hh]
  · simp [flHash, h, hn, hp, hh]
  · simp [flEq, flInit, flInitOn, setAttr, dictStore, dictEq] at he
    simp [flHash, hh n n' he.1, hh p p' he.2]

end PyLean.ImportSys.Ext
