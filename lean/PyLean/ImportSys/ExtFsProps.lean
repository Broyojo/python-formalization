import PyLean.ImportSys.ExtFs
import PyLean.ImportSys.CachePathProps

/-!
Properties of the file-system helpers of `Lib/importlib/_bootstrap_external.py`
(`ImportSys/ExtFs.lean`). Each statement quantifies over every `_os` (every outcome of every
call) and every argument; the comment above it lists the branches of the body and the clause
that fixes each.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-! ### `_make_relax_case` -/

/-- `_make_relax_case()`, `:60-74`, then a call of the closure it returns, for every
`sys.platform`, `sys.flags.ignore_environment` and `_os.environ`. Branches:
* `:61` false (platform starts with none of cygwin, darwin, ios, tvos, watchos, win): the closure
  returns `False` whatever the flags and environment (clause 1);
* `:61` true, `:62` true (starts with `win`): key `'PYTHONCASEOK'` as `str` (clause 2);
* `:61` true, `:62` false: key `b'PYTHONCASEOK'` (clause 3);
* the closure, `:68-69`: `not ignore_environment and key in _os.environ` (clauses 2-3, with both
  values of each operand).
So `linux` never relaxes, `darwin`, `ios` and `cygwin` use the bytes key and `win32` the str
key. -/
def MakeRelaxCase : Prop :=
  (∀ plat, startsWithAny plat caseInsensitive = false →
    ∀ ig inEnv, relaxCase (makeRelaxCase plat) ig inEnv = false) ∧
  (∀ plat, startsWithAny plat caseInsensitive = true → "win".isPrefixOf plat = true →
    ∀ ig inEnv, relaxCase (makeRelaxCase plat) ig inEnv = (!ig && inEnv (.str "PYTHONCASEOK"))) ∧
  (∀ plat, startsWithAny plat caseInsensitive = true → "win".isPrefixOf plat = false →
    ∀ ig inEnv, relaxCase (makeRelaxCase plat) ig inEnv =
      (!ig && inEnv (.bytes "PYTHONCASEOK")))

theorem makeRelaxCase_proven : MakeRelaxCase := by
  refine ⟨fun plat h ig inEnv => ?_, fun plat h hw ig inEnv => ?_, fun plat h hw ig inEnv => ?_⟩
  · simp only [makeRelaxCase, h, Bool.false_eq_true, ↓reduceIte, relaxCase]
  all_goals
    have hs : startsWithAny plat caseInsensitiveStrKey = "win".isPrefixOf plat := by
      simp [startsWithAny, caseInsensitiveStrKey]
    simp only [makeRelaxCase, h, hs, hw, Bool.false_eq_true, ↓reduceIte, relaxCase]

/-! ### `_path_stat`, `_path_is_mode_type`, `_path_isfile`, `_path_isdir` -/

/-- `_path_is_mode_type(path, mode)` (`:155-161`) through `_path_stat` (`:145-152`,
`_os.stat(path)`), and its two callers, for every `_os`, path and mode. Branches of
`_path_is_mode_type`:
* `stat` returns: `(st_mode & 0o170000) == mode` (clause 1);
* `stat` raises an `OSError`: `False` (clause 2);
* `stat` raises anything else: it propagates (clause 3).
`_path_isfile` (`:164-166`) is the same with `mode = 0o100000` (clauses 4-6, stated on `stat`
directly). `_path_isdir` (`:169-173`): a non-empty path is tested for `0o040000` (clauses 7-9);
an empty path calls `_os.getcwd()` first, whose exception propagates whatever its class
(clause 10), and otherwise tests the working directory, which is what gets stat'ed (clause 11). -/
def PathModeType : Prop :=
  ∀ (fs : FS) (p : UStr) (mode : Nat),
    (∀ st, fs.stat p = .ok st → pathIsModeType fs p mode = .ok ((st.mode &&& 0o170000) == mode)) ∧
    (∀ e, fs.stat p = .error e → isOSError e = true → pathIsModeType fs p mode = .ok false) ∧
    (∀ e, fs.stat p = .error e → isOSError e = false → pathIsModeType fs p mode = .error e) ∧
    (∀ st, fs.stat p = .ok st → pathIsfile fs p = .ok ((st.mode &&& 0o170000) == 0o100000)) ∧
    (∀ e, fs.stat p = .error e → isOSError e = true → pathIsfile fs p = .ok false) ∧
    (∀ e, fs.stat p = .error e → isOSError e = false → pathIsfile fs p = .error e) ∧
    (p ≠ [] → ∀ st, fs.stat p = .ok st →
      pathIsdir fs p = .ok ((st.mode &&& 0o170000) == 0o040000)) ∧
    (p ≠ [] → ∀ e, fs.stat p = .error e → isOSError e = true → pathIsdir fs p = .ok false) ∧
    (p ≠ [] → ∀ e, fs.stat p = .error e → isOSError e = false → pathIsdir fs p = .error e) ∧
    (∀ e, fs.getcwd = .error e → pathIsdir fs [] = .error e) ∧
    (∀ c, fs.getcwd = .ok c → pathIsdir fs [] = pathIsModeType fs c 0o040000)

theorem pathModeType_proven : PathModeType := by
  intro fs p mode
  refine ⟨fun st h => ?_, fun e h ho => ?_, fun e h ho => ?_, fun st h => ?_, fun e h ho => ?_,
    fun e h ho => ?_, fun hp st h => ?_, fun hp e h ho => ?_, fun hp e h ho => ?_,
    fun e h => ?_, fun c h => ?_⟩ <;>
    simp_all [pathIsModeType, pathStat, pathIsfile, pathIsdir]

/-! ### `_path_isabs`, `_path_abspath` -/

/-- `_path_abspath(path)` (`:190-197`) with the POSIX `_path_isabs` (`:185-187`,
`path.startswith('/')`), for every `_os` and str path. Branches:
* `_path_isabs` true (the path starts with `/`): the path is returned and `getcwd` is not called,
  so its failure does not matter (clause 1);
* `_path_isabs` false (empty, or another first character): one leading `./` is removed
  (`removeprefix`, `:193-194`, clause 3 with it, clause 4 without), then
  `_path_join(_os.getcwd(), path)`; `getcwd`'s exception propagates (clause 2). -/
def PathAbspath : Prop :=
  ∀ (fs : FS),
    (∀ r, pathAbspathFs fs (SEP :: r) = .ok (SEP :: r)) ∧
    (∀ p e, p.head? ≠ some SEP → fs.getcwd = .error e → pathAbspathFs fs p = .error e) ∧
    (∀ r c, fs.getcwd = .ok c → pathAbspathFs fs (DOT :: SEP :: r) = .ok (pathJoin [c, r])) ∧
    (∀ p c, p.head? ≠ some SEP → ¬ [DOT, SEP].IsPrefix p → fs.getcwd = .ok c →
      pathAbspathFs fs p = .ok (pathJoin [c, p]))

theorem pathAbspath_proven : PathAbspath := by
  intro fs
  refine ⟨fun r => ?_, fun p e hp he => ?_, fun r c hc => ?_, fun p c hp hpre hc => ?_⟩
  · simp [pathAbspathFs, pathAbspath, pathIsabs]
  · have : pathIsabs p = false := by simpa [pathIsabs] using hp
    simp [pathAbspathFs, pathAbspath, this, he]
  · simp [pathAbspathFs, pathAbspath, pathIsabs, removePrefix, hc, SEP, DOT]
  · have : pathIsabs p = false := by simpa [pathIsabs] using hp
    have h2 : List.isPrefixOf [DOT, SEP] p = false := by
      cases h : List.isPrefixOf [DOT, SEP] p
      · rfl
      · exact absurd (List.isPrefixOf_iff_prefix.mp h) hpre
    simp [pathAbspathFs, pathAbspath, this, removePrefix, h2, hc]

/-! ### `_calc_mode` -/

/-- `_calc_mode(path)`, `:370-379`, for every `_os` and path. Branches: `stat` returns, giving
`st_mode | 0o200` (clause 1); `stat` raises an `OSError`, giving `0o666 | 0o200 = 0o666`
(clause 2); `stat` raises anything else, which propagates (clause 3). -/
def CalcMode : Prop :=
  ∀ (fs : FS) (p : UStr),
    (∀ st, fs.stat p = .ok st → calcMode fs p = .ok (st.mode ||| 0o200)) ∧
    (∀ e, fs.stat p = .error e → isOSError e = true → calcMode fs p = .ok 0o666) ∧
    (∀ e, fs.stat p = .error e → isOSError e = false → calcMode fs p = .error e)

theorem calcMode_proven : CalcMode := by
  intro fs p
  refine ⟨fun st h => ?_, fun e h ho => ?_, fun e h ho => ?_⟩
  · simp [calcMode, pathStat, h]
  · simp [calcMode, pathStat, h, ho]
  · simp [calcMode, pathStat, h, ho]

/-! ### `_write_atomic` -/

/-- `_write_atomic(path, data, mode)`, `:200-219`, for every outcome of each call and every
path, `id(path)` and mode; `T = f'{path}.{id(path)}'` and `M = mode & 0o666`. Branches:
* `_os.open(T, O_EXCL|O_CREAT|O_WRONLY, M)` raises (outside the `try`): it propagates and
  nothing else is called, not even `unlink`, for every exception class (clause 1);
* writing through `_io.open(fd, 'wb')` raises an `OSError` (clause 2), or `_os.replace(T, path)`
  does (clause 3): `_os.unlink(T)` is called; when it succeeds or raises an `OSError` the first
  error is re-raised (`:216-219`), when it raises anything else that propagates instead;
* writing or `replace` raises a non-`OSError`: it propagates with no `unlink` (clause 4);
* everything succeeds: open, write, replace, in that order, and `None` (clause 5). -/
def WriteAtomic : Prop :=
  ∀ (w : WFS) (path : UStr) (idp mode : Nat),
    let T := path ++ [DOT] ++ natStr idp
    let M := mode &&& 0o666
    (∀ e, w.open_ T M = .error e → writeAtomic w path idp mode = ([.open_ T M], .error e)) ∧
    (w.open_ T M = .ok () → ∀ e, w.write = .error e → isOSError e = true →
      (∀ e2, w.unlink T = .error e2 → writeAtomic w path idp mode =
        ([.open_ T M, .write, .unlink T], .error (if isOSError e2 then e else e2))) ∧
      (w.unlink T = .ok () → writeAtomic w path idp mode =
        ([.open_ T M, .write, .unlink T], .error e))) ∧
    (w.open_ T M = .ok () → w.write = .ok () → ∀ e, w.replace T path = .error e →
      isOSError e = true →
      (∀ e2, w.unlink T = .error e2 → writeAtomic w path idp mode =
        ([.open_ T M, .write, .replace T path, .unlink T],
          .error (if isOSError e2 then e else e2))) ∧
      (w.unlink T = .ok () → writeAtomic w path idp mode =
        ([.open_ T M, .write, .replace T path, .unlink T], .error e))) ∧
    (w.open_ T M = .ok () → ∀ e, isOSError e = false →
      (w.write = .error e → writeAtomic w path idp mode = ([.open_ T M, .write], .error e)) ∧
      (w.write = .ok () → w.replace T path = .error e →
        writeAtomic w path idp mode = ([.open_ T M, .write, .replace T path], .error e))) ∧
    (w.open_ T M = .ok () → w.write = .ok () → w.replace T path = .ok () →
      writeAtomic w path idp mode = ([.open_ T M, .write, .replace T path], .ok ()))

theorem writeAtomic_proven : WriteAtomic := by
  intro w path idp mode T M
  refine ⟨fun e h => ?_, fun ho e hw he => ⟨fun e2 hu => ?_, fun hu => ?_⟩,
    fun ho hw e hr he => ⟨fun e2 hu => ?_, fun hu => ?_⟩,
    fun ho e he => ⟨fun hw => ?_, fun hw hr => ?_⟩, fun ho hw hr => ?_⟩
  · simp only [writeAtomic, T, M] at *; simp only [h]
  · simp only [writeAtomic, T, M] at *; simp only [ho, hw, he, hu, ↓reduceIte, List.cons_append, List.nil_append]
  · simp only [writeAtomic, T, M] at *; simp only [ho, hw, he, hu, ↓reduceIte, List.cons_append, List.nil_append]
  · simp only [writeAtomic, T, M] at *; simp only [ho, hw, hr, he, hu, ↓reduceIte, List.cons_append, List.nil_append]
  · simp only [writeAtomic, T, M] at *; simp only [ho, hw, hr, he, hu, ↓reduceIte, List.cons_append, List.nil_append]
  · simp only [writeAtomic, T, M] at *; simp only [ho, hw, he, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeAtomic, T, M] at *; simp only [ho, hw, hr, he, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeAtomic, T, M] at *; simp only [ho, hw, hr]

end PyLean.ImportSys.Ext
