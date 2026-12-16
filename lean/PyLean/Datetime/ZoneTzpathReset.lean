import PyLean.Datetime.ZoneTzpathProps

/-!
# `find_tzfile`, `_reset_tzpath`, `reset_tzpath` and `load_tzdata`: whole-body properties
-/

namespace PyLean.Datetime.Zone.Tzpath

open PyLean PyLean.TextLibs.Path

theorem validate_ok_str (key : PV) (h : validate key testPath = .ok ()) : key.isb = false := by
  rw [validateExact_proven] at h
  obtain ⟨isb, s⟩ := key
  cases isb
  · rfl
  · exfalso
    by_cases ha : startsWithL s [47] = true
    · simp [ha] at h
    · simp only [ha] at h
      simp at h
      split at h
      · cases h
      · split at h <;> cases h

/-! ### `find_tzfile` -/

theorem findLoop_str (fs : Fs) (k : Str) :
    ∀ tzpath : List Str,
      findLoop fs ⟨false, k⟩ tzpath = .ok ((tzpath.map (fun sp => joinS sp k)).find? (isfileG fs))
  | [] => rfl
  | sp :: rest => by
    have ih := findLoop_str fs k rest
    by_cases hf : isfileG fs (joinS sp k) = true
    · simp [findLoop, liftPy, joinP_str, hf, bind, Except.bind, pure, Except.pure]
    · simp [findLoop, liftPy, joinP_str, hf, bind, Except.bind, ih]

/-- `find_tzfile(key)` (`_tzpath.py:78-86`): the exception of `_validate_tzfile_path(key)` if it
raises; otherwise the first `os.path.join(p, key)`, for `p` in `TZPATH` in order, that
`os.path.isfile` accepts, or `None`. -/
def FindExact : Prop :=
  ∀ (fs : Fs) (tzpath : List Str) (key : PV),
    findTzfile fs tzpath key =
      match validate key testPath with
      | .error e => .error e
      | .ok () => .ok ((tzpath.map (fun sp => joinS sp key.s)).find? (isfileG fs))

theorem findExact_proven : FindExact := by
  intro fs tzpath key
  cases hv : validate key testPath with
  | error e => simp [findTzfile, hv, bind, Except.bind]
  | ok u =>
    have hk := validate_ok_str key hv
    obtain ⟨isb, s⟩ := key
    simp at hk
    subst hk
    simp [findTzfile, hv, bind, Except.bind, findLoop_str]

/-! ### `_reset_tzpath`, `reset_tzpath` -/

theorem mapM_ok {α β ε : Type} (f : α → Except ε β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: t, h => by
    have ih := mapM_ok f g t (fun x hx => h x (by simp [hx]))
    simp [List.mapM_cons, h a (by simp), ih, bind, Except.bind, pure, Except.pure]

theorem mapM_err {α β ε : Type} (f : α → Except ε β) :
    ∀ (pre : List α) (it : α) (post : List α) (e : ε), (∀ x ∈ pre, ∃ v, f x = .ok v) →
      f it = .error e → (pre ++ it :: post).mapM f = .error e
  | [], it, post, e, _, he => by simp [List.mapM_cons, he, bind, Except.bind]
  | a :: t, it, post, e, hp, he => by
    obtain ⟨v, hv⟩ := hp a (by simp)
    have ih := mapM_err f t it post e (fun x hx => hp x (by simp [hx])) he
    simp [List.mapM_cons, hv, ih, bind, Except.bind]

theorem mustBeListMsg_eq (ty r : Str) :
    mustBeListMsg ty r = strOf "tzpaths must be a list or tuple, not " ++ ty ++ strOf ": " ++ r := by
  have : strOf "tzpaths must be a list or tuple, " ++ strOf "not " =
      strOf "tzpaths must be a list or tuple, not " := by decide
  simp [mustBeListMsg, ← this, List.append_assoc]

/-- What `_reset_tzpath(to, stacklevel)` (`_tzpath.py:5-32`) does, as the result (the new
`TZPATH`, which the global takes only on success) and the warnings issued:

* `None`: `PYTHONTZPATH` when it is set (even to `""`), else `sysconfig`'s `TZPATH` (or its
  exception), parsed by `_parse_python_tzpath` with this `stacklevel`;
* a `str` or `bytes`: `TypeError("tzpaths must be a list or tuple, not <type>: <repr>")`, or the
  exception of `repr`;
* not iterable: the exception of `iter`;
* an iterable: no warning; the first element whose `os.fspath` raises gives that exception;
  else the exception that ended the iteration; else a `TypeError` if some element converted to
  `bytes`, else a `ValueError` with the invalid-paths message for the relative elements if there
  is one, else the converted `str`s in order. -/
def ResetSpec (env : REnv) (to : ToArg) (sl : Int) (out : ZPy (List Str) × List Warn) : Prop :=
  match to with
  | .none =>
    (∀ v, env.environ = some v → out = parseTzpath env.warn (some v) sl) ∧
    (env.environ = none → ∀ e, env.configVar = .error e → out = (.error (.exc e), [])) ∧
    (env.environ = none → ∀ cv, env.configVar = .ok cv → out = parseTzpath env.warn cv sl)
  | .strBytes ty r =>
    out = ((match r with
      | .error e => .error (.exc e)
      | .ok rs => .error (typeErr (strOf "tzpaths must be a list or tuple, not " ++ ty ++
          strOf ": " ++ rs))), [])
  | .iterFail e => out = (.error (.exc e), [])
  | .iter items stop =>
    out.2 = [] ∧
    (∀ pre it post e, items = pre ++ it :: post → (∀ x ∈ pre, ∃ v, fspathI x = .ok v) →
      fspathI it = .error e → out.1 = .error e) ∧
    (∀ g : Item → PV, (∀ x ∈ items, fspathI x = .ok (g x)) →
      (∀ e, stop = some e → out.1 = .error (.exc e)) ∧
      (stop = none →
        ((∃ x ∈ items, (g x).isb = true) → out.1 = .error (typeErr elemsMsg)) ∧
        ((∀ x ∈ items, (g x).isb = false) → (∃ x ∈ items, isabsS (g x).s = false) →
          out.1 = .error (valueErr (msgHeader ++
            (relOf (items.map (fun x => (g x).s))).flatMap (indentPrefix ++ ·)))) ∧
        ((∀ x ∈ items, (g x).isb = false ∧ isabsS (g x).s = true) →
          out.1 = .ok (items.map (fun x => (g x).s)))))

def ResetExact : Prop :=
  ∀ (env : REnv) (to : ToArg) (sl : Int), ResetSpec env to sl (resetTzpath env to sl)

theorem resetExact_proven : ResetExact := by
  intro env to sl
  cases to with
  | none =>
    refine ⟨fun v hv => ?_, fun hn e he => ?_, fun hn cv hc => ?_⟩
    · simp [resetTzpath, hv]
    · simp [resetTzpath, hn, he]
    · simp [resetTzpath, hn, hc]
  | strBytes ty r =>
    cases r <;> simp [ResetSpec, resetTzpath, mustBeListMsg_eq]
  | iterFail e => rfl
  | iter items stop =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [resetTzpath]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    · intro pre it post e hi hp he
      subst hi
      simp [resetTzpath, fspathAll, mapM_err fspathI pre it post e hp he]
    · intro g hg
      have hm := mapM_ok fspathI g items hg
      refine ⟨fun e he => ?_, fun hs => ⟨fun hb => ?_, fun hstr hrel => ?_, fun hall => ?_⟩⟩
      · simp [resetTzpath, fspathAll, hm, he]
      · subst hs
        obtain ⟨x, hx, hxb⟩ := hb
        have : (items.map g).all (fun p => !p.isb) = false := by
          rw [List.all_eq_false]; exact ⟨g x, List.mem_map_of_mem hx, by simp [hxb]⟩
        simp [resetTzpath, fspathAll, hm, this]
      · subst hs
        have h1 : (items.map g).all (fun p => !p.isb) = true := by
          rw [List.all_eq_true]; intro p hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          simp [hstr x hx]
        have h2 : (items.map (fun x => (g x).s)).all isabsS = false := by
          obtain ⟨x, hx, hxa⟩ := hrel
          rw [List.all_eq_false]
          exact ⟨(g x).s, List.mem_map_of_mem hx, by simp [hxa]⟩
        have hmsg := invalidMsgExact_proven (items.map (fun x => (g x).s))
        rw [h2] at hmsg
        simp only [Bool.false_eq_true, ↓reduceIte] at hmsg
        simp [resetTzpath, fspathAll, hm, h1, hrel, Function.comp_def, hmsg]
      · subst hs
        have h1 : (items.map g).all (fun p => !p.isb) = true := by
          rw [List.all_eq_true]; intro p hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          simp [(hall x hx).1]
        have hn : ¬∃ x, x ∈ items ∧ isabsS (g x).s = false := by
          rintro ⟨x, hx, hxa⟩
          simp [(hall x hx).2] at hxa
        simp [resetTzpath, fspathAll, hm, h1, hn]

/-- `reset_tzpath(to)` (`_tzpath.py:35-40`) behaves as `ResetSpec` with `stacklevel` 4: a
warning it issues names the caller of `reset_tzpath`. -/
def ResetPublicExact : Prop :=
  ∀ (env : REnv) (to : ToArg), ResetSpec env to 4 (resetTzpathPublic env to)

theorem resetPublicExact_proven : ResetPublicExact := fun env to => resetExact_proven env to 4

/-! ### `load_tzdata` -/

def notFoundOf (key : Str) : ZErr := zoneNotFound (strOf "No time zone found with key " ++ key)

/-- `load_tzdata(key)` (`_common.py:4-29`): with `package_name` the components of
`key.split("/")` but the last, joined with `.` after `"tzdata.zoneinfo"`, and `resource_name`
the last component, the calls `files`, `joinpath`, `is_dir` and `open("rb")` run in order; the
opened file is returned; a directory gives `ZoneInfoNotFoundError("No time zone found with key
<key>")`, as does an exception of any of them that is an `ImportError`, `FileNotFoundError`,
`UnicodeEncodeError` or `IsADirectoryError` (or a subclass); any other exception propagates. -/
def LoadExact : Prop :=
  ∀ (env : LEnv) (key : Str),
    let pkg := pkgOf key
    let res := resOf key
    let fail (e : ZExc) : ZPy Nat :=
      if e.mro.contains "ImportError" || e.mro.contains "FileNotFoundError" ||
        e.mro.contains "UnicodeEncodeError" || e.mro.contains "IsADirectoryError"
      then .error (notFoundOf key) else .error (.exc e)
    loadTzdata env key =
      match env.files pkg, env.joinpath pkg res, env.isDir pkg res, env.openRb pkg res with
      | some e, _, _, _ => fail e
      | none, some e, _, _ => fail e
      | none, none, .error e, _ => fail e
      | none, none, .ok true, _ => .error (notFoundOf key)
      | none, none, .ok false, .error e => fail e
      | none, none, .ok false, .ok h => .ok h

theorem loadExact_proven : LoadExact := by
  intro env key
  simp only [loadTzdata]
  rcases h1 : env.files (pkgOf key) with _ | e1 <;>
  rcases h2 : env.joinpath (pkgOf key) (resOf key) with _ | e2 <;>
  rcases h3 : env.isDir (pkgOf key) (resOf key) with e3 | d <;>
  rcases h4 : env.openRb (pkgOf key) (resOf key) with e4 | fh <;>
  (try cases d) <;>
  simp_all [loadBody, pkgOf, resOf, ldCaught, ZErr.isa, notFoundOf, isADirErr, mkExc, bind,
    Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

example : pkgOf (strOf "America/Argentina/Buenos_Aires") = strOf "tzdata.zoneinfo.America.Argentina" ∧
    resOf (strOf "America/Argentina/Buenos_Aires") = strOf "Buenos_Aires" := by decide +kernel
example : pkgOf (strOf "UTC") = strOf "tzdata.zoneinfo" ∧ resOf (strOf "UTC") = strOf "UTC" := by
  decide +kernel
example : pkgOf (strOf "a/") = strOf "tzdata.zoneinfo.a" ∧ resOf (strOf "a/") = [] := by
  decide +kernel
example : pkgOf [] = strOf "tzdata.zoneinfo" ∧ resOf [] = [] := by decide +kernel

end PyLean.Datetime.Zone.Tzpath
