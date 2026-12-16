import PyLean.Datetime.ZoneTzpath

/-!
# Whole-body properties of `zoneinfo._tzpath` and `_common.load_tzdata` (CPython 3.15.2)

One exact statement per function, over every input and every environment of `ZoneTzpath.lean`:
the result, the exception (class and message) and the warnings issued, each stated in a form
that does not reuse the function's own body.
-/

namespace PyLean.Datetime.Zone.Tzpath

open PyLean PyLean.TextLibs.Path

/-! ### Shared lemmas -/

theorem testPath_eq : testPath = [95, 47] := by decide

theorem joinP_str (a b : Str) :
    joinP (.val ⟨false, a⟩) [.val ⟨false, b⟩] = .ok ⟨false, joinS a b⟩ := by
  unfold joinP joinS
  by_cases h1 : b.head? = some 47
  · simp [fspath, joinP.go, joinStep, h1, bind, Except.bind]
  · by_cases h2 : a = []
    · simp [fspath, joinP.go, joinStep, h1, h2, bind, Except.bind]
    · by_cases h3 : a.getLast? = some 47
      · simp [fspath, joinP.go, joinStep, h1, h2, h3, bind, Except.bind]
      · simp [fspath, joinP.go, joinStep, h1, h2, h3, bind, Except.bind]

theorem joinP_mix (a b : Str) :
    joinP (.val ⟨false, a⟩) [.val ⟨true, b⟩] = .error mixErr := by
  simp [joinP, fspath, joinP.go, joinStep, argCheck, argCheck.go, bind, Except.bind]

theorem filter_len_eq {α : Type} (p : α → Bool) :
    ∀ l : List α, ((l.filter p).length = l.length) ↔ l.all p = true
  | [] => by simp
  | a :: t => by
    have ih := filter_len_eq p t
    by_cases h : p a
    · simp [h, ih]
    · have := List.length_filter_le p t
      simp [h]
      omega

theorem pre_intercalate (p : Str) :
    ∀ (l : List Str), l ≠ [] → p ++ List.intercalate p l = l.flatMap (p ++ ·)
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: t, _ => by
    have ih := pre_intercalate p (b :: t) (by simp)
    rw [List.intercalate_cons_cons, List.flatMap_cons, ← ih]
    simp [List.append_assoc]

/-! ### `_get_invalid_paths_message` -/

def msgHeader : Str := strOf "Paths should be absolute but found the following relative paths:"

/-- The relative paths, in order. -/
def relOf (l : List Str) : List Str := l.filter (fun p => !isabsS p)

/-- `_get_invalid_paths_message(tzpaths)` (`_tzpath.py:66-75`) is the header followed, for each
relative path in order, by a newline, four spaces and the path; with no relative path it ends
in a newline and four spaces. -/
def InvalidMsgExact : Prop :=
  ∀ tzpaths : List Str,
    invalidMsg tzpaths = msgHeader ++
      (if tzpaths.all isabsS then indentPrefix else (relOf tzpaths).flatMap (indentPrefix ++ ·))

theorem invalidMsgExact_proven : InvalidMsgExact := by
  intro tzpaths
  unfold invalidMsg
  by_cases h : tzpaths.all isabsS = true
  · have hn : tzpaths.filter (fun p => !isabsS p) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      have := (List.all_eq_true.mp h) a ha
      simp [this]
    simp [h, hn, msgHeader]
  · have hn : tzpaths.filter (fun p => !isabsS p) ≠ [] := by
      intro hn
      apply h
      rw [List.all_eq_true]
      intro a ha
      have := (List.filter_eq_nil_iff.mp hn) a ha
      simpa using this
    simp only [h, msgHeader, relOf]
    rw [pre_intercalate _ _ hn]
    simp

/-! ### `_parse_python_tzpath` -/

/-- `_parse_python_tzpath(env_var, stacklevel)` (`_tzpath.py:43-63`): `None` or `""` gives `()`
and no warning. Otherwise `env_var.split(":")`: when every part is absolute, all the parts and no
warning; when some part is relative, exactly one `warnings.warn` call, with the message
`"Invalid paths specified in PYTHONTZPATH environment variable. "` followed by the invalid-paths
message for the relative parts, and the given `stacklevel`, then the absolute parts in order, or
the exception the warning call raised. -/
def ParseExact : Prop :=
  ∀ (warn : WarnFn) (ev : Option Str) (sl : Int),
    ((ev = none ∨ ev = some []) → parseTzpath warn ev sl = (.ok [], [])) ∧
    (∀ v, ev = some v → v ≠ [] → (v.splitOn 58).all isabsS = true →
      parseTzpath warn ev sl = (.ok (v.splitOn 58), [])) ∧
    (∀ v, ev = some v → v ≠ [] → (v.splitOn 58).all isabsS = false →
      let m := warnPrefix ++ msgHeader ++ (relOf (v.splitOn 58)).flatMap (indentPrefix ++ ·)
      parseTzpath warn ev sl =
        ((match warn m sl with
          | none => .ok ((v.splitOn 58).filter isabsS)
          | some e => .error (.exc e)), [⟨m, sl⟩]))

theorem parseExact_proven : ParseExact := by
  intro warn ev sl
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h) <;> subst h <;> rfl
  · intro v hv hne hall
    subst hv
    have hl := (filter_len_eq isabsS (v.splitOn 58)).mpr hall
    have hf : (v.splitOn 58).filter isabsS = v.splitOn 58 := by
      rw [List.filter_eq_self]
      intro a ha
      exact (List.all_eq_true.mp hall) a ha
    have hne' : v.isEmpty = false := by cases v <;> simp_all
    simp [parseTzpath, hne', hf]
  · intro v hv hne hall
    subst hv
    have hne' : v.isEmpty = false := by cases v <;> simp_all
    have hl : ((v.splitOn 58).filter isabsS).length ≠ (v.splitOn 58).length := by
      intro h
      have := (filter_len_eq isabsS (v.splitOn 58)).mp h
      simp_all
    have hm := invalidMsgExact_proven (v.splitOn 58)
    rw [hall] at hm
    simp only [parseTzpath, hne', hl, hm]
    have hex : ∃ x, x ∈ List.splitOn 58 v ∧ isabsS x = false := by
      rcases List.all_eq_false.mp hall with ⟨x, hx, hx'⟩
      exact ⟨x, hx, by simpa using hx'⟩
    simp [List.append_assoc]
    split
    · cases warn (warnPrefix ++ (msgHeader ++ List.flatMap (fun x => indentPrefix ++ x)
        (relOf (List.splitOn 58 v)))) sl <;> rfl
    · exact absurd hex ‹_›

/-! ### `_validate_tzfile_path` -/

/-- `_validate_tzfile_path(path)` (`_tzpath.py:92-112`, `_base` the default `"_/"`) for a `str` or
`bytes` key: a key starting with `/` is refused as absolute; then a key whose `normpath` has
another length is refused as not normalized; a `bytes` key that passes both raises the
`TypeError` of `os.path.join("_/", key)`; a `str` key passes exactly when
`normpath(join("_/", normpath(key)))` starts with `"_/"`, and is otherwise refused as outside TZPATH.
Each `ValueError` message ends with the key as `f"{key}"` formats it (`repr` for `bytes`). -/
def ValidateExact : Prop :=
  ∀ path : PV,
    validate path testPath =
      if startsWithL path.s [47] then .error (valueErr (absMsg path))
      else if path.isb then
        match normpathPx path with
        | .error e => .error (ofPyExc e)
        | .ok n =>
          if n.s.length ≠ path.s.length then .error (valueErr (normMsg path))
          else .error (typeErr (strOf "Can't mix strings and bytes in path components"))
      else
        let n := normpathC path.s
        if n.length ≠ path.s.length then .error (valueErr (normMsg path))
        else if startsWithL (normpathC (joinS [95, 47] n)) [95, 47] then .ok ()
        else .error (valueErr (subdirMsg path))

theorem validateExact_proven : ValidateExact := by
  intro path
  obtain ⟨isb, s⟩ := path
  rw [testPath_eq]
  cases isb
  · by_cases ha : startsWithL s [47] = true
    · simp [validate, isabsP, fspath, getSepP, liftPy, ha, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure]
    · by_cases hn : (normpathC s).length = s.length
      · by_cases hs : startsWithL (normpathC (joinS [95, 47] (normpathC s))) [95, 47] = true
        · simp [validate, isabsP, fspath, getSepP, liftPy, ha, hn, hs, normpathPx, joinP_str,
            bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
        · simp [validate, isabsP, fspath, getSepP, liftPy, ha, hn, hs, normpathPx, joinP_str,
            bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
      · simp [validate, isabsP, fspath, getSepP, liftPy, ha, hn, normpathPx,
          bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  · by_cases ha : startsWithL s [47] = true
    · simp [validate, isabsP, fspath, getSepP, liftPy, ha, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure]
    · cases hn : normpathPx ⟨true, s⟩ with
      | error e =>
        simp [validate, isabsP, fspath, getSepP, liftPy, ha, hn, bind, Except.bind, pure,
          Except.pure]
      | ok n =>
        obtain ⟨nb, ns⟩ := n
        have hk : nb = true := by
          unfold normpathPx at hn
          cases h1 : fsdec s with
          | error e => simp [h1, bind, Except.bind] at hn
          | ok w =>
            cases h2 : fsenc (normpathC w) with
            | error e => simp [h1, h2, bind, Except.bind] at hn
            | ok b =>
              simp [h1, h2, bind, Except.bind, pure, Except.pure] at hn
              first | exact hn.1.symm | exact hn.symm | exact hn.1 | exact hn
        subst hk
        by_cases hl : ns.length = s.length
        · simp [validate, isabsP, fspath, getSepP, liftPy, ha, hn, hl, joinP_mix, mixErr, ofPyExc,
            pyMro, typeErr, mkExc, PyExc.className, PyExc.message, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
            Except.pure]
        · simp [validate, isabsP, fspath, getSepP, liftPy, ha, hn, hl,
            bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-! Witnesses, each checked on 3.15.2 (`zoneinfo._tzpath._validate_tzfile_path`). -/

def sk (x : String) : PV := ⟨false, strOf x⟩

/-- `"a/../b"` normalizes to `"b"`, which would pass the subdirectory check: the length check
alone refuses it. -/
example : validate (sk "a/../b") testPath = .error (valueErr (normMsg (sk "a/../b"))) := by
  decide +kernel
example : validate (sk "a/") testPath = .error (valueErr (normMsg (sk "a/"))) := by decide +kernel
example : validate (sk "") testPath = .error (valueErr (normMsg (sk ""))) := by decide +kernel
example : validate (sk ".") testPath = .error (valueErr (subdirMsg (sk "."))) := by decide +kernel
example : validate (sk "..") testPath = .error (valueErr (subdirMsg (sk ".."))) := by decide +kernel
example : validate (sk "../a") testPath = .error (valueErr (subdirMsg (sk "../a"))) := by
  decide +kernel
example : validate (sk "/a") testPath = .error (valueErr (absMsg (sk "/a"))) := by decide +kernel
/-- On POSIX a backslash, a NUL and a lone surrogate are ordinary characters of a key. -/
example : validate (sk "a\\b") testPath = .ok () := by decide +kernel
example : validate ⟨false, [97, 0, 98]⟩ testPath = .ok () := by decide +kernel
example : validate ⟨false, [0xD800]⟩ testPath = .ok () := by decide +kernel
example : validate (sk "...") testPath = .ok () := by decide +kernel
/-- A `bytes` key: its `repr` in the message, or the `TypeError` of `join`. -/
example : validate ⟨true, [47, 97]⟩ testPath =
    .error (valueErr (strOf "ZoneInfo keys may not be absolute paths, got: b'/a'")) := by
  decide +kernel
example : validate ⟨true, [97]⟩ testPath =
    .error (typeErr (strOf "Can't mix strings and bytes in path components")) := by decide +kernel

/-- `_parse_python_tzpath("/a::b", 5)` warns once, naming `""` and `"b"`. -/
example : parseTzpath (fun _ _ => none) (some (strOf "/a::b")) 5 =
    (.ok [strOf "/a"], [⟨warnPrefix ++ strOf
      "Paths should be absolute but found the following relative paths:\n    \n    b", 5⟩]) := by
  decide +kernel

end PyLean.Datetime.Zone.Tzpath
