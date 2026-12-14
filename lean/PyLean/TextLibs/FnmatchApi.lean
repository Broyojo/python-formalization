import PyLean.TextLibs.FnmatchLatin

/-! `_compile_pattern`, `fnmatchcase`, `fnmatch`, `filter` and `filterfalse`, whole bodies, in terms
of `globRe` (what `translate` returns, `FnmatchTranslate`), the callbacks `re.compile` (`cp`) and
`Pattern.match` (`mt`), and `os.fspath` (what `posixpath.normcase` is, reviewed `PxNormcaseSpec`). -/

namespace PyLean.TextLibs.Fnmatch

open PyLean
open PyLean.TextLibs.Path (PV PathArg normcaseP fspath)

set_option linter.unusedSimpArgs false

/-! ### `_compile_pattern` -/

/-- `_compile_pattern(pat)`: `re.compile` gets exactly `translate(pat)` (for a `bytes`, the
translation of its ISO-8859-1 decoding, encoded back, each byte its code point), and its result is
the value; its error passes through. An unhashable object fails in the cache's `hash()` before
anything else; another object without `__len__` fails in `translate`. -/
def CompileSpec : Prop :=
  ∀ (M : Type) (cp : PV → Py M),
    (∀ s : S, compilePattern cp (.str s) = cp ⟨false, globRe s⟩) ∧
    (∀ b : S, Lt256 b → compilePattern cp (.bytes b) = cp ⟨true, globRe b⟩) ∧
    (∀ cls, compilePattern cp (.other cls false) = .error (.typeError s!"unhashable type: '{cls}'")) ∧
    (∀ cls, compilePattern cp (.other cls true) =
      .error (.typeError s!"object of type '{cls}' has no len()"))

theorem compileSpec_proven : CompileSpec := by
  intro M cp
  refine ⟨fun s => ?_, fun b hb => ?_, fun _ => rfl, fun _ => rfl⟩
  · show (do let res ← translate (.str s); cp ⟨false, res⟩) = _
    rw [translateSpec_proven.1 s]; rfl
  · show (do let resStr ← translateStr b; let res ← latin1Encode resStr; cp ⟨true, res⟩) = _
    rw [translateStr_spec b]
    simp only [bind, Except.bind]
    rw [latin1Encode_ok _ (lt_globRe b hb)]

/-! ### `fnmatchcase` -/

/-- `fnmatchcase(name, pat)`: `match(name)` on what `re.compile(translate(pat))` returns, with
every error in order (the cache's `hash`, `translate`, `re.compile`, `match`). -/
def FnmatchcaseSpec : Prop :=
  ∀ (M N : Type) (cp : PV → Py M) (mt : M → N → Py Bool) (name : N),
    (∀ s : S, fnmatchcase cp mt name (.str s) = (cp ⟨false, globRe s⟩ >>= fun m => mt m name)) ∧
    (∀ b : S, Lt256 b → fnmatchcase cp mt name (.bytes b) = (cp ⟨true, globRe b⟩ >>= fun m => mt m name)) ∧
    (∀ cls, fnmatchcase cp mt name (.other cls false) = .error (.typeError s!"unhashable type: '{cls}'")) ∧
    (∀ cls, fnmatchcase cp mt name (.other cls true) =
      .error (.typeError s!"object of type '{cls}' has no len()"))

theorem fnmatchcaseSpec_proven : FnmatchcaseSpec := by
  intro M N cp mt name
  obtain ⟨h1, h2, h3, h4⟩ := compileSpec_proven M cp
  refine ⟨fun s => ?_, fun b hb => ?_, fun cls => ?_, fun cls => ?_⟩
  · unfold fnmatchcase; rw [h1]
  · unfold fnmatchcase; rw [h2 b hb]
  · unfold fnmatchcase; rw [h3]; rfl
  · unfold fnmatchcase; rw [h4]; rfl

/-! ### `fnmatch` -/

/-- `fnmatch(name, pat)` on Linux: `os.fspath(name)` first, then `os.fspath(pat)` (each error in
that order), then `match` of the normalized name on `re.compile(translate(pat))`, a `str` or
`bytes` pattern as it came. `bytes` hold bytes (type invariant). -/
def FnmatchSpec : Prop :=
  ∀ (M : Type) (cp : PV → Py M) (mt : M → PathArg → Py Bool) (name pat : PathArg),
    (∀ e, fspath name = .error e → fnmatch cp mt name pat = .error e) ∧
    (∀ v e, fspath name = .ok v → fspath pat = .error e → fnmatch cp mt name pat = .error e) ∧
    (∀ v p : PV, fspath name = .ok v → fspath pat = .ok p → (p.isb = true → Lt256 p.s) →
      fnmatch cp mt name pat = (cp ⟨p.isb, globRe p.s⟩ >>= fun m => mt m (.val v)))

theorem compile_patOf {M : Type} (cp : PV → Py M) (p : PV) (hp : p.isb = true → Lt256 p.s) :
    compilePattern cp (patOf p) = cp ⟨p.isb, globRe p.s⟩ := by
  obtain ⟨isb, s⟩ := p
  cases isb with
  | false => exact (compileSpec_proven M cp).1 s
  | true => exact (compileSpec_proven M cp).2.1 s (hp rfl)

theorem fnmatchSpec_proven : FnmatchSpec := by
  intro M cp mt name pat
  refine ⟨fun e he => ?_, fun v e hv he => ?_, fun v p hv hp hb => ?_⟩
  · simp [fnmatch, fnmatchG, normcaseP, he, bind, Except.bind]
  · simp [fnmatch, fnmatchG, normcaseP, hv, he, bind, Except.bind]
  · simp only [fnmatch, fnmatchG, normcaseP, hv, hp, bind, Except.bind, fnmatchcase]
    rw [compile_patOf cp p hb]

/-! ### `filter` and `filterfalse` -/

theorem keepLoop_all (test : PathArg → Py Bool) (keep : Bool) (stop : Option PyExc) (b : PathArg → Bool) :
    ∀ (xs acc : List PathArg), (∀ x ∈ xs, test x = .ok (b x)) →
      keepLoop test keep stop xs acc = (match stop with
        | none => .ok (acc ++ xs.filter (fun x => b x == keep))
        | some e => .error e)
  | [], acc, _ => by cases stop <;> simp [keepLoop]
  | x :: xs, acc, h => by
    have hx := h x (by simp)
    simp only [keepLoop, hx, bind, Except.bind]
    rw [keepLoop_all test keep stop b xs _ (fun y hy => h y (by simp [hy]))]
    cases stop <;> by_cases hk : b x = keep <;> simp [hk, List.filter_cons]

theorem keepLoop_err (test : PathArg → Py Bool) (keep : Bool) (stop : Option PyExc) (e : PyExc)
    (x : PathArg) (post : List PathArg) (hx : test x = .error e) :
    ∀ (pre acc : List PathArg), (∀ y ∈ pre, ∃ r, test y = .ok r) →
      keepLoop test keep stop (pre ++ x :: post) acc = .error e
  | [], acc, _ => by simp [keepLoop, hx, bind, Except.bind]
  | y :: pre, acc, h => by
    obtain ⟨r, hr⟩ := h y (by simp)
    simp only [List.cons_append, keepLoop, hr, bind, Except.bind]
    exact keepLoop_err test keep stop e x post hx pre _ (fun z hz => h z (by simp [hz]))

/-- `filter(names, pat)` for either value of `os.path is posixpath` and any `os.path.normcase`
(`nc`): the pattern's `normcase` error, then `re.compile`'s, then `iter(names)`'s; then, with
`test(name)` being `match(name)` (posix) or `match(normcase(name))`, the names whose test is true in
order when every test succeeds (then the iterator's own error, if it raises at the end), else the
first test's error. On Linux `filter` is the posix case with `posixpath.normcase`. -/
def FilterSpec : Prop :=
  ∀ (M : Type) (posix : Bool) (nc : PathArg → Py PV) (cp : PV → Py M) (mt : M → PathArg → Py Bool)
    (pat : PathArg),
    let test := fun (m : M) (x : PathArg) =>
      if posix then mt m x else (nc x >>= fun v => mt m (.val v))
    (∀ names e, nc pat = .error e → filterG posix nc cp mt names pat = .error e) ∧
    (∀ names (p : PV) e, nc pat = .ok p → (p.isb = true → Lt256 p.s) → cp ⟨p.isb, globRe p.s⟩ = .error e →
      filterG posix nc cp mt names pat = .error e) ∧
    (∀ (p : PV) m, nc pat = .ok p → (p.isb = true → Lt256 p.s) → cp ⟨p.isb, globRe p.s⟩ = .ok m →
      (∀ cls, filterG posix nc cp mt (.notIter cls) pat = .error (.typeError s!"'{cls}' object is not iterable")) ∧
      (∀ xs stop (b : PathArg → Bool), (∀ x ∈ xs, test m x = .ok (b x)) →
        filterG posix nc cp mt (.iter xs stop) pat =
          (match stop with | none => .ok (xs.filter b) | some e => .error e)) ∧
      (∀ pre x post stop e, (∀ y ∈ pre, ∃ r, test m y = .ok r) → test m x = .error e →
        filterG posix nc cp mt (.iter (pre ++ x :: post) stop) pat = .error e))

theorem filterSpec_proven : FilterSpec := by
  intro M posix nc cp mt pat test
  refine ⟨fun names e he => ?_, fun names p e hp hb hc => ?_, fun p m hp hb hc => ⟨fun cls => ?_, ?_, ?_⟩⟩
  · simp [filterG, he, bind, Except.bind]
  · simp only [filterG, hp, bind, Except.bind]
    rw [compile_patOf cp p hb, hc]
  · simp only [filterG, hp, bind, Except.bind]
    rw [compile_patOf cp p hb, hc]
    rfl
  · intro xs stop b hall
    simp only [filterG, hp, bind, Except.bind]
    rw [compile_patOf cp p hb, hc]
    simp only [iterNames]
    cases posix with
    | true =>
      simp only [if_true]
      rw [keepLoop_all _ true stop b xs [] (fun x hx => by simpa [test, bind, Except.bind] using hall x hx)]
      cases stop <;> simp
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [keepLoop_all _ true stop b xs [] (fun x hx => by simpa [test, bind, Except.bind] using hall x hx)]
      cases stop <;> simp
  · intro pre x post stop e hpre hx
    simp only [filterG, hp, bind, Except.bind]
    rw [compile_patOf cp p hb, hc]
    simp only [iterNames]
    cases posix with
    | true =>
      simp only [if_true]
      exact keepLoop_err _ true stop e x post (by simpa [test, bind, Except.bind] using hx) pre []
        (fun y hy => by simpa [test, bind, Except.bind] using hpre y hy)
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact keepLoop_err _ true stop e x post (by simpa [test, bind, Except.bind] using hx) pre []
        (fun y hy => by simpa [test, bind, Except.bind] using hpre y hy)

/-- `filterfalse(names, pat)`: as `filter`, keeping the names whose test is false. -/
def FilterfalseSpec : Prop :=
  ∀ (M : Type) (posix : Bool) (nc : PathArg → Py PV) (cp : PV → Py M) (mt : M → PathArg → Py Bool)
    (pat : PathArg),
    let test := fun (m : M) (x : PathArg) =>
      if posix then mt m x else (nc x >>= fun v => mt m (.val v))
    (∀ names e, nc pat = .error e → filterfalseG posix nc cp mt names pat = .error e) ∧
    (∀ names (p : PV) e, nc pat = .ok p → (p.isb = true → Lt256 p.s) → cp ⟨p.isb, globRe p.s⟩ = .error e →
      filterfalseG posix nc cp mt names pat = .error e) ∧
    (∀ (p : PV) m, nc pat = .ok p → (p.isb = true → Lt256 p.s) → cp ⟨p.isb, globRe p.s⟩ = .ok m →
      (∀ cls, filterfalseG posix nc cp mt (.notIter cls) pat =
        .error (.typeError s!"'{cls}' object is not iterable")) ∧
      (∀ xs stop (b : PathArg → Bool), (∀ x ∈ xs, test m x = .ok (b x)) →
        filterfalseG posix nc cp mt (.iter xs stop) pat =
          (match stop with | none => .ok (xs.filter (fun x => !b x)) | some e => .error e)) ∧
      (∀ pre x post stop e, (∀ y ∈ pre, ∃ r, test m y = .ok r) → test m x = .error e →
        filterfalseG posix nc cp mt (.iter (pre ++ x :: post) stop) pat = .error e))

theorem filterfalseSpec_proven : FilterfalseSpec := by
  intro M posix nc cp mt pat test
  refine ⟨fun names e he => ?_, fun names p e hp hb hc => ?_, fun p m hp hb hc => ⟨fun cls => ?_, ?_, ?_⟩⟩
  · simp [filterfalseG, he, bind, Except.bind]
  · simp only [filterfalseG, hp, bind, Except.bind]
    rw [compile_patOf cp p hb, hc]
  · simp only [filterfalseG, hp, bind, Except.bind]
    rw [compile_patOf cp p hb, hc]
    cases posix <;> rfl
  · intro xs stop b hall
    simp only [filterfalseG, hp, bind, Except.bind]
    rw [compile_patOf cp p hb, hc]
    simp only [iterNames]
    have hf : (xs.filter fun x => b x == false) = xs.filter (fun x => !b x) := by
      congr 1
    cases posix with
    | true =>
      simp only [if_true]
      rw [keepLoop_all _ false stop b xs [] (fun x hx => by simpa [test, bind, Except.bind] using hall x hx)]
      cases stop <;> simp [hf]
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [keepLoop_all _ false stop b xs [] (fun x hx => by simpa [test, bind, Except.bind] using hall x hx)]
      cases stop <;> simp [hf]
  · intro pre x post stop e hpre hx
    simp only [filterfalseG, hp, bind, Except.bind]
    rw [compile_patOf cp p hb, hc]
    simp only [iterNames]
    cases posix with
    | true =>
      simp only [if_true]
      exact keepLoop_err _ false stop e x post (by simpa [test, bind, Except.bind] using hx) pre []
        (fun y hy => by simpa [test, bind, Except.bind] using hpre y hy)
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact keepLoop_err _ false stop e x post (by simpa [test, bind, Except.bind] using hx) pre []
        (fun y hy => by simpa [test, bind, Except.bind] using hpre y hy)

end PyLean.TextLibs.Fnmatch
