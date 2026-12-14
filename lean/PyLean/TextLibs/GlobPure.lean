import PyLean.TextLibs.GlobModel

/-! `has_magic`, `_ishidden`, `_isrecursive`, `escape`, `translate`, `_compile_pattern` and `_join`,
whole bodies, in primitive terms and the reviewed descriptions of `fnmatch._translate`
(`Fnmatch.tokens`, `Fnmatch.partOf`, `TranslatePartsSpec`) and `posixpath.join` (`JoinLaw`). -/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV PathArg fspath joinP splitdriveP mixErr)
open PyLean.TextLibs.Fnmatch (S reEscape1 reOpen reClose translateParts Tok tokens partOf)

set_option linter.unusedSimpArgs false

/-! ### `has_magic` -/

theorem magicSearch_isSome (s : S) : (magicSearch s).isSome = s.any isMagic := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    simp only [magicSearch, List.any_cons]
    by_cases hc : isMagic c
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, if_false, Bool.false_or]
      cases h : magicSearch r <;> simp_all

theorem any_isMagic (s : S) : s.any isMagic = decide (42 ∈ s ∨ 63 ∈ s ∨ 91 ∈ s) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    simp only [isMagic, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  · rintro (h | h | h) <;> exact ⟨_, h, by decide⟩

theorem hasMagic_pv (v : PV) : hasMagic (.pv v) = .ok (hasMagicV v) := by
  obtain ⟨isb, s⟩ := v
  cases isb <;> rfl

theorem hasMagicV_eq (v : PV) : hasMagicV v = decide (42 ∈ v.s ∨ 63 ∈ v.s ∨ 91 ∈ v.s) := by
  unfold hasMagicV; rw [magicSearch_isSome, any_isMagic]

/-- `has_magic(s)` is whether the `str` or `bytes` `s` holds `*`, `?` or `[` (either kind, by its
own pattern); another bytes-like object and any other object raise the `TypeError` of a `str`
pattern's `search`. -/
def HasMagicSpec : Prop :=
  (∀ v : PV, hasMagic (.pv v) = .ok (decide (42 ∈ v.s ∨ 63 ∈ v.s ∨ 91 ∈ v.s))) ∧
  (∀ cls s, hasMagic (.byteslike cls s) =
    .error (.typeError "cannot use a string pattern on a bytes-like object")) ∧
  (∀ cls, hasMagic (.other cls) = .error (.typeError s!"expected string or bytes-like object, got '{cls}'"))

theorem hasMagicSpec_proven : HasMagicSpec :=
  ⟨fun v => by rw [hasMagic_pv, hasMagicV_eq], fun _ _ => rfl, fun _ => rfl⟩

/-! ### `_ishidden` -/

/-- `_ishidden(path)` for a `str` or `bytes`: whether its first item is the dot (`'.'` for a `str`,
`46` for a `bytes`, so either kind is tested against its own form of the dot); an empty one raises
the `IndexError` of its kind. -/
def IshiddenSpec : Prop :=
  ∀ v : PV,
    (v.s = [] → ishidden v = .error (.indexError
      (if v.isb then "index out of range" else "string index out of range"))) ∧
    (∀ c r, v.s = c :: r → ishidden v = .ok (decide (c = 46)))

theorem ishiddenSpec_proven : IshiddenSpec := by
  intro v
  obtain ⟨isb, s⟩ := v
  refine ⟨fun h => by simp only at h; subst h; rfl, fun c r h => ?_⟩
  simp only at h
  subst h
  cases isb <;> by_cases hc : c = 46 <;> simp [ishidden, itemEq, hc]

/-! ### `_isrecursive` -/

/-- `_isrecursive(pattern)` is whether a `str` is `'**'` or a `bytes` is `b'**'`; a `bytearray`
(even `bytearray(b'**')`) and any other object are not. -/
def IsrecursiveSpec : Prop :=
  (∀ v : PV, isrecursive (.pv v) = decide (v.s = [42, 42])) ∧
  (∀ cls s, isrecursive (.byteslike cls s) = false) ∧
  (∀ cls, isrecursive (.other cls) = false)

theorem isrecursiveSpec_proven : IsrecursiveSpec := by
  refine ⟨fun v => ?_, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨isb, s⟩ := v
  by_cases h : s = [42, 42] <;> cases isb <;> simp [isrecursive, h]

/-! ### `escape` -/

/-- A character with `*`, `?` and `[` put between brackets. -/
def escChar (c : Nat) : S := if c = 42 ∨ c = 63 ∨ c = 91 then [91, c, 93] else [c]

/-- What a character of an escaped pattern reads as, as a token of `fnmatch`: a one-character set
for `*`, `?`, `[`, itself otherwise. -/
def escTok (c : Nat) : Tok := if c = 42 ∨ c = 63 ∨ c = 91 then .set [c] else .lit c

theorem isMagic_iff (c : Nat) : isMagic c = true ↔ (c = 42 ∨ c = 63 ∨ c = 91) := by
  simp [isMagic, or_assoc]

theorem magicSub_none (s : S) (h : magicSearch s = none) : magicSub s = s := by
  rw [magicSub]
  split
  · rfl
  · rename_i i hi; rw [h] at hi; cases hi

theorem magicSub_some (s : S) (i : Nat) (h : magicSearch s = some i) :
    magicSub s = s.take i ++ [91, s.getD i 0, 93] ++ magicSub (s.drop (i + 1)) := by
  rw [magicSub]
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i j hj; rw [h] at hj; cases hj; rfl

theorem magicSub_cons (c : Nat) (r : S) : magicSub (c :: r) = escChar c ++ magicSub r := by
  by_cases hc : isMagic c
  · have hs : magicSearch (c :: r) = some 0 := by simp [magicSearch, hc]
    rw [magicSub_some _ 0 hs]
    have : escChar c = [91, c, 93] := by simp [escChar, (isMagic_iff c).mp hc]
    simp [this]
  · have he : escChar c = [c] := by
      have : ¬(c = 42 ∨ c = 63 ∨ c = 91) := fun h => hc ((isMagic_iff c).mpr h)
      simp [escChar, this]
    rw [he]
    cases hr : magicSearch r with
    | none =>
      have hs : magicSearch (c :: r) = none := by simp [magicSearch, hc, hr]
      rw [magicSub_none _ hs, magicSub_none _ hr]; rfl
    | some j =>
      have hs : magicSearch (c :: r) = some (j + 1) := by simp [magicSearch, hc, hr]
      rw [magicSub_some _ _ hs, magicSub_some _ _ hr]
      simp

theorem magicSub_eq (s : S) : magicSub s = s.flatMap escChar := by
  induction s with
  | nil => exact magicSub_none [] rfl
  | cons c r ih => rw [magicSub_cons, ih]; simp

theorem tokens_esc (s : S) : tokens (s.flatMap escChar) = s.map escTok := by
  induction s with
  | nil => simp [Fnmatch.tokens_nil]
  | cons c r ih =>
    simp only [List.flatMap_cons, List.map_cons]
    by_cases hm : c = 42 ∨ c = 63 ∨ c = 91
    · have he : escChar c = [91, c, 93] := by simp [escChar, hm]
      have ht : escTok c = .set [c] := by simp [escTok, hm]
      rw [he, ht]
      have h33 : c ≠ 33 := by omega
      have h93 : c ≠ 93 := by omega
      have hcb : Fnmatch.closeBr (c :: 93 :: r.flatMap escChar) = some ([c], r.flatMap escChar) := by
        simp [Fnmatch.closeBr, Fnmatch.skipLen, h33, h93]
      show tokens (91 :: c :: 93 :: r.flatMap escChar) = _
      rw [Fnmatch.tokens_br_some _ _ _ hcb, ih]
    · have he : escChar c = [c] := by simp [escChar, hm]
      have ht : escTok c = .lit c := by simp [escTok, hm]
      rw [he, ht]
      show tokens (c :: r.flatMap escChar) = _
      rw [Fnmatch.tokens_lit c _ (by omega) (by omega) (by omega), ih]

/-- `escape(pathname)` on Linux: the error of `os.fspath` (via `posixpath.splitdrive`, whose drive
is empty), else the `str` or `bytes` with each `*`, `?` and `[` put between brackets. And the
escaped pattern has no wildcard left: as `fnmatch` reads it, each of `*`, `?`, `[` is a set of that
one character and every other character is itself. -/
def EscapeSpec : Prop :=
  (∀ a e, fspath a = .error e → escape a = .error e) ∧
  (∀ a v, fspath a = .ok v → escape a = .ok ⟨v.isb, v.s.flatMap escChar⟩) ∧
  (∀ s : S, tokens (s.flatMap escChar) = s.map escTok)

theorem escapeSpec_proven : EscapeSpec := by
  refine ⟨fun a e h => ?_, fun a v h => ?_, tokens_esc⟩
  · simp [escape, splitdriveP, h, bind, Except.bind]
  · obtain ⟨isb, s⟩ := v
    cases isb <;> simp [escape, splitdriveP, h, bind, Except.bind, pure, Except.pure, magicSub_eq]

/-! ### `translate` -/

/-- The regex parts of one part of the pattern: `next` is the part after it (`none` for the last).
`*` is one segment (with its separator unless last); with `recursive`, `**` is any number of
segments (nothing when the next part is `**` too, so a run of them counts once) or, last, any
number of segments then possibly a last one; any other non-empty part is `fnmatch`'s reading with
`*` as `not_sep*` and `?` as `not_sep` (after `(?!\.)` when it starts with `*` or `?` and hidden
files are excluded), then the separator unless last. -/
def partL (P : Pieces) (rec incl : Bool) (p : S) (next : Option S) : List S :=
  if p = [42] then [if next.isSome then P.oneSeg else P.oneLast]
  else if rec ∧ p = [42, 42] then
    match next with
    | some q => if q ≠ [42, 42] then [P.anySegs] else []
    | none => [P.anyLast]
  else
    (if p ≠ [] then
      (if ¬incl ∧ (p.head? = some 42 ∨ p.head? = some 63) then [noDot] else []) ++
        (tokens p).map (partOf (P.notSep ++ [42]) P.notSep)
    else []) ++
    (if next.isSome then [P.anySep] else [])

/-- The regex parts of the pattern's parts, each with the part after it. -/
def segsL (P : Pieces) (rec incl : Bool) : List S → List S
  | [] => []
  | [p] => partL P rec incl p none
  | p :: q :: r => partL P rec incl p (some q) ++ segsL P rec incl (q :: r)

theorem getD_succ_mid (pre r : List S) (p q : S) :
    (pre ++ p :: q :: r).getD (pre.length + 1) [] = q := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem tLoop_spec (P : Pieces) (rec incl : Bool) (parts : List S) :
    ∀ (rest pre results : List S), parts = pre ++ rest →
      tLoop P rec incl parts pre.length rest results = .ok (results ++ segsL P rec incl rest)
  | [], pre, results, _ => by simp [tLoop, segsL]
  | p :: rest, pre, results, hp => by
    have ih := tLoop_spec P rec incl parts rest (pre ++ [p])
    have hlen : parts.length - 1 = pre.length + rest.length := by rw [hp]; simp
    have hp' : parts = (pre ++ [p]) ++ rest := by rw [hp]; simp
    have htp := Fnmatch.translatePartsSpec_proven p (P.notSep ++ [42]) P.notSep
    have ih2 : ∀ res, tLoop P rec incl parts (pre.length + 1) rest res =
        .ok (res ++ segsL P rec incl rest) := fun res => by
      have := ih res hp'; simpa using this
    rw [tLoop]
    cases rest with
    | nil =>
      have hlt : ¬ pre.length < parts.length - 1 := by rw [hlen]; simp
      simp only [hlt, if_false, segsL, partL, Option.isSome_none, Bool.false_eq_true]
      by_cases h1 : p = [42]
      · simp [h1, tLoop]
      · by_cases h2 : rec = true ∧ p = [42, 42]
        · obtain ⟨rfl, rfl⟩ := h2
          simp [tLoop]
        · by_cases h3 : p = []
          · simp [h1, h2, h3, tLoop, bind, Except.bind, pure, Except.pure]
          · simp only [h1, h2, h3, htp, tLoop, bind, Except.bind, pure, Except.pure, if_false, ne_eq,
              not_false_eq_true, if_true]
            cases incl <;> by_cases hh : (p.head? = some 42 ∨ p.head? = some 63) <;> simp [hh]
    | cons q r =>
      have hlt : pre.length < parts.length - 1 := by rw [hlen]; simp
      have hg : parts.getD (pre.length + 1) [] = q := by rw [hp]; exact getD_succ_mid pre r p q
      simp only [hlt, if_true, hg, segsL, partL, Option.isSome_some]
      by_cases h1 : p = [42]
      · simp [h1, ih2]
      · by_cases h2 : rec = true ∧ p = [42, 42]
        · obtain ⟨rfl, rfl⟩ := h2
          by_cases h4 : q = [42, 42]
          · subst h4; simp [ih2]
          · simp [h4, ih2]
        · by_cases h3 : p = []
          · simp [h1, h2, h3, ih2, bind, Except.bind, pure, Except.pure]
          · simp only [h1, h2, h3, htp, bind, Except.bind, pure, Except.pure, if_false, ne_eq,
              not_false_eq_true, if_true]
            cases incl <;> by_cases hh : (p.head? = some 42 ∨ p.head? = some 63) <;> simp [hh, ih2]

/-- The `seps` `translate` uses: `'/'` for a false value. -/
def sepsOf (seps : List S) : List S := if seps = [] then [[47]] else seps

/-- The separators' class is empty: more than one separator, all empty. -/
def badSeps (seps : List S) : Prop := seps.length > 1 ∧ (seps.map reEscapeS).flatten = []

/-- `translate(pat, recursive, include_hidden, seps)` for every pattern and separators (`'/'` when
`seps` is false): with more than one separator, all empty, the class `[]` fails to compile; else a
`str` pattern is split by `re.split(any_sep, pat)` (`splitParts`: at each separator character for
several separators, at each non-overlapping occurrence of a single non-empty one, between every
character for a single empty one) and the result is `(?s:` + the regex parts of the parts
(`segsL`, with `pieces`, the exact strings of `Lib/glob.py:297-309`) + `)\z`; a `bytes`, a
bytes-like object or another object raises the `TypeError` of `re.split`. -/
def TranslateSpec : Prop :=
  ∀ (rec incl : Bool) (seps : List S),
    (badSeps (sepsOf seps) → ∀ pat, translate pat rec incl seps =
      .error (.named "PatternError" "unterminated character set at position 0")) ∧
    (¬badSeps (sepsOf seps) →
      (∀ s : S, translate (.pv ⟨false, s⟩) rec incl seps =
        .ok (reOpen ++ (segsL (pieces (sepsOf seps) incl) rec incl (splitParts (sepsOf seps) s)).flatten
          ++ reClose)) ∧
      (∀ b : S, translate (.pv ⟨true, b⟩) rec incl seps =
        .error (.typeError "cannot use a string pattern on a bytes-like object")) ∧
      (∀ cls b, translate (.byteslike cls b) rec incl seps =
        .error (.typeError "cannot use a string pattern on a bytes-like object")) ∧
      (∀ cls, translate (.other cls) rec incl seps =
        .error (.typeError s!"expected string or bytes-like object, got '{cls}'")))

theorem translateSpec_proven : TranslateSpec := by
  intro rec incl seps
  refine ⟨fun hb pat => ?_, fun hb => ⟨fun s => ?_, fun b => ?_, fun cls b => ?_, fun cls => ?_⟩⟩
  · unfold badSeps sepsOf at hb
    simp only [translate, reSplit, hb, and_self, if_true, bind, Except.bind]
  all_goals unfold badSeps sepsOf at hb
  all_goals simp only [translate, reSplit, hb, if_false, bind, Except.bind]
  · have := tLoop_spec (pieces (if seps = [] then [[47]] else seps) incl) rec incl
      (splitParts (if seps = [] then [[47]] else seps) s)
      (splitParts (if seps = [] then [[47]] else seps) s) [] [] rfl
    simp only [List.length_nil] at this
    simp only [Bool.false_eq_true, if_false, this, pure, Except.pure, List.nil_append, sepsOf]
  all_goals rfl

/-! ### `_compile_pattern` -/

/-- `_compile_pattern(pat, seps, case_sensitive, recursive)` for a `str` `pat`: `re.compile` gets
the regex of `translate(pat, recursive=recursive, include_hidden=True, seps=seps)` and
`re.IGNORECASE` exactly when `case_sensitive` is false, and its result or error is the value; with
an empty separator class the compile error of `translate` comes first. -/
def CompileSpec : Prop :=
  ∀ (M : Type) (cp : S → Bool → Py M) (s : S) (seps : List S) (cs rec : Bool),
    (badSeps (sepsOf seps) → compilePattern cp (.pv ⟨false, s⟩) seps cs rec =
      .error (.named "PatternError" "unterminated character set at position 0")) ∧
    (¬badSeps (sepsOf seps) → compilePattern cp (.pv ⟨false, s⟩) seps cs rec =
      cp (reOpen ++ (segsL (pieces (sepsOf seps) true) rec true (splitParts (sepsOf seps) s)).flatten
          ++ reClose) (!cs))

theorem compileSpec_proven : CompileSpec := by
  intro M cp s seps cs rec
  obtain ⟨h1, h2⟩ := translateSpec_proven rec true seps
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · simp only [compilePattern, h1 hb, bind, Except.bind]
  · simp only [compilePattern, (h2 hb).1 s, bind, Except.bind]

/-! ### `_join` -/

/-- `_join(dirname, basename)`: an empty `dirname` gives `basename` and an empty `basename` gives
`dirname` (whatever their kinds); otherwise `posixpath.join`: the error of mixing `str` and `bytes`,
else `basename` if it is absolute, `dirname + basename` if `dirname` ends in `/`, else
`dirname + '/' + basename`. -/
def JoinGSpec : Prop :=
  ∀ d b : PV,
    (d.s = [] → joinG d b = .ok b) ∧
    (d.s ≠ [] → b.s = [] → joinG d b = .ok d) ∧
    (d.s ≠ [] → b.s ≠ [] → d.isb ≠ b.isb → joinG d b = .error mixErr) ∧
    (d.s ≠ [] → b.s ≠ [] → d.isb = b.isb → joinG d b =
      .ok ⟨d.isb, if b.s.head? = some 47 then b.s
        else if d.s.getLast? = some 47 then d.s ++ b.s else d.s ++ [47] ++ b.s⟩)

theorem joinGSpec_proven : JoinGSpec := by
  intro d b
  refine ⟨fun h => by simp [joinG, h], fun h1 h2 => by simp [joinG, h1, h2],
    fun h1 h2 hk => ?_, fun h1 h2 hk => ?_⟩
  · obtain ⟨di, ds⟩ := d
    obtain ⟨bi, bs⟩ := b
    simp only at h1 h2 hk
    have hb : bi = !di := by cases di <;> cases bi <;> simp_all
    subst hb
    cases di <;> simp [joinG, h1, h2, joinP, Path.fspath, joinP.go, Path.joinStep, bind, Except.bind,
      Path.argCheck, Path.argCheck.go, mixErr]
  · obtain ⟨di, ds⟩ := d
    obtain ⟨bi, bs⟩ := b
    simp only at h1 h2 hk
    subst hk
    have hj := Path.joinLaw_proven ds bs di
    have hne : ds.isEmpty = false := by cases ds <;> simp_all
    simp only [joinG, h1, h2, or_self, if_false]
    rw [hj]
    by_cases hh : bs.head? = some 47
    · simp [hh]
    · by_cases hl : ds.getLast? = some 47 <;> simp [hh, hl, hne]

end PyLean.TextLibs.Glob
