import PyLean.TextLibs.GlobWalk

/-! `_glob0` and `_glob1`, whole bodies, composed with the `_lexists`/`_isdir`/`_listdir` theorems
of `GlobWalk` and `fnmatch.filter` (`Fnmatch.FilterSpec`). -/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV PathArg fspath pathConv isOSErr isValErr normcaseP)
open PyLean.TextLibs.Fnmatch (S Names Lt256 globRe filterSpec_proven)

set_option linter.unusedSimpArgs false

/-! ### `_glob0` -/

/-- `_glob0(dirname, basename, dir_fd, dironly, include_hidden)`, for every file system and every
`dironly`/`include_hidden` (neither is read): with a non-empty `basename`, `[basename]` when
`_lexists(_join(dirname, basename), dir_fd)` (the `_join` error raised first), else `[]`; with an
empty one, `[basename]` when `_isdir(dirname, dir_fd)`, else `[]`. It never raises an `OSError`.
With the reviewed `LexistsSpec`/`IsdirSpec` and `JoinGSpec` this is exact: e.g. without `dir_fd`,
`[basename]` iff `lstat(2)` of the joined path answers. -/
def Glob0Spec : Prop :=
  LexistsSpec ∧ IsdirSpec ∧ JoinGSpec ∧
  ∀ (o : GOs) (d b : PV) (dfd : Option Int) (dironly incl : Bool),
    glob0 o d b dfd dironly incl = glob0 o d b dfd false false ∧
    (b.s ≠ [] →
      (∀ e, joinG d b = .error e → glob0 o d b dfd dironly incl = .error e) ∧
      (∀ p, joinG d b = .ok p →
        (∀ e, lexistsG o p dfd = .error e → glob0 o d b dfd dironly incl = .error e) ∧
        (∀ x, lexistsG o p dfd = .ok x → glob0 o d b dfd dironly incl = .ok (if x then [b] else [])) ∧
        (dfd = none → ∀ w bs, pathConv "lstat" (.val p) = .ok (w, bs) →
          glob0 o d b dfd dironly incl = .ok (if okB (o.lstat none bs) then [b] else [])))) ∧
    (b.s = [] →
      (∀ e, isdirG o d dfd = .error e → glob0 o d b dfd dironly incl = .error e) ∧
      (∀ x, isdirG o d dfd = .ok x → glob0 o d b dfd dironly incl = .ok (if x then [b] else [])) ∧
      (dfd = none → ∀ w bs, pathConv "stat" (.val d) = .ok (w, bs) →
        glob0 o d b dfd dironly incl = .ok (if dirB (o.stat none bs) then [b] else []))) ∧
    NoOSP (glob0 o d b dfd dironly incl)

theorem glob0Spec_proven : Glob0Spec := by
  refine ⟨lexistsSpec_proven, isdirSpec_proven, joinGSpec_proven, fun o d b dfd dironly incl =>
    ⟨rfl, fun hb => ⟨fun e he => ?_, fun p hp => ⟨fun e he => ?_, fun x hx => ?_, fun hd w bs hc => ?_⟩⟩,
     fun hb => ⟨fun e he => ?_, fun x hx => ?_, fun hd w bs hc => ?_⟩, ?_⟩⟩
  · simp [glob0, hb, he, bind, Except.bind]
  · simp [glob0, hb, hp, he, bind, Except.bind]
  · simp [glob0, hb, hp, hx, bind, Except.bind, pure, Except.pure]
  · subst hd
    have := ((lexistsSpec_proven.2 o p none).2.1 w bs hc).1 rfl
    simp [glob0, hb, hp, this, bind, Except.bind, pure, Except.pure]
  · simp [glob0, hb, he, bind, Except.bind]
  · simp [glob0, hb, hx, bind, Except.bind, pure, Except.pure]
  · subst hd
    have := ((isdirSpec_proven.2 o d none).2.1 w bs hc).1 rfl
    simp [glob0, hb, this, bind, Except.bind, pure, Except.pure]
  · intro e he
    unfold glob0 at he
    by_cases hb : b.s ≠ []
    · simp only [hb, ne_eq, not_false_eq_true, ite_true, bind, Except.bind] at he
      cases hj : joinG d b with
      | error x =>
        simp only [hj] at he
        have hxe : x = e := by cases he; rfl
        subst hxe
        -- `_join` raises only `TypeError` (mixed kinds)
        have : isOSErr x = false := by
          obtain ⟨di, ds⟩ := d
          obtain ⟨bi, bs⟩ := b
          by_cases h1 : ds = []
          · rw [(joinGSpec_proven _ _).1 h1] at hj; cases hj
          · by_cases h2 : bs = []
            · exact absurd h2 hb
            · by_cases hk : di = bi
              · rw [(joinGSpec_proven _ _).2.2.2 h1 h2 hk] at hj; cases hj
              · rw [(joinGSpec_proven _ _).2.2.1 h1 h2 hk] at hj; cases hj; rfl
        exact this
      | ok p =>
        simp only [hj] at he
        cases hl : lexistsG o p dfd with
        | error y =>
          simp only [hl] at he
          have hxe : y = e := by cases he; rfl
          subst hxe; exact (lexistsSpec_proven.2 o p dfd).2.2 y hl
        | ok y => simp [hl, pure, Except.pure] at he
    · simp only [hb, ite_false, bind, Except.bind] at he
      cases hi : isdirG o d dfd with
      | error y =>
        simp only [hi] at he
        have hxe : y = e := by cases he; rfl
        subst hxe; exact (isdirSpec_proven.2 o d dfd).2.2 y hi
      | ok y => simp [hi, pure, Except.pure] at he

/-! ### `_glob1` -/

theorem ishidden_eq (v : PV) :
    ishidden v = match v.s with
      | [] => .error (.indexError (if v.isb then "index out of range" else "string index out of range"))
      | c :: _ => .ok (c == 46) := by
  obtain ⟨isb, s⟩ := v
  cases s with
  | nil => rfl
  | cons c r => cases isb <;> simp [ishidden, itemEq, List.any] <;> rfl

/-- Not hidden: does not start with `.`. -/
def shownB (x : PV) : Bool := x.s.head? != some 46

theorem hiddenFilter_ok : ∀ (names : List PV) (acc : List PathArg), (∀ x ∈ names, x.s ≠ []) →
    hiddenFilter names acc = .iter (acc ++ (names.filter shownB).map .val) none
  | [], acc, _ => by simp [hiddenFilter]
  | x :: r, acc, h => by
    have hx := h x (by simp)
    have ih := hiddenFilter_ok r
    obtain ⟨isb, s⟩ := x
    cases s with
    | nil => exact absurd rfl hx
    | cons c t =>
      simp only [hiddenFilter, ishidden_eq]
      by_cases hc : c = 46
      · subst hc
        simp [ih _ (fun y hy => h y (by simp [hy])), shownB]
      · have : (c == 46) = false := by simpa using hc
        simp [this, ih _ (fun y hy => h y (by simp [hy])), shownB, hc, List.filter_cons]

theorem hiddenFilter_err : ∀ (pre : List PV) (x : PV) (post : List PV) (acc : List PathArg),
    (∀ y ∈ pre, y.s ≠ []) → x.s = [] →
    hiddenFilter (pre ++ x :: post) acc =
      .iter (acc ++ (pre.filter shownB).map .val)
        (some (.indexError (if x.isb then "index out of range" else "string index out of range")))
  | [], x, post, acc, _, hx => by
    obtain ⟨isb, s⟩ := x
    simp only at hx
    subst hx
    simp [hiddenFilter, ishidden_eq]
  | y :: r, x, post, acc, h, hx => by
    have hy := h y (by simp)
    have ih := hiddenFilter_err r x post
    obtain ⟨isb, s⟩ := y
    cases s with
    | nil => exact absurd rfl hy
    | cons c t =>
      simp only [List.cons_append, hiddenFilter, ishidden_eq]
      by_cases hc : c = 46
      · subst hc
        simp [ih _ (fun z hz => h z (by simp [hz])) hx, shownB]
      · have : (c == 46) = false := by simpa using hc
        simp [this, ih _ (fun z hz => h z (by simp [hz])) hx, shownB, hc, List.filter_cons]

theorem argPV_val (v : PV) : argPV (.val v) = v := rfl

theorem filter_argPV (bf : PV → Bool) : ∀ xs : List PV,
    (((xs.map PathArg.val).filter (fun a => bf (argPV a))).map argPV) = xs.filter bf
  | [] => rfl
  | x :: r => by
    have ih := filter_argPV bf r
    by_cases h : bf x = true <;> simp [List.filter_cons, h, argPV_val, ih]

/-- The names `_glob1` matches against: all of them when `include_hidden` or the pattern is
hidden, else those not starting with `.`. -/
def keptNames (incl : Bool) (pattern : PV) (names : List PV) : List PV :=
  if incl || pattern.s.head? == some 46 then names else names.filter shownB

/-- `_glob1(dirname, pattern, dir_fd, dironly, include_hidden)`, for every file system, compiler
(`cp`, `re.compile` of the translated pattern) and matcher (`mt`, the compiled pattern's `match`,
able to raise): `_listdir`'s exception is raised; without `include_hidden`, `_ishidden(pattern)`'s
`IndexError` (an empty pattern) is next; then `re.compile` of `fnmatch`'s translation of the pattern
(its exception raised); then the names (all of them, or only those not starting with `.` unless
`include_hidden` or the pattern starts with `.`) are matched in order: the result is the matching
names in order, the first exception of `match` is raised, and when hidden names are filtered an
empty name raises `IndexError` at its turn. Bytes patterns are Latin-1 (the type invariant of
`bytes`). -/
def Glob1Spec : Prop :=
  ListdirSpec ∧
  ∀ (M : Type) (cp : PV → Py M) (mt : M → PathArg → Py Bool) (o : GOs) (dirname pattern : PV)
    (dfd : Option Int) (dironly incl : Bool),
    (∀ e, listdir o dirname dfd dironly = .error e → glob1 cp mt o dirname pattern dfd dironly incl = .error e) ∧
    ∀ names, listdir o dirname dfd dironly = .ok names →
      (incl = false → pattern.s = [] →
        glob1 cp mt o dirname pattern dfd dironly incl =
          .error (.indexError (if pattern.isb then "index out of range" else "string index out of range"))) ∧
      ((incl = true ∨ pattern.s ≠ []) → (pattern.isb = true → Lt256 pattern.s) →
        (∀ e, cp ⟨pattern.isb, globRe pattern.s⟩ = .error e →
          glob1 cp mt o dirname pattern dfd dironly incl = .error e) ∧
        ∀ m, cp ⟨pattern.isb, globRe pattern.s⟩ = .ok m →
          ((∀ x ∈ names, x.s ≠ []) → ∀ bf : PV → Bool,
            (∀ x ∈ keptNames incl pattern names, mt m (.val x) = .ok (bf x)) →
            glob1 cp mt o dirname pattern dfd dironly incl = .ok ((keptNames incl pattern names).filter bf)) ∧
          ((∀ x ∈ names, x.s ≠ []) → ∀ pre x post e,
            keptNames incl pattern names = pre ++ x :: post →
            (∀ y ∈ pre, ∃ r, mt m (.val y) = .ok r) → mt m (.val x) = .error e →
            glob1 cp mt o dirname pattern dfd dironly incl = .error e) ∧
          ((incl || pattern.s.head? == some 46) = false → ∀ pre x post,
            names = pre ++ x :: post → (∀ y ∈ pre, y.s ≠ []) → x.s = [] →
            (∀ y ∈ pre.filter shownB, ∃ r, mt m (.val y) = .ok r) →
            glob1 cp mt o dirname pattern dfd dironly incl =
              .error (.indexError (if x.isb then "index out of range" else "string index out of range"))))

theorem keepAll_eq (incl : Bool) (pattern : PV) (h : incl = true ∨ pattern.s ≠ []) :
    (if incl then (pure true : Py Bool) else ishidden pattern) = .ok (incl || pattern.s.head? == some 46) := by
  cases incl with
  | true => rfl
  | false =>
    have hp : pattern.s ≠ [] := by simpa using h
    obtain ⟨isb, s⟩ := pattern
    cases s with
    | nil => exact absurd rfl hp
    | cons c t => simp [ishidden_eq]

theorem glob1_eq {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (o : GOs) (dirname pattern : PV)
    (dfd : Option Int) (dironly incl : Bool) (names : List PV) (k : Bool)
    (h : listdir o dirname dfd dironly = .ok names) (hip : incl = true ∨ pattern.s ≠ [])
    (hk : (incl || pattern.s.head? == some 46) = k) :
    glob1 cp mt o dirname pattern dfd dironly incl =
      match Fnmatch.filterG true normcaseP cp mt
          (if k then .iter (names.map .val) none else hiddenFilter names []) (.val pattern) with
      | .ok r => .ok (r.map argPV)
      | .error e => .error e := by
  have hk' := keepAll_eq incl pattern hip
  rw [hk] at hk'
  cases incl with
  | true =>
    simp only [Bool.true_or] at hk
    subst hk
    cases hf : Fnmatch.filterG true normcaseP cp mt (.iter (names.map .val) none) (.val pattern) <;>
      simp [glob1, h, hf, bind, Except.bind, pure, Except.pure, Fnmatch.filter]
  | false =>
    simp only [ite_false, Bool.false_eq_true] at hk'
    cases hf : Fnmatch.filterG true normcaseP cp mt
        (if k then .iter (names.map .val) none else hiddenFilter names []) (.val pattern) <;>
      simp [glob1, h, hk', hf, bind, Except.bind, pure, Except.pure, Fnmatch.filter] <;>
      cases k <;> simp_all

theorem glob1Spec_proven : Glob1Spec := by
  refine ⟨listdirSpec_proven, fun M cp mt o dirname pattern dfd dironly incl => ⟨fun e he => ?_, fun names hn => ⟨fun hi hp => ?_, fun hip hlt => ⟨fun e hc => ?_, fun m hc => ⟨?_, ?_, ?_⟩⟩⟩⟩⟩
  · simp [glob1, he, bind, Except.bind]
  · subst hi
    obtain ⟨isb, s⟩ := pattern
    simp only at hp
    subst hp
    simp [glob1, hn, ishidden_eq, bind, Except.bind]
  · have hk := keepAll_eq incl pattern hip
    have := (filterSpec_proven M true normcaseP cp mt (.val pattern)).2.1
      (if (incl || pattern.s.head? == some 46) then .iter (names.map .val) none else hiddenFilter names [])
      pattern e rfl hlt hc
    rw [glob1_eq cp mt o dirname pattern dfd dironly incl names _ hn hip rfl, this]
  · intro hne bf hall
    have hk := keepAll_eq incl pattern hip
    have hf := ((filterSpec_proven M true normcaseP cp mt (.val pattern)).2.2 pattern m rfl hlt hc).2.1
    rw [glob1_eq cp mt o dirname pattern dfd dironly incl names _ hn hip rfl]
    by_cases hka : (incl || pattern.s.head? == some 46) = true
    · have hkn : keptNames incl pattern names = names := by simp [keptNames, hka]
      rw [hkn] at hall ⊢
      simp only [hka, ite_true]
      rw [hf (names.map .val) none (fun a => bf (argPV a)) (by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        simpa [argPV] using hall x hx)]
      simp [pure, Except.pure, filter_argPV]
    · have hkn : keptNames incl pattern names = names.filter shownB := by simp [keptNames, hka]
      rw [hkn] at hall ⊢
      simp only [hka, Bool.false_eq_true, ite_false]
      rw [hiddenFilter_ok names [] hne]
      simp only [List.nil_append]
      rw [hf ((names.filter shownB).map .val) none (fun a => bf (argPV a)) (by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        simpa [argPV] using hall x hx)]
      simp [pure, Except.pure, filter_argPV]
  · intro hne pre x post e hkn hpre hx
    have hk := keepAll_eq incl pattern hip
    have hf := ((filterSpec_proven M true normcaseP cp mt (.val pattern)).2.2 pattern m rfl hlt hc).2.2
    rw [glob1_eq cp mt o dirname pattern dfd dironly incl names _ hn hip rfl]
    have hpre' : ∀ y ∈ pre.map PathArg.val, ∃ r, mt m y = .ok r := by
      intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      exact hpre z hz
    by_cases hka : (incl || pattern.s.head? == some 46) = true
    · have hkn' : keptNames incl pattern names = names := by simp [keptNames, hka]
      rw [hkn'] at hkn
      simp only [hka, ite_true, hkn, List.map_append, List.map_cons]
      rw [hf (pre.map .val) (.val x) (post.map .val) none e hpre' hx]
    · have hkn' : keptNames incl pattern names = names.filter shownB := by simp [keptNames, hka]
      rw [hkn'] at hkn
      simp only [hka, Bool.false_eq_true, ite_false]
      rw [hiddenFilter_ok names [] hne, List.nil_append, hkn, List.map_append, List.map_cons]
      rw [hf (pre.map .val) (.val x) (post.map .val) none e hpre' hx]
  · intro hka pre x post hnames hpre hx hmt
    have hk := keepAll_eq incl pattern hip
    have hf := ((filterSpec_proven M true normcaseP cp mt (.val pattern)).2.2 pattern m rfl hlt hc).2.1
    rw [glob1_eq cp mt o dirname pattern dfd dironly incl names _ hn hip rfl]
    simp only [hka, Bool.false_eq_true, ite_false]
    rw [hnames, hiddenFilter_err pre x post [] hpre hx, List.nil_append]
    have hall : ∀ a ∈ (pre.filter shownB).map PathArg.val, mt m a = .ok
        (match mt m a with | .ok r => r | .error _ => false) := by
      intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, hr⟩ := hmt z hz
      simp [hr]
    rw [hf _ _ _ hall]

end PyLean.TextLibs.Glob
