import PyLean.TextLibs.GlobLevel

/-! `_rlistdir`, `_glob2`, `_iglob`, `iglob` and `glob`: the generator bodies, with `_ishidden`,
`_isrecursive`, `has_magic` and the empty-string skip of `iglob` resolved into primitive terms. -/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV PathArg fspath pathConv isOSErr splitP joinP)
open PyLean.TextLibs.Fnmatch (S)

set_option linter.unusedSimpArgs false

/-- Whether `_rlistdir` descends into a name: `include_hidden`, or the name does not start with
`.`. -/
def showB (incl : Bool) (x : PV) : Bool := incl || x.s.head? != some 46

/-- The directory `_rlistdir` lists next for a name `x` of `dirname`. -/
def subPath (d x : PV) : Py PV := if d.s ≠ [] then joinG d x else .ok x

/-- What `_rlistdir` runs for one shown name `x`: `yield x`, then `_join(x, y)` for every `y` of the
recursive call on `subPath`. -/
def rlBody (o : GOs) (f : Nat) (d : PV) (dfd : Option Int) (dironly incl : Bool) (x : PV) : Run :=
  (Run.yield1 x).seq <|
    match subPath d x with
    | .error e => .raise e
    | .ok p => Run.forR (rlistdir o f p dfd dironly incl) fun y =>
        match joinG x y with
        | .ok z => .yield1 z
        | .error e => .raise e

theorem shown_eq (incl : Bool) (x : PV) (hx : x.s ≠ []) :
    (if incl then (.ok true : Py Bool) else (ishidden x).map (!·)) = .ok (showB incl x) := by
  obtain ⟨isb, s⟩ := x
  cases s with
  | nil => exact absurd rfl hx
  | cons c t =>
    cases incl <;> by_cases h : c = 46 <;> simp [showB, ishidden_eq, Except.map, h, bne]

theorem forL_ext {α : Type} (k1 k2 : α → Run) : ∀ xs : List α, (∀ x ∈ xs, k1 x = k2 x) →
    Run.forL xs k1 = Run.forL xs k2
  | [], _ => rfl
  | x :: r, h => by
    simp only [Run.forL]
    rw [h x (by simp), forL_ext k1 k2 r (fun y hy => h y (by simp [hy]))]

theorem forL_filter (k : PV → Run) (b : PV → Bool) : ∀ xs : List PV,
    Run.forL xs (fun x => if b x then k x else .nil) = Run.forL (xs.filter b) k
  | [] => rfl
  | x :: r => by
    have ih := forL_filter k b r
    by_cases h : b x = true
    · simp [Run.forL, h, List.filter_cons, ih]
    · simp only [Run.forL, h, List.filter_cons, Bool.false_eq_true, ite_false, ih]
      simp [Run.seq, Run.nil]

theorem forL_err (k : PV → Run) : ∀ (pre : List PV) (x : PV) (post : List PV) (e : PyExc),
    (∀ y ∈ pre, (k y).exc = none) → k x = .raise e →
    Run.forL (pre ++ x :: post) k = ⟨(pre.flatMap fun y => (k y).ys), some e⟩
  | [], x, post, e, _, hx => by simp [Run.forL, hx, Run.seq, Run.raise]
  | y :: r, x, post, e, h, hx => by
    have ih := forL_err k r x post e (fun z hz => h z (by simp [hz])) hx
    have hy := h y (by simp)
    simp [Run.forL, Run.seq, hy, ih]

theorem flatMap_shown (k g : PV → Run) : ∀ pre : List PV,
    (∀ y ∈ pre, g y = if showB false y then k y else .nil) →
    pre.flatMap (fun y => (g y).ys) = (pre.filter (showB false)).flatMap (fun y => (k y).ys)
  | [], _ => rfl
  | y :: r, h => by
    have ih := flatMap_shown k g r (fun z hz => h z (by simp [hz]))
    have hy := h y (by simp)
    by_cases hb : showB false y = true
    · simp [hy, hb, List.filter_cons, ih]
    · simp only [Bool.not_eq_true] at hb
      simp [hy, hb, List.filter_cons, ih, Run.nil]

/-- `_rlistdir(dirname, dir_fd, dironly, include_hidden)` (with `n + 1` levels of fuel; at 0 the
model stops with `modelFuel`, where CPython would raise `RecursionError`), for every file system:
`_listdir`'s exception is raised before anything is yielded; with names that are all non-empty
(as `readdir` gives), the run is `rlBody` over exactly the names `showB` keeps, in order (the hidden
ones are neither yielded nor descended into); without `include_hidden`, an empty name raises
`IndexError` at its turn, after the bodies of the names before it. The run never ends in an
`OSError` (every one is caught by `_iterdir`). -/
def RlistdirSpec : Prop :=
  ListdirSpec ∧ JoinGSpec ∧
  ∀ (o : GOs) (n : Nat) (d : PV) (dfd : Option Int) (dironly incl : Bool),
    (∀ e, listdir o d dfd dironly = .error e → rlistdir o (n + 1) d dfd dironly incl = .raise e) ∧
    (∀ names, listdir o d dfd dironly = .ok names →
      ((∀ x ∈ names, x.s ≠ []) →
        rlistdir o (n + 1) d dfd dironly incl =
          Run.forL (names.filter (showB incl)) (rlBody o n d dfd dironly incl)) ∧
      (incl = false → ∀ pre x post, names = pre ++ x :: post → (∀ y ∈ pre, y.s ≠ []) → x.s = [] →
        (∀ y ∈ pre.filter (showB incl), (rlBody o n d dfd dironly incl y).exc = none) →
        rlistdir o (n + 1) d dfd dironly incl =
          ⟨(pre.filter (showB incl)).flatMap (fun y => (rlBody o n d dfd dironly incl y).ys),
           some (.indexError (if x.isb then "index out of range" else "string index out of range"))⟩)) ∧
    NoOS (rlistdir o n d dfd dironly incl)

theorem seq_noOS (a b : Run) (ha : NoOS a) (hb : NoOS b) : NoOS (a.seq b) := by
  intro e he
  unfold Run.seq at he
  cases h : a.exc with
  | some x => simp [h] at he; exact ha e (by rw [h, he])
  | none => simp [h] at he; exact hb e he

theorem forL_noOS {α : Type} (k : α → Run) : ∀ xs : List α, (∀ x ∈ xs, NoOS (k x)) →
    NoOS (Run.forL xs k)
  | [], _ => by intro e he; simp [Run.forL, Run.nil] at he
  | x :: r, h => seq_noOS _ _ (h x (by simp)) (forL_noOS k r (fun y hy => h y (by simp [hy])))

theorem forR_noOS (g : Run) (k : PV → Run) (hg : NoOS g) (hk : ∀ y, NoOS (k y)) :
    NoOS (Run.forR g k) :=
  seq_noOS _ _ (forL_noOS k g.ys (fun y _ => hk y)) (by intro e he; exact hg e he)

theorem raise_noOS (e : PyExc) (h : isOSErr e = false) : NoOS (Run.raise e) := by
  intro x hx; simp [Run.raise] at hx; subst hx; exact h

theorem joinG_noOS (a b : PV) (e : PyExc) (h : joinG a b = .error e) : isOSErr e = false := by
  obtain ⟨di, ds⟩ := a
  obtain ⟨bi, bs⟩ := b
  by_cases h1 : ds = []
  · rw [(joinGSpec_proven _ _).1 h1] at h; cases h
  · by_cases h2 : bs = []
    · rw [(joinGSpec_proven _ _).2.1 h1 h2] at h; cases h
    · by_cases hk : di = bi
      · rw [(joinGSpec_proven _ _).2.2.2 h1 h2 hk] at h; cases h
      · rw [(joinGSpec_proven _ _).2.2.1 h1 h2 hk] at h; cases h; rfl

theorem rlistdir_noOS (o : GOs) : ∀ (n : Nat) (d : PV) (dfd : Option Int) (dironly incl : Bool),
    NoOS (rlistdir o n d dfd dironly incl)
  | 0, d, dfd, dironly, incl => raise_noOS _ rfl
  | n + 1, d, dfd, dironly, incl => by
    unfold rlistdir
    cases hl : listdir o d dfd dironly with
    | error x => exact raise_noOS x ((listdirSpec_proven o d dfd dironly).2.2.1 x hl)
    | ok names =>
      apply forL_noOS
      intro x _
      cases hs : (if incl then (.ok true : Py Bool) else (ishidden x).map (!·)) with
      | error e =>
        simp only
        apply raise_noOS
        cases incl
        · obtain ⟨isb, s⟩ := x
          cases s with
          | nil => simp [ishidden_eq, Except.map] at hs; subst hs; rfl
          | cons c t => simp [ishidden_eq, Except.map] at hs
        · cases hs
      | ok b =>
        cases b with
        | false => intro e he; simp [Run.nil] at he
        | true =>
          apply seq_noOS _ _ (by intro e he; simp [Run.yield1] at he)
          split
          · rename_i e he
            apply raise_noOS
            split at he
            · exact joinG_noOS _ _ _ he
            · cases he
          · apply forR_noOS _ _ (rlistdir_noOS o n _ dfd dironly incl)
            intro y
            split
            · intro e he; simp [Run.yield1] at he
            · rename_i e he; exact raise_noOS e (joinG_noOS _ _ _ he)

theorem rlistdirSpec_proven : RlistdirSpec := by
  refine ⟨listdirSpec_proven, joinGSpec_proven, fun o n d dfd dironly incl =>
    ⟨fun e he => ?_, fun names hn => ⟨fun hne => ?_, fun hi pre x post hnames hpre hx hok => ?_⟩,
     rlistdir_noOS o n d dfd dironly incl⟩⟩
  · simp [rlistdir, he]
  · simp only [rlistdir, hn]
    rw [← forL_filter]
    apply forL_ext
    intro x hx
    rw [shown_eq incl x (hne x hx)]
    by_cases hb : showB incl x = true
    · simp only [hb, ite_true]; rfl
    · simp [hb]
  · subst hi
    simp only [rlistdir, hn, hnames]
    rw [forL_err _ pre x post _ ?h1 ?h2]
    · congr 1
      apply flatMap_shown _ _ pre
      intro y hy
      try dsimp only
      rw [shown_eq false y (hpre y hy)]
      by_cases hb : showB false y = true
      · simp only [hb, ite_true]; rfl
      · simp [hb]
    case h1 =>
      intro y hy
      try dsimp only
      rw [shown_eq false y (hpre y hy)]
      by_cases hb : showB false y = true
      · simp only [hb]; exact hok y (List.mem_filter.mpr ⟨hy, hb⟩)
      · simp only [Bool.not_eq_true] at hb
        simp [hb, Run.nil]
    case h2 =>
      obtain ⟨isb, s⟩ := x
      simp only at hx
      subst hx
      simp [ishidden_eq, Except.map]

/-! ### `_glob2` -/

/-- `_glob2(dirname, pattern, dir_fd, dironly, include_hidden)`, for every file system: with a
pattern other than `'**'`/`b'**'` the `assert` fails (asserts enabled; scope); else `pattern[:0]`
is yielded first when `dirname` is empty or `_isdir(dirname, dir_fd)` (whose exception is raised;
it is never an `OSError`), then the whole run of `_rlistdir(dirname, ...)`. It never ends in an
`OSError`. -/
def Glob2Spec : Prop :=
  IsdirSpec ∧ RlistdirSpec ∧
  ∀ (o : GOs) (d pat : PV) (dfd : Option Int) (dironly incl : Bool),
    (pat.s ≠ [42, 42] → glob2 o d pat dfd dironly incl = .raise (.assertionError "")) ∧
    (pat.s = [42, 42] →
      (d.s = [] → glob2 o d pat dfd dironly incl =
        ⟨⟨pat.isb, []⟩ :: (rlistdir o o.fuel d dfd dironly incl).ys, (rlistdir o o.fuel d dfd dironly incl).exc⟩) ∧
      (d.s ≠ [] → isdirG o d dfd = .ok true → glob2 o d pat dfd dironly incl =
        ⟨⟨pat.isb, []⟩ :: (rlistdir o o.fuel d dfd dironly incl).ys, (rlistdir o o.fuel d dfd dironly incl).exc⟩) ∧
      (d.s ≠ [] → isdirG o d dfd = .ok false → glob2 o d pat dfd dironly incl = rlistdir o o.fuel d dfd dironly incl) ∧
      (∀ e, d.s ≠ [] → isdirG o d dfd = .error e → glob2 o d pat dfd dironly incl = .raise e)) ∧
    NoOS (glob2 o d pat dfd dironly incl)

theorem glob2Spec_proven : Glob2Spec := by
  refine ⟨isdirSpec_proven, rlistdirSpec_proven, fun o d pat dfd dironly incl =>
    ⟨fun hp => ?_, fun hp => ⟨fun hd => ?_, fun hd hi => ?_, fun hd hi => ?_, fun e hd hi => ?_⟩, ?_⟩⟩
  · have : isrecursive (.pv pat) = false := by
      rw [isrecursiveSpec_proven.1]; simp [hp]
    simp [glob2, this]
  · have : isrecursive (.pv pat) = true := by rw [isrecursiveSpec_proven.1]; simp [hp]
    simp [glob2, this, hd, Run.seq, Run.yield1]
  · have : isrecursive (.pv pat) = true := by rw [isrecursiveSpec_proven.1]; simp [hp]
    simp [glob2, this, hd, hi, Run.seq, Run.yield1]
  · have : isrecursive (.pv pat) = true := by rw [isrecursiveSpec_proven.1]; simp [hp]
    simp [glob2, this, hd, hi, Run.seq, Run.nil]
  · have : isrecursive (.pv pat) = true := by rw [isrecursiveSpec_proven.1]; simp [hp]
    simp [glob2, this, hd, hi, Run.seq, Run.raise]
  · unfold glob2
    split
    · exact raise_noOS _ rfl
    · apply seq_noOS _ _ _ (rlistdir_noOS o _ d dfd dironly incl)
      split
      · intro e he; simp [Run.yield1] at he
      · split
        · rename_i e he; exact raise_noOS e ((isdirSpec_proven.2 o d dfd).2.2 e he)
        · intro e he; simp [Run.yield1] at he
        · intro e he; simp [Run.nil] at he

/-! ### `_iglob` -/

/-- `has_magic`, resolved: a `*`, `?` or `[`. -/
def mag (v : PV) : Prop := 42 ∈ v.s ∨ 63 ∈ v.s ∨ 91 ∈ v.s

instance (v : PV) : Decidable (mag v) := by unfold mag; infer_instance

/-- `if <r>: yield y`, with `r`'s exception raised. -/
def condRun (r : Py Bool) (y : PV) : Run :=
  match r with
  | .error e => .raise e
  | .ok true => .yield1 y
  | .ok false => .nil

/-- The `glob_in_dir` `_iglob` picks for a basename. -/
def gidOf {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (o : GOs) (bn : PV)
    (dfd : Option Int) (rec dironly incl : Bool) (p : PV) : Run :=
  if mag bn then
    if rec = true ∧ bn.s = [42, 42] then glob2 o p bn dfd dironly incl
    else .ofPy (glob1 cp mt o p bn dfd dironly incl)
  else .ofPy (glob0 o p bn dfd dironly incl)

/-- `_iglob(pathname, root_dir, dir_fd, recursive, dironly, include_hidden)`, for every file system,
compiler and matcher, by its branches, with `os.path.split(pathname) == (dn, bn)`: without magic,
the `assert not dironly` (asserts enabled), else `pathname` when `_lexists(_join(root_dir,
pathname))` (a non-empty `bn`) or `_isdir(_join(root_dir, dn))` (an empty one); with magic and no
`dn`, `_glob2` for a recursive `'**'`, else `_glob1`, in `root_dir`; else, for every `d` of the
directories (`_iglob` of `dn` with `dironly` when `dn` has magic and is not `pathname`, else just
`dn`), every `name` that `glob_in_dir(_join(root_dir, d), bn)` yields, `os.path.join(d, name)`.
Exceptions end the run where they are raised. -/
def IglobRSpec : Prop :=
  HasMagicSpec ∧ IsrecursiveSpec ∧ Glob0Spec ∧ Glob1Spec ∧ Glob2Spec ∧
  ∀ (M : Type) (cp : PV → Py M) (mt : M → PathArg → Py Bool) (o : GOs) (pathname root : PV)
    (dfd : Option Int) (rec dironly incl : Bool),
    (∃ dn bn, splitP (.val pathname) = .ok (dn, bn)) ∧
    ∀ dn bn, splitP (.val pathname) = .ok (dn, bn) →
      (¬ mag pathname → dironly = true → iglobR cp mt o pathname root dfd rec dironly incl = .raise (.assertionError "")) ∧
      (¬ mag pathname → dironly = false → bn.s ≠ [] →
        iglobR cp mt o pathname root dfd rec dironly incl = condRun (joinG root pathname >>= fun p => lexistsG o p dfd) pathname) ∧
      (¬ mag pathname → dironly = false → bn.s = [] →
        iglobR cp mt o pathname root dfd rec dironly incl = condRun (joinG root dn >>= fun p => isdirG o p dfd) pathname) ∧
      (mag pathname → dn.s = [] →
        iglobR cp mt o pathname root dfd rec dironly incl =
          if rec = true ∧ bn.s = [42, 42] then glob2 o root bn dfd dironly incl
          else .ofPy (glob1 cp mt o root bn dfd dironly incl)) ∧
      (mag pathname → dn.s ≠ [] →
        iglobR cp mt o pathname root dfd rec dironly incl =
          Run.forR (if dn ≠ pathname ∧ mag dn then iglobR cp mt o dn root dfd rec true incl else .yield1 dn)
            fun d => match joinG root d with
              | .error e => .raise e
              | .ok p => Run.forR (gidOf cp mt o bn dfd rec dironly incl p) fun name =>
                  match joinP (.val d) [.val name] with
                  | .ok z => .yield1 z
                  | .error e => .raise e)

theorem hasMagicV_mag (v : PV) : hasMagicV v = decide (mag v) := hasMagicV_eq v

theorem isrec_eq (v : PV) : isrecursive (.pv v) = decide (v.s = [42, 42]) := isrecursiveSpec_proven.1 v

theorem iglobR_unfold {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (o : GOs)
    (pathname root : PV) (dfd : Option Int) (rec dironly incl : Bool) (dn bn : PV)
    (hs : splitP (.val pathname) = .ok (dn, bn)) :
    iglobR cp mt o pathname root dfd rec dironly incl =
      if ¬ hasMagicV pathname then
        if dironly then .raise (.assertionError "")
        else if bn.s ≠ [] then condRun (joinG root pathname >>= fun p => lexistsG o p dfd) pathname
        else condRun (joinG root dn >>= fun p => isdirG o p dfd) pathname
      else if dn.s = [] then
        if rec ∧ isrecursive (.pv bn) then glob2 o root bn dfd dironly incl
        else .ofPy (glob1 cp mt o root bn dfd dironly incl)
      else
        Run.forR (if dn ≠ pathname ∧ hasMagicV dn then iglobR cp mt o dn root dfd rec true incl else .yield1 dn)
          fun d => match joinG root d with
            | .error e => .raise e
            | .ok p => Run.forR ((if hasMagicV bn then
                  if rec ∧ isrecursive (.pv bn) then fun p => glob2 o p bn dfd dironly incl
                  else fun p => .ofPy (glob1 cp mt o p bn dfd dironly incl)
                else fun p => .ofPy (glob0 o p bn dfd dironly incl)) p) fun name =>
                match joinP (.val d) [.val name] with
                | .ok z => .yield1 z
                | .error e => .raise e := by
  rw [iglobR]
  split
  · rename_i e he; rw [hs] at he; cases he
  · rename_i d' b' he
    rw [hs] at he
    cases he
    rfl

theorem gid_eq {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (o : GOs) (bn : PV)
    (dfd : Option Int) (rec dironly incl : Bool) (p : PV) :
    (if mag bn then
        (if rec = true ∧ bn.s = [42, 42] then fun p => glob2 o p bn dfd dironly incl
         else fun p => Run.ofPy (glob1 cp mt o p bn dfd dironly incl))
      else fun p => Run.ofPy (glob0 o p bn dfd dironly incl)) p = gidOf cp mt o bn dfd rec dironly incl p := by
  unfold gidOf
  by_cases hb : mag bn
  · by_cases hr : rec = true ∧ bn.s = [42, 42]
    · simp only [hb, hr, ite_true, and_self]
    · simp only [hb, hr, ite_true, ite_false]
  · simp only [hb, ite_false]


theorem iglobRSpec_proven : IglobRSpec := by
  refine ⟨hasMagicSpec_proven, isrecursiveSpec_proven, glob0Spec_proven, glob1Spec_proven,
    glob2Spec_proven, fun M cp mt o pathname root dfd rec dironly incl => ⟨?_, fun dn bn hs => ?_⟩⟩
  · exact ⟨_, _, rfl⟩
  · rw [iglobR_unfold cp mt o pathname root dfd rec dironly incl dn bn hs]
    simp only [hasMagicV_mag, isrec_eq, decide_eq_true_eq]
    refine ⟨fun hm hd => by simp [hm, hd], fun hm hd hb => by simp [hm, hd, hb],
      fun hm hd hb => by simp [hm, hd, hb], fun hm hd => by simp [hm, hd], fun hm hd => ?_⟩
    simp only [hm, hd, not_true_eq_false, ite_false, gid_eq]

/-! ### `iglob`, `glob` -/

/-- `iglob(pathname, *, root_dir, dir_fd, recursive, include_hidden)`, for every audit hook,
compiler, matcher and file system. When called, it makes the audit call
`sys.audit('glob.glob', pathname, recursive)`; if a hook raises, that is the only audit call and
the call raises the exception. Otherwise it makes
`sys.audit('glob.glob/2', pathname, recursive, root_dir, dir_fd)` (`root_dir` and `dir_fd` as
passed: `None` or the object); if a hook raises, the call raises it. Otherwise, after exactly
these two audit calls: `os.fspath(root_dir)` (its exception raised; `pathname[:0]` without one);
then the run `it` of `_iglob(pathname, root, dir_fd, recursive, False)`; for an empty `pathname`
or, with `recursive`, one starting `'**'`, its first item is taken at once: an exception it raises
is raised by `iglob` itself, and an empty first item is dropped. -/
def IglobSpec : Prop :=
  IglobRSpec ∧
  ∀ (M : Type) (cp : PV → Py M) (mt : M → PathArg → Py Bool) (aud : String → List AObj → Py Unit)
    (o : GOs) (pathname : PV) (rootDir : Option PathArg) (dfd : Option Int) (rec incl : Bool),
    let a1 : List AObj := [.path (.val pathname), .bool rec]
    let a2 : List AObj := [.path (.val pathname), .bool rec,
      (match rootDir with | none => .none | some a => .path a),
      (match dfd with | none => .none | some n => .int n)]
    (∀ e, aud "glob.glob" a1 = .error e →
      iglob cp mt aud o pathname rootDir dfd rec incl = ([⟨"glob.glob", a1⟩], .error e)) ∧
    (aud "glob.glob" a1 = .ok () → ∀ e, aud "glob.glob/2" a2 = .error e →
      iglob cp mt aud o pathname rootDir dfd rec incl =
        ([⟨"glob.glob", a1⟩, ⟨"glob.glob/2", a2⟩], .error e)) ∧
    (aud "glob.glob" a1 = .ok () → aud "glob.glob/2" a2 = .ok () →
      (iglob cp mt aud o pathname rootDir dfd rec incl).1 = [⟨"glob.glob", a1⟩, ⟨"glob.glob/2", a2⟩] ∧
      (∀ a e, rootDir = some a → fspath a = .error e → (iglob cp mt aud o pathname rootDir dfd rec incl).2 = .error e) ∧
      (∀ root, (rootDir = none ∧ root = ⟨pathname.isb, []⟩ ∨ ∃ a, rootDir = some a ∧ fspath a = .ok root) →
        (¬ (pathname.s = [] ∨ (rec = true ∧ pathname.s.take 2 = [42, 42])) →
          (iglob cp mt aud o pathname rootDir dfd rec incl).2 = .ok (iglobR cp mt o pathname root dfd rec false incl)) ∧
        ((pathname.s = [] ∨ (rec = true ∧ pathname.s.take 2 = [42, 42])) →
          ((iglobR cp mt o pathname root dfd rec false incl).ys = [] → ∀ e,
            (iglobR cp mt o pathname root dfd rec false incl).exc = some e →
            (iglob cp mt aud o pathname rootDir dfd rec incl).2 = .error e) ∧
          ((iglobR cp mt o pathname root dfd rec false incl).ys = [] →
            (iglobR cp mt o pathname root dfd rec false incl).exc = none →
            (iglob cp mt aud o pathname rootDir dfd rec incl).2 = .ok ⟨[], none⟩) ∧
          (∀ y rest, (iglobR cp mt o pathname root dfd rec false incl).ys = y :: rest → y.s ≠ [] →
            (iglob cp mt aud o pathname rootDir dfd rec incl).2 = .ok (iglobR cp mt o pathname root dfd rec false incl)) ∧
          (∀ y rest, (iglobR cp mt o pathname root dfd rec false incl).ys = y :: rest → y.s = [] →
            (iglob cp mt aud o pathname rootDir dfd rec incl).2 =
              .ok ⟨rest, (iglobR cp mt o pathname root dfd rec false incl).exc⟩))))

/-- The tail of `iglob` after the audits and `root_dir`: the first-item skip, when `c`. -/
def iglobTail (it : Run) (c : Prop) [Decidable c] : Py Run :=
  if c then
    match it.ys with
    | [] =>
      match it.exc with
      | none => .ok it
      | some e => .error e
    | s :: rest => .ok (if s.s ≠ [] then it else ⟨rest, it.exc⟩)
  else .ok it

theorem aobj_root (r : Option PathArg) :
    AObj.ofRoot r = (match r with | none => .none | some a => .path a) := by cases r <;> rfl

theorem aobj_fd (r : Option Int) :
    AObj.ofFd r = (match r with | none => .none | some a => .int a) := by cases r <;> rfl

theorem iglob_eq {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (aud : String → List AObj → Py Unit)
    (o : GOs) (pathname : PV) (rootDir : Option PathArg) (dfd : Option Int) (rec incl : Bool) (root : PV)
    (h1 : aud "glob.glob" [.path (.val pathname), .bool rec] = .ok ())
    (h2 : aud "glob.glob/2" [.path (.val pathname), .bool rec, AObj.ofRoot rootDir, AObj.ofFd dfd] = .ok ())
    (hr : rootDir = none ∧ root = ⟨pathname.isb, []⟩ ∨ ∃ a, rootDir = some a ∧ fspath a = .ok root) :
    (iglob cp mt aud o pathname rootDir dfd rec incl).2 =
      iglobTail (iglobR cp mt o pathname root dfd rec false incl)
        (pathname.s = [] ∨ (rec = true ∧ pathname.s.take 2 = [42, 42])) := by
  have hrec : isrecursive (.pv ⟨pathname.isb, pathname.s.take 2⟩) = decide (pathname.s.take 2 = [42, 42]) :=
    isrec_eq _
  rcases hr with ⟨rfl, rfl⟩ | ⟨a, rfl, ha⟩
  · simp only [iglob, h1, h2, bind, Except.bind, pure, Except.pure, hrec, iglobTail, decide_eq_true_eq]
    by_cases hc : pathname.s = [] ∨ (rec = true ∧ pathname.s.take 2 = [42, 42])
    · rw [if_pos hc, if_pos hc]
      rfl
    · rw [if_neg hc, if_neg hc]
  · simp only [iglob, h1, h2, ha, bind, Except.bind, pure, Except.pure, hrec, iglobTail, decide_eq_true_eq]
    by_cases hc : pathname.s = [] ∨ (rec = true ∧ pathname.s.take 2 = [42, 42])
    · rw [if_pos hc, if_pos hc]
      rfl
    · rw [if_neg hc, if_neg hc]

theorem iglobSpec_proven : IglobSpec := by
  refine ⟨iglobRSpec_proven, fun M cp mt aud o pathname rootDir dfd rec incl => ?_⟩
  simp only [← aobj_root, ← aobj_fd]
  refine ⟨fun e he => ?_, fun h1 e he => ?_, fun h1 h2 => ⟨?_, fun a e ha he => ?_, fun root hr => ?_⟩⟩
  · simp [iglob, he]
  · simp [iglob, h1, he]
  · simp [iglob, h1, h2]
  · subst ha; simp [iglob, h1, h2, he, bind, Except.bind]
  · rw [iglob_eq cp mt aud o pathname rootDir dfd rec incl root h1 h2 hr]
    refine ⟨fun hc => ?_, fun hc => ⟨fun hy e he => ?_, fun hy he => ?_, fun y rest hy hne => ?_,
      fun y rest hy he => ?_⟩⟩
    · simp only [iglobTail, hc, ite_false]
    · simp only [iglobTail, hc, ite_true, hy, he]
    · simp only [iglobTail, hc, ite_true, hy, he]
      cases h : iglobR cp mt o pathname root dfd rec false incl
      simp_all
    · simp only [iglobTail, hc, ite_true, hy, hne, ne_eq, not_false_eq_true]
    · simp only [iglobTail, hc, ite_true, hy, he, ne_eq, not_true_eq_false, ite_false]


/-- `glob(...)` is `list(iglob(...))`: the same audit calls as `iglob`; `iglob`'s exception, else the
run's items, or the exception it ends in. With `IglobSpec` this pins every case. -/
def GlobSpec : Prop :=
  IglobSpec ∧
  ∀ (M : Type) (cp : PV → Py M) (mt : M → PathArg → Py Bool) (aud : String → List AObj → Py Unit)
    (o : GOs) (pathname : PV) (rootDir : Option PathArg) (dfd : Option Int) (rec incl : Bool),
    (glob cp mt aud o pathname rootDir dfd rec incl).1 = (iglob cp mt aud o pathname rootDir dfd rec incl).1 ∧
    (∀ e, (iglob cp mt aud o pathname rootDir dfd rec incl).2 = .error e →
      (glob cp mt aud o pathname rootDir dfd rec incl).2 = .error e) ∧
    (∀ it, (iglob cp mt aud o pathname rootDir dfd rec incl).2 = .ok it →
      (it.exc = none → (glob cp mt aud o pathname rootDir dfd rec incl).2 = .ok it.ys) ∧
      (∀ e, it.exc = some e → (glob cp mt aud o pathname rootDir dfd rec incl).2 = .error e))

theorem globSpec_proven : GlobSpec := by
  refine ⟨iglobSpec_proven, fun M cp mt aud o pathname rootDir dfd rec incl =>
    ⟨rfl, fun e he => ?_, fun it hi => ⟨fun hx => ?_, fun e hx => ?_⟩⟩⟩
  · simp [glob, he, bind, Except.bind]
  · simp [glob, hi, hx, bind, Except.bind, Run.toList]
  · simp [glob, hi, hx, bind, Except.bind, Run.toList]

end PyLean.TextLibs.Glob
