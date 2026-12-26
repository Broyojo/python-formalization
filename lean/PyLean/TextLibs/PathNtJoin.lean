import PyLean.TextLibs.PathNtExt

/-!
`ntpath.join` (`Lib/ntpath.py:99-140`, 3.15.2) for every argument list, with the pure-Python `splitroot` (`:174-216`). The arguments are
those of `PathPxJoin.lean`: what `os.fspath` and `_check_arg_types` ask of an object is an arbitrary function of the interpreter state,
which may raise.

`joinNJ` mirrors the body, the `TypeError` of each operation on a `str` and a `bytes` included; `NtJoinAny` gives its result for every
input; `joinNt_unique` says that no other function satisfies it; the end of the file refutes wrong ones. (`joinN` of `PathModel.lean`
is the stateless model that the callers of `join` use.)

Scope: a `str` or `bytes` is one that behaves as its text: an instance of a subclass that overrides something the bodies use is not
modelled. The interpreter runs without `-b`, which makes `p_drive != result_drive` warn of a `str` and a `bytes`. `str.lower` is
`unicodeLower`.
-/

namespace PyLean.TextLibs.Path

open PyLean

variable {σ : Type}

/-! ### The mirror -/

/-- `v[-1] not in seps`, for a `v` that is not empty; `seps` is of the kind `k` and `test` says which characters are in it. -/
def lastNotIn (k : Bool) (test : Nat → Bool) (v : PV) : Except Raised Bool :=
  if v.isb = k then .ok !(test (v.s.getLast?.getD 0))
  else if k then .error (typeE "a bytes-like object is required, not 'str'")
  else .error (typeE "'in <string>' requires string as left operand, not int")

/-- `seps` and `colon_seps`, `:103-108`. -/
def isColonSep (c : Nat) : Bool := c == 58 || isSepN c

/-- `v.lower()`, of the kind of `v`. -/
def lowerN (v : PV) : PV := ⟨v.isb, lowerD v⟩

/-- `:129-132`, with `result_drive` already set to `d`. -/
def relativeNJ (k : Bool) (st : JSt) (d p : PV) : Except Raised JSt :=
  match if st.p.s.isEmpty then .ok false else lastNotIn k isSepN st.p with
  | .error e => .error e
  | .ok sepless => do
    let sepped ← if sepless then addJ st.p ⟨k, [92]⟩ else pure st.p
    return { st with d, p := ← addJ sepped p }

/-- One turn of the loop after `os.fspath`, `:112-132`; `k` is the kind of `path`. -/
def stepNJ (k : Bool) (st : JSt) (q : PV) : Except Raised JSt :=
  let (d, r, t) := splitrootN q.s
  let pDrive : PV := ⟨q.isb, d⟩
  let pRoot : PV := ⟨q.isb, r⟩
  let pPath : PV := ⟨q.isb, t⟩
  if !pRoot.s.isEmpty then
    .ok { d := if !pDrive.s.isEmpty || st.d.s.isEmpty then pDrive else st.d, r := pRoot, p := pPath }
  else if !pDrive.s.isEmpty && pDrive != st.d then
    if lowerN pDrive != lowerN st.d then .ok { d := pDrive, r := pRoot, p := pPath }
    else relativeNJ k st pDrive pPath
  else relativeNJ k st st.d pPath

/-- `for p in paths:`, `:111-132`; `splitroot(p)` calls `os.fspath(p)`. -/
def loopNJ (k : Bool) : List (JArg σ) → JSt → σ → Except Raised JSt × σ
  | [], st, s => (.ok st, s)
  | p :: r, st, s =>
    match fspathJ p s with
    | (.error e, s) => (.error e, s)
    | (.ok q, s) =>
      match stepNJ k st q with
      | .error e => (.error e, s)
      | .ok st => loopNJ k r st s

/-- `:134-137`. -/
def endNJ (k : Bool) (st : JSt) : Except Raised PV :=
  match if !st.p.s.isEmpty && st.r.s.isEmpty && !st.d.s.isEmpty then lastNotIn k isColonSep st.d else .ok false with
  | .error e => .error e
  | .ok true => do addJ (← addJ st.d ⟨k, [92]⟩) st.p
  | .ok false => do addJ (← addJ st.d st.r) st.p

/-- `ntpath.join(path, *paths)`, `Lib/ntpath.py:99-140`. The `os.fspath` of `splitroot(path)` gets a `str` or `bytes`. -/
def joinNJ (path : JArg σ) (paths : List (JArg σ)) (s : σ) : Py PV × σ :=
  match fspathJ path s with
  | (.error e, s) => (.error e.exc, s)
  | (.ok path, s) =>
    let k := path.isb
    let (d, r, t) := splitrootN path.s
    match loopNJ k paths ⟨⟨k, d⟩, ⟨k, r⟩, ⟨k, t⟩⟩ s with
    | (.error e, s) => exceptJ "join" (.val path :: paths) e s
    | (.ok st, s) =>
      match endNJ k st with
      | .error e => exceptJ "join" (.val path :: paths) e s
      | .ok v => (.ok v, s)

/-! ### The statement -/

/-- `t` after the path `p`, with a `\` between them unless `p` is empty or ends in a slash. -/
def glueN (p t : List Nat) : List Nat :=
  if p = [] ∨ (∃ c, p.getLast? = some c ∧ isSepN c = true) then p ++ t else p ++ [92] ++ t

/-- `D` is a drive, and another one than `old`: not the same up to case. A `str` and a `bytes` are never the same. -/
def OtherDrive (old D : PV) : Prop := D.s ≠ [] ∧ lowerN D ≠ lowerN old

/-- What the part `q` makes of the drive, the root and the path so far, `k` being the kind of the first argument.
* With a root it replaces the root and the path, and the drive too if it has one or there was none.
* With another drive and no root it replaces everything.
* Otherwise it is relative: its tail follows the path (`glueN`), and its drive, if it has one, is the one kept, in its case.
Only the last asks that the kinds agree, and the path need not be of the kind `k` when it is empty. -/
inductive NtMerge (k : Bool) (st : JSt) (q : PV) : JSt → Prop where
  | root {D R T : List Nat} : NtRootShape q.s D R T → R ≠ [] → D ≠ [] ∨ st.d.s = [] → NtMerge k st q ⟨⟨q.isb, D⟩, ⟨q.isb, R⟩, ⟨q.isb, T⟩⟩
  | rootOnly {R T : List Nat} : NtRootShape q.s [] R T → R ≠ [] → st.d.s ≠ [] → NtMerge k st q ⟨st.d, ⟨q.isb, R⟩, ⟨q.isb, T⟩⟩
  | drive {D T : List Nat} : NtRootShape q.s D [] T → OtherDrive st.d ⟨q.isb, D⟩ → NtMerge k st q ⟨⟨q.isb, D⟩, ⟨q.isb, []⟩, ⟨q.isb, T⟩⟩
  | relative {D T : List Nat} : NtRootShape q.s D [] T → ¬OtherDrive st.d ⟨q.isb, D⟩ → st.p.s = [] ∨ st.p.isb = k → st.p.isb = q.isb →
    NtMerge k st q ⟨if D = [] then st.d else ⟨q.isb, D⟩, st.r, ⟨q.isb, glueN st.p.s T⟩⟩

/-- The text of `c in seps` with `seps` of the kind `k` and `c` from the other one, and of `a + b` with `a` of the kind `a` and `b` of
the other one. -/
def inText (k : Bool) : String := if k then "a bytes-like object is required, not 'str'" else "'in <string>' requires string as left operand, not int"
def addText (a : Bool) : String := if a then "can't concat str to bytes" else "can only concatenate str (not \"bytes\") to str"

/-- The part `q` is relative and of the wrong kind: `x` is the exception. -/
inductive NtClash (k : Bool) (st : JSt) (q : PV) : PyExc → Prop where
  | last {D T : List Nat} : NtRootShape q.s D [] T → ¬OtherDrive st.d ⟨q.isb, D⟩ → st.p.s ≠ [] → st.p.isb ≠ k → NtClash k st q (.typeError (inText k))
  | add {D T : List Nat} : NtRootShape q.s D [] T → ¬OtherDrive st.d ⟨q.isb, D⟩ → st.p.s = [] ∨ st.p.isb = k → st.p.isb ≠ q.isb →
    NtClash k st q (.typeError (addText st.p.isb))

/-- A drive and a path without a root. -/
def Rootless (st : JSt) : Prop := st.p.s ≠ [] ∧ st.r.s = [] ∧ st.d.s ≠ []

/-- A `\` belongs between them, unless the drive ends in a colon or a slash (`c:` and `a` make `c:a`). -/
def NeedsSep (st : JSt) : Prop := Rootless st ∧ ∀ c, st.d.s.getLast? = some c → isColonSep c = false

/-- The drive, the root and the path are put together, or the exception `x` is raised, `k` being the kind of the first argument. They
must agree in kind; but `k` matters only when the end of the drive is looked at. -/
def NtEnd (k : Bool) (st : JSt) (r : Except PyExc PV) : Prop :=
  (Rootless st ∧ st.d.isb ≠ k → r = .error (.typeError (inText k))) ∧
  (¬(Rootless st ∧ st.d.isb ≠ k) →
    (NeedsSep st →
      (st.d.isb = st.p.isb → r = .ok ⟨st.d.isb, st.d.s ++ [92] ++ st.p.s⟩) ∧
      (st.d.isb ≠ st.p.isb → r = .error (.typeError (addText st.d.isb)))) ∧
    (¬NeedsSep st →
      (st.d.isb = st.r.isb ∧ st.r.isb = st.p.isb → r = .ok ⟨st.d.isb, st.d.s ++ st.r.s ++ st.p.s⟩) ∧
      (¬(st.d.isb = st.r.isb ∧ st.r.isb = st.p.isb) → r = .error (.typeError (addText st.d.isb)))))

/-- The parts, read by `os.fspath` in order from the state `s`, are merged one after the other. -/
inductive Merged (k : Bool) : List (JArg σ) → JSt → σ → JSt → σ → Prop where
  | nil {st : JSt} {s : σ} : Merged k [] st s st s
  | cons {b : JArg σ} {r : List (JArg σ)} {st st1 st2 : JSt} {s s1 s2 : σ} {q : PV} :
    fspathJ b s = (.ok q, s1) → NtMerge k st q st1 → Merged k r st1 s1 st2 s2 → Merged k (b :: r) st s st2 s2

/-- The parts are read by `os.fspath` in order, each once, up to the first that fails, and none after it.
* An error of `os.fspath(path)` is the result.
* When all merge, their drive, root and path are put together (`NtEnd`).
* An exception of a later argument that is no `TypeError`, `AttributeError` or `BytesWarning` is the result. After one of these, or
  the `TypeError` of a `str` that meets a `bytes`, the arguments as they were given are looked at (`Explained`). -/
def NtJoinSpec (F : JoinFn) : Prop :=
  ∀ (σ : Type) (a : JArg σ) (p : List (JArg σ)) (s s1 : σ),
    (∀ e, fspathJ a s = (.error e, s1) → F a p s = (.error e.exc, s1)) ∧
    (∀ v D R T, fspathJ a s = (.ok v, s1) → NtRootShape v.s D R T →
      (∀ st s2, Merged v.isb p ⟨⟨v.isb, D⟩, ⟨v.isb, R⟩, ⟨v.isb, T⟩⟩ s1 st s2 →
        (∀ t, NtEnd v.isb st (.ok t) → F a p s = (.ok t, s2)) ∧
        (∀ x, NtEnd v.isb st (.error x) → Explained "join" (.val v :: p) x s2 (F a p s))) ∧
      (∀ (pre : List (JArg σ)) (b : JArg σ) (post : List (JArg σ)) (st : JSt) (s2 s3 : σ), p = pre ++ b :: post →
        Merged v.isb pre ⟨⟨v.isb, D⟩, ⟨v.isb, R⟩, ⟨v.isb, T⟩⟩ s1 st s2 →
        (∀ e, fspathJ b s2 = (.error e, s3) → e.caught = false → F a p s = (.error e.exc, s3)) ∧
        (∀ e, fspathJ b s2 = (.error e, s3) → e.caught = true → Explained "join" (.val v :: p) e.exc s3 (F a p s)) ∧
        (∀ q x, fspathJ b s2 = (.ok q, s3) → NtClash v.isb st q x → Explained "join" (.val v :: p) x s3 (F a p s))))

/-- Arguments that `os.fspath` finds to be all of one kind are joined without an error, to a path of that kind. -/
def NtJoinKind (F : JoinFn) : Prop :=
  ∀ (σ : Type) (a : JArg σ) (p : List (JArg σ)) (s s1 s2 : σ) (v : PV) (ts : List (List Nat)),
    fspathJ a s = (.ok v, s1) → Reads v.isb p s1 ts s2 → ∃ t, F a p s = (.ok ⟨v.isb, t⟩, s2)

def NtJoinAny : Prop := NtJoinSpec @joinNJ ∧ NtJoinKind @joinNJ

/-- "All of these functions accept either only bytes or only string objects as their parameters" (`Doc/library/os.path.rst`): two
paths of different kinds are refused. -/
def NtJoinRefusesMix : Prop :=
  ∀ a b : PV, a.isb ≠ b.isb → ∃ e, (joinNJ (.val a) [.val b] ()).1 = .error e

/-! ### The proof -/

theorem addJ_same {a b : PV} (h : a.isb = b.isb) : addJ a b = .ok ⟨a.isb, a.s ++ b.s⟩ := by simp [addJ, h]
theorem addJ_ne {a b : PV} (h : a.isb ≠ b.isb) : addJ a b = .error (typeE (addText a.isb)) := by
  cases ha : a.isb <;> simp [addJ, ha, addText] <;> simp [ha] at h <;> simp [h]
theorem lastNotIn_same {k : Bool} {t : Nat → Bool} {v : PV} (h : v.isb = k) : lastNotIn k t v = .ok !(t (v.s.getLast?.getD 0)) := by
  simp [lastNotIn, h]
theorem lastNotIn_ne {k : Bool} {t : Nat → Bool} {v : PV} (h : v.isb ≠ k) : lastNotIn k t v = .error (typeE (inText k)) := by
  cases k <;> simp [lastNotIn, inText, h]

theorem last_of_ne {l : List Nat} (h : l ≠ []) : ∃ c, l.getLast? = some c := ⟨_, List.getLast?_eq_some_getLast h⟩

theorem glueN_empty (t : List Nat) : glueN [] t = t := by simp [glueN]
theorem glueN_sep {p t : List Nat} {c : Nat} (h : p.getLast? = some c) (hc : isSepN c = true) : glueN p t = p ++ t := by
  rw [glueN, if_pos (.inr ⟨c, h, hc⟩)]
theorem glueN_no {p t : List Nat} {c : Nat} (h : p.getLast? = some c) (hc : isSepN c = false) : glueN p t = p ++ [92] ++ t := by
  rw [glueN, if_neg]
  rintro (rfl | ⟨d, hd, hd2⟩)
  · simp at h
  · rw [h] at hd; cases hd; rw [hc] at hd2; cases hd2

theorem relative_ok {k : Bool} {st : JSt} {d p : PV} (h : st.p.s = [] ∨ st.p.isb = k) (h2 : st.p.isb = p.isb) :
    relativeNJ k st d p = .ok ⟨d, st.r, ⟨p.isb, glueN st.p.s p.s⟩⟩ := by
  obtain ⟨d0, r0, ⟨b0, t0⟩⟩ := st
  obtain ⟨pb, pt⟩ := p
  simp only at h h2
  subst h2
  by_cases h0 : t0 = []
  · subst h0
    simp [relativeNJ, addJ, glueN_empty, bind, Except.bind, pure, Except.pure]
  · obtain ⟨c, hc⟩ := last_of_ne h0
    have hk : b0 = k := h.resolve_left h0
    subst hk
    cases hs : isSepN c with
    | true => simp [relativeNJ, addJ, h0, lastNotIn, hc, hs, glueN_sep hc hs, bind, Except.bind, pure, Except.pure]
    | false => simp [relativeNJ, addJ, h0, lastNotIn, hc, hs, glueN_no hc hs, bind, Except.bind, pure, Except.pure]

theorem relative_last {k : Bool} {st : JSt} {d p : PV} (h : st.p.s ≠ []) (h2 : st.p.isb ≠ k) :
    relativeNJ k st d p = .error (typeE (inText k)) := by
  simp [relativeNJ, h, lastNotIn_ne h2, bind, Except.bind]

theorem relative_add {k : Bool} {st : JSt} {d p : PV} (h : st.p.s = [] ∨ st.p.isb = k) (h2 : st.p.isb ≠ p.isb) :
    relativeNJ k st d p = .error (typeE (addText st.p.isb)) := by
  by_cases h0 : st.p.s = []
  · have : ({ st.p with s := [] } : PV) = st.p := by rw [← h0]
    simp [relativeNJ, h0, addJ_ne h2, bind, Except.bind, pure, Except.pure]
  · have hk := h.resolve_left h0
    simp only [relativeNJ, List.isEmpty_iff, h0, ite_false, lastNotIn_same hk, bind, Except.bind]
    cases (!isSepN (st.p.s.getLast?.getD 0)) with
    | false => simp [addJ_ne h2, pure, Except.pure]
    | true =>
      simp only [ite_true, addJ_same (a := st.p) (b := ⟨k, [92]⟩) hk]
      rw [addJ_ne (a := ⟨st.p.isb, st.p.s ++ [92]⟩) h2]

/-- A part without a root and with no other drive. -/
theorem step_relative {k : Bool} {st : JSt} {q : PV} {D T : List Nat} (h : NtRootShape q.s D [] T) (hd : ¬OtherDrive st.d ⟨q.isb, D⟩) :
    stepNJ k st q = relativeNJ k st (if D = [] then st.d else ⟨q.isb, D⟩) ⟨q.isb, T⟩ := by
  simp only [stepNJ, root_eq h, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases h0 : D = []
  · simp [h0]
  · have hl : lowerN ⟨q.isb, D⟩ = lowerN st.d := by
      apply Classical.byContradiction; intro h1; exact hd ⟨h0, h1⟩
    by_cases h1 : (⟨q.isb, D⟩ : PV) = st.d
    · simp [h0, h1]
    · simp [h0, h1, hl]

theorem step_merge {k : Bool} {st st' : JSt} {q : PV} (h : NtMerge k st q st') : stepNJ k st q = .ok st' := by
  cases h with
  | @root D R T h hr hd =>
    simp only [stepNJ, root_eq h]
    rcases hd with hd | hd <;> simp [hr, hd]
  | @rootOnly R T h hr hd => simp [stepNJ, root_eq h, hr, hd]
  | @drive D T h hd =>
    have h1 : (⟨q.isb, D⟩ : PV) ≠ st.d := by
      intro e; exact hd.2 (by rw [e])
    have h2 : D ≠ [] := hd.1
    simp [stepNJ, root_eq h, h1, h2, hd.2]
  | @relative D T h hd h1 h2 => rw [step_relative h hd, relative_ok (p := ⟨q.isb, T⟩) h1 h2]

theorem step_clash {k : Bool} {st : JSt} {q : PV} {x : PyExc} (h : NtClash k st q x) : ∃ e, stepNJ k st q = .error e ∧ e.caught = true ∧ e.exc = x := by
  cases h with
  | last h hd h1 h2 => exact ⟨_, by rw [step_relative h hd, relative_last h1 h2], rfl, rfl⟩
  | @add _ T h hd h1 h2 => exact ⟨_, by rw [step_relative h hd, relative_add (p := ⟨q.isb, T⟩) h1 h2], rfl, rfl⟩

/-- A part merges or clashes. -/
theorem merge_cases (k : Bool) (st : JSt) (q : PV) : (∃ st', NtMerge k st q st') ∨ ∃ x, NtClash k st q x := by
  obtain ⟨D, R, T, h⟩ := root_exists q.s
  by_cases hr : R = []
  · subst hr
    by_cases hd : OtherDrive st.d ⟨q.isb, D⟩
    · exact .inl ⟨_, .drive h hd⟩
    · by_cases h1 : st.p.s = [] ∨ st.p.isb = k
      · by_cases h2 : st.p.isb = q.isb
        · exact .inl ⟨_, .relative h hd h1 h2⟩
        · exact .inr ⟨_, .add h hd h1 h2⟩
      · exact .inr ⟨_, .last h hd (fun h => h1 (.inl h)) (fun h => h1 (.inr h))⟩
  · by_cases hd : D ≠ [] ∨ st.d.s = []
    · exact .inl ⟨_, .root h hr hd⟩
    · have hD : D = [] := by
        apply Classical.byContradiction; intro h; exact hd (.inl h)
      subst hD
      exact .inl ⟨_, .rootOnly h hr (fun h => hd (.inr h))⟩

theorem loopNJ_merged {k : Bool} {pre : List (JArg σ)} {st st' : JSt} {s s' : σ} (h : Merged k pre st s st' s') :
    ∀ rest : List (JArg σ), loopNJ k (pre ++ rest) st s = loopNJ k rest st' s' := by
  induction h with
  | nil => intro rest; rfl
  | cons h1 h2 _ ih =>
    intro rest
    simp only [List.cons_append, loopNJ, h1, step_merge h2]
    exact ih rest

def outE (r : Except Raised PV) : Except PyExc PV := match r with | .ok v => .ok v | .error e => .error e.exc

theorem needsSep_iff {st : JSt} (h : Rootless st) : NeedsSep st ↔ isColonSep (st.d.s.getLast?.getD 0) = false := by
  obtain ⟨c, hc⟩ := last_of_ne h.2.2
  simp [NeedsSep, h, hc]

/-- `:134-137` gives the result of `NtEnd`, and only `TypeError`s. -/
theorem end_mirror (k : Bool) (st : JSt) : NtEnd k st (outE (endNJ k st)) ∧ ∀ e, endNJ k st = .error e → e.caught = true := by
  have plain : endNJ k st = (do addJ (← addJ st.d st.r) st.p) → ¬NeedsSep st → ¬(Rootless st ∧ st.d.isb ≠ k) →
      NtEnd k st (outE (endNJ k st)) ∧ ∀ e, endNJ k st = .error e → e.caught = true := by
    intro he hn hc
    rw [he]
    by_cases h1 : st.d.isb = st.r.isb
    · rw [addJ_same h1]
      by_cases h2 : st.r.isb = st.p.isb
      · have h3 : addJ ⟨st.d.isb, st.d.s ++ st.r.s⟩ st.p = .ok ⟨st.d.isb, st.d.s ++ st.r.s ++ st.p.s⟩ := addJ_same (h1.trans h2)
        simp only [bind, Except.bind, h3, outE]
        exact ⟨⟨fun h => absurd h hc, fun _ => ⟨fun h => absurd h hn, fun _ => ⟨fun _ => rfl, fun h => absurd ⟨h1, h2⟩ h⟩⟩⟩, fun e h => by cases h⟩
      · have h3 : addJ ⟨st.d.isb, st.d.s ++ st.r.s⟩ st.p = .error (typeE (addText st.d.isb)) :=
          addJ_ne (a := ⟨st.d.isb, st.d.s ++ st.r.s⟩) (fun h => h2 (h1.symm.trans h))
        simp only [bind, Except.bind, h3, outE]
        exact ⟨⟨fun h => absurd h hc, fun _ => ⟨fun h => absurd h hn, fun _ => ⟨fun h => absurd h.2 h2, fun _ => rfl⟩⟩⟩, fun e h => by cases h; rfl⟩
    · rw [addJ_ne h1]
      simp only [bind, Except.bind, outE]
      exact ⟨⟨fun h => absurd h hc, fun _ => ⟨fun h => absurd h hn, fun _ => ⟨fun h => absurd h.1 h1, fun _ => rfl⟩⟩⟩, fun e h => by cases h; rfl⟩
  by_cases h : Rootless st
  · have hb : (!st.p.s.isEmpty && st.r.s.isEmpty && !st.d.s.isEmpty) = true := by
      obtain ⟨h1, h2, h3⟩ := h; simp [h1, h2, h3]
    by_cases hk : st.d.isb = k
    · cases hs : isColonSep (st.d.s.getLast?.getD 0) with
      | true =>
        refine plain ?_ ?_ (fun h => h.2 hk)
        · simp [endNJ, hb, lastNotIn_same hk, hs]
        · rw [needsSep_iff h, hs]; simp
      | false =>
        have hn := (needsSep_iff h).2 hs
        have he : endNJ k st = addJ ⟨st.d.isb, st.d.s ++ [92]⟩ st.p := by
          simp [endNJ, hb, lastNotIn_same hk, hs, bind, Except.bind, addJ_same (a := st.d) (b := ⟨k, [92]⟩) hk]
        rw [he]
        by_cases hp : st.d.isb = st.p.isb
        · rw [addJ_same (a := ⟨st.d.isb, st.d.s ++ [92]⟩) hp]
          exact ⟨⟨fun h => absurd hk h.2, fun _ => ⟨fun _ => ⟨fun _ => rfl, fun h => absurd hp h⟩, fun h => absurd hn h⟩⟩, fun e h => by cases h⟩
        · rw [addJ_ne (a := ⟨st.d.isb, st.d.s ++ [92]⟩) hp]
          exact ⟨⟨fun h => absurd hk h.2, fun _ => ⟨fun _ => ⟨fun h => absurd h hp, fun _ => rfl⟩, fun h => absurd hn h⟩⟩, fun e h => by cases h; rfl⟩
    · have he : endNJ k st = .error (typeE (inText k)) := by simp [endNJ, hb, lastNotIn_ne hk]
      rw [he]
      exact ⟨⟨fun _ => rfl, fun h1 => absurd ⟨h, hk⟩ h1⟩, fun e h => by cases h; rfl⟩
  · refine plain ?_ (fun hn => h hn.1) (fun hn => h hn.1)
    have hb : (!st.p.s.isEmpty && st.r.s.isEmpty && !st.d.s.isEmpty) = false := by
      cases hx : (!st.p.s.isEmpty && st.r.s.isEmpty && !st.d.s.isEmpty) with
      | false => rfl
      | true => exact absurd (by simpa [Rootless, and_assoc] using hx) h
    simp [endNJ, hb]

theorem end_unique {k : Bool} {st : JSt} {r r' : Except PyExc PV} (h : NtEnd k st r) (h' : NtEnd k st r') : r = r' := by
  by_cases h1 : Rootless st ∧ st.d.isb ≠ k
  · exact (h.1 h1).trans (h'.1 h1).symm
  · have h := h.2 h1
    have h' := h'.2 h1
    by_cases h2 : NeedsSep st
    · by_cases h3 : st.d.isb = st.p.isb
      · exact ((h.1 h2).1 h3).trans ((h'.1 h2).1 h3).symm
      · exact ((h.1 h2).2 h3).trans ((h'.1 h2).2 h3).symm
    · by_cases h3 : st.d.isb = st.r.isb ∧ st.r.isb = st.p.isb
      · exact ((h.2 h2).1 h3).trans ((h'.2 h2).1 h3).symm
      · exact ((h.2 h2).2 h3).trans ((h'.2 h2).2 h3).symm

theorem joinNJ_ok {a : JArg σ} {p : List (JArg σ)} {s s1 : σ} {v : PV} {D R T : List Nat} (h : fspathJ a s = (.ok v, s1))
    (hr : NtRootShape v.s D R T) :
    joinNJ a p s = match loopNJ v.isb p ⟨⟨v.isb, D⟩, ⟨v.isb, R⟩, ⟨v.isb, T⟩⟩ s1 with
      | (.error e, s) => exceptJ "join" (.val v :: p) e s
      | (.ok st, s) => match endNJ v.isb st with
        | .error e => exceptJ "join" (.val v :: p) e s
        | .ok v => (.ok v, s) := by
  simp only [joinNJ, h, root_eq hr]

theorem ntJoinSpec_joinNJ : NtJoinSpec @joinNJ := by
  intro σ a p s s1
  refine ⟨fun e h => by simp only [joinNJ, h], fun v D R T h hr => ⟨fun st s2 hm => ?_, fun pre b post st s2 s3 hp hm => ?_⟩⟩
  · have hl := loopNJ_merged hm []
    rw [List.append_nil] at hl
    have hj : joinNJ a p s = match endNJ v.isb st with
        | .error e => exceptJ "join" (.val v :: p) e s2
        | .ok v => (.ok v, s2) := by rw [joinNJ_ok h hr, hl]; rfl
    obtain ⟨h1, h2⟩ := end_mirror v.isb st
    refine ⟨fun t ht => ?_, fun x hx => ?_⟩
    · have := end_unique h1 ht
      cases he : endNJ v.isb st with
      | error e => rw [he] at this; cases this
      | ok w => rw [he] at this; cases this; rw [hj, he]
    · have := end_unique h1 hx
      cases he : endNJ v.isb st with
      | ok w => rw [he] at this; cases this
      | error e =>
        rw [he] at this; cases this
        rw [hj, he]
        exact explained_except "join" _ e (h2 e he) s2
  · have hl := loopNJ_merged hm (b :: post)
    rw [← hp] at hl
    have hj : ∀ e, loopNJ v.isb (b :: post) st s2 = (.error e, s3) → joinNJ a p s = exceptJ "join" (.val v :: p) e s3 := by
      intro e he
      rw [joinNJ_ok h hr, hl, he]
    refine ⟨fun e h1 hc => ?_, fun e h1 hc => ?_, fun q x h1 hx => ?_⟩
    · rw [hj e (by simp only [loopNJ, h1])]
      simp only [exceptJ, hc, Bool.false_eq_true, ite_false]
    · rw [hj e (by simp only [loopNJ, h1])]
      exact explained_except "join" _ e hc s3
    · obtain ⟨e, h2, hc, rfl⟩ := step_clash hx
      rw [hj e (by simp only [loopNJ, h1, h2])]
      exact explained_except "join" _ e hc s3

/-- All of the state is of the kind `k`. -/
def OfKind (k : Bool) (st : JSt) : Prop := st.d.isb = k ∧ st.r.isb = k ∧ st.p.isb = k

theorem merge_kind {k : Bool} {st : JSt} (h : OfKind k st) (t : List Nat) : ∃ st', NtMerge k st ⟨k, t⟩ st' ∧ OfKind k st' := by
  rcases merge_cases k st ⟨k, t⟩ with ⟨st', hm⟩ | ⟨x, hx⟩
  · refine ⟨st', hm, ?_⟩
    cases hm with
    | root => exact ⟨rfl, rfl, rfl⟩
    | rootOnly => exact ⟨h.1, rfl, rfl⟩
    | drive => exact ⟨rfl, rfl, rfl⟩
    | relative =>
      refine ⟨?_, h.2.1, rfl⟩
      dsimp only
      split
      · exact h.1
      · rfl
  · cases hx with
    | last _ _ _ h4 => exact absurd h.2.2 h4
    | add _ _ _ h4 => exact absurd h.2.2 h4

theorem merged_kind {k : Bool} {p : List (JArg σ)} {s s2 : σ} {ts : List (List Nat)} (h : Reads k p s ts s2) :
    ∀ st, OfKind k st → ∃ st', Merged k p st s st' s2 ∧ OfKind k st' := by
  induction h with
  | nil => intro st hk; exact ⟨st, .nil, hk⟩
  | @cons b r s s1 s2 t ts h1 _ ih =>
    intro st hk
    obtain ⟨st1, h2, hk1⟩ := merge_kind hk t
    obtain ⟨st2, h3, hk2⟩ := ih st1 hk1
    exact ⟨st2, .cons h1 h2 h3, hk2⟩

theorem ntJoinKind_joinNJ : NtJoinKind @joinNJ := by
  intro σ a p s s1 s2 v ts h hr
  obtain ⟨D, R, T, hs⟩ := root_exists v.s
  obtain ⟨st, hm, hk⟩ := merged_kind hr ⟨⟨v.isb, D⟩, ⟨v.isb, R⟩, ⟨v.isb, T⟩⟩ ⟨rfl, rfl, rfl⟩
  have hj := (((ntJoinSpec_joinNJ σ a p s s1).2 v D R T h hs).1 st s2 hm).1
  have h1 : ¬(Rootless st ∧ st.d.isb ≠ v.isb) := fun h => h.2 hk.1
  obtain ⟨e1, e2, e3⟩ := hk
  by_cases hn : NeedsSep st
  · refine ⟨_, hj ⟨v.isb, _⟩ ⟨fun h => absurd h h1, fun _ => ⟨fun _ => ⟨fun _ => by rw [e1], fun h => ?_⟩, fun h => absurd hn h⟩⟩⟩
    exact absurd (e1.trans e3.symm) h
  · refine ⟨_, hj ⟨v.isb, _⟩ ⟨fun h => absurd h h1, fun _ => ⟨fun h => absurd h hn, fun _ => ⟨fun _ => by rw [e1], fun h => ?_⟩⟩⟩⟩
    exact absurd ⟨e1.trans e2.symm, e2.trans e3.symm⟩ h

theorem ntJoinAny_proven : NtJoinAny := ⟨ntJoinSpec_joinNJ, ntJoinKind_joinNJ⟩

/-- `ntpath.join('a', b'/b')` is `b'/b'`. -/
theorem ntJoinRefusesMix_refuted : ¬NtJoinRefusesMix := fun h => by
  obtain ⟨e, he⟩ := h ⟨false, [97]⟩ ⟨true, [47, 98]⟩ (by simp)
  have : (joinNJ (.val ⟨false, [97]⟩) [.val ⟨true, [47, 98]⟩] ()).1 = .ok ⟨true, [47, 98]⟩ := by decide +kernel
  rw [this] at he
  cases he

/-- All parts merge, or there is a first one that does not. -/
theorem merged_cases (k : Bool) : ∀ (p : List (JArg σ)) (st : JSt) (s : σ),
    (∃ st' s', Merged k p st s st' s') ∨
    ∃ pre b post st' s2 s3, p = pre ++ b :: post ∧ Merged k pre st s st' s2 ∧
      ((∃ e, fspathJ b s2 = (.error e, s3)) ∨ ∃ q x, fspathJ b s2 = (.ok q, s3) ∧ NtClash k st' q x)
  | [], st, s => .inl ⟨_, _, .nil⟩
  | b :: p, st, s => by
    rcases h : fspathJ b s with ⟨e | q, s1⟩
    · exact .inr ⟨[], b, p, st, s, s1, rfl, .nil, .inl ⟨e, h⟩⟩
    · rcases merge_cases k st q with ⟨st1, h1⟩ | ⟨x, hx⟩
      · rcases merged_cases k p st1 s1 with ⟨st2, s2, hm⟩ | ⟨pre, b', post, st2, s2, s3, e, hm, hx⟩
        · exact .inl ⟨_, _, .cons h h1 hm⟩
        · exact .inr ⟨b :: pre, b', post, st2, s2, s3, by rw [e]; rfl, .cons h h1 hm, hx⟩
      · exact .inr ⟨[], b, p, st, s, s1, rfl, .nil, .inr ⟨q, x, h, hx⟩⟩

theorem joinNt_unique {F : JoinFn} (hF : NtJoinSpec F) (a : JArg σ) (p : List (JArg σ)) (s : σ) : F a p s = joinNJ a p s := by
  rcases h : fspathJ a s with ⟨e | v, s1⟩
  · exact ((hF σ a p s s1).1 e h).trans ((ntJoinSpec_joinNJ σ a p s s1).1 e h).symm
  · obtain ⟨D, R, T, hr⟩ := root_exists v.s
    have f := (hF σ a p s s1).2 v D R T h hr
    have g := (ntJoinSpec_joinNJ σ a p s s1).2 v D R T h hr
    rcases merged_cases v.isb p ⟨⟨v.isb, D⟩, ⟨v.isb, R⟩, ⟨v.isb, T⟩⟩ s1 with
      ⟨st, s2, hm⟩ | ⟨pre, b, post, st, s2, s3, hp, hm, ⟨e, h1⟩ | ⟨q, x, h1, hx⟩⟩
    · have f := f.1 st s2 hm
      have g := g.1 st s2 hm
      have he := (end_mirror v.isb st).1
      cases hc : outE (endNJ v.isb st) with
      | ok t => rw [hc] at he; exact (f.1 t he).trans (g.1 t he).symm
      | error x => rw [hc] at he; exact explained_unique (f.2 x he) (g.2 x he)
    · have f := f.2 pre b post st s2 s3 hp hm
      have g := g.2 pre b post st s2 s3 hp hm
      cases hc : e.caught with
      | false => exact (f.1 e h1 hc).trans (g.1 e h1 hc).symm
      | true => exact explained_unique (f.2.1 e h1 hc) (g.2.1 e h1 hc)
    · exact explained_unique ((f.2 pre b post st s2 s3 hp hm).2.2 q x h1 hx) ((g.2 pre b post st s2 s3 hp hm).2.2 q x h1 hx)

/-! ### Wrong functions -/

namespace WrongNtJoin

/-- The last argument is the result: `NtJoinAbsolute` lets it through. -/
def joinLast : JoinFn := fun a p s =>
  match joinNJ a p s, (a :: p).getLast? with
  | (.ok _, s), some (.val v) => (.ok v, s)
  | r, _ => r
/-- Only the first two parts are joined. -/
def joinTwo : JoinFn := fun a p s => joinNJ a (p.take 1) s
/-- `posixpath.join`. -/
def joinPx : JoinFn := @joinJ
/-- The loop as it is, and other ends. -/
def withEnd (fin : Bool → JSt → Except Raised PV) : JoinFn := fun path paths s =>
  match fspathJ path s with
  | (.error e, s) => (.error e.exc, s)
  | (.ok path, s) =>
    let (d, r, t) := splitrootN path.s
    match loopNJ path.isb paths ⟨⟨path.isb, d⟩, ⟨path.isb, r⟩, ⟨path.isb, t⟩⟩ s with
    | (.error e, s) => exceptJ "join" (.val path :: paths) e s
    | (.ok st, s) =>
      match fin path.isb st with
      | .error e => exceptJ "join" (.val path :: paths) e s
      | .ok v => (.ok v, s)
/-- No `\` after a UNC drive. -/
def joinNoUncSep : JoinFn := withEnd fun _ st => do addJ (← addJ st.d st.r) st.p
/-- A `\` after a drive letter too. -/
def joinColonSep : JoinFn := withEnd fun k st =>
  if !st.p.s.isEmpty && st.r.s.isEmpty && !st.d.s.isEmpty then do addJ (← addJ st.d ⟨k, [92]⟩) st.p else endNJ k st
/-- The drive of the first part is kept in its case. -/
def joinOldCase : JoinFn := fun a p s =>
  match a, joinNJ a p s with
  | .val v, (.ok w, s) =>
    let d := (splitrootN v.s).1
    if lowerN ⟨v.isb, d⟩ = lowerN ⟨w.isb, (splitrootN w.s).1⟩ then (.ok ⟨w.isb, d ++ w.s.drop d.length⟩, s) else (.ok w, s)
  | _, r => r
/-- A mix is refused before anything else. -/
def joinRefuses : JoinFn := fun a p s =>
  match a, p with
  | .val v, [.val w] => if v.isb = w.isb then joinNJ a p s else (.error (.typeError "Can't mix strings and bytes in path components"), s)
  | _, _ => joinNJ a p s
/-- Every exception goes to `_check_arg_types`. -/
def joinCatchAll : JoinFn := fun {σ} a p s =>
  joinNJ a (p.map fun (b : JArg σ) => match b with
    | .obj o => .obj { o with fspath := o.fspath.map fun f s => match f s with | (.raised e, s) => (.raised { e with caught := true }, s) | r => r }
    | b => b) s
/-- `isinstance` is the type of the object. -/
def joinTypeOnly : JoinFn := fun {σ} a p s =>
  joinNJ a (p.map fun (b : JArg σ) => match b with
    | .obj o => .obj { o with isStr := fun s => (.ok false, s), isBytes := fun s => (.ok false, s) }
    | b => b) s

open WrongJoin

/-- `join('a', 'b')`, `join('/', 'a', 'b')`, `join('a', '\b')`, `join('//a/b', 'c')`, `join('c:', 'a')`, `join('c:/a', 'C:b')`,
`join('a', b'/b')`. -/
theorem not_joinLast : ¬ NtJoinSpec @joinLast := fun h => by
  have := joinNt_unique h (str [97]) [str [98]] []; revert this; decide +kernel
theorem not_joinTwo : ¬ NtJoinSpec @joinTwo := fun h => by
  have := joinNt_unique h (str [47]) [str [97], str [98]] []; revert this; decide +kernel
theorem not_joinPx : ¬ NtJoinSpec @joinPx := fun h => by
  have := joinNt_unique h (str [97]) [str [92, 98]] []; revert this; decide +kernel
theorem not_joinNoUncSep : ¬ NtJoinSpec @joinNoUncSep := fun h => by
  have := joinNt_unique h (str [47, 47, 97, 47, 98]) [str [99]] []; revert this; decide +kernel
theorem not_joinColonSep : ¬ NtJoinSpec @joinColonSep := fun h => by
  have := joinNt_unique h (str [99, 58]) [str [97]] []; revert this; decide +kernel
theorem not_joinOldCase : ¬ NtJoinSpec @joinOldCase := fun h => by
  have := joinNt_unique h (.val ⟨true, [99, 58, 47, 97]⟩) [.val ⟨true, [67, 58, 98]⟩] ([] : List Nat); revert this; decide +kernel
theorem not_joinRefuses : ¬ NtJoinSpec @joinRefuses := fun h => by
  have := joinNt_unique h (str [97]) [.val ⟨true, [47, 98]⟩] []; revert this; decide +kernel
theorem not_joinCatchAll : ¬ NtJoinSpec @joinCatchAll := fun h => by
  have := joinNt_unique h (str [97]) [pl 1 (.raised ⟨.valueError "x", false⟩)] []; revert this; decide +kernel
theorem not_joinTypeOnly : ¬ NtJoinSpec @joinTypeOnly := fun h => by
  have := joinNt_unique h (str [97]) [pl 1 (.bad "int") true] []; revert this; decide +kernel

end WrongNtJoin

end PyLean.TextLibs.Path
