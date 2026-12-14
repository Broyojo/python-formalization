import PyLean.TextLibs.PathPxSplit
import PyLean.TextLibs.PathNtCommon

/-! `posixpath.abspath`, `relpath` and `commonpath`, whole bodies. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

/-! ### `abspath` -/

/-- `join(cwd, p)` for a `p` that does not start with `/`, both of one kind (`JoinLaw`). -/
def pxJoinRel (c p : List Nat) : List Nat :=
  if c = [] then p else if c.getLast? = some 47 then c ++ p else c ++ [47] ++ p

theorem join_rel (k : Bool) (c p : List Nat) (hp : p.head? ≠ some 47) :
    joinP (.val ⟨k, c⟩) [.val ⟨k, p⟩] = .ok ⟨k, pxJoinRel c p⟩ := by
  rw [joinLaw_proven]
  unfold pxJoinRel
  have h1 : (p.head? == some 47) = false := by simpa using hp
  by_cases hc : c = []
  · subst hc; simp [h1]
  · have : c.isEmpty = false := by simpa using hc
    by_cases hl : c.getLast? = some 47 <;> simp [h1, this, hc, hl]

/-- `posixpath.abspath(path)`: the error of `os.fspath`; for a `str` or `bytes` that starts with `/`,
its `normpath`; for any other, the error of `os.getcwdb()` (a `bytes` path) or `os.getcwd()` (the
same bytes decoded with UTF-8 and `surrogateescape`, for a `str`), else the `normpath` of
`pxJoinRel` of it and the path. `normpath` is `posix._path_normpath`: `_Py_normpath_and_size`
(`normpathC`) on a `str`, and on a `bytes` decoded, normalized and encoded back. -/
def PxAbspathSpec : Prop :=
  (∀ s, normpathPx ⟨false, s⟩ = .ok ⟨false, normpathC s⟩) ∧
  (∀ b, normpathPx ⟨true, b⟩ = (fsdec b).bind fun w => (fsenc (normpathC w)).map (⟨true, ·⟩)) ∧
  ∀ (o : PxOs) (a : PathArg),
    (∀ e, fspath a = .error e → abspathPx o a = .error e) ∧
    (∀ v, fspath a = .ok v → v.s.head? = some 47 → abspathPx o a = normpathPx v) ∧
    (∀ v, fspath a = .ok v → v.s.head? ≠ some 47 → v.isb = true →
      abspathPx o a = o.cwdb.bind fun c => normpathPx ⟨true, pxJoinRel c v.s⟩) ∧
    (∀ v, fspath a = .ok v → v.s.head? ≠ some 47 → v.isb = false →
      abspathPx o a = (o.cwdb.bind fsdec).bind fun c => normpathPx ⟨false, pxJoinRel c v.s⟩)

theorem pxAbspathSpec_proven : PxAbspathSpec := by
  refine ⟨fun s => rfl, fun b => ?_, fun o a => ⟨fun e h => ?_, fun v h hs => ?_, fun v h hs hb => ?_,
    fun v h hs hb => ?_⟩⟩
  · simp only [normpathPx, if_true, bind, Except.bind, Except.map, pure, Except.pure]
    try (cases fsdec b with
      | error e => rfl
      | ok w => cases fsenc (normpathC w) <;> rfl)
  · simp [abspathPx, h, bind, Except.bind]
  · have : startsWithL v.s [47] = true := by rw [startsWith_slash]; simp [hs]
    obtain ⟨isb, s⟩ := v
    cases isb <;> simp_all [abspathPx, bind, Except.bind, pure, Except.pure]
  · have : startsWithL v.s [47] = false := by rw [startsWith_slash]; simp [hs]
    obtain ⟨isb, s⟩ := v
    subst hb
    simp only [abspathPx, h, this, bind, Except.bind, if_true, Bool.not_false]
    cases o.cwdb with
    | error e => rfl
    | ok c => simp only [join_rel true c s hs]
  · have : startsWithL v.s [47] = false := by rw [startsWith_slash]; simp [hs]
    obtain ⟨isb, s⟩ := v
    subst hb
    simp only [abspathPx, h, this, bind, Except.bind, Bool.false_eq_true, if_false, Bool.not_false,
      if_true, getcwd]
    cases o.cwdb with
    | error e => rfl
    | ok cb =>
      simp only
      cases fsdec cb with
      | error e => rfl
      | ok c => simp only [join_rel false c s hs]

theorem normpathPx_kind (v w : PV) (h : normpathPx v = .ok w) : w.isb = v.isb := by
  obtain ⟨isb, s⟩ := v
  cases isb with
  | false => simp [normpathPx] at h; subst h; rfl
  | true =>
    simp only [normpathPx, if_true, bind, Except.bind, pure, Except.pure] at h
    cases hd : fsdec s with
    | error e => rw [hd] at h; cases h
    | ok x =>
      rw [hd] at h
      simp only at h
      cases he : fsenc (normpathC x) with
      | error e => rw [he] at h; cases h
      | ok y => rw [he] at h; simp at h; subst h; rfl

theorem abspath_kind (o : PxOs) (v w : PV) (h : abspathPx o (.val v) = .ok w) : w.isb = v.isb := by
  obtain ⟨_, _, c3⟩ := pxAbspathSpec_proven
  obtain ⟨_, h1, h2, h3⟩ := c3 o (.val v)
  by_cases hs : v.s.head? = some 47
  · rw [h1 v rfl hs] at h
    exact normpathPx_kind _ _ h
  · cases hb : v.isb with
    | true =>
      rw [h2 v rfl hs hb] at h
      cases hc : o.cwdb with
      | error e => rw [hc] at h; cases h
      | ok c => rw [hc] at h; exact normpathPx_kind _ _ h
    | false =>
      rw [h3 v rfl hs hb] at h
      cases hc : o.cwdb.bind fsdec with
      | error e => rw [hc] at h; cases h
      | ok c => rw [hc] at h; exact normpathPx_kind _ _ h

/-! ### `relpath` -/

/-- How many leading items two lists share. -/
def lcpLen : List (List Nat) → List (List Nat) → Nat
  | x :: xs, y :: ys => if x = y then lcpLen xs ys + 1 else 0
  | _, _ => 0

theorem seqLt_asymm : ∀ x y : List Nat, seqLt x y = true → seqLt y x = false
  | [], [], h => by simp [seqLt] at h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp [seqLt] at h
  | a :: x, b :: y, h => by
    unfold seqLt at h ⊢
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, if_true] at h ⊢
      exact seqLt_asymm x y h
    · have hba : (b == a) = false := by simpa using Ne.symm hab
      have hab' : (a == b) = false := by simpa using hab
      rw [hab'] at h
      rw [hba]
      simp only [Bool.false_eq_true, if_false, decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.not_lt] at h ⊢
      omega

theorem listLt_asymm : ∀ x y : List (List Nat), listLt x y = true → listLt y x = false
  | [], [], h => by simp [listLt] at h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp [listLt] at h
  | a :: x, b :: y, h => by
    unfold listLt at h ⊢
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, if_true] at h ⊢
      exact listLt_asymm x y h
    · have hba : (b == a) = false := by simpa using Ne.symm hab
      have hab' : (a == b) = false := by simpa using hab
      rw [hab'] at h
      rw [hba]
      simp only [Bool.false_eq_true, if_false] at h ⊢
      exact seqLt_asymm a b h

theorem listLt_prefix : ∀ (a : List (List Nat)) y t, listLt a (a ++ y :: t) = true
  | [], _, _ => rfl
  | x :: a, y, t => by
    simp only [List.cons_append, listLt, beq_self_eq_true, if_true]
    exact listLt_prefix a y t

theorem lcp_decomp : ∀ a b : List (List Nat), ∃ r1 r2,
    a = a.take (lcpLen a b) ++ r1 ∧ b = a.take (lcpLen a b) ++ r2 ∧
    (r1 = [] ∨ r2 = [] ∨ ∃ x y t1 t2, r1 = x :: t1 ∧ r2 = y :: t2 ∧ x ≠ y)
  | [], b => ⟨[], b, by simp [lcpLen], by simp [lcpLen], .inl rfl⟩
  | x :: a, [] => ⟨x :: a, [], by simp [lcpLen], by simp [lcpLen], .inr (.inl rfl)⟩
  | x :: a, y :: b => by
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨r1, r2, h1, h2, h3⟩ := lcp_decomp a b
      refine ⟨r1, r2, ?_, ?_, h3⟩
      · simp only [lcpLen, if_true, List.take_succ_cons, List.cons_append]
        exact congrArg _ h1
      · simp only [lcpLen, if_true, List.take_succ_cons, List.cons_append]
        exact congrArg _ h2
    · exact ⟨x :: a, y :: b, by simp [lcpLen, hxy], by simp [lcpLen, hxy],
        .inr (.inr ⟨x, y, a, b, rfl, rfl, hxy⟩)⟩

theorem lcpLen_comm : ∀ a b : List (List Nat), lcpLen a b = lcpLen b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    simp only [lcpLen]
    by_cases h : x = y
    · subst h; simp [lcpLen_comm a b]
    · simp [h, Ne.symm h]

theorem lcpLen_le : ∀ a b : List (List Nat), lcpLen a b ≤ a.length
  | [], _ => by simp [lcpLen]
  | _ :: _, [] => by simp [lcpLen]
  | x :: a, y :: b => by
    simp only [lcpLen, List.length_cons]
    split
    · have := lcpLen_le a b; omega
    · omega

theorem lcp_decomp' (a b : List (List Nat)) : ∃ pre r1 r2, a = pre ++ r1 ∧ b = pre ++ r2 ∧
    pre.length = lcpLen a b ∧ (r1 = [] ∨ r2 = [] ∨ ∃ x y t1 t2, r1 = x :: t1 ∧ r2 = y :: t2 ∧ x ≠ y) := by
  obtain ⟨r1, r2, h1, h2, h3⟩ := lcp_decomp a b
  exact ⟨_, r1, r2, h1, h2, by simp [lcpLen_le a b], h3⟩

theorem seqLt_tri : ∀ p q : List Nat, p ≠ q → seqLt p q = true ∨ seqLt q p = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => .inl rfl
  | _ :: _, [], _ => .inr rfl
  | c :: p, d :: q, h => by
    by_cases hcd : c = d
    · subst hcd
      have : p ≠ q := fun e => h (by rw [e])
      simpa [seqLt] using seqLt_tri p q this
    · have h1 : (c == d) = false := by simpa using hcd
      have h2 : (d == c) = false := by simpa using Ne.symm hcd
      simp only [seqLt, h1, h2, Bool.false_eq_true, if_false, decide_eq_true_eq]
      omega

theorem listLt_split (pre : List (List Nat)) (x y : List Nat) (t1 t2 : List (List Nat)) (hne : x ≠ y) :
    listLt (pre ++ x :: t1) (pre ++ y :: t2) = seqLt x y := by
  induction pre with
  | nil =>
    have : (x == y) = false := by simpa using hne
    simp [listLt, this]
  | cons z pre ih => simpa [listLt] using ih

/-- `_commonprefix([a, b])` has as many items as `a` and `b` share: the smaller of the two by list
order is cut at the first index where it differs from the larger, which is never past the end of
the larger. -/
theorem commonprefix2_len (a b : List (List Nat)) :
    ∃ x, commonprefix2 a b = .ok x ∧ x.length = lcpLen a b := by
  have hmin : minL [a, b] = if listLt b a then b else a := by simp [minL]
  have hmax : maxL [a, b] = if listLt a b then b else a := by simp [maxL]
  have key : ∀ s1 s2 : List (List Nat), lcpLen s1 s2 = lcpLen a b → listLt s2 s1 = false →
      ∃ x, (do
        match ← cutLoop s2 s1 0 with
        | some i => return s1.take i
        | none => return s1 : Py (List (List Nat))) = .ok x ∧ x.length = lcpLen a b := by
    intro s1 s2 hl hlt
    obtain ⟨pre, r1, r2, h1, h2, hpl, h3⟩ := lcp_decomp' s1 s2
    rw [← hl, ← hpl]
    subst h1
    subst h2
    obtain ⟨c1, c2, c3⟩ := cutLoop_spec pre r1 r2 []
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at c1 c2 c3
    rcases h3 with e | e | ⟨x, y, t1, t2, e1, e2, hne⟩
    · subst e
      simp only [c1 rfl, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, by simp⟩
    · subst e
      cases r1 with
      | nil =>
        simp only [c1 rfl, bind, Except.bind, pure, Except.pure]
        exact ⟨_, rfl, by simp⟩
      | cons x t1 =>
        exfalso
        rw [List.append_nil, listLt_prefix] at hlt
        cases hlt
    · simp only [c2 x y t1 t2 e1 e2 hne, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, by simp⟩
  unfold commonprefix2
  rw [hmin, hmax]
  by_cases hba : listLt b a = true
  · have hab : listLt a b = false := listLt_asymm b a hba
    simp only [hba, hab, if_true, Bool.false_eq_true, if_false]
    exact key b a (lcpLen_comm b a) hab
  · have hba' : listLt b a = false := by simpa using hba
    simp only [hba', Bool.false_eq_true, if_false]
    by_cases hab : listLt a b = true
    · simp only [hab, if_true]
      exact key a b rfl hba'
    · have hab' : listLt a b = false := by simpa using hab
      simp only [hab', Bool.false_eq_true, if_false]
      -- neither is smaller, so they are equal
      have heq : a = b := by
        obtain ⟨pre, r1, r2, h1, h2, _, h3⟩ := lcp_decomp' a b
        rw [h1, h2] at hab' hba'
        rw [h1, h2]
        rcases h3 with e | e | ⟨x, y, t1, t2, e1, e2, hne⟩
        · subst e
          cases r2 with
          | nil => rfl
          | cons y t2 =>
            exfalso
            rw [List.append_nil, listLt_prefix] at hab'
            cases hab'
        · subst e
          cases r1 with
          | nil => rfl
          | cons x t1 =>
            exfalso
            rw [List.append_nil, listLt_prefix] at hba'
            cases hba'
        · exfalso
          subst e1
          subst e2
          rw [listLt_split pre x y t1 t2 hne] at hab'
          rw [listLt_split pre y x t2 t1 (Ne.symm hne)] at hba'
          rcases seqLt_tri x y hne with h | h
          · rw [h] at hab'; cases hab'
          · rw [h] at hba'; cases hba'
      subst heq
      exact key a a rfl hab'

/-- The components of the part of an absolute path after its leading `/`s
(`Lib/posixpath.py:542-543`): none when nothing is left, else its pieces between `/`s. -/
def pxRelParts (r : List Nat) : List (List Nat) := if r = [] then [] else r.splitOn 47

/-- What `relpath` does with an exception from its `try` body (`Lib/posixpath.py:551-553`): the
caught kinds become the mixing error when `path` and `start` differ in kind. -/
def pxRelCatch (p st : PV) (e : PyExc) : Py PV :=
  if relCaughtP e && (p.isb != st.isb) then .error mixErr else .error e

theorem pxRelCatch_eq (p st : PV) (e : PyExc) :
    (if relCaughtP e then (do argCheck "relpath" [.val p, .val st]; (.error e : Py PV)) else .error e) =
      pxRelCatch p st e := by
  have h := argCheck_vals "relpath" [p, st]
  simp only [List.map_cons, List.map_nil] at h
  rw [pxRelCatch]
  cases hc : relCaughtP e
  · simp
  · simp only [ite_true, Bool.true_and, h, bind, Except.bind]
    obtain ⟨pb, ps⟩ := p
    obtain ⟨sb, ss⟩ := st
    cases pb <;> cases sb <;> rfl

/-- `posixpath.relpath(path, start)`: the error of `os.fspath(path)`; `ValueError` for an empty path;
the error of `os.fspath(start)` (`start` defaulting to `.` of the path's kind); then, an exception
of the kinds caught at :551 becoming the mixing `TypeError` when `path` and `start` differ in kind:
the error of `abspath(start)`; the mixing `TypeError` when `start` is of the other kind (its
`lstrip` fails); the error of `abspath(path)`; else, with both made absolute and stripped of their
leading `/`s and split at `/` (none for an empty rest), `k` the number of leading components they
share, one `..` per remaining start component then the remaining path components, joined with `/`,
or `.` if none. -/
def PxRelpathSpec : Prop :=
  ∀ (o : PxOs) (a : PathArg) (start : Option PathArg),
    (∀ e, fspath a = .error e → relpathPx o a start = .error e) ∧
    (∀ p, fspath a = .ok p → p.s = [] → relpathPx o a start = .error (.valueError "no path specified")) ∧
    (∀ p s e, fspath a = .ok p → p.s ≠ [] → start = some s → fspath s = .error e →
      relpathPx o a start = .error e) ∧
    (∀ p st, fspath a = .ok p → p.s ≠ [] →
      (start = none ∧ st = ⟨p.isb, [46]⟩ ∨ ∃ s, start = some s ∧ fspath s = .ok st) →
      (∀ e, abspathPx o (.val st) = .error e → relpathPx o a start = pxRelCatch p st e) ∧
      (∀ sa, abspathPx o (.val st) = .ok sa → st.isb ≠ p.isb → relpathPx o a start = .error mixErr) ∧
      (∀ sa e, abspathPx o (.val st) = .ok sa → st.isb = p.isb → abspathPx o (.val p) = .error e →
        relpathPx o a start = pxRelCatch p st e) ∧
      (∀ sa pa, abspathPx o (.val st) = .ok sa → st.isb = p.isb → abspathPx o (.val p) = .ok pa →
        relpathPx o a start = .ok ⟨p.isb,
          let sl := pxRelParts (sa.s.dropWhile (· == 47))
          let pl := pxRelParts (pa.s.dropWhile (· == 47))
          let k := lcpLen sl pl
          if sl.length = k ∧ pl.length = k then [46]
          else List.intercalate [47] (List.replicate (sl.length - k) [46, 46] ++ pl.drop k)⟩))

theorem relpathPx_main (o : PxOs) (a : PathArg) (start : Option PathArg) (p st : PV)
    (hp : fspath a = .ok p) (hne : p.s ≠ [])
    (hst : start = none ∧ st = ⟨p.isb, [46]⟩ ∨ ∃ s, start = some s ∧ fspath s = .ok st) :
    relpathPx o a start =
      match relBodyP o p.isb p st with
      | .ok v => .ok v
      | .error e => pxRelCatch p st e := by
  have hne' : p.s.isEmpty = false := by
    cases h : p.s with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  rcases hst with ⟨h1, h2⟩ | ⟨s, h1, h2⟩
  · subst h1; subst h2
    simp only [relpathPx, hp, hne', bind, Except.bind, Bool.false_eq_true, ite_false, pure, Except.pure]
    cases relBodyP o p.isb p ⟨p.isb, [46]⟩ with
    | ok v => rfl
    | error e => exact pxRelCatch_eq p _ e
  · subst h1
    simp only [relpathPx, hp, hne', h2, bind, Except.bind, Bool.false_eq_true, ite_false]
    cases relBodyP o p.isb p st with
    | ok v => rfl
    | error e => exact pxRelCatch_eq p st e

theorem pxRelpathSpec_proven : PxRelpathSpec := by
  intro o a start
  refine ⟨fun e h => ?_, fun p h he => ?_, fun p s e h hne hs he => ?_, fun p st h hne hst => ?_⟩
  · simp [relpathPx, h, bind, Except.bind]
  · simp [relpathPx, h, he, bind, Except.bind]
  · have hne' : p.s.isEmpty = false := by
      cases h' : p.s with
      | nil => exact absurd h' hne
      | cons _ _ => rfl
    subst hs
    simp [relpathPx, h, hne', he, bind, Except.bind]
  rw [relpathPx_main o a start p st h hne hst]
  refine ⟨fun e ha => ?_, fun sa ha hk => ?_, fun sa e ha hk hb => ?_, fun sa pa ha hk hb => ?_⟩
  · simp [relBodyP, ha, bind, Except.bind]
  · have hs := abspath_kind o st sa ha
    have : (sa.isb != p.isb) = true := by simpa [hs] using hk
    have hc : relCaughtP (.typeError "~lstrip() argument of the other kind") = true := rfl
    have hk' : (p.isb != st.isb) = true := by simpa using Ne.symm hk
    simp [relBodyP, ha, lstripSep, this, bind, Except.bind, pxRelCatch, hc, hk']
  · have hs := abspath_kind o st sa ha
    have : (sa.isb != p.isb) = false := by simpa [hs] using hk
    simp [relBodyP, ha, lstripSep, this, hb, bind, Except.bind]
  · have hs := abspath_kind o st sa ha
    have hpk := abspath_kind o p pa hb
    have e1 : (sa.isb != p.isb) = false := by simpa [hs] using hk
    have e2 : (pa.isb != p.isb) = false := by simpa [hpk]
    obtain ⟨x, hx, hxl⟩ := commonprefix2_len (pxRelParts (sa.s.dropWhile (· == 47)))
      (pxRelParts (pa.s.dropWhile (· == 47)))
    have hpart : ∀ r : List Nat, (if r.isEmpty then [] else r.splitOn 47) = pxRelParts r := by
      intro r; simp [pxRelParts, List.isEmpty_iff]
    simp only [relBodyP, ha, hb, lstripSep, e1, e2, bind, Except.bind, Bool.false_eq_true, if_false,
      hpart, hx, hxl, pure, Except.pure]
    generalize pxRelParts (sa.s.dropWhile (· == 47)) = sl
    generalize pxRelParts (pa.s.dropWhile (· == 47)) = pl
    have hle1 := lcpLen_le sl pl
    have hle2 : lcpLen sl pl ≤ pl.length := by rw [lcpLen_comm]; exact lcpLen_le pl sl
    by_cases hz : sl.length = lcpLen sl pl ∧ pl.length = lcpLen sl pl
    · have : (List.replicate (sl.length - lcpLen sl pl) [46, 46] ++ pl.drop (lcpLen sl pl)).isEmpty = true := by
        simp; omega
      rw [if_pos this, if_pos hz]
    · have : (List.replicate (sl.length - lcpLen sl pl) [46, 46] ++ pl.drop (lcpLen sl pl)).isEmpty = false := by
        simp; omega
      rw [if_neg (by simp [this]), if_neg hz]

/-! ### `commonpath` -/

theorem mapM_split_ok (isb : Bool) (paths : List PV) (hk : ∀ p ∈ paths, p.isb = isb) :
    paths.mapM (splitSepP isb) = .ok (paths.map fun p => p.s.splitOn 47) ∧
    paths.mapM (startsSepP isb) = .ok (paths.map fun p => decide (p.s.head? = some 47)) := by
  induction paths with
  | nil => exact ⟨rfl, rfl⟩
  | cons p r ih =>
    have hp : (p.isb != isb) = false := by simpa using hk p (by simp)
    obtain ⟨i1, i2⟩ := ih (fun q hq => hk q (by simp [hq]))
    refine ⟨?_, ?_⟩
    · simp [List.mapM_cons, splitSepP, hp, i1, bind, Except.bind, pure, Except.pure]
    · simp [List.mapM_cons, startsSepP, hp, i2, startsWith_slash, bind, Except.bind, pure, Except.pure]

theorem mapM_split_bad (isb : Bool) : ∀ paths : List PV, (∃ x ∈ paths, x.isb ≠ isb) →
    ∃ m, paths.mapM (splitSepP isb) = .error (.typeError m)
  | [], h => by simp at h
  | p :: r, h => by
    by_cases hp : p.isb = isb
    · have hp' : (p.isb != isb) = false := by simpa using hp
      have : ∃ x ∈ r, x.isb ≠ isb := by
        obtain ⟨x, hx, hne⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hp hne
        · exact ⟨x, hx, hne⟩
      obtain ⟨m, hm⟩ := mapM_split_bad isb r this
      exact ⟨m, by simp [List.mapM_cons, splitSepP, hp', hm, bind, Except.bind]⟩
    · have hp' : (p.isb != isb) = true := by simpa using hp
      exact ⟨"~split() argument of the other kind", by simp [List.mapM_cons, splitSepP, hp', bind, Except.bind]⟩

/-- `posixpath.commonpath(paths)`: the error of iterating or of `os.fspath` on an item, in order;
`ValueError` for none; the mixing `TypeError` when some path is of the other kind than the first;
`ValueError` when absolute and relative paths are mixed; else, with each path split at `/` and its
empty and `.` components dropped, the components the smallest and the largest of those lists (by
Python list order) share, joined with `/`, after a `/` when the paths are absolute. -/
def PxCommonpathSpec : Prop :=
  ∀ it : PIter,
    (∀ e, fspathAll it.items it.stop = .error e → commonpathPx it = .error e) ∧
    (fspathAll it.items it.stop = .ok [] →
      commonpathPx it = .error (.valueError "commonpath() arg is an empty sequence")) ∧
    (∀ p0 ps, fspathAll it.items it.stop = .ok (p0 :: ps) →
      ((∃ x ∈ ps, x.isb ≠ p0.isb) → commonpathPx it = .error mixErr) ∧
      ((∀ x ∈ ps, x.isb = p0.isb) →
        ((∃ x ∈ p0 :: ps, x.s.head? = some 47) → (∃ x ∈ p0 :: ps, x.s.head? ≠ some 47) →
          commonpathPx it = .error (.valueError "Can't mix absolute and relative paths")) ∧
        ((∀ x ∈ p0 :: ps, (x.s.head? = some 47 ↔ p0.s.head? = some 47)) →
          ∀ pre r1 r2,
            minL ((p0 :: ps).map fun p => dropDots (p.s.splitOn 47)) = pre ++ r1 →
            maxL ((p0 :: ps).map fun p => dropDots (p.s.splitOn 47)) = pre ++ r2 →
            ((r1 = [] ∨ ∃ x y t1 t2, r1 = x :: t1 ∧ r2 = y :: t2 ∧ x ≠ y) →
              commonpathPx it = .ok ⟨p0.isb,
                (if p0.s.head? = some 47 then [47] else []) ++ List.intercalate [47] pre⟩) ∧
            (∀ x t1, r1 = x :: t1 → r2 = [] →
              commonpathPx it = .error (.indexError "list index out of range")))))

theorem pxCommonpathSpec_proven : PxCommonpathSpec := by
  intro it
  refine ⟨fun e h => ?_, fun h => ?_, fun p0 ps h => ⟨fun hx => ?_, fun hk => ⟨fun h1 h2 => ?_,
    fun hall pre r1 r2 e1 e2 => ⟨fun hc => ?_, fun x t1 f1 f2 => ?_⟩⟩⟩⟩
  · simp [commonpathPx, h, bind, Except.bind]
  · simp [commonpathPx, h, bind, Except.bind]
  · obtain ⟨m, hm⟩ := mapM_split_bad p0.isb (p0 :: ps) (by
      obtain ⟨x, hx, hne⟩ := hx; exact ⟨x, by simp [hx], hne⟩)
    have hmix : ((p0 :: ps).any (·.isb) && (p0 :: ps).any (!·.isb)) = true := by
      obtain ⟨x, hxm, hne⟩ := hx
      cases hb : p0.isb
      · have : x.isb = true := by rw [hb] at hne; simpa using hne
        simp only [List.any_cons, hb, Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true]
        exact List.any_eq_true.2 ⟨x, hxm, this⟩
      · have : x.isb = false := by rw [hb] at hne; simpa using hne
        simp only [List.any_cons, hb, Bool.true_or, Bool.not_true, Bool.false_or, Bool.true_and]
        exact List.any_eq_true.2 ⟨x, hxm, by simp [this]⟩
    have hac := argCheck_vals "commonpath" (p0 :: ps)
    rw [hmix, if_pos rfl] at hac
    simp only [commonpathPx, h, bind, Except.bind, commonBodyP, hm, hac]
  all_goals
    have hk' : ∀ p ∈ p0 :: ps, p.isb = p0.isb := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hk p hp
    obtain ⟨m1, m2⟩ := mapM_split_ok p0.isb (p0 :: ps) hk'
  · have hc : ((p0 :: ps).map fun p => decide (p.s.head? = some 47)).contains true = true ∧
        ((p0 :: ps).map fun p => decide (p.s.head? = some 47)).contains false = true := by
      obtain ⟨x, hx, hx1⟩ := h1
      obtain ⟨y, hy, hy1⟩ := h2
      refine ⟨?_, ?_⟩
      · rw [List.contains_iff_mem, List.mem_map]; exact ⟨x, hx, by simp [hx1]⟩
      · rw [List.contains_iff_mem, List.mem_map]; exact ⟨y, hy, by simp [hy1]⟩
    simp only [commonpathPx, h, bind, Except.bind, commonBodyP, m1, m2, hc.1, hc.2, Bool.and_self,
      if_true]
  all_goals
    have hnc : ¬(((p0 :: ps).map fun p => decide (p.s.head? = some 47)).contains true = true ∧
        ((p0 :: ps).map fun p => decide (p.s.head? = some 47)).contains false = true) := by
      rintro ⟨ht, hf⟩
      rw [List.contains_iff_mem, List.mem_map] at ht hf
      obtain ⟨x, hx, hx1⟩ := ht
      obtain ⟨y, hy, hy1⟩ := hf
      have a1 := hall x hx
      have a2 := hall y hy
      simp only [decide_eq_true_eq] at hx1
      simp only [decide_eq_false_iff_not] at hy1
      exact hy1 (a2.2 (a1.1 hx1))
    have hnc' : (((p0 :: ps).map fun p => decide (p.s.head? = some 47)).contains true &&
        ((p0 :: ps).map fun p => decide (p.s.head? = some 47)).contains false) = false := by
      simpa using hnc
    obtain ⟨c1, c2, c3⟩ := cutLoop_spec pre r1 r2 []
    simp only [List.nil_append, List.length_nil] at c1 c2 c3
    rw [← e1, ← e2] at c1 c2 c3
    try simp only [List.map_map, Function.comp_def] at c1 c2 c3 e1 e2
    have hpre : (if ((p0 :: ps).map fun p => decide (p.s.head? = some 47)).headD false = true
        then [47] else []) = (if p0.s.head? = some 47 then [47] else []) := by
      by_cases hh : p0.s.head? = some 47 <;> simp [hh]
    simp only [commonpathPx, h, bind, Except.bind, commonBodyP, m1, m2, hnc', Bool.false_eq_true,
      if_false, List.map_map, Function.comp_def]
  · rcases hc with hc | ⟨x, y, t1, t2, f1, f2, hne⟩
    · rw [c1 hc, e1, hc]
      simp only [List.append_nil, pure, Except.pure]
      rw [← hpre]
    · rw [c2 x y t1 t2 f1 f2 hne, e1]
      simp only [pure, Except.pure, List.take_left', Nat.zero_add]
      rw [← hpre]
  · rw [c3 x t1 f1 f2]

end PyLean.TextLibs.Path
