import PyLean.TextLibs.PathNtCommon

/-! `ntpath.relpath`, whole body. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

/-- Two components agree in the `for` of `relpath` (`Lib/ntpath.py:796`): `normcase` of each
succeeds, with equal results. -/
def NtNormEq (ka kb : Bool) (x y : List Nat) : Prop :=
  ∃ n, normcaseNt (.val ⟨ka, x⟩) = .ok n ∧ normcaseNt (.val ⟨kb, y⟩) = .ok n

/-- How the `for` of `relpath` ends after `k` agreeing components: one list is used up, or the next
pair lowers to different values. -/
def NtRelStop (ka kb : Bool) (sl pl : List (List Nat)) (k : Nat) : Prop :=
  k = sl.length ∨ k = pl.length ∨
    (k < sl.length ∧ k < pl.length ∧ ∃ n1 n2, normcaseNt (.val ⟨ka, sl.getD k []⟩) = .ok n1 ∧
      normcaseNt (.val ⟨kb, pl.getD k []⟩) = .ok n2 ∧ n1 ≠ n2)

theorem relCount_spec (ka kb : Bool) : ∀ (sl pl : List (List Nat)) (i k : Nat),
    (∀ j < k, j < sl.length ∧ j < pl.length ∧ NtNormEq ka kb (sl.getD j []) (pl.getD j [])) →
    (NtRelStop ka kb sl pl k → relCount ka kb sl pl i = .ok (i + k)) ∧
    (∀ e, k < sl.length → k < pl.length → normcaseNt (.val ⟨ka, sl.getD k []⟩) = .error e →
      relCount ka kb sl pl i = .error e) ∧
    (∀ n e, k < sl.length → k < pl.length → normcaseNt (.val ⟨ka, sl.getD k []⟩) = .ok n →
      normcaseNt (.val ⟨kb, pl.getD k []⟩) = .error e → relCount ka kb sl pl i = .error e) := by
  intro sl
  induction sl with
  | nil =>
    intro pl i k hk
    have : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => exact absurd (hk 0 (by omega)).1 (by simp)
    subst this
    refine ⟨fun _ => by simp [relCount], fun e h1 => by simp at h1, fun n e h1 => by simp at h1⟩
  | cons e1 r1 ih =>
    intro pl i k hk
    cases pl with
    | nil =>
      have : k = 0 := by
        cases k with
        | zero => rfl
        | succ k => exact absurd (hk 0 (by omega)).2.1 (by simp)
      subst this
      refine ⟨fun _ => by simp [relCount], fun e _ h2 => by simp at h2, fun n e _ h2 => by simp at h2⟩
    | cons e2 r2 =>
      cases k with
      | zero =>
        refine ⟨fun hs => ?_, fun e _ _ he => ?_, fun n e _ _ hn he => ?_⟩
        · rcases hs with h | h | ⟨_, _, n1, n2, h1, h2, hne⟩
          · simp at h
          · simp at h
          · simp only [List.getD_cons_zero] at h1 h2
            have : (n1 != n2) = true := by simpa using hne
            simp [relCount, h1, h2, bind, Except.bind, this, pure, Except.pure]
        · simp only [List.getD_cons_zero] at he
          simp [relCount, he, bind, Except.bind]
        · simp only [List.getD_cons_zero] at hn he
          simp [relCount, hn, he, bind, Except.bind]
      | succ k =>
        obtain ⟨_, _, n, h1, h2⟩ := hk 0 (by omega)
        simp only [List.getD_cons_zero] at h1 h2
        have hk' : ∀ j < k, j < r1.length ∧ j < r2.length ∧ NtNormEq ka kb (r1.getD j []) (r2.getD j []) := by
          intro j hj
          obtain ⟨a1, a2, a3⟩ := hk (j + 1) (by omega)
          simp only [List.length_cons, List.getD_cons_succ] at a1 a2 a3
          exact ⟨by omega, by omega, a3⟩
        obtain ⟨i1, i2, i3⟩ := ih r2 (i + 1) k hk'
        have step : relCount ka kb (e1 :: r1) (e2 :: r2) i = relCount ka kb r1 r2 (i + 1) := by
          simp [relCount, h1, h2, bind, Except.bind]
        rw [step]
        refine ⟨fun hs => ?_, fun e a b he => ?_, fun n' e a b hn he => ?_⟩
        · rw [i1 ?_]
          · congr 1; omega
          · rcases hs with h | h | ⟨a, b, n1, n2, h1, h2, hne⟩
            · left; simpa using h
            · right; left; simpa using h
            · right; right
              simp only [List.length_cons, List.getD_cons_succ] at a b h1 h2
              exact ⟨by omega, by omega, n1, n2, h1, h2, hne⟩
        · simp only [List.length_cons, List.getD_cons_succ] at a b he
          exact i2 e (by omega) (by omega) he
        · simp only [List.length_cons, List.getD_cons_succ] at a b hn he
          exact i3 n' e (by omega) (by omega) hn he

/-- What `relpath` does with an exception from its `try` body (`Lib/ntpath.py:805-807`): the
caught kinds become the mixing error when `path` and `start` differ in kind. -/
def ntRelCatch (p st : PV) (e : PyExc) : Py PV :=
  if relCaught e && (p.isb != st.isb) then .error mixErr else .error e

theorem relCatch_eq (p st : PV) (e : PyExc) :
    (if relCaught e then (do argCheck "relpath" [.val p, .val st]; (.error e : Py PV)) else .error e) =
      ntRelCatch p st e := by
  have h := argCheck_vals "relpath" [p, st]
  simp only [List.map_cons, List.map_nil] at h
  rw [ntRelCatch]
  cases hc : relCaught e
  · simp
  · simp only [ite_true, Bool.true_and, h, bind, Except.bind]
    obtain ⟨pb, ps⟩ := p
    obtain ⟨sb, ss⟩ := st
    cases pb <;> cases sb <;> rfl

/-- The components of a rest-of-path in `relpath` (`Lib/ntpath.py:789-794`): none for an empty
one, else its pieces between backslashes. -/
def ntRelParts (r : List Nat) : List (List Nat) := if r.isEmpty then [] else r.splitOn 92

/-- `ntpath.relpath(path, start)`: the error of `os.fspath(path)`; `ValueError` for an empty path;
the error of `os.fspath(start)` (`start` defaulting to `.` of the path's kind); then, with errors
of the kinds caught at :805 becoming the mixing `TypeError` when `path` and `start` differ in kind:
the error of `abspath(start)`, then of `abspath(path)`; the error of `normcase` of the start's drive,
then of the path's; `ValueError` naming both drives when they lower differently; the `TypeError` of
splitting a non-empty rest of the other kind than `path`; else, for the `k` leading components that
agree under `normcase` (stopping at the first pair that differs or the end of a list, or at the
error of `normcase` on that pair), one `..` per remaining start component then the remaining path
components, joined with `\`, or `.` if none. -/
def NtRelpathSpec : Prop :=
  ∀ (o : NtOs) (a : PathArg) (start : Option PathArg),
    (∀ e, fspath a = .error e → relpathNt o a start = .error e) ∧
    (∀ p, fspath a = .ok p → p.s = [] → relpathNt o a start = .error (.valueError "no path specified")) ∧
    (∀ p s e, fspath a = .ok p → p.s ≠ [] → start = some s → fspath s = .error e →
      relpathNt o a start = .error e) ∧
    (∀ p st, fspath a = .ok p → p.s ≠ [] →
      (start = none ∧ st = ⟨p.isb, [46]⟩ ∨ ∃ s, start = some s ∧ fspath s = .ok st) →
      (∀ e, abspathNt o (.val st) = .error e → relpathNt o a start = ntRelCatch p st e) ∧
      (∀ sa e, abspathNt o (.val st) = .ok sa → abspathNt o (.val p) = .error e →
        relpathNt o a start = ntRelCatch p st e) ∧
      (∀ sa pa sd sx sr pd px pr, abspathNt o (.val st) = .ok sa → abspathNt o (.val p) = .ok pa →
        splitrootN sa.s = (sd, sx, sr) → splitrootN pa.s = (pd, px, pr) →
        (∀ e, normcaseNt (.val ⟨sa.isb, sd⟩) = .error e → relpathNt o a start = ntRelCatch p st e) ∧
        (∀ n e, normcaseNt (.val ⟨sa.isb, sd⟩) = .ok n → normcaseNt (.val ⟨pa.isb, pd⟩) = .error e →
          relpathNt o a start = ntRelCatch p st e) ∧
        (∀ n1 n2, normcaseNt (.val ⟨sa.isb, sd⟩) = .ok n1 → normcaseNt (.val ⟨pa.isb, pd⟩) = .ok n2 →
          n1 ≠ n2 → relpathNt o a start = ntRelCatch p st (.valueError
            s!"path is on mount {natsStr (reprPV ⟨pa.isb, pd⟩)}, start on mount {natsStr (reprPV ⟨sa.isb, sd⟩)}")) ∧
        (∀ n, normcaseNt (.val ⟨sa.isb, sd⟩) = .ok n → normcaseNt (.val ⟨pa.isb, pd⟩) = .ok n →
          (sr ≠ [] → sa.isb ≠ p.isb →
            relpathNt o a start = ntRelCatch p st (.typeError "~split() argument of the other kind")) ∧
          ((sr = [] ∨ sa.isb = p.isb) → pr ≠ [] → pa.isb ≠ p.isb →
            relpathNt o a start = ntRelCatch p st (.typeError "~split() argument of the other kind")) ∧
          ((sr = [] ∨ sa.isb = p.isb) → (pr = [] ∨ pa.isb = p.isb) →
            ∀ k, (∀ j < k, j < (ntRelParts sr).length ∧ j < (ntRelParts pr).length ∧
                NtNormEq sa.isb pa.isb ((ntRelParts sr).getD j []) ((ntRelParts pr).getD j [])) →
              (NtRelStop sa.isb pa.isb (ntRelParts sr) (ntRelParts pr) k →
                relpathNt o a start = .ok ⟨p.isb,
                  if (ntRelParts sr).length = k ∧ (ntRelParts pr).length = k then [46]
                  else List.intercalate [92]
                    (List.replicate ((ntRelParts sr).length - k) [46, 46] ++ (ntRelParts pr).drop k)⟩) ∧
              (∀ e, k < (ntRelParts sr).length → k < (ntRelParts pr).length →
                normcaseNt (.val ⟨sa.isb, (ntRelParts sr).getD k []⟩) = .error e →
                relpathNt o a start = ntRelCatch p st e) ∧
              (∀ n e, k < (ntRelParts sr).length → k < (ntRelParts pr).length →
                normcaseNt (.val ⟨sa.isb, (ntRelParts sr).getD k []⟩) = .ok n →
                normcaseNt (.val ⟨pa.isb, (ntRelParts pr).getD k []⟩) = .error e →
                relpathNt o a start = ntRelCatch p st e)))))

theorem relpath_main (o : NtOs) (a : PathArg) (start : Option PathArg) (p st : PV)
    (hp : fspath a = .ok p) (hne : p.s ≠ [])
    (hst : start = none ∧ st = ⟨p.isb, [46]⟩ ∨ ∃ s, start = some s ∧ fspath s = .ok st) :
    relpathNt o a start =
      match relBody o p.isb p st with
      | .ok v => .ok v
      | .error e => ntRelCatch p st e := by
  have hne' : p.s.isEmpty = false := by
    cases h : p.s with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  rcases hst with ⟨h1, h2⟩ | ⟨s, h1, h2⟩
  · subst h1; subst h2
    simp only [relpathNt, hp, hne', bind, Except.bind, Bool.false_eq_true, ite_false, pure, Except.pure]
    cases relBody o p.isb p ⟨p.isb, [46]⟩ with
    | ok v => rfl
    | error e => exact relCatch_eq p _ e
  · subst h1
    simp only [relpathNt, hp, hne', h2, bind, Except.bind, Bool.false_eq_true, ite_false]
    cases relBody o p.isb p st with
    | ok v => rfl
    | error e => exact relCatch_eq p st e

theorem ntRelpathSpec_proven : NtRelpathSpec := by
  intro o a start
  refine ⟨fun e h => ?_, fun p h he => ?_, fun p s e h hne hs he => ?_, fun p st h hne hst => ?_⟩
  · simp [relpathNt, h, bind, Except.bind]
  · simp [relpathNt, h, he, bind, Except.bind]
  · have hne' : p.s.isEmpty = false := by
      cases h' : p.s with
      | nil => exact absurd h' hne
      | cons _ _ => rfl
    subst hs
    simp [relpathNt, h, hne', he, bind, Except.bind]
  rw [relpath_main o a start p st h hne hst]
  refine ⟨fun e ha => ?_, fun sa e ha hb => ?_, fun sa pa sd sx sr pd px pr ha hb hsa hpa => ?_⟩
  · simp [relBody, ha, bind, Except.bind]
  · simp [relBody, ha, hb, bind, Except.bind]
  refine ⟨fun e hn => ?_, fun n e hn1 hn2 => ?_, fun n1 n2 hn1 hn2 hne12 => ?_, fun n hn1 hn2 => ?_⟩
  · simp [relBody, ha, hb, hsa, hpa, hn, bind, Except.bind]
  · simp [relBody, ha, hb, hsa, hpa, hn1, hn2, bind, Except.bind]
  · have : (n1 != n2) = true := by simpa using hne12
    simp [relBody, ha, hb, hsa, hpa, hn1, hn2, this, bind, Except.bind]
  have hb0 : relBody o p.isb p st =
      (do
        let sl ← relParts p.isb sa.isb sr
        let pl ← relParts p.isb pa.isb pr
        let i ← relCount sa.isb pa.isb sl pl 0
        let rel := List.replicate (sl.length - i) [46, 46] ++ pl.drop i
        if rel.isEmpty then return ⟨p.isb, [46]⟩
        return ⟨p.isb, List.intercalate [92] rel⟩) := by
    simp only [relBody, ha, hb, hsa, hpa, hn1, hn2, bind, Except.bind, bne_self_eq_false,
      Bool.false_eq_true, ite_false]
  rw [hb0]
  have okParts : ∀ kb r, (r = [] ∨ kb = p.isb) → relParts p.isb kb r = .ok (ntRelParts r) := by
    intro kb r hr
    rcases hr with hr | hr
    · subst hr; rfl
    · subst hr; simp [relParts, splitSep, ntRelParts]; split <;> rfl
  have badParts : ∀ kb r, r ≠ [] → kb ≠ p.isb →
      relParts p.isb kb r = .error (.typeError "~split() argument of the other kind") := by
    intro kb r hr hk
    have e1 : r.isEmpty = false := by cases r with | nil => exact absurd rfl hr | cons _ _ => rfl
    have e2 : (kb != p.isb) = true := by simpa using hk
    simp [relParts, splitSep, e1, e2]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 k hk => ?_⟩
  · simp only [badParts sa.isb sr h1 h2, bind, Except.bind]
  · simp only [okParts sa.isb sr h1, badParts pa.isb pr h2 h3, bind, Except.bind]
  · obtain ⟨c1, c2, c3⟩ := relCount_spec sa.isb pa.isb (ntRelParts sr) (ntRelParts pr) 0 k hk
    simp only [okParts sa.isb sr h1, okParts pa.isb pr h2, bind, Except.bind]
    refine ⟨fun hstop => ?_, fun e x y he => ?_, fun n e x y hn he => ?_⟩
    · rw [c1 hstop]
      have hkl : k ≤ (ntRelParts sr).length ∧ k ≤ (ntRelParts pr).length := by
        rcases hstop with h | h | ⟨x, y, _⟩
        · refine ⟨by omega, ?_⟩
          rcases Nat.eq_zero_or_pos k with hz | hz
          · omega
          · have := (hk (k - 1) (by omega)).2.1; omega
        · refine ⟨?_, by omega⟩
          rcases Nat.eq_zero_or_pos k with hz | hz
          · omega
          · have := (hk (k - 1) (by omega)).1; omega
        · omega
      simp only [Nat.zero_add, pure, Except.pure]
      by_cases hz : (ntRelParts sr).length = k ∧ (ntRelParts pr).length = k
      · have : (List.replicate ((ntRelParts sr).length - k) [46, 46] ++ (ntRelParts pr).drop k).isEmpty = true := by
          simp; omega
        rw [if_pos this, if_pos hz]
      · have : (List.replicate ((ntRelParts sr).length - k) [46, 46] ++ (ntRelParts pr).drop k).isEmpty = false := by
          simp; omega
        rw [if_neg (by simp [this]), if_neg hz]
    · rw [c2 e x y he]
    · rw [c3 n e x y hn he]

end PyLean.TextLibs.Path
