import PyLean.CoreLibs.Warn.MatchFn

/-!
`_match_filename` (Lib/_py_warnings.py:523-553) for every pattern object and filename: which
`pattern.match` calls it makes, in which order, and what it returns.
-/

namespace PyLean.CoreLibs.Warn.MatchFn

open PyLean

/-- Calls tried in order: the first whose result is true (`bool()`) gives `True`, the first that
raises (or whose `bool()` raises) propagates, and `False` when none is true. -/
def firstTrue : List (Py MR) → Py Bool
  | [] => .ok false
  | r :: rs => (r.bind truthMR).bind fun b => if b then .ok true else firstTrue rs

/-- One past every `.` of `cs`, whose first character is at index `k`. -/
def dotStarts : List Char → Nat → List Nat
  | [], _ => []
  | c :: cs, k => if c = '.' then (k + 1) :: dotStarts cs (k + 1) else dotStarts cs (k + 1)

/-- `_match_filename(pattern, filename, MS_WINDOWS=win)`: `''` is matched as `'<unknown>'` and a
name in angle brackets as itself (`pattern.match(...) is not None`, no `bool()`); otherwise the
name without a `.py` suffix (case-insensitive on Windows) is tried first, for backward
compatibility, and then the dotted module name (without `/__init__`, `.pyw` and `\__init__` on
Windows, separators turned into dots) at position 0 and just after each of its dots, in order: the
result is `True` at the first true match, and `False` when there is none. -/
def MatchFilenameSpec : Prop :=
  ∀ (p : Pat) (filename : String) (win : Bool),
    matchFilename p filename win =
      if filename.isEmpty then (p "<unknown>" none).map notNone
      else if filename.front = '<' ∧ filename.back = '>' then (p filename none).map notNone
      else
        let isPy := if win then lowerEq (lastN filename 3) ".py" else filename.endsWith ".py"
        let f1 := if isPy then dropR filename 3 else filename
        let f3 := (tail win isPy f1).replace "/" "."
        firstTrue (p f1 none :: (0 :: dotStarts f3.toList 0).map (fun i => p f3 (some i)))

theorem dotStarts_find : ∀ (rest : List Char) (i : Nat),
    dotStarts rest i = match rest.findIdx? (· == '.') with
      | none => []
      | some d => (d + i + 1) :: dotStarts (rest.drop (d + 1)) (d + i + 1)
  | [], i => by simp [dotStarts]
  | c :: r, i => by
    by_cases hc : c = '.'
    · subst hc; rw [List.findIdx?_cons]; simp [dotStarts]
    · rw [List.findIdx?_cons]
      have hb : (c == '.') = false := by simpa using hc
      simp only [dotStarts, hc, ite_false, hb, Bool.false_eq_true]
      rw [dotStarts_find r (i + 1)]
      cases r.findIdx? (· == '.') with
      | none => rfl
      | some d =>
        simp only [Option.map_some, List.drop_succ_cons]
        have : d + (i + 1) + 1 = d + 1 + i + 1 := by omega
        rw [this]

theorem loop_eq (p : Pat) (f : String) :
    ∀ (fuel i : Nat), (f.toList.drop i).length < fuel →
      loop p f fuel i = firstTrue ((i :: dotStarts (f.toList.drop i) i).map (fun k => p f (some k)))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, i, h => by
    simp only [loop, List.map_cons, firstTrue, bind, Except.bind]
    cases p f (some i) with
    | error e => rfl
    | ok r =>
      simp only
      cases truthMR r with
      | error e => rfl
      | ok b =>
        cases b with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false, findFrom]
          rw [dotStarts_find (f.toList.drop i) i]
          cases hd : (f.toList.drop i).findIdx? (· == '.') with
          | none => simp [firstTrue, pure, Except.pure]
          | some d =>
            simp only [Option.map_some]
            have hlt : d < (f.toList.drop i).length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hd).1
            have hdrop : (f.toList.drop i).drop (d + 1) = f.toList.drop (d + i + 1) := by
              rw [List.drop_drop]; congr 1; omega
            rw [hdrop]
            have := loop_eq p f fuel (d + i + 1) (by
              simp only [List.length_drop] at h hlt ⊢; omega)
            rw [this]

theorem matchFilename_proven : MatchFilenameSpec := by
  intro p filename win
  unfold matchFilename
  by_cases he : filename.isEmpty = true
  · simp [he, bind, Except.bind, pure, Except.pure, Except.map]
  · simp only [he, Bool.false_eq_true, ite_false]
    by_cases ha : filename.front = '<' ∧ filename.back = '>'
    · simp only [ha, and_self, ite_true, bind, Except.bind, pure, Except.pure, Except.map]
    · simp only [ha, ite_false, bind, Except.bind, firstTrue, List.map_cons]
      generalize (if win then lowerEq (lastN filename 3) ".py" else filename.endsWith ".py") = isPy
      generalize (if isPy = true then dropR filename 3 else filename) = f1
      cases p f1 none with
      | error e => rfl
      | ok r =>
        simp only
        cases truthMR r with
        | error e => rfl
        | ok b =>
          cases b with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            generalize (tail win isPy f1).replace "/" "." = f3
            have := loop_eq p f3 (f3.length + 1) 0 (by simp [String.length_toList])
            simp only [List.drop_zero] at this
            rw [this]
            rfl

end PyLean.CoreLibs.Warn.MatchFn
