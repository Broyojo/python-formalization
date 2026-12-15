import PyLean.CoreLibs.Warn.Unawaited

/-!
`_warn_unawaited_coroutine(coro)` (Lib/_py_warnings.py:896-917) for every coroutine and
environment: the message it warns, stated through runs of repeated frames.
-/

namespace PyLean.CoreLibs.Warn.Unaw

open PyLean PyLean.CoreLibs.Warn

abbrev Fr := String × Int × String × String

def keyOf (x : Fr) : String × Int × String := (x.1, x.2.1, x.2.2.1)

def rowOf (x : Fr) : String := frameRows x.1 x.2.1 x.2.2.1 x.2.2.2

theorem dropWhile_len {α : Type} (p : α → Bool) : ∀ (l : List α), (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | x :: xs => by
    simp only [List.dropWhile_cons]
    split
    · have := dropWhile_len p xs; simp only [List.length_cons]; omega
    · exact Nat.le_refl _

/-- The rows of a frame list as runs of frames with the same `(filename, lineno, name)`: each run
shows its first three frames, then, when it is longer, `[Previous line repeated N more time(s)]`
for the other `N` (`StackSummary.format`'s docstring). -/
def specRows : List Fr → List String
  | [] => []
  | f :: fs =>
    let same := fs.takeWhile (fun g => keyOf g = keyOf f)
    let rest := fs.dropWhile (fun g => keyOf g = keyOf f)
    (((f :: same).take 3).map rowOf ++
      (if (f :: same).length > 3 then [repeated ((f :: same).length - 3)] else [])) ++ specRows rest
termination_by fs => fs.length
decreasing_by
  have := dropWhile_len (fun g => decide (keyOf g = keyOf f)) fs
  simp only [List.length_cons]; omega

theorem fmtLoop_some (k : String × Int × String) :
    ∀ (fs : List Fr) (c : Nat),
      fmtLoop fs (some k) c =
        ((fs.takeWhile (fun g => keyOf g = k)).take (3 - c)).map rowOf ++
          (if c + (fs.takeWhile (fun g => keyOf g = k)).length > 3 then
            [repeated (c + (fs.takeWhile (fun g => keyOf g = k)).length - 3)] else []) ++
          specRows (fs.dropWhile (fun g => keyOf g = k))
  | [], c => by simp [fmtLoop, specRows]
  | f :: fs, c => by
    obtain ⟨fn, ln, nm, line⟩ := f
    by_cases hk : (fn, ln, nm) = k
    · subst hk
      have hkk : keyOf (fn, ln, nm, line) = (fn, ln, nm) := rfl
      simp only [fmtLoop, ne_eq, not_true_eq_false, ite_false, List.nil_append]
      rw [fmtLoop_some (fn, ln, nm) fs (c + 1)]
      simp only [List.takeWhile_cons, List.dropWhile_cons, hkk, decide_true, ite_true, List.length_cons]
      generalize (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length = L
      have hL : c + (L + 1) = c + 1 + L := by omega
      by_cases hc : c + 1 > 3
      · have h3 : 3 - c = 0 := by omega
        have h3' : 3 - (c + 1) = 0 := by omega
        simp [hc, h3, h3', List.take_zero, hL]
      · have h3 : 3 - c = (3 - (c + 1)) + 1 := by omega
        rw [h3]
        simp [hc, rowOf, hL]
    · have hkk : ¬ keyOf (fn, ln, nm, line) = k := hk
      simp only [fmtLoop, ne_eq, Option.some.injEq]
      have hne : ¬ (k = (fn, ln, nm)) := fun e => hk e.symm
      simp only [hne, not_false_eq_true, ite_true, List.takeWhile_cons, List.dropWhile_cons, hkk,
        decide_false, Bool.false_eq_true, ite_false, List.take_nil, List.map_nil, List.length_nil,
        Nat.add_zero, List.nil_append]
      rw [fmtLoop_some (fn, ln, nm) fs 1]
      conv => rhs; rw [specRows]
      simp only [List.append_assoc, List.length_cons]
      have : keyOf (fn, ln, nm, line) = (fn, ln, nm) := rfl
      rw [this]
      by_cases h2 : (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length + 1 > 3
      · simp [h2, rowOf, show 1 + (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length > 3 by omega,
          show 1 + (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length - 3 =
            (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length + 1 - 3 by omega]
      · simp [h2, rowOf, show ¬ 1 + (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length > 3 by omega]

theorem fmtLoop_none (fs : List Fr) : fmtLoop fs none 0 = specRows fs := by
  cases fs with
  | nil => simp [fmtLoop, specRows]
  | cons f fs =>
    obtain ⟨fn, ln, nm, line⟩ := f
    simp only [fmtLoop, ne_eq, reduceCtorEq, not_false_eq_true, ite_true, Nat.lt_irrefl, ite_false,
      List.nil_append, Nat.zero_add]
    rw [fmtLoop_some (fn, ln, nm) fs 1]
    conv => rhs; rw [specRows]
    have : keyOf (fn, ln, nm, line) = (fn, ln, nm) := rfl
    rw [this]
    simp only [List.append_assoc, List.length_cons]
    by_cases h2 : (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length + 1 > 3
    · simp [h2, rowOf, show 1 + (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length > 3 by omega,
        show 1 + (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length - 3 =
          (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length + 1 - 3 by omega]
    · simp [h2, rowOf, show ¬ 1 + (List.takeWhile (fun g => decide (keyOf g = (fn, ln, nm))) fs).length > 3 by omega]

theorem extract_eq (U : UEnv) : ∀ (o : List (String × Int × String)),
    extract U o = o.mapM (fun x => (U.getline x.1 x.2.1).map fun l => (x.1, x.2.1, x.2.2, l))
  | [] => rfl
  | (fn, ln, nm) :: o => by
    simp only [extract, List.mapM_cons, bind, Except.bind, extract_eq U o, Except.map, pure, Except.pure]
    cases U.getline fn ln <;> rfl

/-- `_warn_unawaited_coroutine(coro)` warns once, with category `RuntimeWarning`, stacklevel 2 and
`source=coro`, the message `coroutine '<qualname>' was never awaited`, followed, when `cr_origin`
is not `None`, by `Coroutine created at (most recent call last)` and the origin frames oldest
first (`cr_origin` is most recent first), each `  File "<filename>", line <n>, in <name>` (a
`<stdin-N>` filename shown as `<stdin>`) with its stripped source line from `linecache.getline`
indented by four spaces when it has a non-whitespace character, runs of more than three equal
frames shortened to three and `[Previous line repeated N more time(s)]`; trailing newlines are
removed. Exceptions from the imports, `getline` (in frame order) and `warn` propagate. -/
def UnawaitedSpec : Prop :=
  ∀ (U : UEnv) (coro : Coro),
    warnUnawaited U coro =
      ((match coro.origin with
        | none => .ok ""
        | some origin => U.imp.bind fun _ =>
          (origin.reverse.mapM (fun x => (U.getline x.1 x.2.1).map fun l => (x.1, x.2.1, x.2.2, l))).map
            fun frs => "Coroutine created at (most recent call last)\n" ++ String.join (specRows frs) : Py String)).bind
        fun tail => U.warn (rstripNL ("coroutine '" ++ coro.qualname ++ "' was never awaited\n" ++ tail))
          "RuntimeWarning" 2 true

theorem unawaited_proven : UnawaitedSpec := by
  intro U coro
  unfold warnUnawaited
  obtain ⟨q, origin⟩ := coro
  cases origin with
  | none => simp [bind, Except.bind, pure, Except.pure, String.join_cons, String.join_nil]
  | some origin =>
    simp only [extract_eq]
    cases hm : origin.reverse.mapM (fun x => (U.getline x.1 x.2.1).map fun l => (x.1, x.2.1, x.2.2, l)) with
    | error e =>
      simp only [bind, Except.bind, pure, Except.pure, Except.map, hm]
      cases U.imp <;> rfl
    | ok frs =>
      simp only [bind, Except.bind, pure, Except.pure, Except.map, hm]
      cases U.imp with
      | error e => rfl
      | ok u => simp [fmtLoop_none, String.join_cons, List.cons_append]

end PyLean.CoreLibs.Warn.Unaw
