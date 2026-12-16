import PyLean.RangeSlice.SliceObj

/-!
Properties of the slice and ellipsis objects (RangeSlice/SliceObj.lean), each quantified over
every argument list, every keyword dict and every part type.
-/

namespace PyLean.RangeSlice

open PyLean

/-- `type(...)` called with no positional argument and no (or an empty) keyword dict returns the
one `Ellipsis` object; any positional argument or a non-empty keyword dict raises exactly
`TypeError('EllipsisType takes no arguments')`. The object's `repr` is `'Ellipsis'` and its
`__reduce__` returns that same string, the name pickle saves it by. -/
def EllipsisTypeSpec : Prop :=
  ∀ (nargs : Nat) (kw : Option Nat),
    (ellipsisNew nargs kw = .ok () ↔ nargs = 0 ∧ kw.getD 0 = 0) ∧
    (¬ (nargs = 0 ∧ kw.getD 0 = 0) →
      ellipsisNew nargs kw = .error (.typeError "EllipsisType takes no arguments")) ∧
    (∀ e : Unit, ellipsisRepr e = .ok "Ellipsis" ∧ ellipsisReduce e = ellipsisRepr e)

theorem ellipsisTypeSpec_proven : EllipsisTypeSpec := by
  intro nargs kw
  refine ⟨?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · cases kw with
    | none => by_cases h : nargs = 0 <;> simp [ellipsisNew, h]
    | some k => by_cases h : nargs = 0 <;> by_cases hk : k = 0 <;> simp [ellipsisNew, h, hk]
  · intro h
    cases kw with
    | none =>
      have : nargs ≠ 0 := fun h0 => h ⟨h0, rfl⟩
      simp [ellipsisNew, this]
    | some k =>
      by_cases h0 : nargs = 0
      · have hk : k ≠ 0 := fun hk => h ⟨h0, by simp [hk]⟩
        simp [ellipsisNew, hk]
      · simp [ellipsisNew, h0]

/-- The slice-building entry points agree and store the given objects themselves: for every
part type and every `start`, `stop`, `step` (each an object or `NULL`), `PySlice_New` stores
`start`, `stop`, `step` with every `NULL` replaced by `None` and nothing else changed (no copy,
no conversion, no default other than `None`); and `_PyBuildSlice_ConsumeRefs(a, b)`, the key of
`x[a:b]` (`BINARY_SLICE`), is the slice `PySlice_New(a, b, NULL)` that `STORE_SLICE` and a
two-argument `BUILD_SLICE` build. -/
def SliceBuild : Prop :=
  ∀ (α : Type) (noneObj : α) (start stop step : Option α),
    pySliceNew noneObj start stop step =
      ⟨start.getD noneObj, stop.getD noneObj, step.getD noneObj⟩ ∧
    ∀ a b : α, buildSliceConsumeRefs noneObj a b = pySliceNew noneObj (some a) (some b) none

theorem sliceBuild_proven : SliceBuild := by
  intro α noneObj start stop step
  refine ⟨?_, fun a b => rfl⟩
  cases start <;> cases stop <;> cases step <;> rfl

/-- `slice(*args, **kw)` (and `slice.__new__(slice, *args, **kw)`), for every part type, every
argument list and every keyword dict: a non-empty keyword dict is
`TypeError('slice() takes no keyword arguments')`, checked before the count; no argument and
more than three are `TypeError`s naming the count; one argument is the stop, with start and step
`None`; two are start and stop with step `None`; three are start, stop and step. The members are
the argument objects themselves. -/
def SliceNewSpec : Prop :=
  ∀ (α : Type) (noneObj : α) (args : List α) (kw : Option Nat),
    sliceNew noneObj args kw =
      if kw.getD 0 ≠ 0 then .error (.typeError "slice() takes no keyword arguments")
      else match args with
        | [] => .error (.typeError "slice expected at least 1 argument, got 0")
        | [b] => .ok ⟨noneObj, b, noneObj⟩
        | [a, b] => .ok ⟨a, b, noneObj⟩
        | [a, b, c] => .ok ⟨a, b, c⟩
        | _ => .error (.typeError ("slice expected at most 3 arguments, got " ++
            toString args.length))

theorem sliceNewSpec_proven : SliceNewSpec := by
  intro α noneObj args kw
  have hkw : noKeywordsNamed "slice" kw =
      if kw.getD 0 ≠ 0 then .error (.typeError "slice() takes no keyword arguments") else .ok () := by
    cases kw with
    | none => rfl
    | some k => by_cases hk : k = 0 <;> simp [noKeywordsNamed, hk]
  unfold sliceNew
  rw [hkw]
  by_cases hk : kw.getD 0 ≠ 0
  · rw [if_pos hk, if_pos hk]; rfl
  · rw [if_neg hk, if_neg hk]
    match args with
    | [] => simp [checkPositional, bind, Except.bind]; rfl
    | [b] => simp [checkPositional, bind, Except.bind, pure, Except.pure, pySliceNew, buildSliceConsume2]
    | [a, b] => simp [checkPositional, bind, Except.bind, pure, Except.pure, pySliceNew, buildSliceConsume2]
    | [a, b, c] => simp [checkPositional, bind, Except.bind, pure, Except.pure, pySliceNew, buildSliceConsume2]
    | a :: b :: c :: d :: rest =>
      simp [checkPositional, bind, Except.bind]
      decide

/-- `repr(s)` calls `repr` on start, then stop, then step, each once, stops at the first that
raises (propagating its exception), and otherwise is `'slice(' + a + ', ' + b + ', ' + c + ')'`,
`None` members included. Stated for every part type and every fallible `repr` `f`, observed
through a `repr` that logs the part it is called on. -/
def SliceReprLog : Prop :=
  ∀ (α : Type) (f : α → Py String) (s : SliceOf α),
    sliceRepr (fun x (log : List α) => (f x, log ++ [x])) s [] =
      match f s.start with
      | .error e => (.error e, [s.start])
      | .ok a =>
        match f s.stop with
        | .error e => (.error e, [s.start, s.stop])
        | .ok b =>
          match f s.step with
          | .error e => (.error e, [s.start, s.stop, s.step])
          | .ok c => (.ok ("slice(" ++ a ++ ", " ++ b ++ ", " ++ c ++ ")"), [s.start, s.stop, s.step])

theorem sliceReprLog_proven : SliceReprLog := by
  intro α f s
  unfold sliceRepr
  cases h1 : f s.start with
  | error e => simp [h1]
  | ok a =>
    cases h2 : f s.stop with
    | error e => simp [h1, h2]
    | ok b => cases h3 : f s.step <;> simp [h1, h2, h3]

/-- Pickling round-trips: for every slice, `s.__reduce__()` is `(slice, args)` and calling
`slice(*args)` (with no keywords, or an empty keyword dict) rebuilds a slice whose start, stop
and step are the same three objects. -/
def SliceReduceRoundTrip : Prop :=
  ∀ (α : Type) (noneObj : α) (s : SliceOf α), ∃ args,
    sliceReduce s = .ok (.sliceType, args) ∧
    sliceNew noneObj args none = .ok s ∧ sliceNew noneObj args (some 0) = .ok s

theorem sliceReduceRoundTrip_proven : SliceReduceRoundTrip := by
  intro α noneObj s
  exact ⟨_, rfl, rfl, rfl⟩

end PyLean.RangeSlice
