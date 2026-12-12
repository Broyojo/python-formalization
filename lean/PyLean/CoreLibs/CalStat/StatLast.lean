import PyLean.CoreLibs.CalStat.DistExact
import PyLean.CoreLibs.CalStat.StatFmean
import PyLean.ListSort.Fallible

/-!
# Whole-body statements for `_coerce`, `_float_sqrt_of_frac`, `_mean_stdev`, `median_grouped`,
`covariance` and `_rank` (Lib/statistics.py, CPython 3.15.2)

The generic rows are modelled over an abstract element type: the comparison `<` (and `==`) is a
fallible `PLt α`, `float(x)` is a fallible conversion, iterables are `GIter α` (what `len()` gives,
the items, the exception `__next__` ends with, the exception `iter()` raises). Each statement gives
the function's outcome for every input as an expression over the models of the builtins it calls
(`list.sort` = `ListSort.listSortCntF`, `bisect` = `bisectLeftF`/`bisectRightF`, `math.fsum`,
`math.sumprod`, `int / int` = `intTrueDiv`) and binary64 operations in source order, and every loop
of the row's body as explicit step equations.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean
open PyLean.ListSort (PLt)
open PyLean.CoreLibs.Warn (Hier isA)

variable {α β : Type}

/-! ## Iterables -/

/-- An iterable of `α`: `len(it)`; the items iteration yields, then the end (`fin = none`) or the
exception `__next__` raises (`fin = some e`); the exception `iter(it)` raises (`iterErr`). Every
iteration behaves the same way (scope limit, as for `PyIter`). -/
structure GIter (α : Type) where
  len : Py Nat
  items : List α
  fin : Option PyExc := none
  iterErr : Option PyExc := none

/-- `list(it)` (`PySequence_List`, Objects/listobject.c `list_extend_iter`): `iter(it)`, then the
length hint `PyObject_LengthHint(it, 8)`, which calls `len(it)` and lets every exception through but a
`TypeError` (or subclass, under the class relation `H`), then every item, then the end. -/
def listOfG (H : Hier) (it : GIter α) : Py (List α) :=
  match it.iterErr with
  | some e => .error e
  | none =>
    match it.len with
    | .error e => if isA H e "TypeError" then
        (match it.fin with
          | some e => .error e
          | none => .ok it.items)
      else .error e
    | .ok _ =>
      match it.fin with
      | some e => .error e
      | none => .ok it.items

/-- `sorted(it)`: `list(it)` then `list.sort()` with the fallible `<`
(Objects/listobject.c `list_sort_impl`; the first comparison that raises ends the sort). -/
def sortedG (H : Hier) (lt : PLt α) (it : GIter α) : Py (List α) := do
  let xs ← listOfG H it
  match ListSort.listSortCntF lt xs false with
  | (r, _, none) => .ok r
  | (_, _, some e) => .error e

/-! ## `bisect`, Modules/_bisectmodule.c:53-145 and :233-325 -/

/-- `internal_bisect_left`: `if a[mid] < x: lo = mid + 1 else: hi = mid`, `mid = (lo + hi) / 2`,
the comparison's exception propagating. The fuel `len(a) + 1` is never exhausted. -/
def bisectLeftGoF (lt : PLt α) (a : List α) (x : α) : Nat → Nat → Nat → Py Nat
  | 0, lo, _ => .ok lo
  | f + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match a[mid]? with
      | some v => do
        if ← lt v x then bisectLeftGoF lt a x f (mid + 1) hi else bisectLeftGoF lt a x f lo mid
      | none => .ok lo
    else .ok lo

def bisectLeftF (lt : PLt α) (a : List α) (x : α) (lo : Nat := 0) : Py Nat :=
  bisectLeftGoF lt a x (a.length + 1) lo a.length

/-- `internal_bisect_right`: `if x < a[mid]: hi = mid else: lo = mid + 1`. -/
def bisectRightGoF (lt : PLt α) (a : List α) (x : α) : Nat → Nat → Nat → Py Nat
  | 0, lo, _ => .ok lo
  | f + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match a[mid]? with
      | some v => do
        if ← lt x v then bisectRightGoF lt a x f lo mid else bisectRightGoF lt a x f (mid + 1) hi
      | none => .ok lo
    else .ok lo

def bisectRightF (lt : PLt α) (a : List α) (x : α) (lo : Nat := 0) : Py Nat :=
  bisectRightGoF lt a x (a.length + 1) lo a.length

/-! ## `_coerce`, statistics.py:1566-1595 -/

/-- `_coerce(T, S)` for every pair of classes, classes by identity (their names; scope limit: a
metaclass overriding `__eq__` or `__subclasscheck__` is out of scope), `issubclass` as membership in
the MRO: the eleven tests in source order, with the assertion first. The message is rendered in full;
its `~` only marks it for the difftests of `_sum`/`_ss`, where the iteration order of a `set` of
types decides which pair is reported. Then the coercion table over abstract subclasses of `float`:
`int` and `Fraction` with a float subclass give the float subclass, in either order, and `Decimal`
with it is the `TypeError`. -/
def CoerceExact : Prop :=
  (∀ T S : Cls, coerce T S =
    if T.name = "bool" then .error (.assertionError "initial type T is bool")
    else if T.name = S.name then .ok T
    else if S.name = "int" ∨ S.name = "bool" then .ok T
    else if T.name = "int" then .ok S
    else if T.name ∈ S.mro then .ok S
    else if S.name ∈ T.mro then .ok T
    else if "int" ∈ T.mro then .ok S
    else if "int" ∈ S.mro then .ok T
    else if "Fraction" ∈ T.mro ∧ "float" ∈ S.mro then .ok S
    else if "float" ∈ T.mro ∧ "Fraction" ∈ S.mro then .ok T
    else .error (.typeError s!"~don't know how to coerce {T.name} and {S.name}")) ∧
  (∀ F : Cls, F.mro = [F.name, "float"] → F.name ∉ ["int", "bool", "Fraction", "Decimal"] →
    coerce clsInt F = .ok F ∧ coerce F clsInt = .ok F ∧ coerce clsBool F = .error (.assertionError "initial type T is bool") ∧
    coerce F clsBool = .ok F ∧ coerce clsFraction F = .ok F ∧ coerce F clsFraction = .ok F ∧
    coerce clsDecimal F = .error (.typeError s!"~don't know how to coerce {clsDecimal.name} and {F.name}") ∧
    coerce F clsDecimal = .error (.typeError s!"~don't know how to coerce {F.name} and {clsDecimal.name}")) ∧
  coerce clsInt clsFloat = .ok clsFloat ∧ coerce clsFraction clsFloat = .ok clsFloat ∧
  coerce clsFloat clsFraction = .ok clsFloat ∧ coerce clsInt clsFraction = .ok clsFraction ∧
  coerce clsDecimal clsInt = .ok clsDecimal ∧
  coerce clsDecimal clsFraction = .error (.typeError "~don't know how to coerce Decimal and Fraction")

theorem coerce_chain (T S : Cls) : coerce T S =
    if T.name = "bool" then .error (.assertionError "initial type T is bool")
    else if T.name = S.name then .ok T
    else if S.name = "int" ∨ S.name = "bool" then .ok T
    else if T.name = "int" then .ok S
    else if T.name ∈ S.mro then .ok S
    else if S.name ∈ T.mro then .ok T
    else if "int" ∈ T.mro then .ok S
    else if "int" ∈ S.mro then .ok T
    else if "Fraction" ∈ T.mro ∧ "float" ∈ S.mro then .ok S
    else if "float" ∈ T.mro ∧ "Fraction" ∈ S.mro then .ok T
    else .error (.typeError s!"~don't know how to coerce {T.name} and {S.name}") := by
  simp only [coerce, Cls.same, isSubclass, clsBool, clsInt, clsFraction, clsFloat,
    beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true]

theorem coerceExact_proven : CoerceExact := by
  refine ⟨coerce_chain, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro F hm hn
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨h1, h2, h3, h4⟩ := hn
  have g1 := Ne.symm h1
  have g2 := Ne.symm h2
  have g3 := Ne.symm h3
  have g4 := Ne.symm h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [coerce_chain] <;>
    simp [clsInt, clsBool, clsFraction, clsDecimal, hm, h1, h2, h3, h4, g1, g3, g4]

/-! ## `_float_sqrt_of_frac`, statistics.py:1718-1728 -/

theorem floor_sqrt_unique (N a r : Nat) (h1 : a * a ≤ N) (h2 : N < (a + 1) * (a + 1))
    (h3 : r * r ≤ N) (h4 : N < (r + 1) * (r + 1)) : a = r := by
  rcases Nat.lt_trichotomy a r with h | h | h
  · have : (a + 1) * (a + 1) ≤ r * r := Nat.mul_le_mul h h
    omega
  · exact h
  · have : (r + 1) * (r + 1) ≤ a * a := Nat.mul_le_mul h h
    omega

/-- `_float_sqrt_of_frac(n, m)` for every int `n` and every `m > 0` (its callers pass the numerator
and denominator of a `Fraction`): `q = (n.bit_length() - m.bit_length() - 109) // 2`; the branch on
`q >= 0` shifts `m` left by `2q` or `n` left by `-2q`; `_integer_sqrt_of_frac_rto` is the floor square
root `a` of `N // M` (a `ValueError` from `isqrt` when that is negative), or-ed with 1 when `a*a*M != N`;
the result is `numerator / denominator` as `int / int` (`intTrueDiv`: correctly rounded, `OverflowError`
past the largest float). -/
def FloatSqrtOfFracExact : Prop := ∀ n m : Int, 0 < m →
  let q : Int := ((bitLength n.natAbs : Int) - (bitLength m.natAbs : Int) - 109) / 2
  let N : Int := if 0 ≤ q then n else n * 2 ^ (-2 * q).toNat
  let M : Int := if 0 ≤ q then m * 2 ^ (2 * q).toNat else m
  (N / M < 0 → floatSqrtOfFrac n m = .error (.valueError "isqrt() argument must be nonnegative")) ∧
  (∀ a : Nat, 0 ≤ N / M → a * a ≤ (N / M).toNat → (N / M).toNat < (a + 1) * (a + 1) →
    let r : Int := if (a : Int) * a * M ≠ N then ((a ||| 1 : Nat) : Int) else a
    floatSqrtOfFrac n m =
      if 0 ≤ q then intTrueDiv (r * 2 ^ q.toNat) 1 else intTrueDiv r (2 ^ (-q).toNat))

theorem isqrtInt_of_floor (z : Int) (a : Nat) (hz : 0 ≤ z) (h1 : a * a ≤ z.toNat)
    (h2 : z.toNat < (a + 1) * (a + 1)) : isqrtInt z = .ok (a : Int) := by
  obtain ⟨r, hr, r1, r2⟩ := MathInt.isqrtFloorSqrt_proven z.toNat
  have hz' : ((z.toNat : Nat) : Int) = z := Int.toNat_of_nonneg hz
  have := floor_sqrt_unique _ _ _ h1 h2 r1 r2
  subst this
  unfold isqrtInt
  rw [← hz', hr]
  rfl

theorem isqrtInt_neg (z : Int) (hz : z < 0) :
    isqrtInt z = .error (.valueError "isqrt() argument must be nonnegative") := by
  have : MathInt.isqrt z = .error (.valueError "isqrt() argument must be nonnegative") := by
    unfold MathInt.isqrt; simp [hz]
  unfold isqrtInt; rw [this]; rfl

theorem floatSqrtOfFracExact_proven : FloatSqrtOfFracExact := by
  intro n m _hm
  have e : bitLen n - bitLen m - sqrtBitWidth =
      (bitLength n.natAbs : Int) - (bitLength m.natAbs : Int) - 109 := rfl
  refine ⟨fun hneg => ?_, fun a h0 h1 h2 => ?_⟩
  · unfold floatSqrtOfFrac integerSqrtOfFracRto
    rw [e]
    by_cases hq : 0 ≤ ((bitLength n.natAbs : Int) - (bitLength m.natAbs : Int) - 109) / 2
    · simp only [hq, ite_true] at hneg
      simp only [ge_iff_le, hq, ite_true, isqrtInt_neg _ hneg]
      rfl
    · simp only [hq, ite_false] at hneg
      simp only [ge_iff_le, hq, ite_false, isqrtInt_neg _ hneg]
      rfl
  · unfold floatSqrtOfFrac integerSqrtOfFracRto
    rw [e]
    by_cases hq : 0 ≤ ((bitLength n.natAbs : Int) - (bitLength m.natAbs : Int) - 109) / 2
    · simp only [hq, ite_true] at h0 h1 h2 ⊢
      try simp only [ge_iff_le, hq, ite_true]
      rw [isqrtInt_of_floor _ a h0 h1 h2]
      simp only [bind, Except.bind, pure, Except.pure, Int.toNat_natCast]
    · simp only [hq, ite_false] at h0 h1 h2 ⊢
      try simp only [ge_iff_le, hq, ite_false]
      rw [isqrtInt_of_floor _ a h0 h1 h2]
      simp only [bind, Except.bind, pure, Except.pure, Int.toNat_natCast]

/-! ## `_mean_stdev`, statistics.py:1759-1769 -/

/-- `_ss(data)` with `c = None`, statistics.py:1521-1556, over a fallible iterable: `groupby(data,
type)` calls `iter(data)`; each item is converted by `_exact_ratio` and added before the next is
fetched; an exception of `__next__` ends the loop; then the sums, then `reduce(_coerce, types, int)`
(the types in first-seen order). The result is `(ssd, c, count)`. -/
def ssPair (st : SsSt) : Val × Val :=
  if st.count = 0 then (.frac 0, .frac 0)
  else match st.specialX with
    | some s => (s, s)
    | none =>
      let sx := sumPartials st.sx
      let sxx := sumPartialsSq st.sxx
      let n : Rat := (st.count : Rat)
      (.frac ((n * sxx - sx * sx) / n), .frac (sx / n))

def ssIt (data : PyIter) : Py (Val × Val × Nat) :=
  match data.iterErr with
  | some e => .error e
  | none => do
    let st ← data.items.foldlM ssStep ({} : SsSt)
    match data.fin with
    | some e => .error e
    | none =>
      let p := ssPair st
      let _ ← reduceCoerce st.types
      return (p.1, p.2, st.count)

/-- `_mean_stdev(data)`: `float(xbar)` is evaluated in the `try`, then `mss.numerator` raises
`AttributeError` when `mss` is not a `Fraction` (a float or Decimal NaN/infinity), and the handler
evaluates `float(xbar)` twice more and `float(ss)`. -/
def meanStdevIt (data : PyIter) : Py (Flt × Flt) := do
  let (ss, xbar, n) ← ssIt data
  if n < 2 then throw (statErr "stdev requires at least two data points")
  let mss ← vdiv ss (.int ((n : Int) - 1))
  match mss with
  | .frac q =>
    let m ← toFloat xbar
    return (m, ← floatSqrtOfFrac q.num q.den)
  | _ =>
    let _ ← toFloat xbar
    let m ← toFloat xbar
    let m2 ← toFloat xbar
    let s ← toFloat ss
    return (m, ← fltDiv m2 s)

/-- `_mean_stdev(data)` for every iterable: `iter()`'s exception; the per-item `_ss` step's; the
iterator's; the coercion's; fewer than two points; then, for finite data, `float(sx / n)` and
`_float_sqrt_of_frac` of the exact `((n*sxx - sx*sx)/n) / (n - 1)`; for data with a NaN or infinity
`s` (the only special value `_ss` keeps), `(float(s), float(s) / float(s))`. -/
def MeanStdevExact : Prop := ∀ data : PyIter,
  meanStdevIt data = do
    match data.iterErr with
    | some e => throw e
    | none =>
      let st ← data.items.foldlM ssStep ({} : SsSt)
      match data.fin with
      | some e => throw e
      | none =>
        let _ ← reduceCoerce st.types
        if st.count < 2 then throw (statErr "stdev requires at least two data points")
        match st.specialX with
        | none =>
          let N : Rat := (st.count : Rat)
          let sx := sumPartials st.sx
          let sxx := sumPartialsSq st.sxx
          let mss : Rat := ((N * sxx - sx * sx) / N) / (((st.count : Int) - 1 : Int) : Rat)
          let m ← intTrueDiv (sx / N).num (sx / N).den
          let r ← floatSqrtOfFrac mss.num mss.den
          return (m, r)
        | some s =>
          match ← vdiv s (.int ((st.count : Int) - 1)) with
          | .frac q =>
            let m ← toFloat s
            let r ← floatSqrtOfFrac q.num q.den
            return (m, r)
          | _ =>
            let m ← toFloat s
            let d ← fltDiv m m
            return (m, d)

theorem meanStdevExact_proven : MeanStdevExact := by
  intro data
  rcases data with ⟨len, items, fin, isSeq, iterErr⟩
  cases iterErr with
  | some e => rfl
  | none =>
    cases hf : items.foldlM ssStep ({} : SsSt) with
    | error e => simp only [meanStdevIt, ssIt, hf, bind, Except.bind]
    | ok st =>
      cases fin with
      | some e => (simp only [meanStdevIt, ssIt, hf, bind, Except.bind]) <;> rfl
      | none =>
        cases hc : reduceCoerce st.types with
        | error e => simp only [meanStdevIt, ssIt, hf, hc, bind, Except.bind]
        | ok T =>
          by_cases h2 : st.count < 2
          · simp only [meanStdevIt, ssIt, hf, hc, h2, bind, Except.bind, ite_true, pure, Except.pure]
            rfl
          · have h0 : st.count ≠ 0 := by omega
            cases hs : st.specialX with
            | none =>
              have hn : (((st.count : Int) - 1 : Int) : Rat) ≠ 0 := by
                have : ((st.count : Int) - 1) ≠ 0 := by omega
                exact_mod_cast this
              simp only [meanStdevIt, ssIt, hf, hc, h2, ite_false, bind, Except.bind, pure,
                Except.pure, ssPair, h0, hs, vdiv, arith, divOp, hn, toFloat, ratToFlt]
              repeat (first | rfl | (split <;> simp_all))
            | some s =>
              simp only [meanStdevIt, ssIt, hf, hc, h2, ite_false, bind, Except.bind, pure,
                Except.pure, ssPair, h0, hs]
              repeat (first | rfl | (split <;> simp_all))

/-! ## `median_grouped`, statistics.py:396-465 -/

/-- `try: float(...) except ValueError: raise TypeError(...)`, statistics.py:454-458, `except`
decided by the class relation `H`. -/
def floatOrTypeError (H : Hier) (r : Py Flt) : Py Flt :=
  match r with
  | .error e => .error (if isA H e "ValueError" then .typeError "Value cannot be converted to a float" else e)
  | .ok v => .ok v

/-- `median_grouped(data, interval)` over elements of any type `α`: `lt` is `<` on them, `toF x` is
`float(x)`, `interval` is the outcome of `float(interval)`. -/
def medianGroupedG [Inhabited α] (H : Hier) (lt : PLt α) (toF : α → Py Flt) (data : GIter α)
    (interval : Py Flt) : Py Flt := do
  let data ← sortedG H lt data
  let n := data.length
  if n = 0 then throw (statErr "no median for empty data")
  let x := pick data (n / 2)
  let i ← bisectLeftF lt data x
  let j ← bisectRightF lt data x i
  let iv ← floatOrTypeError H interval
  let xf ← floatOrTypeError H (toF x)
  let L := Flt.sub xf (Flt.div iv Flt.two)
  let cf := i
  let f := j - i
  let n2 ← intTrueDiv n 2
  let t ← fltDiv (Flt.mul iv (Flt.sub n2 (Flt.ofInt cf))) (Flt.ofInt f)
  return Flt.add L t

/-- `median_grouped(data, interval)` for every iterable of every element type, every `<` (which may
raise or be inconsistent), every `float()` outcome: `sorted(data)` (with the length hint); the empty `StatisticsError`;
`x = data[n // 2]`; `i = bisect_left(data, x)`, `j = bisect_right(data, x, lo=i)`; `float(interval)`
then `float(x)`, a `ValueError` (or subclass) of either becoming the `TypeError`; then
`(x - interval / 2.0) + interval * (n / 2 - i) / (j - i)` in binary64, in that order, `n / 2` being
`int / int` and `/ (j - i)` the float division that raises on zero. -/
def MedianGroupedExact : Prop :=
  ∀ [Inhabited α] (H : Hier) (lt : PLt α) (toF : α → Py Flt) (data : GIter α) (interval : Py Flt),
  medianGroupedG H lt toF data interval = do
    let s ← sortedG H lt data
    if s.length = 0 then throw (statErr "no median for empty data")
    let i ← bisectLeftF lt s (pick s (s.length / 2))
    let j ← bisectRightF lt s (pick s (s.length / 2)) i
    let iv ← floatOrTypeError H interval
    let xf ← floatOrTypeError H (toF (pick s (s.length / 2)))
    let n2 ← intTrueDiv s.length 2
    let t ← fltDiv (Flt.mul iv (Flt.sub n2 (Flt.ofInt i))) (Flt.ofInt ((j - i : Nat) : Int))
    return Flt.add (Flt.sub xf (Flt.div iv Flt.two)) t

/-- The bisection loops, step by step. -/
def BisectSteps : Prop :=
  ∀ (lt : PLt α) (a : List α) (x : α) (f lo hi : Nat),
    bisectLeftGoF lt a x (f + 1) lo hi =
      (if lo < hi then
        match a[(lo + hi) / 2]? with
        | some v =>
          match lt v x with
          | .error e => .error e
          | .ok true => bisectLeftGoF lt a x f ((lo + hi) / 2 + 1) hi
          | .ok false => bisectLeftGoF lt a x f lo ((lo + hi) / 2)
        | none => .ok lo
      else .ok lo) ∧
    bisectRightGoF lt a x (f + 1) lo hi =
      (if lo < hi then
        match a[(lo + hi) / 2]? with
        | some v =>
          match lt x v with
          | .error e => .error e
          | .ok true => bisectRightGoF lt a x f lo ((lo + hi) / 2)
          | .ok false => bisectRightGoF lt a x f ((lo + hi) / 2 + 1) hi
        | none => .ok lo
      else .ok lo)

theorem bisectSteps_proven : BisectSteps (α := α) := by
  intro lt a x f lo hi
  constructor
  · simp only [bisectLeftGoF]
    split
    · split
      · rename_i v _
        simp only [bind, Except.bind]
        cases lt v x with
        | error e => rfl
        | ok b => cases b <;> rfl
      · rfl
    · rfl
  · simp only [bisectRightGoF]
    split
    · split
      · rename_i v _
        simp only [bind, Except.bind]
        cases lt x v with
        | error e => rfl
        | ok b => cases b <;> rfl
      · rfl
    · rfl

theorem medianGroupedExact_proven : MedianGroupedExact (α := α) := by
  intro _ H lt toF data interval
  rfl

/-! ## `covariance`, statistics.py:658-684 -/

/-- `math.fsum(it)` over elements of any type: `iter()`, then each item converted (`toD`, the
`PyFloat_AsDouble` of Modules/mathmodule.c:1299-1305) and added before the next is fetched, then the
end. -/
def fsumG (toD : α → Py Flt) (it : GIter α) : Py Flt :=
  match it.iterErr with
  | some e => .error e
  | none => do
    let st ← it.items.foldlM (fun st v => do fsumStep st (← toD v)) ({} : FsumState)
    match it.fin with
    | some e => .error e
    | none => fsumEnd st

/-- The generator `(xi - c for xi in it)` once `iter(it)` succeeded: the values until the first
subtraction that raises (whose exception ends the generator), else the iterator's end. -/
def genSub (sub : α → Flt → Py PyN) (c : Flt) : List α → Option PyExc → List PyN × Option PyExc
  | [], fin => ([], fin)
  | x :: xs, fin =>
    match sub x c with
    | .error e => ([], some e)
    | .ok v => let r := genSub sub c xs fin; (v :: r.1, r.2)

/-- `covariance(x, y)` over elements of any type: `toD` is `float()` as `fsum` applies it, `sub x c`
is `x - c` for a float `c` (any numeric result). The generator expressions call `iter(x)` and
`iter(y)` when they are created, before `sumprod` runs. -/
def covarianceG (toD : α → Py Flt) (sub : α → Flt → Py PyN) (x y : GIter α) : Py Val := do
  let n ← x.len
  let ny ← y.len
  if ny != n then
    throw (statErr "covariance requires that both inputs have same number of data points")
  if n < 2 then throw (statErr "covariance requires at least two data points")
  let xbar ← fltDiv (← fsumG toD x) (Flt.ofInt n)
  let ybar ← fltDiv (← fsumG toD y) (Flt.ofInt n)
  match x.iterErr with
  | some e => throw e
  | none =>
    match y.iterErr with
    | some e => throw e
    | none =>
      let p := genSub sub xbar x.items x.fin
      let q := genSub sub ybar y.items y.fin
      let sxy ← sumprodIt2 {} p.1 p.2 q.1 q.2
      vdiv sxy (.int ((n : Int) - 1))

/-- `covariance(x, y)` for all sequences of any element type: `len(x)`, `len(y)` and their
exceptions; the two `StatisticsError`s; `xbar = fsum(x) / n`, `ybar = fsum(y) / n` (float division by
`float(n)`); `iter(x)`, `iter(y)`; `math.sumprod` of the two lazily evaluated generators (`p` before
`q` at each step, `sumprodIt2`); `sxy / (n - 1)`. -/
def CovarianceExact : Prop :=
  ∀ (toD : α → Py Flt) (sub : α → Flt → Py PyN) (x y : GIter α),
  covarianceG toD sub x y = do
    let n ← x.len
    let ny ← y.len
    if ny != n then
      throw (statErr "covariance requires that both inputs have same number of data points")
    if n < 2 then throw (statErr "covariance requires at least two data points")
    let xbar ← fltDiv (← fsumG toD x) (Flt.ofInt n)
    let ybar ← fltDiv (← fsumG toD y) (Flt.ofInt n)
    match x.iterErr with
    | some e => throw e
    | none =>
      match y.iterErr with
      | some e => throw e
      | none =>
        let sxy ← sumprodIt2 {} (genSub sub xbar x.items x.fin).1 (genSub sub xbar x.items x.fin).2
          (genSub sub ybar y.items y.fin).1 (genSub sub ybar y.items y.fin).2
        vdiv sxy (.int ((n : Int) - 1))

/-- The generator, step by step. -/
def GenSubSteps : Prop :=
  ∀ (sub : α → Flt → Py PyN) (c : Flt) (x : α) (xs : List α) (fin : Option PyExc),
    genSub sub c [] fin = ([], fin) ∧
    genSub sub c (x :: xs) fin =
      match sub x c with
      | .error e => ([], some e)
      | .ok v => (v :: (genSub sub c xs fin).1, (genSub sub c xs fin).2)

theorem genSubSteps_proven : GenSubSteps (α := α) := by
  intro sub c x xs fin
  exact ⟨rfl, rfl⟩

theorem covarianceExact_proven : CovarianceExact (α := α) := by
  intro toD sub x y
  rfl

/-! ## `_rank`, statistics.py:1652-1703 -/

/-- `(a, i) < (b, j)` for the `(value, position)` pairs, as `unsafe_tuple_compare`
(Objects/listobject.c:2911-2938) runs it: `PyObject_RichCompareBool(a, b, Py_EQ)` (identity first,
then `==`), and when equal the positions decide (`i == j` is false for distinct positions, so
`i < j`); otherwise `a < b`. -/
def pairLtF (same : α → α → Bool) (eq lt : PLt α) (a b : α × Nat) : Py Bool := do
  if same a.1 b.1 then return decide (a.2 < b.2)
  if ← eq a.1 b.1 then return decide (a.2 < b.2)
  lt a.1 b.1

/-- `PyObject_RichCompareBool(tgt, cur, Py_EQ)`: identity, then `==`. -/
def richEq (same : α → α → Bool) (eq : PLt α) (a b : α) : Py Bool :=
  if same a b then .ok true else eq a b

/-- One group of `itertools.groupby(val_pos, key=itemgetter(0))` after its first item
(Modules/itertoolsmodule.c `_grouper_next`, :662-695): each next item's key is compared with the
group's key; the first that differs stays for the next group. (`groupby_next` compares that key with
the target once more, :554; with `==` a function of the two keys it gives the same answer, so the
repeat is not modelled: scope limit, a stateful `__eq__`.) -/
def grpTake (ceq : α → α → Py Bool) (tgt : α) : List (α × Nat) → Py (List (α × Nat) × List (α × Nat))
  | [] => .ok ([], [])
  | p :: ps => do
    if ← ceq tgt p.1 then
      let r ← grpTake ceq tgt ps
      return (p :: r.1, r.2)
    else return ([], p :: ps)

/-- The `for _, g in groupby(...)` loop, statistics.py:1694-1702: the group is taken (its first item
is its key: `tgtkey` and `currkey` are one object, so no comparison), then `rank = i + (size + 1) / 2`,
the assignments, `i += size`. Fuel `len + 1` is never exhausted (each round consumes an item). -/
def rankLoopF (ceq : α → α → Py Bool) : Nat → Val → List (α × Nat) → List Val → Py (List Val)
  | 0, _, _, _ => .error .modelFuel
  | _ + 1, _, [], res => .ok res
  | f + 1, i, p :: rest, res => do
    let r ← grpTake ceq p.1 rest
    let group := p :: r.1
    let size := group.length
    let rank ← vadd i (.flt (← intTrueDiv ((size : Int) + 1) 2))
    let res := group.foldl (fun acc q => acc.set q.2 rank) res
    let i ← vadd i (.int size)
    rankLoopF ceq f i r.2 res

/-- `map(key, data)` consumed by `zip`: `iter(data)` (when `map` is created), then for each item
`key(item)` before the next is fetched; `key = None` is `key = .ok`. -/
def mapItems (key : β → Py α) (it : GIter β) : Py (List α) :=
  match it.iterErr with
  | some e => .error e
  | none => do
    let ys ← it.items.mapM key
    match it.fin with
    | some e => .error e
    | none => .ok ys

/-- `_rank(data, key=key, reverse=reverse, ties=ties, start=start)` over elements of any type: `same`
is object identity, `eq` and `lt` are `==` and `<` (fallible); `tiesNe` is `ties != 'average'` and
`tiesRepr` is `repr(ties)`; `start` is a number. -/
def rankG (same : α → α → Bool) (eq lt : PLt α) (key : β → Py α) (data : GIter β)
    (tiesNe : Py Bool) (tiesRepr : Py String) (reverse : Bool) (start : Val) : Py (List Val) := do
  if ← tiesNe then throw (.valueError s!"Unknown tie resolution method: {← tiesRepr}")
  let vals ← mapItems key data
  let valPos ← match ListSort.listSortCntF (pairLtF same eq lt) vals.zipIdx reverse with
    | (r, _, none) => pure r
    | (_, _, some e) => throw e
  let i ← vsub start (.int 1)
  let result := List.replicate valPos.length (Val.int 0)
  rankLoopF (richEq same eq) (valPos.length + 1) i valPos result

/-- `_rank` for every iterable, key function, comparison, `ties` and `start`: the `ties` test and
its `ValueError` (with `repr(ties)`); `map(key, data)` zipped with `count()` and sorted (with
`reverse`) by the tuple comparison; `i = start - 1`; `result = [0] * n`; then the group loop, whose
steps are given exactly (group taken by `==` against the group's first key; `rank = i + (size+1)/2`
with `(size+1)/2` an `int / int`; every position of the group set to `rank`; `i += size`). -/
def RankExact : Prop :=
  (∀ (same : α → α → Bool) (eq lt : PLt α) (key : β → Py α) (data : GIter β) (tiesNe : Py Bool)
    (tiesRepr : Py String) (reverse : Bool) (start : Val),
    rankG same eq lt key data tiesNe tiesRepr reverse start = do
      if ← tiesNe then throw (.valueError s!"Unknown tie resolution method: {← tiesRepr}")
      let vals ← mapItems key data
      let vp ← match ListSort.listSortCntF (pairLtF same eq lt) vals.zipIdx reverse with
        | (r, _, none) => pure r
        | (_, _, some e) => throw e
      let i ← vsub start (.int 1)
      rankLoopF (richEq same eq) (vp.length + 1) i vp (List.replicate vp.length (.int 0))) ∧
  (∀ (same : α → α → Bool) (eq lt : PLt α) (a b : α) (i j : Nat),
    pairLtF same eq lt (a, i) (b, j) =
      if same a b then .ok (decide (i < j))
      else match eq a b with
        | .error e => .error e
        | .ok true => .ok (decide (i < j))
        | .ok false => lt a b) ∧
  (∀ (ceq : α → α → Py Bool) (f : Nat) (i : Val) (res : List Val),
    rankLoopF ceq (f + 1) i [] res = .ok res) ∧
  (∀ (ceq : α → α → Py Bool) (f : Nat) (i : Val) (p : α × Nat) (rest : List (α × Nat)) (res : List Val),
    rankLoopF ceq (f + 1) i (p :: rest) res =
      match grpTake ceq p.1 rest with
      | .error e => .error e
      | .ok (g, rest') =>
        match intTrueDiv (((p :: g).length : Int) + 1) 2 with
        | .error e => .error e
        | .ok half =>
          match vadd i (.flt half) with
          | .error e => .error e
          | .ok rank =>
            match vadd i (.int (p :: g).length) with
            | .error e => .error e
            | .ok i' => rankLoopF ceq f i' rest' ((p :: g).foldl (fun acc q => acc.set q.2 rank) res)) ∧
  (∀ (ceq : α → α → Py Bool) (tgt : α) (p : α × Nat) (ps : List (α × Nat)),
    grpTake ceq tgt [] = .ok ([], []) ∧
    grpTake ceq tgt (p :: ps) =
      match ceq tgt p.1 with
      | .error e => .error e
      | .ok false => .ok ([], p :: ps)
      | .ok true =>
        match grpTake ceq tgt ps with
        | .error e => .error e
        | .ok r => .ok (p :: r.1, r.2))

theorem rankExact_proven : RankExact (α := α) (β := β) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro same eq lt key data tiesNe tiesRepr reverse start
    rfl
  · intro same eq lt a b i j
    unfold pairLtF
    simp only [bind, Except.bind, pure, Except.pure]
    by_cases h : same a b
    · simp [h]
    · simp only [h, if_false, Bool.false_eq_true]
      cases eq a b with
      | error e => rfl
      | ok c => cases c <;> rfl
  · intro ceq f i res; rfl
  · intro ceq f i p rest res
    simp only [rankLoopF, bind, Except.bind]
    cases grpTake ceq p.1 rest with
    | error e => rfl
    | ok r =>
      rcases r with ⟨g, rest'⟩
      simp only []
      cases intTrueDiv _ 2 with
      | error e => rfl
      | ok h =>
        simp only []
        cases vadd i (.flt h) with
        | error e => rfl
        | ok rank =>
          simp only []
          cases vadd i _ <;> rfl
  · intro ceq tgt p ps
    refine ⟨rfl, ?_⟩
    simp only [grpTake, bind, Except.bind]
    cases ceq tgt p.1 with
    | error e => rfl
    | ok c =>
      cases c
      · rfl
      · simp only [ite_true]
        cases grpTake ceq tgt ps <;> rfl

end PyLean.CoreLibs.CalStat
