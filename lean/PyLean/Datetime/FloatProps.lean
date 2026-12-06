import PyLean.Datetime.TwinsProps
import PyLean.Binary64.RatioProps

/-!
`timedelta * float`, `timedelta / float` and `timedelta / timedelta`, on exact binary64
operands (`PyLean.Binary64.F64`).
-/

namespace PyLean.Binary64
open F64

/-- Every finite double is `k / 2**1074` for an int `k` with `|k| < 2**2098`. -/
theorem grid_bound {x : F64} (hx : x.isFinite = true) :
    ∃ k : Int, x.toRat = (k : Rat) * pw (-1074) ∧ k.natAbs ≤ 2 ^ 2098 := by
  have h1 := mant_lt x
  have h2 := lsbExp_ge x
  have h3 := lsbExp_le x hx
  have hp : pw x.lsbExp = ((2 ^ (x.lsbExp + 1074).toNat : Nat) : Rat) * pw (-1074) := by
    rw [← pw_natCast, Int.toNat_of_nonneg (by omega), ← pw_add]
    congr 1
    omega
  have hb : x.mant * 2 ^ (x.lsbExp + 1074).toNat ≤ 2 ^ 2098 := by
    have : (x.lsbExp + 1074).toNat ≤ 2045 := by omega
    have e : (2 : Nat) ^ 2098 = 2 ^ 53 * 2 ^ 2045 := by rw [← Nat.pow_add]
    rw [e]
    exact Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) this)
  rw [toRat_of_finite hx]
  split
  · refine ⟨-((x.mant * 2 ^ (x.lsbExp + 1074).toNat : Nat) : Int), ?_, ?_⟩
    · rw [hp]; push_cast; grind
    · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hb
  · refine ⟨((x.mant * 2 ^ (x.lsbExp + 1074).toNat : Nat) : Int), ?_, ?_⟩
    · rw [hp]; push_cast; grind
    · rw [Int.natAbs_natCast]; exact hb

/-- The integer ratio `n / d` of a finite double: `d ≤ 2**1074` and `|n| ≤ 2**2098 · d`. -/
theorem ratio_bound {x : F64} (hx : x.isFinite = true) (n d : Int) (hd : 0 < d)
    (hq : (n : Rat) / d = x.toRat) (hg : Nat.gcd n.natAbs d.natAbs = 1) :
    d ≤ 2 ^ 1074 ∧ n.natAbs ≤ 2 ^ 2098 * d.natAbs := by
  obtain ⟨k, hk, hkb⟩ := grid_bound hx
  have hpw : pw (-1074) = (((2 ^ 1074 : Nat) : Int) : Rat)⁻¹ := by
    rw [pw_neg, show (1074 : Int) = ((1074 : Nat) : Int) from rfl, pw_natCast]; rfl
  have hdq : (d : Rat) ≠ 0 := by
    have : d ≠ 0 := by omega
    exact_mod_cast this
  have h2q : (((2 ^ 1074 : Nat) : Int) : Rat) ≠ 0 := by
    have : ((2 ^ 1074 : Nat) : Int) ≠ 0 := by
      have := Nat.pow_pos (n := 1074) (by decide : 0 < 2); omega
    exact_mod_cast this
  have eq : n * ((2 ^ 1074 : Nat) : Int) = k * d := by
    have : (n : Rat) * (((2 ^ 1074 : Nat) : Int) : Rat) = (k : Rat) * (d : Rat) := by
      rw [hk, hpw] at hq
      have e1 : (n : Rat) = (k : Rat) * (((2 ^ 1074 : Nat) : Int) : Rat)⁻¹ * d := by
        rw [← hq]; grind
      rw [e1]; grind
    exact_mod_cast this
  -- `d ∣ n * 2^1074` and `gcd(n, d) = 1`, so `d ∣ 2^1074`
  have hdvd : d.natAbs ∣ 2 ^ 1074 := by
    have : d.natAbs ∣ n.natAbs * 2 ^ 1074 := by
      have h := congrArg Int.natAbs eq
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
      rw [h]; exact Nat.dvd_mul_left _ _
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hg) this
  have hdle : d.natAbs ≤ 2 ^ 1074 := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd
  refine ⟨by omega, ?_⟩
  have h := congrArg Int.natAbs eq
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
  -- |n| * 2^1074 = |k| * |d| ≤ 2^2098 * |d|, so |n| ≤ 2^2098 * |d|
  have : n.natAbs * 2 ^ 1074 ≤ 2 ^ 2098 * d.natAbs * 2 ^ 1074 := by
    rw [h]
    calc k.natAbs * d.natAbs ≤ 2 ^ 2098 * d.natAbs := Nat.mul_le_mul_right _ hkb
      _ ≤ 2 ^ 2098 * d.natAbs * 2 ^ 1074 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact Nat.le_of_mul_le_mul_right this (Nat.pow_pos (by decide))

end PyLean.Binary64

namespace PyLean.Datetime

open PyLean

/-! ### How large a rounded quotient can get

The day count of a result is formatted for Python's `OverflowError` message, which raises the
`ValueError` of the int/str digit limit past 4300 digits (`mkDeltaPy_big`). For a plain float
operand the quotient stays far below that: a finite double is `k / 2**1074` with
`|k| <= 2**2098`. -/

theorem ratio_facts (x : Binary64.F64) (n d : Int) (h : asRatio x = .ok (n, d)) :
    0 < d ∧ d ≤ 2 ^ 1074 ∧ n.natAbs ≤ 2 ^ 2098 * d.natAbs := by
  obtain ⟨hfin, hinf, hnan⟩ := Binary64.asIntegerRatioExact_proven x
  rcases Binary64.F64.classify x with hx | hx | hx
  · obtain ⟨n', d', hr, hd, hq, hg⟩ := hfin hx
    unfold asRatio at h
    rw [hr] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨b1, b2⟩ := Binary64.ratio_bound hx n' d' hd hq hg
    exact ⟨hd, b1, b2⟩
  · unfold asRatio at h; rw [hinf hx] at h; cases h
  · unfold asRatio at h; rw [hnan hx] at h; cases h

theorem daysFmt_mulFloat (a : Delta) (ha : a.Valid) (x : Binary64.F64) (n d : Int)
    (hr : asRatio x = .ok (n, d)) (q : Int) (hq : divideAndRound (a.toUs * n) d = .ok q) : DaysFmt q := by
  obtain ⟨-, -, hn⟩ := ratio_facts x n d hr
  obtain ⟨hb, hround⟩ := rounds_of_ok hq
  have hs := toUs_small a ha
  have hu : a.toUs.natAbs ≤ 2 ^ 100 := by omega
  have hA : (a.toUs * n).natAbs ≤ 2 ^ 2198 * d.natAbs := by
    rw [Int.natAbs_mul]
    calc a.toUs.natAbs * n.natAbs ≤ 2 ^ 100 * (2 ^ 2098 * d.natAbs) := Nat.mul_le_mul hu hn
      _ = 2 ^ 2198 * d.natAbs := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  exact daysFmt_of_round q (round_bound _ _ q _ hb hround hA)

theorem daysFmt_truedivFloat (a : Delta) (ha : a.Valid) (x : Binary64.F64) (n d : Int)
    (hr : asRatio x = .ok (n, d)) (q : Int) (hq : divideAndRound (d * a.toUs) n = .ok q) : DaysFmt q := by
  obtain ⟨hd0, hd1, -⟩ := ratio_facts x n d hr
  obtain ⟨hb, hround⟩ := rounds_of_ok hq
  have hs := toUs_small a ha
  have hu : a.toUs.natAbs ≤ 2 ^ 100 := by omega
  have hd : d.natAbs ≤ 2 ^ 1074 := by omega
  have hn : 1 ≤ n.natAbs := Int.natAbs_pos.2 hb
  have hA : (d * a.toUs).natAbs ≤ 2 ^ 2198 * n.natAbs := by
    rw [Int.natAbs_mul]
    calc d.natAbs * a.toUs.natAbs ≤ 2 ^ 1074 * 2 ^ 100 := Nat.mul_le_mul hd hu
      _ = 2 ^ 1174 := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 2198 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ 2 ^ 2198 * n.natAbs := Nat.le_mul_of_pos_right _ hn
  exact daysFmt_of_round q (round_bound _ _ q _ hb hround hA)

/-- `timedelta * x` and `timedelta / x` for every float `x`: the twins agree in value and
exception class; for a finite `x` with `x.as_integer_ratio() == (n, d)` (exact, `d > 0`),
`t * x` is the timedelta of `t._to_microseconds() * n / d` microseconds rounded half to even,
and `t / x` that of `t._to_microseconds() * d / n` (`ZeroDivisionError` for `x == 0`), each
`OverflowError` when outside the timedelta range; an infinity raises `OverflowError` and a
NaN `ValueError`, from `as_integer_ratio`. Precondition: `t` valid (the type invariant). -/
def TimedeltaFloatOps : Prop :=
  ∀ (a : Delta) (x : Binary64.F64), a.Valid →
    SameOutcome (a.mulFloatPy x) (a.mulFloatC x) ∧
    SameOutcome (a.truedivFloatPy x) (a.truedivFloatC x) ∧
    (x.isFinite = true → ∃ n d : Int, asRatio x = .ok (n, d) ∧ 0 < d ∧ (n : Rat) / d = x.toRat ∧
      (∀ t, a.mulFloatPy x = .ok t → t.Valid ∧ RoundsHalfEven (a.toUs * n) d t.toUs) ∧
      ((∃ t, a.mulFloatPy x = .ok t) ∨ (a.mulFloatPy x).raises "OverflowError") ∧
      (n ≠ 0 → (∀ t, a.truedivFloatPy x = .ok t → t.Valid ∧ RoundsHalfEven (d * a.toUs) n t.toUs) ∧
        ((∃ t, a.truedivFloatPy x = .ok t) ∨ (a.truedivFloatPy x).raises "OverflowError")) ∧
      (n = 0 → (a.truedivFloatPy x).raises "ZeroDivisionError")) ∧
    (x.isInf = true → (a.mulFloatPy x).raises "OverflowError" ∧ (a.truedivFloatPy x).raises "OverflowError") ∧
    (x.isNaN = true → (a.mulFloatPy x).raises "ValueError" ∧ (a.truedivFloatPy x).raises "ValueError")

theorem usToDeltaPy_spec (q : Int) :
    (∀ t, usToDeltaPy q = .ok t → t.Valid ∧ t.toUs = q) ∧
    (DaysFmt q → (∃ t, usToDeltaPy q = .ok t) ∨ (usToDeltaPy q).raises "OverflowError") := by
  rw [usToDeltaPy_eq]
  obtain ⟨h1, -, h3⟩ := mkDeltaPy_spec q
  refine ⟨h1, fun hq => ?_⟩
  rcases h3 with h | ⟨-, h⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hq h

theorem round_then_delta (p d : Int) (hd : d ≠ 0) (hD : ∀ q, divideAndRound p d = .ok q → DaysFmt q) :
    (∀ t, (do usToDeltaPy (← divideAndRound p d)) = .ok t → t.Valid ∧ RoundsHalfEven p d t.toUs) ∧
    ((∃ t, (do usToDeltaPy (← divideAndRound p d)) = .ok t) ∨
      (do usToDeltaPy (← divideAndRound p d) : Py Delta).raises "OverflowError") := by
  obtain ⟨q, hq, hr⟩ := (divideAndRound_proven p d).2.2 hd
  have hDq := hD q hq
  rw [hq]
  simp only [bind, Except.bind]
  obtain ⟨s1, s2⟩ := usToDeltaPy_spec q
  refine ⟨fun t ht => ?_, s2 hDq⟩
  have := s1 t ht
  rw [this.2]; exact ⟨this.1, hr⟩

theorem timedeltaFloatOps_proven : TimedeltaFloatOps := by
  intro a x ha
  obtain ⟨hfin, hinf, hnan⟩ := Binary64.asIntegerRatioExact_proven x
  refine ⟨?_, ?_, fun hx => ?_, fun hi => ?_, fun hn => ?_⟩
  · unfold Delta.mulFloatPy Delta.mulFloatC
    apply sameOutcome_bind_of
    intro ⟨n, d⟩ hr
    simp only
    rw [(divideAndRound_proven (a.toUs * n) d).1]
    apply sameOutcome_bind_of
    intro q hq; rw [usToDeltaPy_eq]
    rw [← (divideAndRound_proven (a.toUs * n) d).1] at hq
    exact sameOutcome_mk q (daysFmt_mulFloat a ha x n d hr q hq)
  · unfold Delta.truedivFloatPy Delta.truedivFloatC
    apply sameOutcome_bind_of
    intro ⟨n, d⟩ hr
    simp only
    rw [Int.mul_comm d a.toUs, (divideAndRound_proven (a.toUs * d) n).1]
    apply sameOutcome_bind_of
    intro q hq; rw [usToDeltaPy_eq]
    rw [← (divideAndRound_proven (a.toUs * d) n).1, Int.mul_comm a.toUs d] at hq
    exact sameOutcome_mk q (daysFmt_truedivFloat a ha x n d hr q hq)
  · obtain ⟨n, d, hr, hd, hq, -⟩ := hfin hx
    have hm := daysFmt_mulFloat a ha x n d hr
    have ht := daysFmt_truedivFloat a ha x n d hr
    refine ⟨n, d, hr, hd, hq, ?_, ?_, fun hn0 => ?_, fun hn0 => ?_⟩
    · unfold Delta.mulFloatPy asRatio; rw [hr]; exact (round_then_delta _ d (by omega) hm).1
    · unfold Delta.mulFloatPy asRatio; rw [hr]; exact (round_then_delta _ d (by omega) hm).2
    · unfold Delta.truedivFloatPy asRatio; rw [hr]; exact round_then_delta _ n hn0 ht
    · unfold Delta.truedivFloatPy asRatio; rw [hr, hn0]
      exact ⟨_, rfl, rfl⟩
  · have e := hinf hi
    unfold Delta.mulFloatPy Delta.truedivFloatPy
    unfold asRatio
    rw [e]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  · have e := hnan hn
    unfold Delta.mulFloatPy Delta.truedivFloatPy
    unfold asRatio
    rw [e]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### Float subclasses with their own `as_integer_ratio` -/

/-- `timedelta * x` and `timedelta / x` agree between the twins for every float operand,
including a float subclass whose `as_integer_ratio` is overridden. -/
def TimedeltaFloatRatioTwins : Prop :=
  ∀ (a : Delta) (x : FloatOperand), a.Valid →
    SameOutcome (a.mulFloatObjPy x) (a.mulFloatObjC x) ∧
    SameOutcome (a.truedivFloatObjPy x) (a.truedivFloatObjC x)

/-- `timedelta(1) * F(1.5)` where `F.as_integer_ratio` returns the list `[3, 2]`: Python's
`a, b = ...` unpacks it and gives `timedelta(days=1, seconds=43200)`; C's
`get_float_as_integer_ratio` raises `TypeError` for a non-tuple. -/
theorem timedeltaFloatRatioTwins_refuted : ¬TimedeltaFloatRatioTwins := by
  intro h
  have := (h ⟨1, 0, 0⟩ (.sub (.ok (.list [3, 2]))) (by unfold Delta.Valid MAX_DELTA_DAYS; decide)).1
  exact not_sameOutcome_ok_err _ _ ⟨1, 43200, 0⟩ (by rfl) (by rfl) this

/-- `timedelta * x` and `timedelta / x` for every float operand: a plain float is the
`float.as_integer_ratio` model of `TimedeltaFloatOps`; for a float subclass whose
`as_integer_ratio` returns a 2-tuple of ints `(n, d)` the result is `t_us * n / d` (and
`d * t_us / n`) rounded half to even and the twins agree, except when that rounded count of
microseconds has a day count of more than 4300 digits (the method can return any ints): then
Python raises the `ValueError` of the int/str digit limit while formatting the day count for its
`OverflowError` message (_pydatetime.py:760-761) and C raises `OverflowError`; a 2-list `[n, d]` gives that same
result in Python and `TypeError` in C (C wants a tuple, Python unpacks any iterable); a
tuple of another length is a `ValueError` in both, a list of another length a `ValueError`
in Python and a `TypeError` in C; a non-iterable is a `TypeError` in both; an exception of
the method propagates in both. Precondition: `t` valid. -/
def TimedeltaFloatRatio : Prop :=
  ∀ (a : Delta) (x : Binary64.F64) (n d : Int) (l : List Int) (e : PyExc), a.Valid →
    a.mulFloatObjPy (.exact x) = a.mulFloatPy x ∧ a.mulFloatObjC (.exact x) = a.mulFloatC x ∧
    a.truedivFloatObjPy (.exact x) = a.truedivFloatPy x ∧ a.truedivFloatObjC (.exact x) = a.truedivFloatC x ∧
    ((∀ q, divideAndRound (a.toUs * n) d = .ok q → DaysFmt q) →
      SameOutcome (a.mulFloatObjPy (.sub (.ok (.tuple [n, d])))) (a.mulFloatObjC (.sub (.ok (.tuple [n, d]))))) ∧
    (∀ q, divideAndRound (a.toUs * n) d = .ok q → ¬ DaysFmt q →
      a.mulFloatObjPy (.sub (.ok (.tuple [n, d]))) = .error (.valueError intStrLimitMsg) ∧
      (a.mulFloatObjC (.sub (.ok (.tuple [n, d])))).raises "OverflowError") ∧
    ((∀ q, divideAndRound (d * a.toUs) n = .ok q → DaysFmt q) →
      SameOutcome (a.truedivFloatObjPy (.sub (.ok (.tuple [n, d]))))
        (a.truedivFloatObjC (.sub (.ok (.tuple [n, d]))))) ∧
    (∀ q, divideAndRound (d * a.toUs) n = .ok q → ¬ DaysFmt q →
      a.truedivFloatObjPy (.sub (.ok (.tuple [n, d]))) = .error (.valueError intStrLimitMsg) ∧
      (a.truedivFloatObjC (.sub (.ok (.tuple [n, d])))).raises "OverflowError") ∧
    a.mulFloatObjPy (.sub (.ok (.tuple [n, d]))) = (do usToDeltaPy (← divideAndRound (a.toUs * n) d)) ∧
    a.truedivFloatObjPy (.sub (.ok (.tuple [n, d]))) = (do usToDeltaPy (← divideAndRound (d * a.toUs) n)) ∧
    a.mulFloatObjPy (.sub (.ok (.list [n, d]))) = a.mulFloatObjPy (.sub (.ok (.tuple [n, d]))) ∧
    a.truedivFloatObjPy (.sub (.ok (.list [n, d]))) = a.truedivFloatObjPy (.sub (.ok (.tuple [n, d]))) ∧
    (a.mulFloatObjC (.sub (.ok (.list l)))).raises "TypeError" ∧
    (a.truedivFloatObjC (.sub (.ok (.list l)))).raises "TypeError" ∧
    (l.length ≠ 2 →
      (a.mulFloatObjPy (.sub (.ok (.tuple l)))).raises "ValueError" ∧
      (a.mulFloatObjC (.sub (.ok (.tuple l)))).raises "ValueError" ∧
      (a.mulFloatObjPy (.sub (.ok (.list l)))).raises "ValueError" ∧
      (a.truedivFloatObjPy (.sub (.ok (.tuple l)))).raises "ValueError" ∧
      (a.truedivFloatObjC (.sub (.ok (.tuple l)))).raises "ValueError" ∧
      (a.truedivFloatObjPy (.sub (.ok (.list l)))).raises "ValueError") ∧
    (a.mulFloatObjPy (.sub (.ok .notIter))).raises "TypeError" ∧
    (a.mulFloatObjC (.sub (.ok .notIter))).raises "TypeError" ∧
    a.mulFloatObjPy (.sub (.error e)) = .error e ∧ a.mulFloatObjC (.sub (.error e)) = .error e ∧
    a.truedivFloatObjPy (.sub (.error e)) = .error e ∧ a.truedivFloatObjC (.sub (.error e)) = .error e

theorem unpack_ne_two (l : List Int) (h : l.length ≠ 2) :
    (unpackRatioPy (.tuple l)).raises "ValueError" ∧ (unpackRatioPy (.list l)).raises "ValueError" ∧
    (getFloatAsIntegerRatioC (.tuple l)).raises "ValueError" := by
  match l, h with
  | [], _ => exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  | [_], _ => exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  | [_, _], h => exact absurd rfl h
  | _ :: _ :: _ :: _, _ => exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem getRatioC_list (l : List Int) : (getFloatAsIntegerRatioC (.list l)).raises "TypeError" :=
  ⟨_, rfl, rfl⟩

theorem timedeltaFloatRatio_proven : TimedeltaFloatRatio := by
  intro a x n d l e ha
  have hm : ∀ r : Py (Int × Int), (do let (n, d) ← r; usToDeltaPy (← divideAndRound (a.toUs * n) d)) =
      (do let p ← r; usToDeltaPy (← divideAndRound (a.toUs * p.1) p.2)) := by
    intro r; cases r <;> rfl
  refine ⟨?_, ?_, ?_, ?_, fun hD => ?_, fun q hq hD => ?_, fun hD => ?_, fun q hq hD => ?_,
    rfl, rfl, rfl, rfl, ?_, ?_, fun hl => ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · unfold Delta.mulFloatObjPy Delta.mulFloatPy
    simp only [FloatOperand.ratioCall]
    cases h : asRatio x with
    | error e => simp [bind, Except.bind, Functor.map, Except.map]
    | ok p => obtain ⟨n, d⟩ := p; simp [bind, Except.bind, Functor.map, Except.map, unpackRatioPy, getFloatAsIntegerRatioC]
  · unfold Delta.mulFloatObjC Delta.mulFloatC
    simp only [FloatOperand.ratioCall]
    cases h : asRatio x with
    | error e => simp [bind, Except.bind, Functor.map, Except.map]
    | ok p => obtain ⟨n, d⟩ := p; simp [bind, Except.bind, Functor.map, Except.map, unpackRatioPy, getFloatAsIntegerRatioC]
  · unfold Delta.truedivFloatObjPy Delta.truedivFloatPy
    simp only [FloatOperand.ratioCall]
    cases h : asRatio x with
    | error e => simp [bind, Except.bind, Functor.map, Except.map]
    | ok p => obtain ⟨n, d⟩ := p; simp [bind, Except.bind, Functor.map, Except.map, unpackRatioPy, getFloatAsIntegerRatioC]
  · unfold Delta.truedivFloatObjC Delta.truedivFloatC
    simp only [FloatOperand.ratioCall]
    cases h : asRatio x with
    | error e => simp [bind, Except.bind, Functor.map, Except.map]
    | ok p => obtain ⟨n, d⟩ := p; simp [bind, Except.bind, Functor.map, Except.map, unpackRatioPy, getFloatAsIntegerRatioC]
  · show SameOutcome (do usToDeltaPy (← divideAndRound (a.toUs * n) d))
      (do usToDeltaC (← divideNearestC (a.toUs * n) d))
    rw [(divideAndRound_proven (a.toUs * n) d).1]
    apply sameOutcome_bind_of
    intro q hq; rw [usToDeltaPy_eq]
    rw [← (divideAndRound_proven (a.toUs * n) d).1] at hq
    exact sameOutcome_mk q (hD q hq)
  · show (do usToDeltaPy (← divideAndRound (a.toUs * n) d)) = _ ∧
      (do usToDeltaC (← divideNearestC (a.toUs * n) d)).raises "OverflowError"
    rw [← (divideAndRound_proven (a.toUs * n) d).1, hq]
    have := mkDeltaPy_big q hD
    rw [← usToDeltaPy_eq] at this
    exact this
  · show SameOutcome (do usToDeltaPy (← divideAndRound (d * a.toUs) n))
      (do usToDeltaC (← divideNearestC (a.toUs * d) n))
    rw [Int.mul_comm d a.toUs, (divideAndRound_proven (a.toUs * d) n).1]
    apply sameOutcome_bind_of
    intro q hq; rw [usToDeltaPy_eq]
    rw [← (divideAndRound_proven (a.toUs * d) n).1, Int.mul_comm a.toUs d] at hq
    exact sameOutcome_mk q (hD q hq)
  · show (do usToDeltaPy (← divideAndRound (d * a.toUs) n)) = _ ∧
      (do usToDeltaC (← divideNearestC (a.toUs * d) n)).raises "OverflowError"
    rw [Int.mul_comm a.toUs d, ← (divideAndRound_proven (d * a.toUs) n).1, hq]
    have := mkDeltaPy_big q hD
    rw [← usToDeltaPy_eq] at this
    exact this
  · obtain ⟨e1, he1, hc1⟩ := getRatioC_list l
    exact ⟨e1, by simp [Delta.mulFloatObjC, FloatOperand.ratioCall, he1, bind, Except.bind], hc1⟩
  · obtain ⟨e1, he1, hc1⟩ := getRatioC_list l
    exact ⟨e1, by simp [Delta.truedivFloatObjC, FloatOperand.ratioCall, he1, bind, Except.bind], hc1⟩
  · obtain ⟨⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩, ⟨e3, he3, hc3⟩⟩ := unpack_ne_two l hl
    exact ⟨⟨e1, by simp [Delta.mulFloatObjPy, FloatOperand.ratioCall, he1, bind, Except.bind], hc1⟩,
      ⟨e3, by simp [Delta.mulFloatObjC, FloatOperand.ratioCall, he3, bind, Except.bind], hc3⟩,
      ⟨e2, by simp [Delta.mulFloatObjPy, FloatOperand.ratioCall, he2, bind, Except.bind], hc2⟩,
      ⟨e1, by simp [Delta.truedivFloatObjPy, FloatOperand.ratioCall, he1, bind, Except.bind], hc1⟩,
      ⟨e3, by simp [Delta.truedivFloatObjC, FloatOperand.ratioCall, he3, bind, Except.bind], hc3⟩,
      ⟨e2, by simp [Delta.truedivFloatObjPy, FloatOperand.ratioCall, he2, bind, Except.bind], hc2⟩⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-- `timedelta / timedelta` is the correctly rounded quotient of the two microsecond counts
in both twins (`usec / other._to_microseconds()` in Python, `PyNumber_TrueDivide` in C, both
`long_true_divide`), for every nonzero divisor; the quotient is below `2**67` in magnitude,
so it never overflows. Open: needs the rounding theory of `long_true_divide`
(`longobj-true-divide-rounds`). -/
def TimedeltaTruedivDelta : Prop :=
  ∀ a b : Delta, a.Valid → b.Valid → b.toUs ≠ 0 →
    a.truedivDeltaPy b = a.truedivDeltaC b ∧
    a.truedivDeltaPy b =
      .ok (LongObj.Cplx.Dbl.roundQ (decide (a.toUs < 0) != decide (b.toUs < 0)) a.toUs.natAbs b.toUs.natAbs)

end PyLean.Datetime
