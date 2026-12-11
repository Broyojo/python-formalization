import PyLean.Decimal.IsInt
import PyLean.Decimal.FormatOutProps
import PyLean.Decimal.FormatSpecProps
import PyLean.Decimal.RoundSig

/-!
`Decimal.__format__` (Lib/_pydecimal.py:3825-3909) end to end: for every value (specials
included), every specifier string, both `capitals`, every rounding mode and every locale dict, the
exact output or exception.

The reference `formatRef` is written from the documented behaviour, step by step, using the
helpers whose own entries pin them: `_parse_format_specifier` (decimal-parse-format-spec-exact),
`_round` (decimal-round-sig-exact), `_rescale` (decimal-rounding-modes-correct), `_format_number`
(decimal-format-number-exact) and `_format_align` (decimal-format-align-exact). What is
`__format__`'s own is stated here: the default type (`g`, or `G` under `capitals`), `%` as the
value times 100, which rounding each type applies (`e`/`E`: `precision + 1` significant digits;
`f`/`F`/`%`: `precision` places; `g`/`G`: at most `precision` significant digits), a zero with a
positive exponent written at exponent 0 for the fixed types, the `z` flag after rounding, where
the decimal point goes (`dotPlace`) and the fixed-point digits around it, which `layoutSpec`
states arithmetically (the integer part is `co // 10**(k - dp)`, the fraction its `k - dp` low
digits) instead of by slicing the digit string as the source does.
-/

namespace PyLean.Decimal

open PyLean

/-! ## The digit layout -/

/-- The `n` lowest decimal digits of `x`, most significant first, as code points (zeros in front
when `x` has fewer than `n` digits). -/
def lowDigits (n x : Nat) : List Nat := (digitsRev n x).reverse.map Char.toNat

/-- `co`'s `k` digits with the decimal point `dp` places from their left: when `dp >= k` the
integer `co * 10**(dp - k)` (its digits, then `dp - k` zeros) and no fraction; otherwise the
integer part `co // 10**(k - dp)` (`'0'` when `dp <= 0`) and the fraction, the `k - dp` lowest
digits of `co` (zeros in front when `dp < 0`). -/
def layoutSpec (co : Nat) (dp : Int) : List Nat × List Nat :=
  let k := numDigits co
  if (k : Int) ≤ dp then (intDigits co ++ List.replicate (dp - k).toNat zeroCp, [])
  else (intDigits (co / 10 ^ (k - dp).toNat), lowDigits (k - dp).toNat co)

theorem intDigits_low (co : Nat) : intDigits co = lowDigits (numDigits co) co := by
  unfold intDigits lowDigits
  rw [← toDigits_reverse, List.reverse_reverse]

theorem intDigits_zero : intDigits 0 = [zeroCp] := by decide

theorem length_intDigits (co : Nat) : (intDigits co).length = numDigits co := by
  simp [intDigits, numDigits]

theorem lowDigits_length (n x : Nat) : (lowDigits n x).length = n := by
  simp [lowDigits, digitsRev_length]

/-- Splitting the low `a + b` digits: the high `b` of them, then the low `a`. -/
theorem lowDigits_add (a b x : Nat) : lowDigits (a + b) x = lowDigits b (x / 10 ^ a) ++ lowDigits a x := by
  unfold lowDigits
  rw [← digitsRev_append a b x]
  simp

theorem splitDigits_layout (co : Nat) (dp : Int) : splitDigits (intDigits co) dp = layoutSpec co dp := by
  have hk := numDigits_pos co
  have hlen := length_intDigits co
  have hlt := lt_pow_numDigits co
  generalize hK : numDigits co = K at hk hlen hlt
  unfold splitDigits layoutSpec
  rw [hK, hlen]
  by_cases hneg : dp < 0
  · rw [if_pos hneg, if_neg (by omega)]
    have e1 : (K - dp).toNat = K + (-dp).toNat := by omega
    rw [e1]
    have hq : co / 10 ^ (K + (-dp).toNat) = 0 := by
      apply Nat.div_eq_of_lt
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hq, intDigits_zero, lowDigits_add, Nat.div_eq_of_lt hlt, ← hK, ← intDigits_low]
    congr 1
    simp [lowDigits, digitsRev_zero, zeroCp, cp]
  rw [if_neg hneg]
  by_cases hbig : dp > K
  · rw [if_pos hbig, if_pos (by omega)]
  rw [if_neg hbig]
  by_cases heq : (K : Int) = dp
  · rw [if_pos (by omega)]
    have hj : dp.toNat = K := by omega
    rw [hj, List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    have hne : intDigits co ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    simp [hne, show (dp - (K : Int)).toNat = 0 by omega]
  rw [if_neg (by omega)]
  generalize hj : dp.toNat = j
  have hjK : j < K := by omega
  have e2 : (K - dp).toNat = K - j := by omega
  rw [e2]
  have hsplit : intDigits co = lowDigits j (co / 10 ^ (K - j)) ++ lowDigits (K - j) co := by
    rw [intDigits_low, hK, ← lowDigits_add, show K - j + j = K by omega]
  rw [hsplit, List.take_left' (lowDigits_length _ _), List.drop_left' (lowDigits_length _ _)]
  congr 1
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    have : co / 10 ^ (K - 0) = 0 := by rw [Nat.sub_zero]; exact Nat.div_eq_of_lt hlt
    rw [this, intDigits_zero]; simp [lowDigits, digitsRev]
  · have hco : co ≠ 0 := by
      intro h; subst h; simp [numDigits_zero] at hK
      all_goals omega
    have hlo := pow_numDigits_le hco
    rw [hK] at hlo
    have hq1 : 10 ^ (j - 1) ≤ co / 10 ^ (K - j) := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hlo
    have hq2 : co / 10 ^ (K - j) < 10 ^ j := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, show j + (K - j) = K by omega]
      exact hlt
    have hnd : numDigits (co / 10 ^ (K - j)) = j := numDigits_eq hq1 hq2 hpos
    have hne : lowDigits j (co / 10 ^ (K - j)) ≠ [] := by
      intro h; have := lowDigits_length j (co / 10 ^ (K - j)); rw [h] at this; simp at this; omega
    dsimp only
    rw [if_neg hne, intDigits_low, hnd]

/-! ## The presentation type -/

theorem parseSpec_type {s : List Nat} {lc : Lconv} {sp : FSpec} (h : parseSpec s lc = .ok sp) :
    sp.type = none ∨ sp.type = some 101 ∨ sp.type = some 69 ∨ sp.type = some 102 ∨
      sp.type = some 70 ∨ sp.type = some 103 ∨ sp.type = some 71 ∨ sp.type = some 37 := by
  unfold parseSpec at h
  cases hm : matchSpec s with
  | none => simp [hm] at h
  | some m =>
    have ht : ∀ c ∈ m.type, isTypeCp c = true := (matchSpec_sound s m hm).1.2.2.2.2.2.2.2.2
    simp only [hm] at h
    have key : (m.type = some (cp 'n') ∧ sp.type = some (cp 'g')) ∨
        (m.type ≠ some (cp 'n') ∧ sp.type = m.type) := by
      revert h
      simp only [bind, Except.bind, pure, Except.pure]
      repeat' split
      all_goals intro h
      all_goals (try cases h)
      all_goals simp_all
    rcases key with ⟨_, h2⟩ | ⟨hn, h2⟩
    · rw [h2]; right; right; right; right; right; left; rfl
    · rw [h2]
      cases hmt : m.type with
      | none => left; rfl
      | some t =>
        rw [hmt] at hn
        rcases type_cases (ht t (by simp [hmt])) with h | h | h | h | h | h | h | h <;> subst h <;>
          simp [cp] at hn ⊢

/-! ## The reference -/

/-- `str()` of a special value's magnitude: `Infinity`, or `NaN` / `sNaN` followed by the payload's
digits when the payload is not 0. -/
def specialBody : Dec → List Nat
  | .inf _ => "Infinity".toList.map Char.toNat
  | .nan _ sig p => ((if sig then "sNaN" else "NaN").toList ++ (if p = 0 then [] else Nat.toDigits 10 p)).map Char.toNat
  | .fin _ _ _ => []

/-- The rounding a precision asks for: `e`/`E` keep `p + 1` significant digits (`_round`), `f`, `F`
and `%` keep `p` places after the point (`_rescale` to exponent `-p`), and `g`/`G` keep at most `p`
significant digits (`_round` only when the coefficient is longer); no precision, no rounding. -/
def fmtRounded (ty : Nat) (precision : Option Nat) (rnd : Rounding) (x : Dec) : Py Dec :=
  match precision with
  | none => .ok x
  | some p =>
    if ty = cp 'e' ∨ ty = cp 'E' then roundSig x (p + 1) rnd
    else if ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%' then rescale x (-p) rnd
    else if numDigits (decCoeff x) > p then roundSig x p rnd
    else .ok x

/-- Where the decimal point goes, counted from the left of the coefficient's digits: one digit
before it for `e`/`E` (a zero with a precision `p` gets `p` zeros after the point, so `1 - p`); the
value's own place (`exp + digits`) for `f`/`F`/`%`; for `g`/`G` fixed point when the exponent is
`<= 0` and the adjusted exponent is `>= -6`, scientific (one digit) otherwise. -/
def dotPlace (ty : Nat) (precision : Option Nat) (r : Dec) : Int :=
  let ld := decExp r + numDigits (decCoeff r)
  if ty = cp 'e' ∨ ty = cp 'E' then (if isZero r = true ∧ precision.isSome = true then 1 - (precision.getD 0 : Int) else 1)
  else if ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%' then ld
  else if decExp r ≤ 0 ∧ ld > -6 then ld else 1

/-- `format(d, specifier)` as documented. -/
def formatRef (charMax : Int) (d : Dec) (specifier : List Nat) (caps : Bool) (rnd : Rounding)
    (lc : Lconv) : Py (List Nat) := do
  let spec ← parseSpec specifier lc
  match d with
  | .fin neg co e =>
    let ty := spec.type.getD (if caps then cp 'G' else cp 'g')
    let r ← fmtRounded ty spec.precision rnd (.fin neg co (if ty = cp '%' then e + 2 else e))
    let r := (if isZero r = true ∧ decExp r > 0 ∧ (ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%') then
      Dec.fin r.neg 0 0 else r)
    let dp := dotPlace ty spec.precision r
    formatNumber charMax (r.neg && !(isZero r && spec.noNeg0)) (layoutSpec (decCoeff r) dp).1
      (layoutSpec (decCoeff r) dp).2 (decExp r + numDigits (decCoeff r) - dp) { spec with type := some ty }
  | _ =>
    formatAlign (formatSign d.neg spec) (specialBody d ++ (if spec.type = some (cp '%') then [cp '%'] else [])) spec

/-! ## The theorem -/

theorem bind_congr' {α β : Type} {x y : Py α} {f g : α → Py β} (h : x = y)
    (hfg : ∀ v, y = .ok v → f v = g v) : x >>= f = y >>= g := by
  subst h
  cases hy : x with
  | error e => rfl
  | ok v => exact hfg v hy

/-- `pyFormatOut`'s steps after the rounding (:3872-3909), verbatim. -/
def modelTail (charMax : Int) (spec : FSpec) (ty : Nat) (rnd : Rounding) (self : Dec) : Py (List Nat) := do
    let precision := spec.precision
    let fF := ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%'
    let self ← if isZero self ∧ decExp self > 0 ∧ fF then rescale self 0 rnd else pure self
    let adjSign := if isZero self ∧ spec.noNeg0 ∧ self.neg then false else self.neg
    let ds := intDigits (decCoeff self)
    let leftdigits : Int := decExp self + ds.length
    let dotplace ← if ty = cp 'e' ∨ ty = cp 'E' then
        pure (if isZero self ∧ precision.isSome then 1 - (precision.getD 0 : Int) else 1)
      else if fF then pure leftdigits
      else if ty = cp 'g' ∨ ty = cp 'G' then
        pure (if decExp self ≤ 0 ∧ leftdigits > -6 then leftdigits else 1)
      else throw (.named "UnboundLocalError" "~")
    let (intpart, fracpart) := splitDigits ds dotplace
    formatNumber charMax adjSign intpart fracpart (leftdigits - dotplace) spec

/-- `format(d, specifier)` in `_pydecimal`, for every value (finite, infinite, NaN with any
payload), every specifier string, both `capitals`, every rounding mode, every locale dict and
every `CHAR_MAX`, is exactly `formatRef`: the specifier's error if `_parse_format_specifier`
refuses it; for a special, the sign (`_format_sign`) and `Infinity`/`NaN<payload>`/`sNaN<payload>`
(plus `%` for type `%`) aligned, type and precision ignored; for a finite value, the type
defaulting to `g` (`G` under `capitals`), `%` scaling by 100, the rounding of `fmtRounded` (its
`_round`/`_rescale` exceptions propagating), a zero with a positive exponent put at exponent 0
for `f`/`F`/`%`, the `z` flag clearing the sign of a zero after rounding, the point placed by
`dotPlace` and the digits laid out by `layoutSpec` around it, with the exponent
`exp + digits - dotplace`, handed to `_format_number` with the type set. -/
def FormatExact : Prop :=
  ∀ (charMax : Int) (d : Dec) (specifier : List Nat) (caps : Bool) (rnd : Rounding) (lc : Lconv),
    pyFormatOut charMax d specifier caps rnd lc = formatRef charMax d specifier caps rnd lc

theorem formatExact_proven : FormatExact := by
  intro charMax d specifier caps rnd lc
  unfold pyFormatOut formatRef
  refine bind_congr' rfl ?_
  intro spec hs
  have hty := parseSpec_type hs
  cases d with
  | inf n => simp [toSci, copyAbs, Dec.withSign, specialBody, Dec.neg]; split <;> simp
  | nan n s p => simp [toSci, copyAbs, Dec.withSign, specialBody, Dec.neg]; split <;> simp
  | fin neg co e =>
    generalize hT : spec.type.getD (if caps then cp 'G' else cp 'g') = ty
    have hty' : ty = 101 ∨ ty = 69 ∨ ty = 102 ∨ ty = 70 ∨ ty = 103 ∨ ty = 71 ∨ ty = 37 := by
      rcases hty with h|h|h|h|h|h|h|h <;> rw [h] at hT <;> cases caps <;> simp [cp] at hT <;> omega
    simp only
    change (match spec.precision with
      | none => pure (if ty = cp '%' then Dec.fin neg co (e + 2) else Dec.fin neg co e) >>=
          modelTail charMax { spec with type := some ty } ty rnd
      | some p =>
        if ty = cp 'e' ∨ ty = cp 'E' then
          roundSig (if ty = cp '%' then Dec.fin neg co (e + 2) else Dec.fin neg co e) (p + 1) rnd >>=
            modelTail charMax { spec with type := some ty } ty rnd
        else if ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%' then
          rescale (if ty = cp '%' then Dec.fin neg co (e + 2) else Dec.fin neg co e) (-p) rnd >>=
            modelTail charMax { spec with type := some ty } ty rnd
        else if (ty = cp 'g' ∨ ty = cp 'G') ∧ numDigits co > p then
          roundSig (if ty = cp '%' then Dec.fin neg co (e + 2) else Dec.fin neg co e) p rnd >>=
            modelTail charMax { spec with type := some ty } ty rnd
        else pure (if ty = cp '%' then Dec.fin neg co (e + 2) else Dec.fin neg co e) >>=
            modelTail charMax { spec with type := some ty } ty rnd) = _
    have hX : (if ty = cp '%' then Dec.fin neg co (e + 2) else Dec.fin neg co e) =
        Dec.fin neg co (if ty = cp '%' then e + 2 else e) := by split <;> rfl
    rw [hX]
    generalize hE : (if ty = cp '%' then e + 2 else e) = e'
    have hA : ∀ (x : Dec), decCoeff x = co →
        (match spec.precision with
        | none => pure x >>= modelTail charMax { spec with type := some ty } ty rnd
        | some p =>
          if ty = cp 'e' ∨ ty = cp 'E' then roundSig x (p + 1) rnd >>= modelTail charMax { spec with type := some ty } ty rnd
          else if ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%' then rescale x (-p) rnd >>= modelTail charMax { spec with type := some ty } ty rnd
          else if (ty = cp 'g' ∨ ty = cp 'G') ∧ numDigits co > p then roundSig x p rnd >>= modelTail charMax { spec with type := some ty } ty rnd
          else pure x >>= modelTail charMax { spec with type := some ty } ty rnd) =
        fmtRounded ty spec.precision rnd x >>= modelTail charMax { spec with type := some ty } ty rnd := by
      intro x hx
      cases spec.precision with
      | none => rfl
      | some p =>
        simp only [fmtRounded, hx]
        have hg : ty = cp 'e' ∨ ty = cp 'E' ∨ ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%' ∨ ty = cp 'g' ∨ ty = cp 'G' := by
          simp only [cp]; rcases hty' with h|h|h|h|h|h|h <;> subst h <;> decide
        by_cases h1 : ty = cp 'e' ∨ ty = cp 'E'
        · simp only [h1, if_true]
        by_cases h2 : ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%'
        · simp only [h1, h2, if_true, if_false]
        have h3 : ty = cp 'g' ∨ ty = cp 'G' := by omega
        simp only [h1, h2, h3, true_and, if_false]
        split <;> rfl
    rw [hA _ rfl]
    refine bind_congr' rfl ?_
    intro r _
    unfold modelTail
    have hsign : ∀ s : Dec, (if isZero s = true ∧ spec.noNeg0 = true ∧ s.neg = true then false else s.neg) =
        (s.neg && !(isZero s && spec.noNeg0)) := by
      intro s; cases isZero s <;> cases spec.noNeg0 <;> cases s.neg <;> rfl
    by_cases hz : isZero r = true ∧ decExp r > 0 ∧ (ty = cp 'f' ∨ ty = cp 'F' ∨ ty = cp '%')
    · have hr0 : ∃ n x, r = .fin n 0 x := by
        cases r with
        | fin n c x => cases c with
          | zero => exact ⟨n, x, rfl⟩
          | succ c => simp [isZero] at hz
        | _ => simp [isZero] at hz
      obtain ⟨n, x, rfl⟩ := hr0
      simp only [hz, if_true, and_self]
      clear hA hX hE hty hs hT
      have hres : rescale (Dec.fin n 0 x) 0 rnd = .ok (.fin n 0 0) := by simp [rescale]
      rw [hres]
      simp only [hsign]
      rcases hty' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [cp, dotPlace, splitDigits_layout, length_intDigits, hsign, pure, Except.pure, bind, Except.bind, Dec.neg, decCoeff, decExp] at hz ⊢
    · simp only [hz, if_false]
      clear hA hX hE hty hs hT
      simp only [hsign]
      rcases hty' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [cp, dotPlace, splitDigits_layout, length_intDigits, hsign, pure, Except.pure, bind, Except.bind] at hz ⊢

end PyLean.Decimal
