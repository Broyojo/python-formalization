import PyLean.Binary64.DtoaSig
import PyLean.Binary64.EFormatProof

/-!
The whole string `'%.{p}e' % x` for every finite `x` and every `p` that
`PyOS_double_to_string` accepts, with no flags (the call `float.__format__` and `%` make for
`'e'` without `'+'`, `' '`, `'#'` or `'z'`).

`PyOS_double_to_string` (pystrtod.c:1237-1308) passes `precision + 1` to `format_float_short`
in mode 2 (:1261-1264, the call at :1302-1307). `_Py_dg_dtoa` in mode 2 returns `n = p + 1`
correctly rounded significant digits or fewer (`dtoaMode2Correct_proven`, DtoaSig.lean).
`format_float_short` (pystrtod.c:984-1234) takes the `'e'` case (:1095-1098: `use_exp`,
`vdigits_end = precision`), so `exp = decpt - 1` and `decpt = 1` (:1125-1128), writes the
sign (:1167-1170), the first digit, `'.'`, the other digits and zeros up to `precision`
(:1174-1211), drops a trailing `'.'` (:1214-1215, only when `p = 0`) and appends
`e%+.02d` (:1218-1222).
-/

namespace PyLean.Binary64
open F64 DF DSig

namespace Efs

/-- The decimal digits of `N`, least significant first, `w` of them. -/
def revDigits : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, N => (48 + N % 10) :: revDigits w (N / 10)

/-- The `w`-digit decimal of `N`, zero-padded on the left (`N < 10 ** w`). -/
def natDigits (w N : Nat) : List Nat := (revDigits w N).reverse

theorem revDigits_revVal : ∀ s : List Nat, AllDig s → revDigits s.length (revVal s) = s
  | [], _ => rfl
  | d :: s, h => by
    have hd := h d (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have ih := revDigits_revVal s (fun c hc => h c (by simp [hc]))
    simp only [List.length_cons, revDigits, revVal]
    have e1 : (10 * revVal s + (d - 48)) % 10 = d - 48 := by omega
    have e2 : (10 * revVal s + (d - 48)) / 10 = revVal s := by omega
    rw [e1, e2, ih]
    congr 1; omega

theorem revDigits_zeros (V w : Nat) : ∀ z : Nat, revDigits (z + w) (V * 10 ^ z) =
    List.replicate z 48 ++ revDigits w V
  | 0 => by simp
  | z + 1 => by
    rw [show z + 1 + w = (z + w) + 1 by omega]
    simp only [revDigits, List.replicate_succ, List.cons_append]
    have e1 : V * 10 ^ (z + 1) % 10 = 0 := by rw [Nat.pow_succ, ← Nat.mul_assoc]; simp
    have e2 : V * 10 ^ (z + 1) / 10 = V * 10 ^ z := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; simp
    rw [e1, e2, revDigits_zeros V w z]

/-- `D` followed by `z` zeros, as a number. -/
theorem natDigits_pad (D : List Nat) (hD : AllDig D) (z : Nat) :
    natDigits (D.length + z) (revVal D.reverse * 10 ^ z) = D ++ List.replicate z 48 := by
  unfold natDigits
  have hR : AllDig D.reverse := fun c hc => hD c (List.mem_reverse.1 hc)
  rw [Nat.add_comm, ← List.length_reverse, revDigits_zeros, List.length_reverse,
    ← List.length_reverse (as := D), revDigits_revVal _ hR]
  simp

theorem digitChar_toNat : ∀ d : Nat, d < 10 → (Nat.digitChar d).toNat = 48 + d := by decide

theorem toDigits_val : ∀ n : Nat, AllDig ((Nat.toDigits 10 n).map Char.toNat) ∧
    revVal ((Nat.toDigits 10 n).map Char.toNat).reverse = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_if (by decide)]
    split
    · rename_i h
      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
        digitChar_toNat n h]
      refine ⟨fun c hc => ?_, ?_⟩
      · simp only [List.mem_singleton] at hc; subst hc; simp [isDigit]; omega
      · simp [revVal]
    · rename_i h
      obtain ⟨a1, a2⟩ := ih (n / 10) (by omega)
      have hm := digitChar_toNat (n % 10) (Nat.mod_lt _ (by decide))
      simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, hm]
      refine ⟨fun c hc => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | hc
        · exact a1 c hc
        · subst hc; simp [isDigit]; omega
      · simp only [revVal, a2]; omega

theorem revVal_append_zero : ∀ s : List Nat, revVal (s ++ [48]) = revVal s
  | [] => rfl
  | d :: s => by simp only [List.cons_append, revVal, revVal_append_zero s]

/-- `fmtExp X`, the model of `sprintf("%+.02d", X)` (pystrtod.c:1218-1222): the sign of `X`,
then at least two ASCII digits that read `|X|`. -/
theorem fmtExp_spec (X : Int) : ∃ ds : List Nat, fmtExp X = (if X < 0 then 45 else 43) :: ds ∧
    2 ≤ ds.length ∧ AllDig ds ∧ revVal ds.reverse = X.natAbs := by
  unfold fmtExp
  have e : (toString X.natAbs).toList = Nat.toDigits 10 X.natAbs := by
    rw [Nat.toString_eq_repr, Nat.toList_repr]
  simp only [e]
  obtain ⟨a1, a2⟩ := toDigits_val X.natAbs
  have hne : (Nat.toDigits 10 X.natAbs).map Char.toNat ≠ [] := by simpa using Nat.toDigits_ne_nil
  generalize (Nat.toDigits 10 X.natAbs).map Char.toNat = D at a1 a2 hne
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · split
    · simp only [List.length_cons]
      cases D with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    · omega
  · split
    · intro c hc; simp only [List.mem_cons] at hc
      rcases hc with hc | hc
      · subst hc; decide
      · exact a1 c hc
    · exact a1
  · split
    · rw [List.reverse_cons, revVal_append_zero, a2]
    · exact a2

end Efs

open Efs

/-- The mantissa of `'%.{p}e'`: the `p + 1` digits of `N`, with `'.'` after the first unless
`p = 0`. -/
def eBody (p N : Nat) : List Nat :=
  match natDigits (p + 1) N with
  | [] => []
  | d :: rest => d :: (if p = 0 then [] else 46 :: rest)

/-- `'%.{p}e' % x` for every finite `x` and every `p` that `PyOS_double_to_string` accepts
(`p <= INT_MAX - 1024`; larger `p` is `ValueError`, `pystrtod-precision-guard`), with no
flags: the call returns the string `sign ++ mantissa ++ 'e' ++ exponent`, where `sign` is
`'-'` exactly when the sign bit of `x` is set (so `-0.0` gives `'-0.000e+00'`), the mantissa
is the `p + 1` digits of an integer `N`, the first one, then `'.'` and the other `p` unless
`p = 0` (`eBody`), and the exponent is `fmtExp X`, the model of `sprintf("%+.02d", X)`:
`'+'` or `'-'` by the sign of `X`, then at least two ASCII digits that read `|X|`. For `x = 0`, `N = 0` and `X = 0`. Otherwise `N` has exactly
`p + 1` digits (`10 ** p <= N < 10 ** (p + 1)`), and `N * 10 ** (X - p)` is
`M * 10 ** (E - p)` with `E` the decimal exponent of `|x|` and `M` the integer nearest
`|x| * 10 ** (p - E)`, ties to even: the mantissa is `|x|` correctly rounded to `p + 1`
significant digits, and `X` is `E`, or `E + 1` when the rounding carries into a new digit. -/
def EFormatString : Prop :=
  ∀ (x : F64) (p : Nat), x.isFinite = true → (p : Int) ≤ precisionMax →
    ∃ (N : Nat) (X : Int),
      (PyOS_double_to_string x 101 p {}).map (fun r => (render r.1, r.2)) =
        some ((if x.sign then [45] else []) ++ eBody p N ++ 101 :: fmtExp X, .finite) ∧
      N < 10 ^ (p + 1) ∧
      (∃ ds : List Nat, fmtExp X = (if X < 0 then 45 else 43) :: ds ∧ 2 ≤ ds.length ∧
        AllDig ds ∧ revVal ds.reverse = X.natAbs) ∧
      (x.isZero = true → N = 0 ∧ X = 0) ∧
      (x.isZero = false → 10 ^ p ≤ N ∧ ∃ E M : Int,
        (10 : Rat) ^ E ≤ Rat.abs x.toRat ∧ Rat.abs x.toRat < (10 : Rat) ^ (E + 1) ∧
        IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ((p : Int) - E)) M ∧
        (N : Rat) * (10 : Rat) ^ (X - p) = (M : Rat) * (10 : Rat) ^ (E - p))

namespace Efs

theorem go_zeros_succ (n : Nat) (rest : List Piece) :
    format_float_short.dropDot.go (.zeros (n + 1) :: rest) = .zeros (n + 1) :: rest := by
  simp [format_float_short.dropDot.go]

theorem go_chars (c : List Nat) (hc : c ≠ []) (h46 : c.getLast? ≠ some 46) (rest : List Piece) :
    format_float_short.dropDot.go (.chars c :: rest) = .chars c :: rest := by
  cases c with
  | nil => exact absurd rfl hc
  | cons a cs =>
    simp only [format_float_short.dropDot.go]
    rw [if_neg (by simpa using h46)]

theorem render_append (a b : List Piece) : render (a ++ b) = render a ++ render b := by
  simp [render]

/-- `format_float_short` for `'e'`, no flags, lower case, `precision = p + 1`, when
`_Py_dg_dtoa` returns between 1 and `p + 1` ASCII digits. -/
theorem ffs_e (x : F64) (p : Nat) (out : DtoaOut) (h : _Py_dg_dtoa x 2 ((p : Int) + 1) = some out)
    (hd : ∀ c ∈ out.digits, isDigit c = true) (hl1 : 1 ≤ out.digits.length)
    (hl : out.digits.length ≤ p + 1) :
    (format_float_short x 101 2 ((p : Int) + 1) {} false).map (fun r => (render r.1, r.2)) =
      some ((if out.sign then [45] else []) ++ out.digits.headD 0 ::
        (if p = 0 then [] else 46 :: (out.digits.tail ++ List.replicate (p + 1 - out.digits.length) 48)) ++
        101 :: fmtExp (out.decpt - 1), .finite) := by
  replace h : _Py_dg_dtoa x ((2 : Nat) : Int) ((p : Int) + 1) = some out := h
  unfold format_float_short
  rw [h]
  simp only
  generalize hD : out.digits = D at hd hl hl1
  cases D with
  | nil => simp at hl1
  | cons a r =>
    have ha := hd a (by simp)
    have hr : ∀ ch ∈ r, isDigit ch = true := fun ch hc => hd ch (by simp [hc])
    simp only [List.length_cons] at hl hl1
    have hv : (if (1 : Int) < (p : Int) + 1 then (p : Int) + 1 else 1) = (p : Int) + 1 := by
      split <;> omega
    simp only [ha, List.length_cons, List.headD_cons, List.tail_cons, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.map_some, Bool.false_and,
      show ¬ ((1 : Int) ≤ 0) by omega, show (0 : Int) < 1 by omega, decide_true, Bool.true_and,
      hv, show Int.toNat 1 = 1 from rfl, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, show ((0 : Int) - 0).toNat = 0 from rfl, Bool.not_false, Bool.true_and,
      bne_iff_ne, ne_eq, Int.reduceSub, Int.toNat_zero, Option.some.injEq]
    have hq1 : decide (1 ≤ ((r.length + 1 : Nat) : Int)) = true := by simp; omega
    have hq2 : ¬ (((r.length + 1 : Nat) : Int) < 1) := by omega
    have hz : ((p : Int) + 1 - ((r.length + 1 : Nat) : Int)).toNat = p + 1 - (r.length + 1) := by omega
    rw [if_pos hq1, if_neg hq2, hz]
    unfold format_float_short.dropDot
    by_cases hp : p = 0
    · subst hp
      have hr0 : r = [] := by cases r <;> simp_all
      subst hr0
      cases out.sign <;> simp [format_float_short.dropDot.go, render, Piece.render]
    · rw [if_neg hp]
      rcases Nat.eq_zero_or_pos (p + 1 - (r.length + 1)) with hz0 | hz0
      · -- no padding: `r` is not empty and ends in a digit
        have hrne : r ≠ [] := by intro h; subst h; simp at hz0; omega
        have hlast : r.getLast? ≠ some 46 := by
          rw [List.getLast?_eq_getLast hrne]
          intro h
          have := hr _ (List.getLast_mem hrne)
          simp only [Option.some.injEq] at h
          rw [h] at this; exact absurd this (by decide)
        rw [hz0]
        cases out.sign <;>
          simp [List.reverse_append, format_float_short.dropDot.go, go_chars r hrne hlast,
            render, Piece.render]
      · obtain ⟨m, hm⟩ : ∃ m, p + 1 - (r.length + 1) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hz0).symm⟩
        rw [hm]
        cases out.sign <;>
          simp [List.reverse_append, go_zeros_succ, render, Piece.render, List.replicate_succ]

end Efs

open Efs D2 Dk in
theorem eFormatString_proven : EFormatString := by
  intro x p hx hp
  have hw : wrap32 ((p : Int) + 1) = (p : Int) + 1 := by
    simp only [precisionMax] at hp
    simp only [wrap32]
    omega
  simp only [PyOS_double_to_string, hw]
  simp only [show (101 == 69) = false by decide, show (101 == 101) = true by decide,
    Bool.false_eq_true, ↓reduceIte]
  have hmax : max ((p : Int) + 1) 1 = (p : Int) + 1 := by omega
  by_cases hz : x.isZero = true
  · -- `_Py_dg_dtoa` returns `"0"` with `decpt = 1` (dtoa.c:2268-2271)
    obtain ⟨us, uf, uv⟩ := abs_facts hx
    have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
      rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
    have h0 : _Py_dg_dtoa x 2 ((p : Int) + 1) = some { digits := [48], decpt := 1, sign := x.sign } := by
      rw [dtoa_eqV2]
      unfold dtoaV
      simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by rw [abs_isZero]; exact hz)]
    refine ⟨0, 0, ?_, (Nat.pos_of_ne_zero (by simp)), fmtExp_spec 0, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hz] at h⟩
    rw [ffs_e x p _ h0 (by simp [isDigit]) (by simp) (by simp)]
    have hN : natDigits (p + 1) 0 = 48 :: List.replicate p 48 := by
      have := natDigits_pad [48] (by simp [AllDig, isDigit]) p
      simp only [List.length_singleton, List.reverse_singleton, revVal, Nat.mul_zero, Nat.sub_self,
        Nat.add_zero, Nat.zero_mul] at this
      rw [Nat.add_comm, this]; simp
    simp [eBody, hN, List.replicate_succ]
  · have hz' : x.isZero = false := by simpa using hz
    obtain ⟨out, E, M, h, hs, hd, hl1, hl, e1, e2, hM, hv, hv1, hv2, -⟩ := dtoaMode2Correct_proven x ((p : Int) + 1) hx hz'
    rw [hmax] at hl hM hv
    rw [ffs_e x p out h hd hl1 (by omega), hs]
    -- `N` is the digits followed by zeros
    have hD : AllDig out.digits := hd
    generalize hL : out.digits.length = L at hl1 hl
    obtain ⟨z, hz⟩ : ∃ z, p + 1 = L + z := ⟨p + 1 - L, by omega⟩
    have hdv : digitsValue out = ((revVal out.digits.reverse : Nat) : Rat) * (10 : Rat) ^ (out.decpt - L) := by
      have := digitsValue_eq (out.digits.reverse, out.decpt - 1) out.sign
      simp only [List.reverse_reverse, show out.decpt - 1 + 1 = out.decpt by omega] at this
      rw [this]; unfold outVal; simp only [List.length_reverse, hL]
      rw [show out.decpt - 1 + 1 - (L : Int) = out.decpt - L by omega]
    refine ⟨revVal out.digits.reverse * 10 ^ z, out.decpt - 1, ?_, ?_, fmtExp_spec _, fun h => by simp [hz'] at h, fun _ => ?_⟩
    · have hN := natDigits_pad out.digits hD z
      rw [hL, ← hz] at hN
      cases hO : out.digits with
      | nil => rw [hO] at hL; simp at hL; omega
      | cons a r =>
        rw [hO] at hN
        simp only [eBody, hN, List.cons_append, List.headD_cons, List.tail_cons,
          show p + 1 - L = z by omega]
    -- the value: `N * 10 ** (decpt - 1 - p)` is the digits' value
    · have hNv : ((revVal out.digits.reverse * 10 ^ z : Nat) : Rat) * (10 : Rat) ^ (out.decpt - 1 - p) =
          digitsValue out := by
        rw [hdv]; push_cast
        rw [show ((10 : Rat) ^ z) = (10 : Rat) ^ (z : Int) from (Rat.zpow_natCast 10 z).symm,
          Rat.mul_assoc, ← t10_add]
        rw [show (z : Int) + (out.decpt - 1 - p) = out.decpt - L by omega]
      have : ((revVal out.digits.reverse * 10 ^ z : Nat) : Rat) < ((10 ^ (p + 1) : Nat) : Rat) := by
        rw [← Dk.z10_nat]
        have hp' := t10_pos (out.decpt - 1 - p)
        rw [← hNv] at hv2
        have := Rat.mul_lt_mul_of_pos_right hv2 (t10_pos (-(out.decpt - 1 - p)))
        rw [Rat.mul_assoc, ← t10_add, ← t10_add, show out.decpt - 1 - p + -(out.decpt - 1 - p) = 0 by omega,
          show out.decpt + -(out.decpt - 1 - p) = ((p + 1 : Nat) : Int) by omega,
          show (10 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one] at this
        exact this
      exact_mod_cast this
    · have hNv : ((revVal out.digits.reverse * 10 ^ z : Nat) : Rat) * (10 : Rat) ^ (out.decpt - 1 - p) =
          digitsValue out := by
        rw [hdv]; push_cast
        rw [show ((10 : Rat) ^ z) = (10 : Rat) ^ (z : Int) from (Rat.zpow_natCast 10 z).symm,
          Rat.mul_assoc, ← t10_add]
        rw [show (z : Int) + (out.decpt - 1 - p) = out.decpt - L by omega]
      refine ⟨?_, E, M, e1, e2, by rw [show (p : Int) + 1 - 1 - E = (p : Int) - E by omega] at hM; exact hM, ?_⟩
      · have : ((10 ^ p : Nat) : Rat) ≤ ((revVal out.digits.reverse * 10 ^ z : Nat) : Rat) := by
          rw [← Dk.z10_nat]
          rw [← hNv] at hv1
          have := Rat.mul_le_mul_of_nonneg_right hv1 (Rat.le_of_lt (t10_pos (-(out.decpt - 1 - p))))
          rw [Rat.mul_assoc, ← t10_add, ← t10_add, show out.decpt - 1 - p + -(out.decpt - 1 - p) = 0 by omega,
            show out.decpt - 1 + -(out.decpt - 1 - p) = ((p : Nat) : Int) by omega,
            show (10 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one] at this
          exact this
        exact_mod_cast this
      · rw [hNv, hv, show E + 1 - ((p : Int) + 1) = E - p by omega]

end PyLean.Binary64
