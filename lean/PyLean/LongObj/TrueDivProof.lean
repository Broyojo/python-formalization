import PyLean.LongObj.FloatConvProof
import PyLean.MathInt.FltLemmas
import PyLean.Binary64.Pack2Props

/-!
`long_true_divide` (Objects/longobject.c:4607-4861, CPython 3.15.2) on `Binary64.F64`: for every
pair of ints it raises `ZeroDivisionError('division by zero')` for a zero divisor, returns the
zero of the quotient's sign for a zero dividend, raises `OverflowError('integer division result
too large for a float')` exactly when the quotient rounds past `DBL_MAX`, and otherwise returns
`F64.ofRat (a / b)`, the correctly rounded (nearest, ties to even, gradual underflow) double.
-/

namespace PyLean.LongObj.FloatConv

open PyLean PyLean.MathInt PyLean.Binary64 PyLean.LongObj

/-! ## The low-digit rounding, longobject.c:4831-4836 -/

theorem and_mod16 (x m : Nat) (hm : m < 16) : x &&& m = (x % 16) &&& m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · simp [hi]
  · have h2 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have : m.testBit i = false := Nat.testBit_lt_two_pow (by omega)
    simp [this]

theorem or_bit (d : Nat) (inex : Bool) :
    d ||| (if inex then 1 else 0) = d + (if inex = true ∧ d % 2 = 0 then 1 else 0) := by
  cases inex
  · simp
  · simp only [↓reduceIte, true_and]
    rw [or_one_eq']
    split <;> omega

theorem roundLow_two (L : Nat) :
    roundLow L 2 = (L / 4 + if 2 ≤ L % 4 ∧ (L / 4 % 2 = 1 ∨ L % 2 = 1) then 1 else 0) * 4 := by
  have hd := Nat.div_add_mod L 16
  have ht := Nat.mod_lt L (show 16 > 0 by decide)
  simp only [roundLow, Nat.reduceShiftLeft, Nat.reduceSub, Nat.reduceMul]
  rw [and_mod16 L 2 (by decide), and_mod16 L 5 (by decide)]
  generalize L % 16 = t at *
  generalize L / 16 = h at *
  subst hd
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> (repeat' split) <;> omega

theorem roundLow_three (L : Nat) :
    roundLow L 3 = (L / 8 + if 4 ≤ L % 8 ∧ (L / 8 % 2 = 1 ∨ L % 4 ≠ 0) then 1 else 0) * 8 := by
  have hd := Nat.div_add_mod L 16
  have ht := Nat.mod_lt L (show 16 > 0 by decide)
  simp only [roundLow, Nat.reduceShiftLeft, Nat.reduceSub, Nat.reduceMul]
  rw [and_mod16 L 4 (by decide), and_mod16 L 11 (by decide)]
  generalize L % 16 = t at *
  generalize L / 16 = h at *
  subst hd
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> (repeat' split) <;> omega

/-- `low = x[0] | inexact; if ((low & mask) && (low & (3*mask-1))) low += mask;
x[0] = low & ~(2*mask-1)` rounds the low digit `d` at bit `k`, half to even, with the inexact
flag as a sticky bit below it. -/
theorem roundLow_spec (d : Nat) (inex : Bool) (k : Nat) (hk : k = 2 ∨ k = 3) :
    roundLow (d ||| (if inex then 1 else 0)) k =
      (d / 2 ^ k + (if 2 ^ (k - 1) ≤ d % 2 ^ k ∧
        ((d / 2 ^ k) % 2 = 1 ∨ d % 2 ^ (k - 1) ≠ 0 ∨ inex = true) then 1 else 0)) * 2 ^ k := by
  rw [or_bit]
  rcases hk with rfl | rfl
  · rw [roundLow_two]
    cases inex <;> simp <;> (repeat' split) <;> omega
  · rw [roundLow_three]
    cases inex <;> simp <;> (repeat' split) <;> omega

/-! ## The shift and the division, longobject.c:4762-4822 -/

/-- `v_rshift` of the digits from `sd` on by `sb`, with the bits below gathered as at :4794-4799. -/
theorem rshift_parts {ds : List Nat} (hd : IsDigits ds) {sd sb : Nat} (hsb : sb < 30)
    (hsdL : sd < ds.length) :
    IsDigits (vRshiftGo sb (ds.drop sd)).1 ∧
    val (vRshiftGo sb (ds.drop sd)).1 = val ds / 2 ^ (30 * sd + sb) ∧
    (((vRshiftGo sb (ds.drop sd)).2 ≠ 0 ∨ stickyOf (ds.take sd) 0 ≠ 0) ↔
      val ds % 2 ^ (30 * sd + sb) ≠ 0) := by
  have hdrop := isDigits_drop hd sd
  obtain ⟨hzd, _, hrem, hv⟩ := vRshiftGo_spec hsb (ds.drop sd) hdrop
  have htl : (ds.take sd).length = sd := by simp; omega
  have hT := val_lt (isDigits_take hd sd)
  rw [htl] at hT
  have hsplit := val_take_add_drop ds sd
  rw [htl] at hsplit
  have hst := stickyOf_zero_iff (ds.take sd)
  generalize vRshiftGo sb (ds.drop sd) = p at *
  obtain ⟨z, rem⟩ := p
  simp only at hv hrem hzd ⊢
  refine ⟨hzd, ?_⟩
  generalize hT' : val (ds.take sd) = T at *
  generalize hV : val ds = V at *
  generalize hZ : val z = Z at *
  generalize hS : 30 * sd + sb = s
  have hP : 2 ^ s = 2 ^ (30 * sd) * 2 ^ sb := by rw [← hS, Nat.pow_add]
  have hVe : V = 2 ^ s * Z + (T + 2 ^ (30 * sd) * rem) := by
    rw [hsplit, ← hv, hP]; grind
  have hlow : T + 2 ^ (30 * sd) * rem < 2 ^ s := by
    rw [hP]
    have : 2 ^ (30 * sd) * rem ≤ 2 ^ (30 * sd) * (2 ^ sb - 1) := Nat.mul_le_mul_left _ (by omega)
    have h1 : 2 ^ (30 * sd) * (2 ^ sb - 1) + 2 ^ (30 * sd) = 2 ^ (30 * sd) * 2 ^ sb := by
      have := Nat.two_pow_pos sb
      rw [Nat.mul_sub, Nat.mul_one]
      have : 2 ^ (30 * sd) ≤ 2 ^ (30 * sd) * 2 ^ sb := Nat.le_mul_of_pos_right _ this
      omega
    omega
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos _
  have hdiv : V / 2 ^ s = Z := by
    rw [hVe, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlow]; simp
  have hmod : V % 2 ^ s = T + 2 ^ (30 * sd) * rem := by
    rw [hVe, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
  refine ⟨hdiv.symm, ?_⟩
  rw [hmod]
  simp only [ne_eq, hst]
  have := Nat.two_pow_pos (30 * sd)
  constructor
  · rintro (h | h) <;> intro h0
    · have : 2 ^ (30 * sd) * rem = 0 := by omega
      exact h ((Nat.mul_eq_zero.1 this).resolve_left (by omega))
    · omega
  · intro h
    by_cases hr : rem = 0
    · right; subst hr; simpa using h
    · left; exact hr

theorem maxLong_big : 2 ^ 58 ≤ maxLongDigits := by decide

/-- Step 2's shift, longobject.c:4762-4802: `x` holds `a * 2 ** -shift` for `shift <= 0`, and
`a >> shift` with `inexact` saying whether a bit shifted out was set for `shift > 0`. -/
theorem tdShift_spec {A : Nat} {s : Int} (hs1 : -1131 ≤ s) (hsA : s < (bitLength A : Int))
    (hsz : digitCount A + 40 ≤ maxLongDigits) :
    tdShift (digitsOf A) s =
      .ok (digitsOf (A * 2 ^ (-s).toNat / 2 ^ s.toNat), decide (A % 2 ^ s.toNat ≠ 0)) := by
  have hd := digitsOf_digits A
  have hvA := val_digitsOf A
  have hlen := length_digitsOf A
  unfold tdShift
  by_cases hs : s ≤ 0
  · simp only [hs, ↓reduceIte]
    have hsd : (-s).toNat / 30 ≤ 37 := by omega
    have h1 : ¬ (((digitsOf A).length : Int) ≥ ssizeMax - 1 - (((-s).toNat / 30 : Nat) : Int)) := by
      rw [hlen]; have := maxLong_big; unfold ssizeMax; unfold maxLongDigits at hsz; omega
    simp only [h1, ↓reduceIte]
    rw [longAlloc_ok (by rw [hlen]; omega)]
    have e0 : s.toNat = 0 := by omega
    simp only [e0, Nat.pow_zero, Nat.div_one, Nat.mod_one, ne_eq, not_true_eq_false, decide_false]
    have hfl := frexpLeft_val hd (sd := (-s).toNat / 30) (Nat.mod_lt ((-s).toNat) (by decide : 30 > 0))
    rw [Nat.div_add_mod] at hfl
    obtain ⟨hr, _, hc, _⟩ := vLshiftGo_spec (Nat.mod_lt ((-s).toNat) (by decide : 30 > 0))
      (digitsOf A) 0 hd (Nat.two_pow_pos _)
    simp only [frexpLeft] at hfl
    generalize vLshiftGo ((-s).toNat % 30) (digitsOf A) 0 = p at *
    obtain ⟨r, rem⟩ := p
    simp only at hfl hr hc ⊢
    have hdl : IsDigits (List.replicate ((-s).toNat / 30) 0 ++ r ++ [rem]) := by
      refine isDigits_append.2 ⟨isDigits_append.2 ⟨isDigits_replicate_zero _, hr⟩, ?_⟩
      refine isDigits_cons.2 ⟨?_, isDigits_nil⟩
      have : 2 ^ ((-s).toNat % 30) ≤ 2 ^ 30 :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
      omega
    rw [digitsOf_normalize hdl, hfl.2, hvA]
  · simp only [hs, ↓reduceIte]
    rw [longAlloc_ok (by rw [hlen]; omega)]
    have hpos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with h | h
      · subst h; simp [bitLength] at hsA; omega
      · exact h
    have hbl : bitLength A ≤ 30 * digitCount A := by unfold digitCount; omega
    have hsdL : s.toNat / 30 < (digitsOf A).length := by rw [hlen]; omega
    obtain ⟨hzd, hzv, hst⟩ := rshift_parts hd (sd := s.toNat / 30)
      (Nat.mod_lt (s.toNat) (by decide : 30 > 0)) hsdL
    rw [Nat.div_add_mod, hvA] at hzv hst
    have e0 : (-s).toNat = 0 := by omega
    simp only [e0, Nat.pow_zero, Nat.mul_one]
    generalize vRshiftGo (s.toNat % 30) (List.drop (s.toNat / 30) (digitsOf A)) = p at *
    obtain ⟨z, rem⟩ := p
    simp only at hzd hzv hst ⊢
    rw [digitsOf_normalize hzd, hzv]
    congr 2
    exact decide_eq_decide.2 hst

/-- `x //= b` with the inexact flag, longobject.c:4806-4822. -/
theorem xDivB_spec {xs : List Nat} (hx : IsDigits xs) (hn : Normal xs) {B : Nat} (hB : 0 < B)
    (hle : B ≤ val xs) (hsz : xs.length + 1 ≤ maxLongDigits) (inex : Bool) :
    xDivB xs (digitsOf B) inex =
      .ok (digitsOf (val xs / B), inex || decide (val xs % B ≠ 0)) := by
  have hbd := digitsOf_digits B
  have hbv := val_digitsOf B
  have hbn := normal_digitsOf B
  have hbl := length_digitsOf B
  unfold xDivB
  by_cases h1 : (digitsOf B).length = 1
  · simp only [h1, ↓reduceIte]
    obtain ⟨b0, hb0⟩ : ∃ b0, digitsOf B = [b0] := by
      match hm : digitsOf B, h1 with
      | [b0], _ => exact ⟨b0, rfl⟩
    have hgb : (digitsOf B).getD 0 0 = B := by
      rw [hb0]; rw [hb0] at hbv; simp at hbv; simpa using hbv
    rw [hgb]
    have hB30 : B < 2 ^ 30 := by
      have := val_lt hbd; rw [h1, hbv] at this; simpa using this
    obtain ⟨qd, _, hr, hv⟩ := inplaceDivrem1_spec hB hB30 xs hx
    generalize inplaceDivrem1 B xs = p at *
    obtain ⟨q, rem⟩ := p
    simp only at qd hr hv ⊢
    have hq : val xs / B = val q := by
      rw [hv, Nat.mul_add_div hB, Nat.div_eq_of_lt hr]; simp
    have hrm : val xs % B = rem := by
      rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [digitsOf_normalize qd, hq, hrm]
    cases inex <;> by_cases h : rem = 0 <;> simp [h]
  · simp only [h1, ↓reduceIte]
    have h2 : 2 ≤ (digitsOf B).length := by
      have : (digitsOf B).length ≠ 0 := by
        rw [hbl]; have := (digitCount_spec B).2 hB; omega
      omega
    have hxs : xs = digitsOf (val xs) := (digitsOf_unique hx hn).symm
    have hle' : (digitsOf B).length ≤ xs.length := by
      rw [hbl, hxs, length_digitsOf]; exact digitCount_mono hle
    rw [xDivrem_spec hx hbd hbn h2 hle' hsz, hbv]
    try simp only
    have : (digitsOf (val xs % B)).isEmpty = decide (val xs % B = 0) := by
      by_cases h : val xs % B = 0
      · simp [h]
      · have h' : digitsOf (val xs % B) ≠ [] := fun h' => h (digitsOf_eq_nil.1 h')
        simp [h, List.isEmpty_iff, h']
    rw [this]
    cases inex <;> simp

/-! ## What `roundPos` does with `x = floor(a / b / 2 ** shift)` -/

/-- `roundPos binary64` once the rounding direction `up` is known. -/
def rpos (up : Bool) (B : Nat) (e : Int) : Option (Nat × Int) :=
  let q' := if up then B + 1 else B
  let r : Nat × Int := if q' = 2 ^ 53 then (2 ^ 52, e + 1) else (q', e)
  if (1023 : Int) < r.2 + 52 then none else some r

theorem roundExp64 {n d : Nat} (hn : 0 < n) (hd : 0 < d) {e1 : Int}
    (h1 : pw e1 ≤ (n : Rat) / d) (h2 : (n : Rat) / d < pw (e1 + 1)) :
    roundExp binary64 n d = max (e1 - 52) (-1074) := by
  obtain ⟨a, b⟩ := floorLog2Q_spec hn hd
  have := floorLog2_unique a b h1 h2
  unfold roundExp
  rw [this]
  rfl

theorem pw_nat' (k : Nat) : pw (k : Int) = ((2 ^ k : Nat) : Rat) := pw_natCast k

/-- The decision of `roundPos` at the scale `2 ** (shift + k)`, from `x` (the floor at
`2 ** shift`), the rest `ρ` in `[0, 1)`, and `k = 2` or `3` extra bits. -/
theorem up_iff {X : Nat} {ρ T : Rat} (k : Nat) (hk : k = 2 ∨ k = 3) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hT : T * ((2 ^ k : Nat) : Rat) = (X : Rat) + ρ) :
    ((X / 2 ^ k : Nat) : Rat) ≤ T ∧ T < ((X / 2 ^ k : Nat) : Rat) + 1 ∧
    ((1 / 2 < T - ((X / 2 ^ k : Nat) : Rat) ∨
      (T - ((X / 2 ^ k : Nat) : Rat) = 1 / 2 ∧ (X / 2 ^ k) % 2 = 1)) ↔
      (2 ^ (k - 1) ≤ X % 2 ^ k ∧ ((X / 2 ^ k) % 2 = 1 ∨ X % 2 ^ (k - 1) ≠ 0 ∨ ρ ≠ 0))) := by
  have hX := Nat.div_add_mod X (2 ^ k)
  have hl := Nat.mod_lt X (Nat.two_pow_pos k)
  generalize X / 2 ^ k = B at *
  generalize hL : X % 2 ^ k = l at *
  have hXr : (X : Rat) = ((2 ^ k : Nat) : Rat) * (B : Rat) + (l : Rat) := by
    rw [← hX]; push_cast; rfl
  rw [hXr, Rat.mul_comm] at hT
  rcases hk with rfl | rfl
  · have hc : ((2 ^ 2 : Nat) : Rat) = 4 := by decide
    rw [hc] at hT
    have hm : X % 2 ^ (2 - 1) = l % 2 := by
      rw [← hL]; simp only [show 2 - 1 = 1 from rfl]; omega
    rw [hm]
    have hl4 : l < 4 := hl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;>
      (refine ⟨by grind, by grind, ?_⟩) <;>
      constructor <;> intro h <;> (try rcases h with h | ⟨h, _⟩) <;>
      first | grind | (exfalso; have e1 : T = (B : Rat) + 1 / 2 := by grind
                       rw [e1] at hT; push_cast at hT; grind)
  · have hc : ((2 ^ 3 : Nat) : Rat) = 8 := by decide
    rw [hc] at hT
    have hm : X % 2 ^ (3 - 1) = l % 4 := by
      rw [← hL]; simp only [show 3 - 1 = 2 from rfl]; omega
    rw [hm]
    have hl8 : l < 8 := hl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨by grind, by grind, ?_⟩) <;>
      constructor <;> intro h <;> (try rcases h with h | ⟨h, _⟩) <;>
      first | grind | (exfalso; have e1 : T = (B : Rat) + 1 / 2 := by grind
                       rw [e1] at hT; push_cast at hT; grind)

/-- `roundPos binary64` of a positive `v = n / d` from the floor `X` of `v / 2 ** s` and the
rest `R / D`, when the scale `roundExp` picks is `2 ** (s + k)`. -/
theorem round_core {v : Rat} {n d : Nat} (hn : 0 < n) (hd : 0 < d) (hnd : (n : Rat) / d = v)
    {s : Int} {X R D : Nat} (hD : 0 < D) (hRD : R < D)
    (hv : (X : Rat) + (R : Rat) / (D : Nat) = v / pw s)
    {xBits k : Nat} (hx1 : 2 ^ (xBits - 1) ≤ X) (hx2 : X < 2 ^ xBits) (hxb : 1 ≤ xBits)
    (hk : k = 2 ∨ k = 3) (hexp : s + k = max (s + xBits - 1 - 52) (-1074)) :
    roundExp binary64 n d = s + k ∧
    roundPos binary64 n d = rpos (decide (2 ^ (k - 1) ≤ X % 2 ^ k ∧
      ((X / 2 ^ k) % 2 = 1 ∨ X % 2 ^ (k - 1) ≠ 0 ∨ R ≠ 0))) (X / 2 ^ k) (s + k) := by
  obtain ⟨_, _, h0, h1, _⟩ := (⟨hD, hRD, frac_facts hD hRD⟩ : 0 < D ∧ R < D ∧ _)
  generalize hρ : (R : Rat) / (D : Nat) = ρ at *
  have hρ0 : ρ = 0 ↔ R = 0 := by
    rw [← hρ]
    have hDr : (0 : Rat) < ((D : Nat) : Rat) := natCast_pos' hD
    constructor
    · intro h
      have : (R : Rat) = 0 := by
        have := Rat.div_mul_cancel (a := (R : Rat)) (Rat.ne_of_gt hDr); rw [h, Rat.zero_mul] at this
        exact this.symm
      exact_mod_cast this
    · intro h; subst h
      rw [Rat.div_def, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
  have hps := pw_pos s
  have hvv : v = ((X : Rat) + ρ) * pw s := by rw [hv, Rat.div_mul_cancel (Rat.ne_of_gt hps)]
  -- the floor of log2 v
  have hl1 : pw (s + xBits - 1) ≤ v := by
    have e : pw (s + xBits - 1) = ((2 ^ (xBits - 1) : Nat) : Rat) * pw s := by
      rw [← pw_nat', ← pw_add]; congr 1; omega
    rw [e, hvv]
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt hps)
    have : ((2 ^ (xBits - 1) : Nat) : Rat) ≤ (X : Rat) := Rat.natCast_le_natCast.2 hx1
    grind
  have hl2 : v < pw (s + xBits - 1 + 1) := by
    have e : pw (s + xBits - 1 + 1) = ((2 ^ xBits : Nat) : Rat) * pw s := by
      rw [← pw_nat', ← pw_add]; congr 1; omega
    rw [e, hvv]
    apply Rat.mul_lt_mul_of_pos_right _ hps
    have : ((X + 1 : Nat) : Rat) ≤ ((2 ^ xBits : Nat) : Rat) := Rat.natCast_le_natCast.2 hx2
    rw [cast_succ] at this
    grind
  rw [← hnd] at hl1 hl2
  have hre : roundExp binary64 n d = s + k := by
    rw [roundExp64 hn hd hl1 hl2, hexp]
  refine ⟨hre, ?_⟩
  -- the scaled value
  have hpk : pw ((k : Nat) : Int) = ((2 ^ k : Nat) : Rat) := pw_nat' k
  have hT : v / pw (s + k) * ((2 ^ k : Nat) : Rat) = (X : Rat) + ρ := by
    rw [← hpk, pw_add, hv]
    have hpk0 : pw (k : Int) ≠ 0 := pw_ne _
    have hc := Rat.inv_mul_cancel (pw (k : Int)) hpk0
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    grind
  obtain ⟨hb1, hb2, hiff⟩ := up_iff k hk h0 h1 hT
  rw [← hnd] at hb1 hb2 hiff
  rw [← hre] at hb1 hb2
  rw [roundPos_by_floor binary64 hd hb1 hb2]
  simp only [rpos, hre]
  have hρ' : (ρ ≠ 0) ↔ (R ≠ 0) := not_congr hρ0
  rw [hρ'] at hiff
  by_cases hup : 2 ^ (k - 1) ≤ X % 2 ^ k ∧ ((X / 2 ^ k) % 2 = 1 ∨ X % 2 ^ (k - 1) ≠ 0 ∨ R ≠ 0)
  · simp only [hiff.2 hup, ↓reduceIte, hup, decide_true]; rfl
  · have : ¬ (1 / 2 < (n : Rat) / d / pw (s + k) - ((X / 2 ^ k : Nat) : Rat) ∨
        ((n : Rat) / d / pw (s + k) - ((X / 2 ^ k : Nat) : Rat) = 1 / 2 ∧
          X / 2 ^ k % 2 = 1)) := fun h => hup (hiff.1 h)
    simp only [this, ↓reduceIte, hup, decide_false]; rfl

/-! ## Exact `double` steps -/

theorem ldexp_val_int {x : F64} {q : Rat} (hx : HasVal x q) (hq : q ≠ 0) {n : Int}
    (hn1 : -2200 ≤ n) (hn2 : n ≤ 2200) : F64.ldexp x n = F64.ofRat (q * pw n) := by
  obtain ⟨hf, rfl⟩ := hx
  have hz : x.isZero = false := by
    cases h : x.isZero
    · rfl
    · exact absurd (F64.toRat_of_isZero h) hq
  have h1 : ¬ (2200 < n) := by omega
  have h2 : ¬ (n < -2200) := by omega
  simp only [F64.ldexp, hf, hz, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, h1, h2,
    dyadic_eq]
  rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]

theorem ldexp_zero (n : Int) : F64.ldexp (F64.zero false) n = F64.zero false := by
  unfold F64.ldexp
  simp [F64.zero_isFinite, F64.zero_isZero]

theorem ofRat_some {m : Nat} {e : Int} (h0 : 0 < m) (h1 : m < 2 ^ 53) (h2 : -1074 ≤ e)
    (h3 : 2 ^ 52 ≤ m ∨ e = -1074) (h4 : e ≤ 971) :
    F64.ofRat ((m : Rat) * pw e) = F64.ofBits (binary64.encode false (some (m, e))) := by
  have hd := F64.encode_decode false h1 h2 h3 h4
  have hz : (F64.ofBits (binary64.encode false (some (m, e)))).isZero = false := by
    cases h : (F64.ofBits (binary64.encode false (some (m, e)))).isZero
    · rfl
    · have := F64.mant_eq_zero_of_zero h; rw [hd.mant] at this; omega
  have := F64.ofRat_toRat hd.finite hz
  rw [F64.toRat_decoded hd] at this
  simpa using this

theorem pow_lt_mul {B b k : Nat} (h : B < 2 ^ b) : B * 2 ^ k < 2 ^ (b + k) := by
  rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k)

theorem pow_le_mul {A a k : Nat} (h : 2 ^ a ≤ A) : 2 ^ (a + k) ≤ A * 2 ^ k := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h

theorem pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

/-! ## Steps 2 to 5 -/

/-- `trueDivSlowF` from the `shift` that :4758 chooses, for `a, b > 0` whose bit lengths differ
by `DBL_MIN_EXP - DBL_MANT_DIG - 1 <= diff <= DBL_MAX_EXP`: `OverflowError` exactly when `a / b`
rounds past `DBL_MAX`, otherwise the correctly rounded quotient with the sign applied. -/
theorem slow_spec {A B : Nat} (hA : 0 < A) (hB : 0 < B) (negate : Bool)
    (hsz : digitCount A + 40 ≤ maxLongDigits)
    (hd1 : -1075 ≤ (bitLength A : Int) - bitLength B) (hd2 : (bitLength A : Int) - bitLength B ≤ 1024) :
    trueDivSlowF (digitsOf A) (digitsOf B) negate
        (max ((bitLength A : Int) - bitLength B) (-1021) - 53 - 2) =
      if overflowLimit ≤ (A : Rat) / B then .error divOverflow
      else .ok (if negate then F64.neg (F64.ofRat ((A : Rat) / B)) else F64.ofRat ((A : Rat) / B)) := by
  obtain ⟨haL, haU⟩ := bitLength_bounds A hA
  obtain ⟨hbL, hbU⟩ := bitLength_bounds B hB
  have haB1 := ((bitLength_facts A).2.1 hA).2
  have hbB1 := ((bitLength_facts B).2.1 hB).2
  have hts := tdShift_spec (A := A) (s := max ((bitLength A : Int) - bitLength B) (-1021) - 53 - 2)
    (by omega) (by omega) hsz
  generalize bitLength A = aB at *
  generalize bitLength B = bB at *
  generalize hsdef : max ((aB : Int) - bB) (-1021) - 53 - 2 = s at *
  unfold trueDivSlowF
  rw [hts]
  simp only
  generalize hn0 : (-s).toNat = n0 at *
  generalize hn1 : s.toNat = n1 at *
  -- `x = floor(a * 2 ** -shift / b)` and the inexact flag
  have hDp : 0 < B * 2 ^ n1 := Nat.mul_pos hB (Nat.two_pow_pos _)
  have hXY : A * 2 ^ n0 / 2 ^ n1 / B = A * 2 ^ n0 / (B * 2 ^ n1) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ n1)]
  have hinex : (decide (A % 2 ^ n1 ≠ 0) || decide (A * 2 ^ n0 / 2 ^ n1 % B ≠ 0)) =
      decide (A * 2 ^ n0 % (B * 2 ^ n1) ≠ 0) := by
    by_cases hs0 : s ≤ 0
    · have : n1 = 0 := by omega
      subst this; simp [Nat.mod_one]
    · have : n0 = 0 := by omega
      subst this
      rw [Nat.pow_zero, Nat.mul_one, Nat.mul_comm B, Nat.mod_mul]
      have := Nat.two_pow_pos n1
      by_cases h1 : A % 2 ^ n1 = 0 <;> by_cases h2 : A / 2 ^ n1 % B = 0 <;> simp [h1, h2] <;>
        first | omega | (intro h; have := Nat.mul_eq_zero.1 (show 2 ^ n1 * (A / 2 ^ n1 % B) = 0 by omega); omega)
  generalize hN : A * 2 ^ n0 = N at *
  generalize hD : B * 2 ^ n1 = D at *
  generalize hX : N / D = X at *
  -- the regime facts
  have hfacts : 1 ≤ X ∧ X < 2 ^ 56 ∧
      ((s = (aB : Int) - bB - 55 ∧ 2 ^ 54 ≤ X) ∨ (s = -1076 ∧ (aB : Int) - bB < -1021 ∧ X < 2 ^ 55)) := by
    have hNa : 2 ^ (aB - 1 + n0) ≤ N := by rw [← hN]; exact pow_le_mul haL
    have hNb : N < 2 ^ (aB + n0) := by rw [← hN]; exact pow_lt_mul haU
    have hDa : 2 ^ (bB - 1 + n1) ≤ D := by rw [← hD]; exact pow_le_mul hbL
    have hDb : D < 2 ^ (bB + n1) := by rw [← hD]; exact pow_lt_mul hbU
    have hXlo : ∀ L : Nat, 2 ^ L * D ≤ N → 2 ^ L ≤ X := fun L h => by
      rw [← hX]; exact (Nat.le_div_iff_mul_le hDp).2 h
    have hXhi : ∀ H : Nat, N < 2 ^ H * D → X < 2 ^ H := fun H h => by
      rw [← hX]; exact (Nat.div_lt_iff_lt_mul hDp).2 h
    by_cases hnorm : (aB : Int) - bB ≥ -1021
    · have hsv : s = (aB : Int) - bB - 55 := by omega
      have h54 : 2 ^ 54 ≤ X := hXlo 54 (by
        have : 2 ^ 54 * D ≤ 2 ^ 54 * 2 ^ (bB + n1) := Nat.mul_le_mul_left _ (Nat.le_of_lt hDb)
        rw [← Nat.pow_add] at this
        have := pow_mono (show 54 + (bB + n1) ≤ aB - 1 + n0 by omega)
        omega)
      have h56 : X < 2 ^ 56 := hXhi 56 (by
        have : 2 ^ 56 * 2 ^ (bB - 1 + n1) ≤ 2 ^ 56 * D := Nat.mul_le_mul_left _ hDa
        rw [← Nat.pow_add] at this
        have := pow_mono (show aB + n0 ≤ 56 + (bB - 1 + n1) by omega)
        omega)
      exact ⟨by omega, h56, Or.inl ⟨hsv, h54⟩⟩
    · have hsv : s = -1076 := by omega
      have h1 : 2 ^ 0 ≤ X := hXlo 0 (by
        have := pow_mono (show bB + n1 ≤ aB - 1 + n0 by omega)
        omega)
      have h55 : X < 2 ^ 55 := hXhi 55 (by
        have : 2 ^ 55 * 2 ^ (bB - 1 + n1) ≤ 2 ^ 55 * D := Nat.mul_le_mul_left _ hDa
        rw [← Nat.pow_add] at this
        have := pow_mono (show aB + n0 ≤ 55 + (bB - 1 + n1) by omega)
        omega)
      exact ⟨by simpa using h1, by omega, Or.inr ⟨hsv, by omega, h55⟩⟩
  obtain ⟨hX1, hX56, hreg⟩ := hfacts
  -- `x //= b`
  have hBY : B ≤ N / 2 ^ n1 := by
    have := (Nat.le_div_iff_mul_le hB).1 (show 1 ≤ N / 2 ^ n1 / B by rw [hXY]; exact hX1)
    omega
  have hsize : (digitsOf (N / 2 ^ n1)).length + 1 ≤ maxLongDigits := by
    rw [length_digitsOf]
    have h1 : N / 2 ^ n1 ≤ N := Nat.div_le_self _ _
    have h2 := (digitCount_spec A).1
    have h3 : N < 2 ^ (30 * digitCount A + n0) := by rw [← hN]; exact pow_lt_mul h2
    have h4 := pow_mono (show 30 * digitCount A + n0 ≤ 30 * (digitCount A + 36) by omega)
    have := digitCount_le_of_lt (show N / 2 ^ n1 < 2 ^ (30 * (digitCount A + 36)) by omega)
    omega
  rw [xDivB_spec (digitsOf_digits _) (normal_digitsOf _) hB (by rw [val_digitsOf]; exact hBY) hsize,
    val_digitsOf, hXY, hinex]
  simp only
  have hnb : numBits ⟨false, digitsOf X⟩ = bitLength X := by
    rw [← Long.ofInt_natCast, numBits_spec]; rfl
  rw [hnb]
  obtain ⟨hxL, hxU⟩ := bitLength_bounds X hX1
  have hxb1 := ((bitLength_facts X).2.1 hX1).2
  generalize hxbdef : bitLength X = xBits at *
  generalize hkdef : (max (xBits : Int) (-1021 - s) - 53).toNat = k
  have hk : (k = 2 ∨ k = 3) ∧ s + k = max (s + xBits - 1 - 52) (-1074) ∧
      ((s + k = s + xBits - 53 ∧ 2 ^ 52 ≤ X / 2 ^ k ∧ X / 2 ^ k < 2 ^ 53) ∨
        (s + k = -1074 ∧ s + xBits ≤ -1021 ∧ k = 2 ∧ X < 2 ^ 55)) := by
    rcases hreg with ⟨hsv, h54⟩ | ⟨hsv, hd, h55⟩
    · have hx1 : 54 < xBits := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
      have hx2 : xBits - 1 < 56 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
      rcases (by omega : xBits = 55 ∨ xBits = 56) with rfl | rfl
      · have : k = 2 := by omega
        subst this; refine ⟨Or.inl rfl, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
      · have : k = 3 := by omega
        subst this; refine ⟨Or.inr rfl, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
    · have hx2 : xBits - 1 < 55 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
      have : k = 2 := by omega
      subst this; exact ⟨Or.inl rfl, by omega, Or.inr ⟨by omega, by omega, rfl, h55⟩⟩
  obtain ⟨hk2, hexp, hreg2⟩ := hk
  -- the low digit and its rounding
  obtain ⟨d, t, hdt⟩ : ∃ d t, digitsOf X = d :: t := by
    cases h : digitsOf X with
    | nil => exact absurd (digitsOf_eq_nil.1 h) (by omega)
    | cons d t => exact ⟨d, t, rfl⟩
  have hXd : X = d + 2 ^ 30 * val t := by rw [← val_digitsOf X, hdt, val_cons]
  have hd30 : d < 2 ^ 30 := (isDigits_cons.1 (hdt ▸ digitsOf_digits X)).1
  rw [hdt]
  simp only
  rw [roundLow_spec d (decide (N % D ≠ 0)) k hk2]
  have hV : (d / 2 ^ k + (if 2 ^ (k - 1) ≤ d % 2 ^ k ∧ (d / 2 ^ k % 2 = 1 ∨ d % 2 ^ (k - 1) ≠ 0 ∨
        decide (N % D ≠ 0) = true) then 1 else 0)) * 2 ^ k + 2 ^ 30 * val t =
      (X / 2 ^ k + (if 2 ^ (k - 1) ≤ X % 2 ^ k ∧ (X / 2 ^ k % 2 = 1 ∨ X % 2 ^ (k - 1) ≠ 0 ∨
        N % D ≠ 0) then 1 else 0)) * 2 ^ k := by
    simp only [decide_eq_true_eq]
    rcases hk2 with rfl | rfl <;> (repeat' split) <;> omega
  generalize hR0 : (d / 2 ^ k + (if 2 ^ (k - 1) ≤ d % 2 ^ k ∧ (d / 2 ^ k % 2 = 1 ∨
      d % 2 ^ (k - 1) ≠ 0 ∨ decide (N % D ≠ 0) = true) then 1 else 0)) * 2 ^ k = r0 at hV
  generalize hq' : X / 2 ^ k + (if 2 ^ (k - 1) ≤ X % 2 ^ k ∧ (X / 2 ^ k % 2 = 1 ∨
      X % 2 ^ (k - 1) ≠ 0 ∨ N % D ≠ 0) then 1 else 0) = q' at hV
  have hq53 : q' ≤ 2 ^ 53 := by
    rw [← hq']; split <;> rcases hreg2 with h | ⟨_, _, rfl, h⟩ <;> omega
  have hok : OkV (val (r0 :: t)) := by
    rw [val_cons, hV]; unfold OkV
    rcases hk2 with rfl | rfl
    · right; left; omega
    · right; right; omega
  have hdx := digitsToDouble_hasVal (by simp) hok
  rw [val_cons, hV] at hdx
  have hone := ldexp_hasVal one_hasVal (n := (xBits : Int)) (by omega) (by omega) (N := 1) (e := xBits)
    (by decide) (by omega) (by omega) (by rw [show ((1 : Nat) : Rat) = 1 from rfl])
  have heq := eq_hasVal hdx hone
  simp only [Rat.one_mul, pw_nat', Rat.natCast_inj] at heq
  rw [heq]
  have hge : X / 2 ^ k ≤ q' := by rw [← hq']; omega
  have hzero : q' = 0 → digitsToDouble (r0 :: t) = F64.zero false := by
    intro h0
    rw [h0, Nat.zero_mul] at hV
    have hr0 : r0 = 0 := by omega
    have ht0 : val t = 0 := by omega
    have htn : Normal t := normal_of_cons (hdt ▸ normal_digitsOf X)
    rw [hr0, eq_nil_of_val_zero htn ht0]
    decide
  generalize digitsToDouble (r0 :: t) = dx at hdx hzero
  -- the specification side
  have hvpos : (0 : Rat) < (A : Rat) / (B : Rat) :=
    (Rat.lt_div_iff (natCast_pos' hB)).2 (by rw [Rat.zero_mul]; exact natCast_pos' hA)
  have hdp := divPow2_spec (n := A) (d := B) hB s
  simp only [divPow2, hn0, hn1, hN, hD, hX] at hdp
  generalize hvdef : (A : Rat) / (B : Rat) = v at *
  have hv0 : v ≠ 0 := Rat.ne_of_gt hvpos
  obtain ⟨hn, hdd, hnd⟩ := natAbs_div_den hv0
  have hnl : ¬ v < 0 := Rat.not_lt.2 (Rat.le_of_lt hvpos)
  rw [if_neg hnl] at hnd
  obtain ⟨hre, hrp⟩ := round_core hn hdd hnd (Nat.pos_of_ne_zero (by omega)) (Nat.mod_lt _ hDp) hdp.2.2
    hxL hxU hxb1 hk2 hexp
  have hofr : F64.ofRat v = F64.ofBits (binary64.encode false (roundPos binary64 v.num.natAbs v.den)) := by
    rw [F64.ofRat_of_ne hv0]; simp [hnl]
  have hnone : overflowLimit ≤ v ↔ roundPos binary64 v.num.natAbs v.den = none := by
    rw [roundPos_none_iff hn hdd, hnd]
  rw [hrp] at hofr hnone
  have hrq : (if decide (2 ^ (k - 1) ≤ X % 2 ^ k ∧ (X / 2 ^ k % 2 = 1 ∨
      X % 2 ^ (k - 1) ≠ 0 ∨ N % D ≠ 0)) = true then X / 2 ^ k + 1 else X / 2 ^ k) = q' := by
    rw [← hq']
    by_cases h : 2 ^ (k - 1) ≤ X % 2 ^ k ∧ (X / 2 ^ k % 2 = 1 ∨ X % 2 ^ (k - 1) ≠ 0 ∨ N % D ≠ 0)
    · rw [if_pos (decide_eq_true h), if_pos h]
    · rw [if_neg (by simpa using h), if_neg h, Nat.add_zero]
  simp only [rpos, hrq] at hofr hnone
  -- the overflow test against `roundPos`
  have hV2 : s + k = s + xBits - 53 → (q' * 2 ^ k = 2 ^ xBits ↔ q' = 2 ^ 53) := by
    intro h1
    have hk' : xBits = 53 + k := by omega
    rw [hk', Nat.pow_add]
    constructor
    · exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k)
    · intro h; rw [h]
  by_cases hc : s + xBits ≥ 1024 ∧ (s + xBits > 1024 ∨ q' * 2 ^ k = 2 ^ xBits)
  · have hc' : overflowLimit ≤ v := by
      rw [hnone]
      rcases hc with ⟨h1, h2 | h2⟩
      · split <;> (rw [if_pos]; rcases hreg2 with ⟨h3, _⟩ | ⟨h3, h4, _⟩ <;> omega)
      · rcases hreg2 with ⟨h5, _⟩ | ⟨h5, h6, _⟩
        · have h3 := (hV2 h5).1 h2
          rw [if_pos h3]; rw [if_pos]; omega
        · omega
    simp only [decide_eq_true_eq]
    rw [if_pos hc, if_pos hc']
  · have hc' : ¬ overflowLimit ≤ v := by
      rw [hnone]
      intro hno
      apply hc
      by_cases h3 : q' = 2 ^ 53
      · rw [if_pos h3] at hno
        split at hno
        · rename_i h5
          rcases hreg2 with ⟨h6, _⟩ | ⟨h6, h7, _⟩
          · refine ⟨by omega, ?_⟩
            by_cases h8 : s + xBits > 1024
            · exact Or.inl h8
            · exact Or.inr ((hV2 h6).2 h3)
          · omega
        · simp at hno
      · rw [if_neg h3] at hno
        split at hno
        · rename_i h5
          rcases hreg2 with ⟨h6, _⟩ | ⟨h6, h7, _⟩ <;> omega
        · simp at hno
    simp only [decide_eq_true_eq]
    rw [if_neg hc, if_neg hc']
    have hsome : ¬ ((1023 : Int) < (if q' = 2 ^ 53 then ((2 ^ 52, s + k + 1) : Nat × Int)
        else (q', s + k)).2 + 52) := by
      intro h; exact hc' (hnone.2 (if_pos h))
    rw [if_neg hsome] at hofr
    have hs1 : -1076 ≤ s ∧ s ≤ 969 := by omega
    have hfin : F64.ldexp dx s = F64.ofRat v := by
      rw [hofr]
      by_cases h3 : q' = 2 ^ 53
      · simp only [h3, ↓reduceIte] at hsome ⊢
        subst h3
        have hV0 : (((2 ^ 53 * 2 ^ k : Nat) : Rat)) ≠ 0 := by
          have := natCast_pos' (Nat.mul_pos (Nat.two_pow_pos 53) (Nat.two_pow_pos k)); grind
        rw [ldexp_val_int hdx hV0 (by omega) (by omega)]
        have e : ((2 ^ 53 * 2 ^ k : Nat) : Rat) * pw s = ((2 ^ 52 : Nat) : Rat) * pw (s + k + 1) := by
          rw [← Nat.pow_add, ← pw_nat', ← pw_nat', ← pw_add, ← pw_add]; congr 1; omega
        rw [e]
        exact ofRat_some (by decide) (by decide) (by omega) (Or.inl (by decide)) (by omega)
      · simp only [h3, ↓reduceIte] at hsome ⊢
        by_cases h0 : q' = 0
        · rw [hzero h0, ldexp_zero, h0, F64.encode_some]; rfl
        · have hV0 : (((q' * 2 ^ k : Nat) : Rat)) ≠ 0 := by
            have := natCast_pos' (Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.two_pow_pos k)); grind
          rw [ldexp_val_int hdx hV0 (by omega) (by omega)]
          have e : ((q' * 2 ^ k : Nat) : Rat) * pw s = (q' : Rat) * pw (s + k) := by
            rw [Rat.natCast_mul, ← pw_nat', Rat.mul_assoc, ← pw_add]; congr 2; omega
          rw [e]
          exact ofRat_some (by omega) (by omega) (by omega)
            (by rcases hreg2 with ⟨_, h5, _⟩ | ⟨h5, _⟩ <;> omega) (by omega)
    rw [hfin]

/-! ## The whole function -/

theorem neg_div'' (a b : Rat) : (-a) / b = -(a / b) := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

theorem div_neg'' (a : Rat) {b : Rat} (hb : b ≠ 0) : a / (-b) = -(a / b) := by
  have : (-b)⁻¹ = -b⁻¹ := by
    apply Rat.inv_eq_of_mul_eq_one
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_inv_cancel _ hb]
  rw [Rat.div_def, Rat.div_def, this, Rat.mul_neg]

theorem int_rat (a : Int) : (a : Rat) = if a < 0 then -((a.natAbs : Nat) : Rat) else ((a.natAbs : Nat) : Rat) := by
  split
  · have : a = -((a.natAbs : Nat) : Int) := by omega
    conv => lhs; rw [this]
    rw [Rat.intCast_neg, Rat.intCast_natCast]
  · have : a = ((a.natAbs : Nat) : Int) := by omega
    conv => lhs; rw [this]
    rw [Rat.intCast_natCast]

/-- `a / b` is `±|a| / |b|`, negative exactly when the signs differ. -/
theorem ratio_sign (a b : Int) (hb : b ≠ 0) :
    (a : Rat) / (b : Rat) = if (decide (a < 0) != decide (b < 0)) = true
      then -(((a.natAbs : Nat) : Rat) / ((b.natAbs : Nat) : Rat))
      else ((a.natAbs : Nat) : Rat) / ((b.natAbs : Nat) : Rat) := by
  have hB : ((b.natAbs : Nat) : Rat) ≠ 0 := by
    have : 0 < b.natAbs := by omega
    have := natCast_pos' this; exact Rat.ne_of_gt this
  rw [int_rat a, int_rat b]
  by_cases ha : a < 0 <;> by_cases hb' : b < 0 <;>
    simp only [ha, hb', ↓reduceIte, decide_true, decide_false, bne_self_eq_false, Bool.bne_true,
      Bool.bne_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, neg_div'', div_neg'' _ hB,
      Rat.neg_neg]

/-- `a_is_small`: an int whose digits pass the test at :4722-4724 is below `2 ** 53`. -/
theorem small_lt {A : Nat} (h : isSmallForDouble (digitsOf A) = true) : A < 2 ^ 53 := by
  have hv := val_digitsOf A
  have hd := digitsOf_digits A
  unfold isSmallForDouble mantDigDigits mantDigBits at h
  simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · have := val_lt hd
    rw [hv] at this
    have : 2 ^ (30 * (digitsOf A).length) ≤ 2 ^ 30 := pow_mono (by omega)
    omega
  · match hm : digitsOf A, h1 with
    | [d0, d1], _ =>
      rw [hm] at hv hd h2
      simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero] at hv
      have h0 := (isDigits_cons.1 hd).1
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.shiftRight_eq_div_pow] at h2
      have : d1 < 2 ^ 23 := by
        rcases Nat.lt_or_ge d1 (2 ^ 23) with h | h
        · exact h
        · have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 23)).2 (by omega : 1 * 2 ^ 23 ≤ d1); omega
      omega

theorem overflowLimit_le : overflowLimit ≤ ((2 ^ 1024 : Nat) : Rat) := by
  unfold overflowLimit
  rw [show (970 : Int) = ((970 : Nat) : Int) from rfl, pw_nat', ← Rat.natCast_mul]
  apply Rat.natCast_le_natCast.2
  have : (2 ^ 54 - 1) * 2 ^ 970 ≤ 2 ^ 54 * 2 ^ 970 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rwa [← Nat.pow_add] at this

theorem lt_overflowLimit {A : Nat} (h : A < 2 ^ 53) : (A : Rat) < overflowLimit := by
  unfold overflowLimit
  rw [show (970 : Int) = ((970 : Nat) : Int) from rfl, pw_nat', ← Rat.natCast_mul]
  apply Rat.natCast_lt_natCast.2
  have h1 : (2 ^ 54 - 1) * 1 ≤ (2 ^ 54 - 1) * 2 ^ 970 := Nat.mul_le_mul_left _ (Nat.one_le_two_pow)
  have h2 : 2 ^ 53 < 2 ^ 54 - 1 := by decide
  omega

theorem le_div_of {c a b : Rat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  apply Rat.not_lt.1
  intro hc
  rw [Rat.div_lt_iff hb] at hc
  exact (Rat.not_le.2 hc) h

/-- Past `DBL_MAX_EXP` bits apart, the quotient is at least `2 ** 1024`. -/
theorem big_of_bits {A B : Nat} (hA : 0 < A) (hB : 0 < B)
    (h : (bitLength A : Int) - bitLength B > 1024) : overflowLimit ≤ (A : Rat) / (B : Rat) := by
  obtain ⟨haL, _⟩ := bitLength_bounds A hA
  obtain ⟨_, hbU⟩ := bitLength_bounds B hB
  have h1 : 2 ^ 1024 * B < 2 ^ (1024 + bitLength B) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_left hbU (Nat.two_pow_pos _)
  have h2 := pow_mono (show 1024 + bitLength B ≤ bitLength A - 1 by omega)
  have h3 : ((2 ^ 1024 : Nat) : Rat) ≤ (A : Rat) / (B : Rat) := by
    apply le_div_of (natCast_pos' hB)
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.2 (by omega)
  exact Rat.le_trans overflowLimit_le h3

/-- Below `DBL_MIN_EXP - DBL_MANT_DIG - 1` bits apart, the quotient is below `2 ** -1075`. -/
theorem tiny_of_bits {A B : Nat} (hA : 0 < A) (hB : 0 < B)
    (h : (bitLength A : Int) - bitLength B < -1075) : (A : Rat) / (B : Rat) < pw (-1075) := by
  obtain ⟨_, haU⟩ := bitLength_bounds A hA
  obtain ⟨hbL, _⟩ := bitLength_bounds B hB
  have h1 : A * 2 ^ 1075 < 2 ^ (bitLength A + 1075) := pow_lt_mul haU
  have h2 := pow_mono (show bitLength A + 1075 ≤ bitLength B - 1 by omega)
  have h3 : ((A * 2 ^ 1075 : Nat) : Rat) < (B : Rat) := Rat.natCast_lt_natCast.2 (by omega)
  rw [Rat.natCast_mul, ← pw_nat'] at h3
  rw [Rat.div_lt_iff (natCast_pos' hB)]
  have e : pw (-1075) * (B : Rat) = (B : Rat) * pw (-((1075 : Nat) : Int)) := Rat.mul_comm _ _
  rw [e]
  have hinv : pw ((1075 : Nat) : Int) * pw (-((1075 : Nat) : Int)) = 1 := by rw [← pw_add]; simp
  have := Rat.mul_lt_mul_of_pos_right h3 (pw_pos (-((1075 : Nat) : Int)))
  rw [Rat.mul_assoc, hinv, Rat.mul_one] at this
  exact this

/-- The specification's sign and overflow test, read on `|a| / |b|`. -/
theorem spec_sign {A B : Nat} (hA : 0 < A) (hB : 0 < B) (negate : Bool) :
    (if (F64.ofRat (if negate = true then -((A : Rat) / (B : Rat)) else (A : Rat) / (B : Rat))).isInf
        then (Except.error (.overflowError "integer division result too large for a float") : Py F64)
        else .ok (F64.ofRat (if negate = true then -((A : Rat) / (B : Rat)) else (A : Rat) / (B : Rat)))) =
      if overflowLimit ≤ (A : Rat) / (B : Rat) then .error divOverflow
      else .ok (if negate then F64.neg (F64.ofRat ((A : Rat) / (B : Rat))) else F64.ofRat ((A : Rat) / (B : Rat))) := by
  have hvpos : (0 : Rat) < (A : Rat) / (B : Rat) :=
    (Rat.lt_div_iff (natCast_pos' hB)).2 (by rw [Rat.zero_mul]; exact natCast_pos' hA)
  have hv0 : (A : Rat) / (B : Rat) ≠ 0 := Rat.ne_of_gt hvpos
  have habs : Rat.abs (if negate = true then -((A : Rat) / (B : Rat)) else (A : Rat) / (B : Rat)) =
      (A : Rat) / (B : Rat) := by
    split
    · rw [F64.abs_neg, abs_of_nonneg (Rat.le_of_lt hvpos)]
    · rw [abs_of_nonneg (Rat.le_of_lt hvpos)]
  have hinf : (F64.ofRat (if negate = true then -((A : Rat) / (B : Rat)) else (A : Rat) / (B : Rat))).isInf
      = decide (overflowLimit ≤ (A : Rat) / (B : Rat)) := by
    generalize (if negate = true then -((A : Rat) / (B : Rat)) else (A : Rat) / (B : Rat)) = q at habs
    rw [← habs]
    cases h : (F64.ofRat q).isInf
    · exact (decide_eq_false (fun h' => by rw [(F64.ofRat_isInf _).2 h'] at h; cases h)).symm
    · exact (decide_eq_true ((F64.ofRat_isInf _).1 h)).symm
  rw [hinf]
  by_cases hov : overflowLimit ≤ (A : Rat) / (B : Rat)
  · simp only [hov, decide_true, ↓reduceIte]; rfl
  · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases negate
    · rfl
    · simp only [↓reduceIte]; rw [MathInt.ofRat_neg hv0]

/-- `long_true_divide` for nonzero `a`, `b` with magnitudes `A`, `B`: from :4705 to the end. -/
theorem nonzero_spec {A B : Nat} (hA : 0 < A) (hB : 0 < B) (na nb : Bool)
    (hsz : digitCount A + 40 ≤ maxLongDigits) :
    trueDivideF ⟨na, digitsOf A⟩ ⟨nb, digitsOf B⟩ =
      if overflowLimit ≤ (A : Rat) / (B : Rat) then .error divOverflow
      else .ok (if na != nb then F64.neg (F64.ofRat ((A : Rat) / (B : Rat)))
        else F64.ofRat ((A : Rat) / (B : Rat))) := by
  have hbl : ¬ (digitsOf B).length = 0 := by
    rw [length_digitsOf]; have := (digitCount_spec B).2 hB; omega
  have hal : ¬ (digitsOf A).length = 0 := by
    rw [length_digitsOf]; have := (digitCount_spec A).2 hA; omega
  unfold trueDivideF
  simp only [hbl, hal, ↓reduceIte]
  generalize hng : (na != nb) = negate
  have hvpos : (0 : Rat) < (A : Rat) / (B : Rat) :=
    (Rat.lt_div_iff (natCast_pos' hB)).2 (by rw [Rat.zero_mul]; exact natCast_pos' hA)
  have hv0 : (A : Rat) / (B : Rat) ≠ 0 := Rat.ne_of_gt hvpos
  have hnl : ¬ (A : Rat) / (B : Rat) < 0 := Rat.not_lt.2 (Rat.le_of_lt hvpos)
  by_cases hsmall : isSmallForDouble (digitsOf A) = true ∧ isSmallForDouble (digitsOf B) = true
  · -- the fast path, :4725-4735
    rw [if_pos hsmall]
    have hA53 := small_lt hsmall.1
    have hB53 := small_lt hsmall.2
    have hda := digitsToDouble_hasVal (xs := digitsOf A) (by rw [Ne, digitsOf_eq_nil]; omega)
      (by left; rw [val_digitsOf]; exact hA53)
    have hdb := digitsToDouble_hasVal (xs := digitsOf B) (by rw [Ne, digitsOf_eq_nil]; omega)
      (by left; rw [val_digitsOf]; exact hB53)
    rw [val_digitsOf] at hda hdb
    have hbz : (digitsToDouble (digitsOf B)).isZero = false := by
      rw [isZero_of_hasVal hdb]; simp; omega
    obtain ⟨hfa, hva⟩ := hda
    obtain ⟨hfb, hvb⟩ := hdb
    rw [div_of_finite hfa hfb hbz, hva, hvb, if_neg hv0]
    have hnov : ¬ overflowLimit ≤ (A : Rat) / (B : Rat) := by
      intro h
      have h1 : (A : Rat) / (B : Rat) ≤ (A : Rat) := by
        apply Rat.not_lt.1
        intro hc
        rw [Rat.lt_div_iff (natCast_pos' hB)] at hc
        have : (A : Rat) * 1 ≤ (A : Rat) * (B : Rat) :=
          Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 hB) (Rat.natCast_le_natCast.2 (Nat.zero_le A))
        rw [Rat.mul_one] at this
        exact (Rat.not_le.2 hc) this
      exact (Rat.not_le.2 (lt_overflowLimit hA53)) (Rat.le_trans h h1)
    rw [if_neg hnov]
  · rw [if_neg hsmall]
    have hlenA := length_digitsOf A
    have hlenB := length_digitsOf B
    -- `_PyLong_NumBits` on the top digits
    have hnbA := numBits_spec (A : Int)
    have hnbB := numBits_spec (B : Int)
    simp only [numBits, Long.ofInt_natCast, Int.natAbs_natCast] at hnbA hnbB
    rw [if_pos (by omega)] at hnbA hnbB
    have hdcA : bitLength A ≤ 30 * digitCount A := by unfold digitCount; omega
    have hdcB : 30 * digitCount B ≤ bitLength B + 29 := by unfold digitCount; omega
    have hmax : (maxLongDigits : Int) ≤ ssizeMax / 30 := by decide
    have h1 : ¬ ((digitsOf A).length : Int) - (digitsOf B).length > ssizeMax / 30 - 1 := by
      rw [hlenA, hlenB]; omega
    rw [if_neg h1]
    generalize hdiff : (((digitsOf A).length : Int) - (digitsOf B).length) * 30 +
      bitLength ((digitsOf A).getD ((digitsOf A).length - 1) 0) -
      bitLength ((digitsOf B).getD ((digitsOf B).length - 1) 0) = diff
    have hdiffv : diff = (bitLength A : Int) - bitLength B := by omega
    have htiny : (bitLength A : Int) - bitLength B < -1075 →
        (Except.ok (F64.zero negate) : Py F64) = if overflowLimit ≤ (A : Rat) / (B : Rat) then .error divOverflow
          else .ok (if negate then F64.neg (F64.ofRat ((A : Rat) / (B : Rat)))
            else F64.ofRat ((A : Rat) / (B : Rat))) := by
      intro hbits
      have ht := tiny_of_bits hA hB hbits
      have hz := MathInt.ofRat_tiny hv0 (by rw [abs_of_nonneg (Rat.le_of_lt hvpos)]; exact ht)
      rw [decide_eq_false hnl] at hz
      have hnov : ¬ overflowLimit ≤ (A : Rat) / (B : Rat) := by
        intro h
        have h1 : pw (-1075) ≤ ((1 : Nat) : Rat) := pw_le (show (-1075 : Int) ≤ 0 by omega)
        exact (Rat.not_le.2 (lt_overflowLimit (A := 1) (by decide)))
          (Rat.le_trans h (Rat.le_trans (Rat.le_of_lt ht) h1))
      rw [if_neg hnov, hz]
      cases negate <;> decide
    by_cases h2 : ((digitsOf A).length : Int) - (digitsOf B).length < 1 - ssizeMax / 30
    · rw [if_pos h2]
      exact htiny (by rw [hlenA, hlenB] at h2; unfold ssizeMax at h2; omega)
    · rw [if_neg h2, hdiffv]
      by_cases h3 : (bitLength A : Int) - bitLength B > 1024
      · rw [if_pos h3, if_pos (big_of_bits hA hB h3)]
      · rw [if_neg h3]
        by_cases h4 : (bitLength A : Int) - bitLength B < -1021 - 53 - 1
        · rw [if_pos h4]; exact htiny (by omega)
        · rw [if_neg h4]; exact slow_spec hA hB negate hsz (by omega) (by omega)

/-- `long_true_divide` on two ints, longobject.c:4607-4861, over every pair: the specification
`trueDivSpec`. The one hypothesis is that `a` is an int CPython can hold with room for the
shifted copy at :4775 (`long_alloc(a_size + shift_digits + 1)`, `shift_digits <= 38`); no int
that close to `MAX_LONG_DIGITS` fits in memory. -/
theorem trueDivideF_spec (a b : Int) (hsz : digitCount a.natAbs + 40 ≤ maxLongDigits) :
    trueDivideF (Long.ofInt a) (Long.ofInt b) = trueDivSpec a b := by
  unfold trueDivSpec
  by_cases hb : b = 0
  · subst hb; simp [trueDivideF, Long.ofInt]
  by_cases ha : a = 0
  · subst ha
    have hbl : ¬ (digitsOf b.natAbs).length = 0 := by
      rw [length_digitsOf]; have := (digitCount_spec b.natAbs).2 (by omega); omega
    simp [trueDivideF, Long.ofInt, hb, hbl]
  rw [if_neg hb, if_neg ha, ratio_sign a b hb, spec_sign (A := a.natAbs) (B := b.natAbs) (by omega) (by omega)]
  exact nonzero_spec (by omega) (by omega) _ _ hsz

/-- `long_true_divide`, longobject.c:4607-4861, at the slot: `NotImplemented` when either operand
is not an int (`CHECK_BINOP`, :4615), and for two ints `a`, `b` exactly `trueDivSpec a b`:
`ZeroDivisionError('division by zero')` for `b == 0`, the zero of the quotient's sign for
`a == 0`, `OverflowError('integer division result too large for a float')` exactly when `a / b`
rounds to an infinity, and otherwise `F64.ofRat (a / b)`, the nearest double with ties to even
and gradual underflow. Hypothesis (type invariant): `a` has at most `MAX_LONG_DIGITS - 40`
digits, the room `long_alloc` needs at :4775 for the shifted copy; no such int fits in memory. -/
def TrueDivideRoundsF : Prop :=
  (∀ (a b : Int), digitCount a.natAbs + 40 ≤ maxLongDigits →
    ∀ {α : Type}, trueDivideObj (α := α) (.int (Long.ofInt a)) (.int (Long.ofInt b)) =
      match trueDivSpec a b with
      | .ok r => .ok (some r)
      | .error e => .error e) ∧
  (∀ {α : Type}, NotImplementedOn (trueDivideObj (α := α)))

theorem trueDivideRoundsF_proven : TrueDivideRoundsF := by
  refine ⟨fun a b h α => ?_, fun o x => checkBinop_other _ o x⟩
  show checkBinop trueDivideF (.int (Long.ofInt a)) (.int (Long.ofInt b)) = _
  simp only [checkBinop, trueDivideF_spec a b h]
  cases trueDivSpec a b <;> rfl

end PyLean.LongObj.FloatConv

namespace PyLean.LongObj

open PyLean.Registry

def entriesTrueDiv : List Entry := [
  { id := "longobj-true-divide-rounds", pyFile := "Objects/longobject.c", pyFns := ["long_true_divide"]
    statement := "For every pair of ints, a / b raises ZeroDivisionError('division by zero') when b == 0, is the zero of the quotient's sign when a == 0, raises OverflowError('integer division result too large for a float') exactly when a / b rounds to an infinity, and is otherwise a / b rounded to the nearest double, ties to even, subnormals included; a non-int operand gives NotImplemented."
    source := "comment at longobject.c:4601 (\"PyLong/PyLong -> float, with correctly rounded result\")", status := .proven
    prop := ``FloatConv.TrueDivideRoundsF, thm := some ``FloatConv.trueDivideRoundsF_proven
    notes := "FloatConv.trueDivideF mirrors :4607-4861 on Binary64.F64: CHECK_BINOP :4615, the zero checks :4707-4716, a_is_small/b_is_small and the da/db loops with F64.div :4722-4738, the extreme diff checks :4741-4747, diff from bit_length_digit :4749-4750, the DBL_MAX_EXP and underflow checks :4752-4755, shift :4758, then trueDivSlowF (:4760-4851): tdShift (v_lshift with the intermediate-overflow check and long_alloc, or v_rshift with the sticky loop), xDivB (inplace_divrem1 or x_divrem, inexact), x_bits, extra_bits, roundLow (mask, low | inexact, the half-even test, the clear), digitsToDouble, the overflow test with ldexp(1.0, x_bits), ldexp and the sign. The proof (TrueDivProof.lean) shows x = floor(|a| * 2**-shift / |b|) with inexact exactly when the rest is non-zero (tdShift_spec, xDivB_spec), extra_bits in {2, 3}, roundLow the half-even rounding at the scale roundPos picks (roundLow_spec, round_core), every double step exact, and the overflow test equal to roundPos returning none; the fast path is F64.div of exact operands. The one hypothesis bounds the digits of a by MAX_LONG_DIGITS - 40 (the shifted copy at :4775). Rejected wrong functions on 3.15.2: truncation ((2**54+3)/1 is 1.8014398509481988e+16, not ...984), ties away from zero ((2**53+1)/1 is 9007199254740992.0), flushing subnormals (1/2**1074 is 5e-324), overflow only at 2**1024 ((2**1024-2**970)/1 raises, (2**1024-2**970-1)/1 is 1.7976931348623157e+308), +0.0 for a zero dividend (0/-3 is -0.0), any other message for 1/0. The statement was checked against / on 250000 pairs with an independent integer rounder. Difftest fns true_div (model) and true_div_round (trueDivSpec itself)." }
]

end PyLean.LongObj
