import PyLean.Binary64.DtoaProps
import PyLean.Binary64.Exact

/-!
`d2b`, `b2d`, `quorem` and `ratio` from `Python/dtoa.c`, CPython 3.15.2: the conversions
between doubles and Bigints, the digit division of `_Py_dg_dtoa`, and the Bigint ratio
of `_Py_dg_strtod`, each against the limb-by-limb mirror in `Bigint.lean`.
-/

namespace PyLean.Binary64

open Bigint F64

/-! ## Bit helpers -/

theorem shl32_eq {y s : Nat} (hs : s ≤ 32) : shl32 y s = 2 ^ s * (y % 2 ^ (32 - s)) := by
  unfold shl32
  have hp : 2 ^ (32 - s) * 2 ^ s = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have hd := Nat.div_add_mod y (2 ^ (32 - s))
  have hr : y % 2 ^ (32 - s) < 2 ^ (32 - s) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlt : 2 ^ s * (y % 2 ^ (32 - s)) < 2 ^ 32 := by
    rw [← hp, Nat.mul_comm (2 ^ (32 - s))]
    exact Nat.mul_lt_mul_of_pos_left hr (Nat.two_pow_pos _)
  have e : y * 2 ^ s = 2 ^ 32 * (y / 2 ^ (32 - s)) + 2 ^ s * (y % 2 ^ (32 - s)) := by
    conv => lhs; rw [← hd]
    rw [← hp]; grind
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem or_add {a b s : Nat} (hb : b < 2 ^ s) : 2 ^ s * a ||| b = 2 ^ s * a + b :=
  (Nat.two_pow_add_eq_or_of_lt hb a).symm

theorem add_or {a b s : Nat} (hb : b < 2 ^ s) : b ||| 2 ^ s * a = 2 ^ s * a + b := by
  rw [Nat.or_comm]; exact or_add hb

/-- `Exp_1 | v` for a `v` whose top bit is bit 20, the hidden bit. -/
theorem exp1_or {v : Nat} (h1 : 2 ^ 20 ≤ v) (h2 : v < 2 ^ 21) : Exp_1 ||| v = Exp_1 + (v - 2 ^ 20) := by
  have hv : v = 2 ^ 20 * 1 ||| (v - 2 ^ 20) := by rw [or_add (by omega)]; omega
  have e1 : (Exp_1 : Nat) = 2 ^ 20 * 1023 := rfl
  have e2 : (Exp_1 ||| 2 ^ 20 * 1 : Nat) = Exp_1 := by decide
  have h3 : Exp_1 ||| v = Exp_1 ||| (2 ^ 20 * 1 ||| (v - 2 ^ 20)) := congrArg _ hv
  rw [h3, ← Nat.or_assoc, e2, e1, or_add (by omega)]

/-! ## Bit length of a normal Bigint -/

theorem top_eq_head (x : List Nat) : x.getLastD 0 = x.reverse.headD 0 := by
  cases h : x.reverse with
  | nil => rw [List.reverse_eq_nil_iff.1 h]; rfl
  | cons t ts =>
    have hx : x = (t :: ts).reverse := by rw [← h]; simp
    rw [hx, List.getLastD_eq_getLast?]; simp

/-- A nonzero normal Bigint has `32 * wds - hi0bits(top)` bits. -/
theorem bitlen {b : Bigint} (hb : Normal b) (h0 : b.val ≠ 0) :
    b.top ≠ 0 ∧ hi0bits b.top < 32 ∧
    2 ^ (32 * b.wds - hi0bits b.top - 1) ≤ b.val ∧ b.val < 2 ^ (32 * b.wds - hi0bits b.top) := by
  cases hr : b.x.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.1 hr) hb.ne
  | cons t ts =>
    have hx : b.x = (t :: ts).reverse := by rw [← hr]; simp
    have htop : b.top = t := by unfold Bigint.top; rw [top_eq_head, hr]; rfl
    have hlen : b.wds = ts.length + 1 := by unfold Bigint.wds; rw [hx]; simp
    have hl : Limbs32 (t :: ts).reverse := by rw [← hx]; exact hb.limbs
    have ht32 : t < 2 ^ 32 := hl t (by simp)
    have hts : Limbs32 ts.reverse := fun d hd => hl d (by
      simp only [List.mem_reverse, List.mem_cons] at hd ⊢; exact Or.inr hd)
    have hR := limbsVal_lt ts.reverse hts
    simp only [List.length_reverse] at hR
    have hv : b.val = limbsVal ts.reverse + 2 ^ (32 * ts.length) * t := by
      unfold Bigint.val; rw [hx, reverse_val]
    have ht0 : t ≠ 0 := by
      rcases hb.top with h1 | h1
      · have : ts = [] := List.length_eq_zero_iff.1 (by omega)
        subst this
        intro ht; apply h0; rw [hv, ht]; simp [limbsVal]
      · rwa [htop] at h1
    obtain ⟨_, hs⟩ := hi0bitsSpec_proven
    obtain ⟨k1, k2, k3⟩ := hs t (by omega) ht32
    rw [htop, hlen]
    generalize hi0bits t = k at *
    refine ⟨ht0, k1, ?_, ?_⟩
    · have e : 32 * (ts.length + 1) - k - 1 = 32 * ts.length + (31 - k) := by omega
      rw [e, Nat.pow_add, hv]
      have : 2 ^ (31 - k) ≤ t := by
        have hp : 2 ^ 31 = 2 ^ (31 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp] at k2
        exact Nat.le_of_mul_le_mul_right k2 (Nat.two_pow_pos k)
      have := Nat.mul_le_mul_left (2 ^ (32 * ts.length)) this
      omega
    · have e : 32 * (ts.length + 1) - k = 32 * ts.length + (32 - k) := by omega
      rw [e, Nat.pow_add, hv]
      have : t + 1 ≤ 2 ^ (32 - k) := by
        have hp : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp] at k3
        exact Nat.lt_of_mul_lt_mul_right k3
      have := Nat.mul_le_mul_left (2 ^ (32 * ts.length)) this
      rw [Nat.mul_add] at this
      omega

/-! ## `d2b` -/

/-- `d2b(d)` writes a finite double as an odd Bigint times a power of two, with its bit
count, as the comment at dtoa.c:1030-1037 says: for nonzero `d`, `fabs(d) = b * 2**e`
with `b` odd and `2**(bits-1) <= b < 2**bits`; for zero, `b == 0`, `e == -1010` and
`bits == 0`. The sign bit is ignored (:1053). The result is a normal Bigint, the invariant
of dtoa.c:291-294: one limb, or a nonzero top limb. -/
def D2bSpec : Prop :=
  ∀ x : F64, x.isFinite = true →
    let r := d2b x
    Normal r.1 ∧
    (x.isZero = false →
      (r.1.val : Rat) * pw r.2.1 = Rat.abs x.toRat ∧ r.1.val % 2 = 1 ∧
        2 ^ (r.2.2 - 1) ≤ r.1.val ∧ r.1.val < 2 ^ r.2.2) ∧
    (x.isZero = true → r = ({ x := [0] }, -1010, 0))

/-- The limbs of `d2b`: a normal limb list whose value, shifted back by `k`, is
`z * 2 ** 32 + y`, odd unless both are zero. -/
theorem d2bLimbs_spec {y z : Nat} (hy : y < 2 ^ 32) (hz : z < 2 ^ 21) :
    let p := d2bLimbs y z
    Limbs32 p.1 ∧ p.1 ≠ [] ∧ (p.1.length = 1 ∨ p.1.getLastD 0 ≠ 0) ∧
    limbsVal p.1 * 2 ^ p.2 = z * 2 ^ 32 + y ∧
    (z * 2 ^ 32 + y ≠ 0 → limbsVal p.1 % 2 = 1 ∧ p.2 < 53 + 11) ∧
    (z * 2 ^ 32 + y = 0 → p = ([0], 64)) := by
  obtain ⟨l0, lspec⟩ := lo0bitsSpec_proven
  unfold d2bLimbs
  by_cases hy0 : y = 0
  · subst hy0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hz0 : z = 0
    · subst hz0
      have : lo0bits 0 = (32, 0) := by decide
      rw [this]
      simp [Limbs32, limbsVal]
    · obtain ⟨a1, a2, a3⟩ := lspec z (by omega) (by omega)
      generalize lo0bits z = p at *
      obtain ⟨k, z'⟩ := p
      simp only at a1 a2 a3 ⊢
      have hz' : z' ≤ z := by
        have := Nat.le_mul_of_pos_right z' (Nat.two_pow_pos k); omega
      refine ⟨fun d hd => by simp at hd <;> omega, by simp, Or.inl rfl, ?_, ?_, ?_⟩
      · simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
        rw [Nat.pow_add, ← Nat.mul_assoc, a1]
      · intro _
        refine ⟨by simp only [limbsVal_cons, limbsVal_nil]; omega, by omega⟩
      · intro h; exfalso; have : 0 < z * 2 ^ 32 := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
        omega
  · have hy' : (y != 0) = true := by simpa using hy0
    simp only [hy', ↓reduceIte]
    obtain ⟨a1, a2, a3⟩ := lspec y (by omega) hy
    generalize lo0bits y = p at *
    obtain ⟨k, y'⟩ := p
    simp only at a1 a2 a3 ⊢
    have hne : z * 2 ^ 32 + y ≠ 0 := by omega
    by_cases hk0 : k = 0
    · subst hk0
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.pow_zero, Nat.mul_one] at a1
      subst a1
      by_cases hz0 : z = 0
      · subst hz0
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun d hd => by simp at hd <;> omega, by simp, Or.inl rfl, by simp [limbsVal], ?_,
          fun h => absurd h hne⟩
        intro _; exact ⟨by simp only [limbsVal_cons, limbsVal_nil]; omega, by omega⟩
      · have hz' : (z != 0) = true := by simpa using hz0
        simp only [hz', ↓reduceIte]
        refine ⟨fun d hd => by simp at hd <;> omega, by simp, Or.inr (by simp; omega), ?_, ?_,
          fun h => absurd h hne⟩
        · simp [limbsVal]; omega
        · intro _; exact ⟨by simp only [limbsVal_cons, limbsVal_nil]; omega, by omega⟩
    · have hk' : (k != 0) = true := by simpa using hk0
      simp only [hk', ↓reduceIte]
      have hk32 : 32 - k ≤ 32 := by omega
      rw [shl32_eq hk32]
      have e1 : 32 - (32 - k) = k := by omega
      rw [e1]
      have hp : 2 ^ (32 - k) * 2 ^ k = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
      have hy'lt : y' < 2 ^ (32 - k) := by
        have : y' * 2 ^ k < 2 ^ (32 - k) * 2 ^ k := by rw [hp]; omega
        exact Nat.lt_of_mul_lt_mul_right this
      rw [add_or hy'lt]
      have hr : z % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hx0 : 2 ^ (32 - k) * (z % 2 ^ k) + y' < 2 ^ 32 := by
        have := Nat.mul_le_mul_left (2 ^ (32 - k)) (show z % 2 ^ k + 1 ≤ 2 ^ k from hr)
        rw [Nat.mul_add, hp] at this; omega
      have hzk := Nat.div_add_mod z (2 ^ k)
      have hzlt : z / 2 ^ k < 2 ^ 32 := by
        have := Nat.div_le_self z (2 ^ k); omega
      have hval : (2 ^ (32 - k) * (z % 2 ^ k) + y' + 2 ^ 32 * (z / 2 ^ k)) * 2 ^ k = z * 2 ^ 32 + y := by
        rw [← a1]
        have e2 : z * 2 ^ 32 = (2 ^ k * (z / 2 ^ k) + z % 2 ^ k) * 2 ^ 32 := by rw [hzk]
        rw [e2, ← hp]; grind
      have hodd : (2 ^ (32 - k) * (z % 2 ^ k) + y') % 2 = 1 := by
        have : 2 ^ (32 - k) = 2 * 2 ^ (31 - k) := by
          rw [← Nat.pow_succ']; congr 1; omega
        rw [this, Nat.mul_assoc, Nat.mul_add_mod]; exact a2
      have hk64 : k < 64 := by omega
      by_cases hz0 : z / 2 ^ k = 0
      · have hz' : (z / 2 ^ k != 0) = false := by simpa using hz0
        simp only [hz', Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun d hd => by simp at hd <;> omega, by simp, Or.inl rfl, ?_, ?_, fun h => absurd h hne⟩
        · simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
          have := hval; rw [hz0, Nat.mul_zero, Nat.add_zero] at this; exact this
        · intro _; exact ⟨by simp only [limbsVal_cons, limbsVal_nil]; omega, hk64⟩
      · have hz' : (z / 2 ^ k != 0) = true := by simpa using hz0
        simp only [hz', ↓reduceIte]
        refine ⟨fun d hd => by simp at hd <;> omega, by simp, Or.inr (by simpa using hz0), ?_, ?_,
          fun h => absurd h hne⟩
        · simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]; exact hval
        · intro _; exact ⟨by simp only [limbsVal_cons, limbsVal_nil]; omega, hk64⟩

theorem d2bSpec_proven : D2bSpec := by
  intro x hf
  have hf' := hf
  rw [isFinite_eq] at hf'
  obtain ⟨h1, h2, h3⟩ := word_parts x
  have hfl := frac_lt x
  have hb := bexp_lt x
  have hw0 : word0 x &&& 0x7fffffff = x.bexp * 2 ^ 20 + x.frac / 2 ^ 32 := by
    have e : (0x7fffffff : Nat) = 2 ^ 31 - 1 := by decide
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
    split at h1 <;> omega
  have hde : (word0 x &&& 0x7fffffff) / 2 ^ Exp_shift = x.bexp := by
    rw [hw0]; unfold Exp_shift; omega
  have hF := frac_word x
  have hZ : (if (x.bexp != 0) = true then x.frac / 2 ^ 32 ||| Exp_msk1 else x.frac / 2 ^ 32) =
      if x.bexp = 0 then x.frac / 2 ^ 32 else x.frac / 2 ^ 32 + 2 ^ 20 := by
    by_cases hb0 : x.bexp = 0
    · simp [hb0]
    · have : (x.bexp != 0) = true := by simpa using hb0
      simp only [this, ↓reduceIte, hb0]
      have e : (Exp_msk1 : Nat) = 2 ^ 20 * 1 := rfl
      rw [e, add_or h3]; omega
  unfold d2b
  simp only [hde, hF, h2, hZ]
  generalize hZd : (if x.bexp = 0 then x.frac / 2 ^ 32 else x.frac / 2 ^ 32 + 2 ^ 20) = Z
  have hZlt : Z < 2 ^ 21 := by rw [← hZd]; split <;> omega
  have hmant : Z * 2 ^ 32 + x.frac % 2 ^ 32 = x.mant := by
    rw [← hZd]; unfold F64.mant; split <;> omega
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := d2bLimbs_spec (y := x.frac % 2 ^ 32) (Nat.mod_lt _ (by decide)) hZlt
  generalize d2bLimbs (x.frac % 2 ^ 32) Z = p at *
  obtain ⟨L, k⟩ := p
  simp only at c1 c2 c3 c4 c5 c6 ⊢
  rw [hmant] at c4 c5 c6
  have hnorm : Normal ({ x := L } : Bigint) := ⟨c1, c2, c3⟩
  have hzero : x.isZero = true ↔ x.mant = 0 := by
    unfold F64.isZero F64.mant; split <;> simp_all <;> omega
  by_cases hb0 : x.bexp = 0
  · have hb0' : (x.bexp != 0) = false := by simpa using hb0
    simp only [hb0', Bool.false_eq_true, ↓reduceIte]
    refine ⟨hnorm, ?_, ?_⟩
    · intro hz
      have hm0 : x.mant ≠ 0 := fun h => by rw [hzero.2 h] at hz; cases hz
      obtain ⟨o1, o2⟩ := c5 hm0
      have hv0 : limbsVal L ≠ 0 := by omega
      obtain ⟨_, _, bl1, bl2⟩ := bitlen hnorm hv0
      simp only [Bigint.val, Bigint.wds, Bigint.top] at bl1 bl2 ⊢
      refine ⟨?_, o1, by omega, bl2⟩
      rw [toRat_of_finite hf]
      have hs : x.sign = false ∨ x.sign = true := by cases x.sign <;> simp
      have hpos : 0 ≤ (x.mant : Rat) * pw x.lsbExp :=
        Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))
      have habs : Rat.abs (if x.sign = true then -((x.mant : Rat) * pw x.lsbExp)
          else (x.mant : Rat) * pw x.lsbExp) = (x.mant : Rat) * pw x.lsbExp := by
        rcases hs with h | h <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
        · exact abs_of_nonneg hpos
        · rw [abs_neg]; exact abs_of_nonneg hpos
      rw [habs, ← c4]
      have hl : x.lsbExp = -1074 := by unfold F64.lsbExp; rw [hb0]; rfl
      rw [hl, Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add]
      congr 1; congr 1; unfold Bias P; omega
    · intro hz
      obtain ⟨d1, d2⟩ := Prod.mk.inj (c6 (hzero.1 hz))
      subst d1; subst d2
      have : hi0bits 0 = 32 := by decide
      simp [this, hb0, Bias, P]
  · have hb0' : (x.bexp != 0) = true := by simpa using hb0
    simp only [hb0', ↓reduceIte]
    have hm : x.mant = 2 ^ 52 + x.frac := by unfold F64.mant; simp [hb0]
    have hm0 : x.mant ≠ 0 := by omega
    have hz : x.isZero = false := by
      cases h : x.isZero
      · rfl
      · exact absurd (hzero.1 h) hm0
    refine ⟨hnorm, ?_, fun h => by rw [hz] at h; cases h⟩
    intro _
    obtain ⟨o1, o2⟩ := c5 hm0
    simp only [Bigint.val]
    have hk : k ≤ 52 := by
      apply Nat.le_of_lt_succ
      apply (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1
      have : 2 ^ k ≤ limbsVal L * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      have := mant_lt x
      omega
    have hp : 2 ^ 52 = 2 ^ (52 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ 53 = 2 ^ (53 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    have hml := mant_lt x
    refine ⟨?_, o1, ?_, ?_⟩
    · rw [toRat_of_finite hf]
      have hs : x.sign = false ∨ x.sign = true := by cases x.sign <;> simp
      have hpos : 0 ≤ (x.mant : Rat) * pw x.lsbExp :=
        Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))
      have habs : Rat.abs (if x.sign = true then -((x.mant : Rat) * pw x.lsbExp)
          else (x.mant : Rat) * pw x.lsbExp) = (x.mant : Rat) * pw x.lsbExp := by
        rcases hs with h | h <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
        · exact abs_of_nonneg hpos
        · rw [abs_neg]; exact abs_of_nonneg hpos
      rw [habs, ← c4]
      have hl : x.lsbExp = (x.bexp : Int) - 1075 := by unfold F64.lsbExp; omega
      rw [hl, Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add]
      congr 1; congr 1; unfold Bias P; omega
    · have e : P - k - 1 = 52 - k := by unfold P; omega
      rw [e]
      apply Nat.le_of_mul_le_mul_right (c := 2 ^ k) _ (Nat.two_pow_pos k)
      rw [← hp]; omega
    · have e : P - k = 53 - k := by unfold P; rfl
      rw [e]
      apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ k)
      rw [← hp2]; omega

/-! ## `b2d` -/

/-- `b2d(a, &e)` returns the leading bits of `a` as a double in `[1, 2)` and the bit length
`e` of the top limb, as the comment at dtoa.c:923 says ("a double plus an exponent"):
with `L = 32 * (wds - 1) + e` the bit length of `a`, the double is `a / 2 ** (L - 1)`
truncated to 52 fraction bits. Precondition: `a` is a nonzero normal Bigint, the
invariant of dtoa.c:291-294 (the source's `Bug("zero y in b2d")` at :935-937 rejects a
zero top limb). -/
def B2dSpec : Prop :=
  ∀ a : Bigint, Normal a → a.val ≠ 0 →
    let r := b2d a
    let L := 32 * (a.wds - 1) + r.2
    r.2 = 32 - hi0bits a.top ∧ 2 ^ (L - 1) ≤ a.val ∧ a.val < 2 ^ L ∧
    r.1.isFinite = true ∧ r.1.sign = false ∧ r.1.bexp = 1023 ∧
    r.1.toRat = ((a.val * 2 ^ 53 / 2 ^ L : Nat) : Rat) * pw (-52)

/-- `(u * 2 ** 32 + v) >> t`, limb by limb. -/
theorem div_split (u v : Nat) {t : Nat} (ht : t ≤ 32) :
    (u * 2 ^ 32 + v) / 2 ^ t = (u / 2 ^ t) * 2 ^ 32 + 2 ^ (32 - t) * (u % 2 ^ t) + v / 2 ^ t := by
  have hp : 2 ^ t * 2 ^ (32 - t) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have hu := Nat.div_add_mod u (2 ^ t)
  have e : u * 2 ^ 32 + v = 2 ^ t * ((u / 2 ^ t) * 2 ^ 32 + 2 ^ (32 - t) * (u % 2 ^ t)) + v := by
    have e1 : u * 2 ^ 32 = (2 ^ t * (u / 2 ^ t) + u % 2 ^ t) * 2 ^ 32 := by rw [hu]
    rw [e1, ← hp]; grind
  rw [e, Nat.mul_add_div (Nat.two_pow_pos t)]

/-- The double `ofBits (Exp_1 * 2 ** 32 + f)` is `(2 ** 52 + f) / 2 ** 52`. -/
theorem bits1023 {f : Nat} (hf : f < 2 ^ 52) :
    (ofBits (2 ^ 52 * 1023 + f)).isFinite = true ∧ (ofBits (2 ^ 52 * 1023 + f)).sign = false ∧
    (ofBits (2 ^ 52 * 1023 + f)).bexp = 1023 ∧
    (ofBits (2 ^ 52 * 1023 + f)).toRat = ((2 ^ 52 + f : Nat) : Rat) * pw (-52) := by
  have hb : (ofBits (2 ^ 52 * 1023 + f)).bits = 2 ^ 52 * 1023 + f := bits_ofBits_of_lt (by omega)
  have he : (ofBits (2 ^ 52 * 1023 + f)).bexp = 1023 := by unfold F64.bexp; rw [hb]; omega
  have hs : (ofBits (2 ^ 52 * 1023 + f)).sign = false := by unfold F64.sign; rw [hb]; simp; omega
  have hfin : (ofBits (2 ^ 52 * 1023 + f)).isFinite = true := by unfold F64.isFinite; rw [he]; rfl
  refine ⟨hfin, hs, he, ?_⟩
  rw [toRat_of_finite hfin, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm : (ofBits (2 ^ 52 * 1023 + f)).mant = 2 ^ 52 + f := by
    unfold F64.mant F64.frac; rw [he, hb]; simp; omega
  have hl : (ofBits (2 ^ 52 * 1023 + f)).lsbExp = -52 := by unfold F64.lsbExp; rw [he]; rfl
  rw [hm, hl]

theorem assemble {v w : Nat} (h1 : 2 ^ 20 ≤ v) :
    (Exp_1 + (v - 2 ^ 20)) * 2 ^ 32 + w = 2 ^ 52 * 1023 + (v * 2 ^ 32 + w - 2 ^ 52) := by
  have : Exp_1 = 1072693248 := rfl
  rw [this]; omega

/-- The branches of `b2d`, dtoa.c:938-956, on the top limb `y` and the next two `n1`, `n2`. -/
def b2dW (y n1 n2 : Nat) : F64 :=
  let k := hi0bits y
  if k < Ebits then
    mkWords (Exp_1 ||| (y / 2 ^ (Ebits - k))) (shl32 y ((32 - Ebits) + k) ||| (n1 / 2 ^ (Ebits - k)))
  else if k - Ebits != 0 then
    mkWords (Exp_1 ||| shl32 y (k - Ebits) ||| (n1 / 2 ^ (32 - (k - Ebits))))
      (shl32 n1 (k - Ebits) ||| (n2 / 2 ^ (32 - (k - Ebits))))
  else mkWords (Exp_1 ||| y) n1

theorem b2d_eq (a : Bigint) :
    b2d a = (b2dW (a.x.reverse.headD 0) (a.x.reverse.getD 1 0) (a.x.reverse.getD 2 0),
      32 - hi0bits (a.x.reverse.headD 0)) := by
  unfold b2d b2dW
  by_cases h : hi0bits (a.x.reverse.headD 0) < Ebits
  · simp only [h, ↓reduceIte]
  · by_cases h' : (hi0bits (a.x.reverse.headD 0) - Ebits != 0) = true
    · simp only [h, h', ↓reduceIte]
    · simp only [h, h', ↓reduceIte, Bool.false_eq_true]

/-- The words `b2d` assembles hold the top 53 of the 96 bits `y`, `n1`, `n2`. -/
theorem b2dW_spec {y n1 n2 : Nat} (hy0 : 0 < y) (hy : y < 2 ^ 32) (h1 : n1 < 2 ^ 32) (h2 : n2 < 2 ^ 32) :
    2 ^ 52 ≤ (y * 2 ^ 64 + n1 * 2 ^ 32 + n2) / 2 ^ (43 - hi0bits y) ∧
    (y * 2 ^ 64 + n1 * 2 ^ 32 + n2) / 2 ^ (43 - hi0bits y) < 2 ^ 53 ∧
    b2dW y n1 n2 = ofBits (2 ^ 52 * 1023 + ((y * 2 ^ 64 + n1 * 2 ^ 32 + n2) / 2 ^ (43 - hi0bits y) - 2 ^ 52)) := by
  obtain ⟨_, hs⟩ := hi0bitsSpec_proven
  obtain ⟨k1, k2, k3⟩ := hs y hy0 hy
  unfold b2dW
  generalize hk : hi0bits y = k at *
  have hylo : 2 ^ (31 - k) ≤ y := by
    have hp : 2 ^ 31 = 2 ^ (31 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    rw [hp] at k2
    exact Nat.le_of_mul_le_mul_right k2 (Nat.two_pow_pos k)
  have hyhi : y < 2 ^ (32 - k) := by
    have hp : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    rw [hp] at k3
    exact Nat.lt_of_mul_lt_mul_right k3
  have hT : (y * 2 ^ 64 + n1 * 2 ^ 32 + n2) = (y * 2 ^ 32 + n1) * 2 ^ 32 + n2 := by grind
  have hT32 : (y * 2 ^ 32 + n1) * 2 ^ 32 + n2 = 2 ^ 32 * (y * 2 ^ 32 + n1) + n2 := by grind
  have hmk : ∀ w0 w1, mkWords w0 w1 = ofBits (w0 * 2 ^ 32 + w1) := fun _ _ => rfl
  unfold Ebits at *
  by_cases hA : k < 11
  · simp only [hA, ↓reduceIte]
    have hp : 2 ^ (11 - k) * 2 ^ 20 = 2 ^ (31 - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ 21 * 2 ^ (11 - k) = 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hp3 : 2 ^ (21 + k) * 2 ^ (11 - k) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
    have hv1 : 2 ^ 20 ≤ y / 2 ^ (11 - k) := by
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2; rw [Nat.mul_comm, hp]; exact hylo
    have hv2 : y / 2 ^ (11 - k) < 2 ^ 21 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2; rw [hp2]; exact hyhi
    have hn : n1 / 2 ^ (11 - k) < 2 ^ (21 + k) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2; rw [hp3]; exact h1
    have e1 : 32 - 11 + k = 21 + k := by omega
    have e2 : 32 - (21 + k) = 11 - k := by omega
    rw [e1, exp1_or hv1 hv2, shl32_eq (by omega), e2, or_add hn, hmk]
    have hM : (y * 2 ^ 64 + n1 * 2 ^ 32 + n2) / 2 ^ (43 - k) =
        y / 2 ^ (11 - k) * 2 ^ 32 + (2 ^ (21 + k) * (y % 2 ^ (11 - k)) + n1 / 2 ^ (11 - k)) := by
      have e3 : 43 - k = 32 + (11 - k) := by omega
      rw [e3, Nat.pow_add, ← Nat.div_div_eq_div_mul, hT, hT32, Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt h2, Nat.add_zero, div_split y n1 (by omega)]
      have e4 : 32 - (11 - k) = 21 + k := by omega
      rw [e4, Nat.add_assoc]
    have hr : 2 ^ (21 + k) * (y % 2 ^ (11 - k)) + n1 / 2 ^ (11 - k) < 2 ^ 32 := by
      have hr0 : y % 2 ^ (11 - k) + 1 ≤ 2 ^ (11 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have := Nat.mul_le_mul_left (2 ^ (21 + k)) hr0
      rw [Nat.mul_add, hp3] at this; omega
    rw [hM]
    generalize y / 2 ^ (11 - k) = v at *
    generalize 2 ^ (21 + k) * (y % 2 ^ (11 - k)) + n1 / 2 ^ (11 - k) = w at *
    exact ⟨by omega, by omega, congrArg ofBits (assemble hv1)⟩
  · simp only [hA, ↓reduceIte]
    by_cases hB : (k - 11 != 0) = true
    · simp only [hB, ↓reduceIte]
      have hk' : 0 < k - 11 := by simp at hB; omega
      generalize hj : k - 11 = j at *
      have hp1 : 2 ^ j * 2 ^ (31 - k) = 2 ^ 20 := by rw [← Nat.pow_add]; congr 1; omega
      have hp2 : 2 ^ j * 2 ^ (32 - k) = 2 ^ 21 := by rw [← Nat.pow_add]; congr 1; omega
      have hp3 : 2 ^ j * 2 ^ (32 - j) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
      have hyj : y % 2 ^ (32 - j) = y := Nat.mod_eq_of_lt (by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show 32 - k ≤ 32 - j by omega); omega)
      have hn1 : n1 / 2 ^ (32 - j) < 2 ^ j := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2; rw [hp3]; exact h1
      have hn2 : n2 / 2 ^ (32 - j) < 2 ^ j := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2; rw [hp3]; exact h2
      rw [shl32_eq (by omega), hyj, Nat.or_assoc, or_add hn1, shl32_eq (by omega), or_add hn2]
      have hv1 : 2 ^ 20 ≤ 2 ^ j * y + n1 / 2 ^ (32 - j) := by
        have := Nat.mul_le_mul_left (2 ^ j) hylo; rw [hp1] at this
        exact Nat.le_trans this (Nat.le_add_right _ _)
      have hv2 : 2 ^ j * y + n1 / 2 ^ (32 - j) < 2 ^ 21 := by
        have := Nat.mul_le_mul_left (2 ^ j) (show y + 1 ≤ 2 ^ (32 - k) from hyhi)
        rw [Nat.mul_add, hp2] at this; omega
      rw [exp1_or hv1 hv2, hmk]
      have hM : (y * 2 ^ 64 + n1 * 2 ^ 32 + n2) / 2 ^ (43 - k) =
          (2 ^ j * y + n1 / 2 ^ (32 - j)) * 2 ^ 32 + (2 ^ j * (n1 % 2 ^ (32 - j)) + n2 / 2 ^ (32 - j)) := by
        have e3 : 43 - k = 32 - j := by omega
        rw [e3, hT, div_split _ n2 (by omega)]
        have e4 : 32 - (32 - j) = j := by omega
        rw [e4]
        have hq : (y * 2 ^ 32 + n1) / 2 ^ (32 - j) = 2 ^ j * y + n1 / 2 ^ (32 - j) := by
          have : y * 2 ^ 32 + n1 = 2 ^ (32 - j) * (2 ^ j * y) + n1 := by rw [← hp3]; grind
          rw [this, Nat.mul_add_div (Nat.two_pow_pos _)]
        have hr : (y * 2 ^ 32 + n1) % 2 ^ (32 - j) = n1 % 2 ^ (32 - j) := by
          have : y * 2 ^ 32 + n1 = 2 ^ (32 - j) * (2 ^ j * y) + n1 := by rw [← hp3]; grind
          rw [this, Nat.mul_add_mod]
        rw [hq, hr, Nat.add_assoc]
      have hr : 2 ^ j * (n1 % 2 ^ (32 - j)) + n2 / 2 ^ (32 - j) < 2 ^ 32 := by
        have hr0 : n1 % 2 ^ (32 - j) + 1 ≤ 2 ^ (32 - j) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have := Nat.mul_le_mul_left (2 ^ j) hr0
        rw [Nat.mul_add, hp3] at this; omega
      rw [hM]
      generalize 2 ^ j * y + n1 / 2 ^ (32 - j) = v at *
      generalize 2 ^ j * (n1 % 2 ^ (32 - j)) + n2 / 2 ^ (32 - j) = w at *
      exact ⟨by omega, by omega, congrArg ofBits (assemble hv1)⟩
    · simp only [hB, Bool.false_eq_true, ↓reduceIte]
      have hk11 : k = 11 := by simp at hB; omega
      subst hk11
      have hv1 : 2 ^ 20 ≤ y := hylo
      have hv2 : y < 2 ^ 21 := hyhi
      rw [exp1_or hv1 hv2, hmk]
      have hM : (y * 2 ^ 64 + n1 * 2 ^ 32 + n2) / 2 ^ (43 - 11) = y * 2 ^ 32 + n1 := by
        (rw [hT, hT32, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h2, Nat.add_zero]) <;> omega
      rw [hM]
      clear hM hT hT32 hs k1 k2 k3
      exact ⟨by omega, by omega, congrArg ofBits (assemble hv1)⟩

theorem getD_lt {l : List Nat} (h : Limbs32 l) (i : Nat) : l.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some v => simpa using h v (List.mem_of_getElem? hi)

/-- `a * 2 ** 53 >> L` is the top 53 bits, read from the three top limbs. -/
theorem key_div {A T R m k : Nat} (h : A * 2 ^ 64 = T * 2 ^ m + R) (hR : R < 2 ^ m) (hk : k ≤ 32) :
    A * 2 ^ 53 / 2 ^ (m + 32 - k) = T / 2 ^ (43 - k) := by
  have e1 : A * 2 ^ 53 / 2 ^ (m + 32 - k) = A * 2 ^ 53 * 2 ^ 11 / (2 ^ (m + 32 - k) * 2 ^ 11) :=
    (Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 11)).symm
  have e2 : A * 2 ^ 53 * 2 ^ 11 = A * 2 ^ 64 := by rw [Nat.mul_assoc, ← Nat.pow_add]
  have e3 : 2 ^ (m + 32 - k) * 2 ^ 11 = 2 ^ m * 2 ^ (43 - k) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e1, e2, e3, ← Nat.div_div_eq_div_mul, h]
  congr 1
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hR, Nat.add_zero]

/-- A limb list read from the top: the three top limbs, then the rest. -/
theorem top3_decomp (y : Nat) (rest : List Nat) :
    limbsVal (y :: rest).reverse * 2 ^ 64 =
      (y * 2 ^ 64 + (y :: rest).getD 1 0 * 2 ^ 32 + (y :: rest).getD 2 0) * 2 ^ (32 * rest.length) +
        limbsVal (rest.drop 2).reverse * 2 ^ 64 := by
  have e0 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]
  match rest with
  | [] =>
    have e1 : limbsVal ([y] : List Nat).reverse = y := by
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, limbsVal_cons, limbsVal_nil,
        Nat.mul_zero, Nat.add_zero]
    have e2 : ([y] : List Nat).getD 1 0 = 0 := rfl
    have e3 : ([y] : List Nat).getD 2 0 = 0 := rfl
    have e4 : 32 * ([] : List Nat).length = 0 := rfl
    have e5 : limbsVal (([] : List Nat).drop 2).reverse = 0 := rfl
    rw [e1, e2, e3, e4, e5, Nat.pow_zero, e0]
    generalize (2 : Nat) ^ 32 = Q
    grind
  | [b1] =>
    have e1 : limbsVal ([y, b1] : List Nat).reverse = b1 + 2 ^ 32 * y := by
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
    have e2 : ([y, b1] : List Nat).getD 1 0 = b1 := rfl
    have e3 : ([y, b1] : List Nat).getD 2 0 = 0 := rfl
    have e4 : 32 * ([b1] : List Nat).length = 32 := rfl
    have e5 : limbsVal (([b1] : List Nat).drop 2).reverse = 0 := rfl
    rw [e1, e2, e3, e4, e5, e0]
    generalize (2 : Nat) ^ 32 = Q
    grind
  | b1 :: b2 :: r =>
    have e1 : limbsVal (y :: b1 :: b2 :: r).reverse = limbsVal r.reverse +
        2 ^ (32 * r.length) * b2 + 2 ^ (32 * r.length) * 2 ^ 32 * b1 +
        2 ^ (32 * r.length) * (2 ^ 32 * 2 ^ 32) * y := by
      rw [reverse_val, reverse_val, reverse_val]
      have l1 : (b1 :: b2 :: r).length = r.length + 2 := rfl
      have l2 : (b2 :: r).length = r.length + 1 := rfl
      have p1 : 2 ^ (32 * (r.length + 1)) = 2 ^ (32 * r.length) * 2 ^ 32 := by
        rw [← Nat.pow_add]; congr 1 <;> omega
      have p2 : 2 ^ (32 * (r.length + 2)) = 2 ^ (32 * r.length) * (2 ^ 32 * 2 ^ 32) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1 <;> omega
      rw [l1, l2, p1, p2]
    have e2 : (y :: b1 :: b2 :: r).getD 1 0 = b1 := rfl
    have e3 : (y :: b1 :: b2 :: r).getD 2 0 = b2 := rfl
    have e4 : 2 ^ (32 * (b1 :: b2 :: r).length) = 2 ^ (32 * r.length) * (2 ^ 32 * 2 ^ 32) := by
      have l1 : (b1 :: b2 :: r).length = r.length + 2 := rfl
      rw [l1, ← Nat.pow_add, ← Nat.pow_add]; congr 1 <;> omega
    have e5 : (b1 :: b2 :: r).drop 2 = r := rfl
    rw [e1, e2, e3, e4, e5, e0]
    generalize (2 : Nat) ^ (32 * r.length) = P
    generalize (2 : Nat) ^ 32 = Q
    grind

theorem b2dSpec_proven : B2dSpec := by
  intro a ha h0
  obtain ⟨htop0, _, bl1, bl2⟩ := bitlen ha h0
  rw [b2d_eq]
  cases hr : a.x.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.1 hr) ha.ne
  | cons y rest =>
    have hx : a.x = (y :: rest).reverse := by rw [← hr]; simp
    have htop : a.top = y := by unfold Bigint.top; rw [top_eq_head, hr]; rfl
    have hl : Limbs32 (y :: rest) := by
      have := limbs32_reverse ha.limbs; rwa [hr] at this
    have hy : y < 2 ^ 32 := hl y (by simp)
    have hy0 : 0 < y := by rw [htop] at htop0; omega
    have hn1 := getD_lt hl 1
    have hn2 := getD_lt hl 2
    simp only [List.headD_cons]
    obtain ⟨m1, m2, m3⟩ := b2dW_spec hy0 hy hn1 hn2
    rw [m3]
    obtain ⟨f1, f2, f3, f4⟩ := bits1023 (f := (y * 2 ^ 64 + (y :: rest).getD 1 0 * 2 ^ 32 +
      (y :: rest).getD 2 0) / 2 ^ (43 - hi0bits y) - 2 ^ 52) (by omega)
    rw [htop] at bl1 bl2 ⊢
    have hw : a.wds = rest.length + 1 := by unfold Bigint.wds; rw [hx]; simp
    have hk := (hi0bitsSpec_proven.2 y hy0 hy).1
    have eL : 32 * (a.wds - 1) + (32 - hi0bits y) = 32 * a.wds - hi0bits y := by omega
    rw [eL]
    refine ⟨rfl, by omega, bl2, f1, f2, f3, ?_⟩
    rw [f4]
    -- the value from the top three limbs
    have hdec : a.val * 2 ^ 64 = (y * 2 ^ 64 + (y :: rest).getD 1 0 * 2 ^ 32 + (y :: rest).getD 2 0) *
        2 ^ (32 * (a.wds - 1)) + limbsVal (rest.drop 2).reverse * 2 ^ 64 := by
      unfold Bigint.val
      rw [hx, hw, Nat.add_sub_cancel]
      exact top3_decomp y rest
    have hR : limbsVal (rest.drop 2).reverse * 2 ^ 64 < 2 ^ (32 * (a.wds - 1)) := by
      have hl2 : Limbs32 (rest.drop 2).reverse := fun d hd =>
        hl d (List.mem_cons_of_mem _ (List.mem_of_mem_drop (List.mem_reverse.1 hd)))
      have := limbsVal_lt _ hl2
      simp only [List.length_reverse, List.length_drop] at this
      by_cases h2 : 2 ≤ rest.length
      · have e : 32 * (a.wds - 1) = 32 * (rest.length - 2) + 64 := by rw [hw]; omega
        rw [e, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
      · have : rest.drop 2 = [] := List.drop_eq_nil_of_le (by omega)
        rw [this]
        simp only [List.reverse_nil, limbsVal_nil, Nat.zero_mul]
        exact Nat.two_pow_pos _
    have e : 32 * a.wds - hi0bits y = 32 * (a.wds - 1) + 32 - hi0bits y := by omega
    have hN : 2 ^ 52 + ((y * 2 ^ 64 + (y :: rest).getD 1 0 * 2 ^ 32 + (y :: rest).getD 2 0) /
        2 ^ (43 - hi0bits y) - 2 ^ 52) = a.val * 2 ^ 53 / 2 ^ (32 * a.wds - hi0bits y) := by
      rw [e, key_div hdec hR (by omega)]
      omega
    rw [hN]

/-! ## `quorem` -/

/-- `quorem(b, S)` returns the quotient digit `b / S` and leaves `b % S` in `b`, under the
precondition of the comment at dtoa.c:1137-1139: the quotient is below 10, and `S` is
normalized so that bit 27 is the top bit of its top limb. `b` and `S` are Bigints
(dtoa.c:291-294: 32-bit limbs, a nonzero top limb unless there is one limb; `b` may also
have the zero limbs `quorem` itself leaves). The remainder keeps 32-bit limbs and a nonzero
top limb unless it has at most one limb. When `S` has one limb and the remainder is zero,
the trim at dtoa.c:1177-1179 or :1199-1201 sets `b->wds` to `0`, below the `wds >= 1`
of dtoa.c:293; every later reader of `b` (`multadd`, `lshift`, `cmp`, and the tests
`!b->x[0] && b->wds <= 1`) treats that as zero, so this states only what is kept. -/
def QuoremSpec : Prop :=
  ∀ b S : Bigint, Limbs32 b.x → (b.wds ≤ 1 ∨ b.top ≠ 0) → Normal S →
    2 ^ 27 ≤ S.top → S.top < 2 ^ 28 → b.val < 10 * S.val →
    let r := quorem b S
    r.1 = b.val / S.val ∧ r.2.val = b.val % S.val ∧
      Limbs32 r.2.x ∧ (r.2.wds ≤ 1 ∨ r.2.top ≠ 0)

theorem getLastD_eq_getD (x : List Nat) : x.getLastD 0 = x.getD (x.length - 1) 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

theorem split_top (x : List Nat) (m : Nat) (hm : x.length = m + 1) (hl : Limbs32 x) :
    limbsVal x = limbsVal (x.take m) + 2 ^ (32 * m) * x.getD m 0 ∧ limbsVal (x.take m) < 2 ^ (32 * m) := by
  have hx : x = x.take m ++ [x.getD m 0] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
  have ht : (x.take m).length = m := by simp; omega
  have hlt : Limbs32 (x.take m) := fun d hd => hl d (List.mem_of_mem_take hd)
  constructor
  · conv => lhs; rw [hx]
    rw [limbsVal_append, ht]; simp [limbsVal]
  · have := limbsVal_lt _ hlt; rwa [ht] at this

/-- One limb step of the subtraction loops of `quorem`. -/
theorem quorem_step (b t br : Nat) (hb : b < 2 ^ 32) (ht : t < 2 ^ 32) (hbr : br ≤ 1) :
    (b + 2 ^ 64 - t - br) % 2 ^ 64 % 2 ^ 32 + t + br =
      b + 2 ^ 32 * ((b + 2 ^ 64 - t - br) % 2 ^ 64 / 2 ^ 32 % 2) ∧
    (b + 2 ^ 64 - t - br) % 2 ^ 64 / 2 ^ 32 % 2 ≤ 1 := by
  omega

/-- The subtraction loops of `quorem` compute `b - q * S`, modulo `2 ** (32 * n)`: the
dropped final carry and borrow are `K`. -/
theorem quoremSub_val (q : Nat) : ∀ (ss bs : List Nat) (c br : Nat), ss.length = bs.length →
    Limbs32 ss → Limbs32 bs → br ≤ 1 →
    (∃ K : Nat, limbsVal (quoremSub q ss bs c br) + q * limbsVal ss + c + br =
      limbsVal bs + 2 ^ (32 * bs.length) * K) ∧
    Limbs32 (quoremSub q ss bs c br) ∧ (quoremSub q ss bs c br).length = bs.length := by
  intro ss
  induction ss with
  | nil =>
    intro bs c br hlen _ _ _
    have : bs = [] := List.length_eq_zero_iff.1 (by simpa using hlen.symm)
    subst this
    have e : quoremSub q [] [] c br = [] := rfl
    rw [e]
    refine ⟨⟨c + br, ?_⟩, (fun d hd => nomatch hd), rfl⟩
    simp only [limbsVal_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    omega
  | cons s ss ih =>
    intro bs c br hlen hls hlb hbr
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hs : s < 2 ^ 32 := hls s (by simp)
      have hb : b < 2 ^ 32 := hlb b (by simp)
      have hls' : Limbs32 ss := fun d hd => hls d (by simp [hd])
      have hlb' : Limbs32 bs := fun d hd => hlb d (by simp [hd])
      rw [quoremSub]
      generalize hys : s * q + c = ys
      have ht : ys % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      obtain ⟨st1, st2⟩ := quorem_step b (ys % 2 ^ 32) br hb ht hbr
      generalize (b + 2 ^ 64 - ys % 2 ^ 32 - br) % 2 ^ 64 = y at *
      obtain ⟨⟨K, hK⟩, hl2, hlen2⟩ := ih bs (ys / 2 ^ 32) (y / 2 ^ 32 % 2) hlen hls' hlb' st2
      refine ⟨⟨K, ?_⟩, ?_, by simp [hlen2]⟩
      · simp only [limbsVal_cons, List.length_cons]
        have hy := Nat.div_add_mod ys (2 ^ 32)
        have e : 2 ^ (32 * (bs.length + 1)) = 2 ^ 32 * 2 ^ (32 * bs.length) := by
          rw [← Nat.pow_add]; congr 1 <;> omega
        rw [e]
        generalize y % 2 ^ 32 = A at *
        generalize ys % 2 ^ 32 = B at *
        generalize y / 2 ^ 32 % 2 = C at *
        generalize ys / 2 ^ 32 = D at *
        generalize limbsVal (quoremSub q ss bs D C) = R at *
        generalize (2 : Nat) ^ (32 * bs.length) = P at *
        generalize (2 : Nat) ^ 32 = W at *
        have hK' : W * (R + q * limbsVal ss + D + C) = W * (limbsVal bs + P * K) := by rw [hK]
        grind
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact Nat.mod_lt _ (by decide)
        · exact hl2 d hd

/-- `quoremSub` is the exact difference when it fits. -/
theorem quoremSub_exact {q : Nat} {ss bs : List Nat} (hlen : ss.length = bs.length)
    (hls : Limbs32 ss) (hlb : Limbs32 bs) (hle : q * limbsVal ss ≤ limbsVal bs) :
    limbsVal (quoremSub q ss bs 0 0) = limbsVal bs - q * limbsVal ss ∧
    Limbs32 (quoremSub q ss bs 0 0) ∧ (quoremSub q ss bs 0 0).length = bs.length := by
  obtain ⟨⟨K, hK⟩, hl, hlen2⟩ := quoremSub_val q ss bs 0 0 hlen hls hlb (by omega)
  refine ⟨?_, hl, hlen2⟩
  have hu := limbsVal_lt _ hl
  rw [hlen2] at hu
  generalize limbsVal (quoremSub q ss bs 0 0) = u at *
  generalize q * limbsVal ss = Q at *
  generalize (2 : Nat) ^ (32 * bs.length) = M at *
  by_cases hK0 : K = 0
  · subst hK0; omega
  · have : M ≤ M * K := Nat.le_mul_of_pos_right M (by omega)
    omega

theorem zeroScan_le (x : List Nat) : ∀ j, zeroScan x j ≤ j := by
  intro j
  induction j with
  | zero => simp [zeroScan]
  | succ j ih =>
    unfold zeroScan
    split
    · omega
    · omega

theorem limbsVal_take_of_zero (x : List Nat) (k : Nat) (hz : ∀ i, k ≤ i → x.getD i 0 = 0) :
    limbsVal (x.take k) = limbsVal x := by
  have hd : x.drop k = List.replicate (x.drop k).length 0 := by
    apply List.eq_replicate_iff.2
    refine ⟨rfl, fun d hd => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
    have := hz (k + i) (by omega)
    rw [List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hi; omega)] at this
    simpa using this
  conv => rhs; rw [← List.take_append_drop k x, hd]
  rw [limbsVal_append_zero]

/-- The trim of `quorem` keeps the value and leaves a nonzero top limb, or at most one limb. -/
theorem zeroScan_spec (x : List Nat) : ∀ j, j < x.length → (∀ i, j ≤ i → x.getD i 0 = 0) →
    limbsVal (x.take (zeroScan x j)) = limbsVal x ∧
    ((x.take (zeroScan x j)).length ≤ 1 ∨ (x.take (zeroScan x j)).getLastD 0 ≠ 0) := by
  intro j
  induction j with
  | zero =>
    intro _ hz
    simp only [zeroScan, List.take_zero, List.length_nil]
    refine ⟨?_, Or.inl (by omega)⟩
    rw [← limbsVal_take_of_zero x 0 hz]
    simp
  | succ j ih =>
    intro hj hz
    unfold zeroScan
    by_cases hc : (0 < j && x.getD j 0 == 0) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      apply ih (by omega)
      intro i hi
      by_cases h : i = j
      · subst h; exact hc.2
      · exact hz i (by omega)
    · have hc' : (0 < j && x.getD j 0 == 0) = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      refine ⟨limbsVal_take_of_zero x (j + 1) hz, ?_⟩
      by_cases hj0 : j = 0
      · left; simp; omega
      · right
        have hxj : x.getD j 0 ≠ 0 := by
          intro h; apply hc; rw [h]; simp; omega
        have hlen : (x.take (j + 1)).length = j + 1 := by simp; omega
        rw [getLastD_eq_getD, hlen, Nat.add_sub_cancel]
        have : (x.take (j + 1)).getD j 0 = x.getD j 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; simp
        rw [this]; exact hxj

theorem quoremTrim_spec {x : List Nat} {n : Nat} (hlen : x.length = n + 1) (hl : Limbs32 x) :
    limbsVal (quoremTrim x n).2 = limbsVal x ∧ Limbs32 (quoremTrim x n).2 ∧
    ((quoremTrim x n).2.length ≤ 1 ∨ (quoremTrim x n).2.getLastD 0 ≠ 0) ∧
    (((quoremTrim x n).1 = n ∧ (quoremTrim x n).2 = x) ∨
      ((quoremTrim x n).2.length = (quoremTrim x n).1 ∧ (quoremTrim x n).1 ≤ n)) := by
  unfold quoremTrim
  by_cases h : (x.getD n 0 == 0) = true
  · simp only [h, ↓reduceIte]
    have h0 : x.getD n 0 = 0 := by simpa using h
    obtain ⟨z1, z2⟩ := zeroScan_spec x n (by omega) (by
      intro i hi
      by_cases hin : i = n
      · subst hin; exact h0
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hle := zeroScan_le x n
    refine ⟨z1, fun d hd => hl d (List.mem_of_mem_take hd), z2, Or.inr ⟨by simp; omega, hle⟩⟩
  · have h' : (x.getD n 0 == 0) = false := by simpa using h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, by simpa using hl, Or.inr ?_, Or.inl (by simp)⟩
    show x.getLastD 0 ≠ 0
    rw [getLastD_eq_getD, hlen, Nat.add_sub_cancel]
    simpa using h

/-- `cmp` against a normal `S`, for a `b` that may have no limbs. -/
theorem cmp_sign {b S : Bigint} (hbl : Limbs32 b.x) (hbt : b.wds ≤ 1 ∨ b.top ≠ 0) (hS : Normal S)
    (hS0 : S.val ≠ 0) : (0 ≤ cmp b S → S.val ≤ b.val) ∧ (cmp b S < 0 → b.val < S.val) := by
  by_cases hb : b.x = []
  · have hv : b.val = 0 := by unfold Bigint.val; rw [hb]; rfl
    have hw : b.wds = 0 := by unfold Bigint.wds; rw [hb]; rfl
    have hSw : 0 < S.wds := List.length_pos_iff.2 hS.ne
    have hc : cmp b S = (b.wds : Int) - S.wds := by
      unfold cmp; have : ((b.wds : Int) - S.wds != 0) = true := by simp; omega
      simp [this]
    rw [hc, hv, hw]
    exact ⟨fun h => by omega, fun _ => by omega⟩
  · have hb' : Normal b := ⟨hbl, hb, by
      rcases hbt with h | h
      · left; have := List.length_pos_iff.2 hb; unfold Bigint.wds at *; omega
      · right; exact h⟩
    obtain ⟨c1, _, c3⟩ := cmpSpec_proven b S hb' hS
    refine ⟨fun h => ?_, fun h => c1.1 h⟩
    rcases Int.lt_or_eq_of_le h with h | h
    · exact Nat.le_of_lt (c3.1 h)
    · have := (cmpSpec_proven b S hb' hS).2.1.1 h.symm; omega

/-- The estimate `q = top(b) / (top(S) + 1)` at dtoa.c:1159 is the quotient or one less. -/
theorem quorem_estimate {bl bt sl st W : Nat} (hbl : bl < W) (hsl : sl < W) (h27 : 2 ^ 27 ≤ st)
    (hlt : bl + W * bt < 10 * (sl + W * st)) :
    bt / (st + 1) * (sl + W * st) ≤ bl + W * bt ∧ bl + W * bt < (bt / (st + 1) + 2) * (sl + W * st) := by
  have hd := Nat.div_add_mod bt (st + 1)
  have hr := Nat.mod_lt bt (show 0 < st + 1 by omega)
  generalize bt / (st + 1) = q0 at *
  generalize bt % (st + 1) = r0 at *
  subst hd
  have h1 : q0 * sl ≤ q0 * W := Nat.mul_le_mul_left _ (by omega)
  have i1 : q0 * (sl + W * st) ≤ bl + W * ((st + 1) * q0 + r0) := by
    have e1 : q0 * (sl + W * st) = q0 * sl + W * st * q0 := by grind
    have e2 : W * ((st + 1) * q0 + r0) = W * st * q0 + q0 * W + W * r0 := by grind
    rw [e1, e2]; omega
  refine ⟨i1, ?_⟩
  have hq : q0 < 10 := by
    have : q0 * (sl + W * st) < 10 * (sl + W * st) := Nat.lt_of_le_of_lt i1 hlt
    exact Nat.lt_of_mul_lt_mul_right this
  have h2 : W * (q0 + 1) ≤ W * st := Nat.mul_le_mul_left _ (by omega)
  have h3 : W * r0 ≤ W * st := Nat.mul_le_mul_left _ (by omega)
  have e1 : W * ((st + 1) * q0 + r0) = W * st * q0 + W * (q0 + 1) - W + W * r0 := by
    have : W * (q0 + 1) = W * q0 + W := by grind
    rw [this]; grind
  have e2 : (q0 + 2) * (sl + W * st) = (q0 + 2) * sl + W * st * q0 + 2 * (W * st) := by grind
  rw [e1, e2]
  have : W ≤ W * (q0 + 1) := Nat.le_mul_of_pos_right W (by omega)
  omega

theorem quoremSpec_proven : QuoremSpec := by
  intro b S hbl hbt hS h27 h28 hlt
  have hn : 0 < S.wds := List.length_pos_iff.2 hS.ne
  obtain ⟨sp1, sp2⟩ := split_top S.x (S.wds - 1) (by have : S.wds = S.x.length := rfl; omega) hS.limbs
  have hst : S.x.getD (S.wds - 1) 0 = S.top := by
    unfold Bigint.top; rw [getLastD_eq_getD]; rfl
  rw [hst] at sp1
  have hSv : S.val = limbsVal (S.x.take (S.wds - 1)) + 2 ^ (32 * (S.wds - 1)) * S.top := sp1
  have hS0 : S.val ≠ 0 := by
    have : 0 < 2 ^ (32 * (S.wds - 1)) * S.top := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    omega
  -- `b` has at most as many limbs as `S`
  have hW : 2 ^ (32 * S.wds) = 2 ^ (32 * (S.wds - 1)) * 2 ^ 32 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hbW : b.val < 2 ^ (32 * S.wds) := by
    rw [hW]
    have : S.val < 2 ^ (32 * (S.wds - 1)) * 2 ^ 28 := by
      have := Nat.mul_le_mul_left (2 ^ (32 * (S.wds - 1))) (show S.top + 1 ≤ 2 ^ 28 from h28)
      rw [Nat.mul_add] at this; omega
    have h2 : 2 ^ (32 * (S.wds - 1)) * 2 ^ 28 * 10 ≤ 2 ^ (32 * (S.wds - 1)) * 2 ^ 32 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by decide)
    omega
  have hbw : b.wds ≤ S.wds := by
    by_cases h : b.wds ≤ 1
    · omega
    · have hb' : Normal b := ⟨hbl, by intro h0; unfold Bigint.wds at h; rw [h0] at h; simp at h,
        Or.inr (hbt.resolve_left h)⟩
      have h1 := top_lower hb' (by omega)
      apply Nat.le_of_not_lt; intro hlt'
      have : 2 ^ (32 * S.wds) ≤ 2 ^ (32 * (b.wds - 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  unfold quorem
  by_cases hw : b.wds < S.wds
  · simp only [hw, ↓reduceIte]
    have hlt' : b.val < S.val := by
      have h1 : b.val < 2 ^ (32 * b.wds) := limbsVal_lt b.x hbl
      have h2 : 2 ^ (32 * b.wds) ≤ 2 ^ (32 * (S.wds - 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (32 * (S.wds - 1)) ≤ 2 ^ (32 * (S.wds - 1)) * S.top :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact ⟨(Nat.div_eq_of_lt hlt').symm, (Nat.mod_eq_of_lt hlt').symm, hbl, hbt⟩
  · simp only [hw, ↓reduceIte]
    have hw' : b.wds = S.wds := by omega
    generalize hm : S.wds - 1 = m at *
    have hbl1 : b.x.length = m + 1 := by have : b.wds = b.x.length := rfl; omega
    have hSl1 : S.x.length = m + 1 := by have : S.wds = S.x.length := rfl; omega
    obtain ⟨bp1, bp2⟩ := split_top b.x m hbl1 hbl
    have hbv : b.val = limbsVal (b.x.take m) + 2 ^ (32 * m) * b.x.getD m 0 := bp1
    obtain ⟨e1, e2⟩ := quorem_estimate (bl := limbsVal (b.x.take m)) (bt := b.x.getD m 0)
      (sl := limbsVal (S.x.take m)) (st := S.top) bp2 sp2 h27 (by rw [← hbv, ← hSv]; exact hlt)
    rw [← hbv, ← hSv] at e1 e2
    rw [hst]
    generalize b.x.getD m 0 / (S.top + 1) = q0 at *
    -- the first subtraction and trim
    have blk : ∃ n1 : Nat, ∃ b1 : Bigint,
        (if (q0 != 0) = true then
          ((quoremTrim (quoremSub q0 S.x b.x 0 0) m).1,
            { b with x := (quoremTrim (quoremSub q0 S.x b.x 0 0) m).2 })
        else (m, b)) = (n1, b1) ∧
        b1.val = b.val - q0 * S.val ∧ Limbs32 b1.x ∧ (b1.wds ≤ 1 ∨ b1.top ≠ 0) ∧
        ((n1 = m ∧ b1.wds = m + 1) ∨ b1.wds ≤ m) := by
      by_cases hq : q0 = 0
      · subst hq
        refine ⟨m, b, by simp, by simp, hbl, hbt, Or.inl ⟨rfl, by unfold Bigint.wds; exact hbl1⟩⟩
      · have hq' : (q0 != 0) = true := by simpa using hq
        simp only [hq', ↓reduceIte]
        obtain ⟨x1, x2, x3⟩ := quoremSub_exact (q := q0) (by rw [hSl1, hbl1]) hS.limbs hbl e1
        rw [hbl1] at x3
        obtain ⟨t1, t2, t3, t4⟩ := quoremTrim_spec x3 x2
        refine ⟨_, _, rfl, ?_, t2, ?_, ?_⟩
        · show limbsVal _ = _
          rw [t1, x1]; rfl
        · rcases t3 with h | h
          · left; exact h
          · right; exact h
        · rcases t4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; refine ⟨h1, ?_⟩
            show (quoremTrim (quoremSub q0 S.x b.x 0 0) m).2.length = m + 1
            rw [h2, x3]
          · right
            show (quoremTrim (quoremSub q0 S.x b.x 0 0) m).2.length ≤ m
            omega
    obtain ⟨n1, b1, hb1, v1, l1, t1, w1⟩ := blk
    rw [hb1]
    simp only
    obtain ⟨cg, cl⟩ := cmp_sign l1 t1 hS hS0
    by_cases hc : 0 ≤ cmp b1 S
    · simp only [hc, ↓reduceIte]
      have hge := cg hc
      have hw1 : n1 = m ∧ b1.wds = m + 1 := by
        rcases w1 with h | h
        · exact h
        · exfalso
          have : cmp b1 S = (b1.wds : Int) - S.wds := by
            unfold cmp; have : ((b1.wds : Int) - S.wds != 0) = true := by simp; omega
            simp [this]
          omega
      obtain ⟨hn1, hb1w⟩ := hw1
      subst hn1
      have hb1l : b1.x.length = n1 + 1 := hb1w
      obtain ⟨x1, x2, x3⟩ := quoremSub_exact (q := 1) (by rw [hSl1, hb1l]) hS.limbs l1
        (by rw [Nat.one_mul]; exact hge)
      rw [hb1l] at x3
      obtain ⟨t1', t2', t3', _⟩ := quoremTrim_spec x3 x2
      have hv : b.val - q0 * S.val - S.val < S.val := by
        have := e2; rw [Nat.add_mul] at this; omega
      have hq1 : b.val / S.val = q0 + 1 := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [Nat.succ_mul, Nat.add_mul, Nat.one_mul]; omega
      refine ⟨hq1.symm, ?_, t2', ?_⟩
      · show limbsVal _ = _
        rw [t1', x1, Nat.one_mul, Nat.mod_eq_sub_mul_div, hq1]
        change b1.val - S.val = _
        rw [v1, Nat.mul_comm S.val, Nat.add_mul, Nat.one_mul]; omega
      · rcases t3' with h | h
        · left; exact h
        · right; exact h
    · simp only [hc, ↓reduceIte]
      have hlt1 := cl (by omega)
      have hq1 : b.val / S.val = q0 := by
        apply Nat.div_eq_of_lt_le
        · exact e1
        · rw [Nat.succ_mul]; omega
      refine ⟨hq1.symm, ?_, l1, t1⟩
      rw [v1, Nat.mod_eq_sub_mul_div, hq1, Nat.mul_comm]

/-! ## `ratio` -/

/-- `ratio(a, b)` is `a / b` within 2.5 ulps of the result, as the comment at dtoa.c:1084-1085
says. Precondition: `a` and `b` are nonzero Bigints (dtoa.c:291-294) whose quotient lies
strictly between `2 ** -1023` and `2 ** 1023`. That keeps the bit-length difference
`k = ka - kb + 32 * (a->wds - b->wds)` of dtoa.c:1095 within `[-1023, 1023]`, the range in
which `word0(&da) += k*Exp_msk1` (:1097) or `word0(&db) += k*Exp_msk1` (:1100) stays inside
the exponent field of a double in `[1, 2)`; past it the add carries into the sign bit, and
for `|k| >= 2048` the `int` product overflows. The one caller, dtoa.c:1978, compares the
result with `2.`. -/
def RatioBound : Prop :=
  ∀ a b : Bigint, Normal a → Normal b → a.val ≠ 0 → b.val ≠ 0 →
    a.val < 2 ^ 1023 * b.val → b.val < 2 ^ 1023 * a.val →
    (ratio a b).isFinite = true ∧
    Rat.abs ((ratio a b).toRat - (a.val : Rat) / b.val) ≤ 5 / 2 * pw (ratio a b).lsbExp

/-- `word0(&d) += j*Exp_msk1` on a double in `[1, 2)` multiplies it by `2 ** j`. -/
theorem scale_exp {x : F64} (hs : x.sign = false) (hb : x.bexp = 1023) {j : Nat} (hj : j ≤ 1023) :
    (setWord0 x (word0 x + j * Exp_msk1)).isFinite = true ∧
    (setWord0 x (word0 x + j * Exp_msk1)).isZero = false ∧
    (setWord0 x (word0 x + j * Exp_msk1)).toRat = x.toRat * pw j := by
  obtain ⟨h1, h2, h3⟩ := word_parts x
  simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
  have hfl := frac_lt x
  have hw : word0 x + j * Exp_msk1 = (1023 + j) * 2 ^ 20 + x.frac / 2 ^ 32 := by
    rw [h1, hb]; unfold Exp_msk1; omega
  have hbits : (setWord0 x (word0 x + j * Exp_msk1)).bits = (1023 + j) * 2 ^ 52 + x.frac := by
    unfold setWord0 mkWords
    rw [hw, h2, bits_ofBits]
    have : (1023 + j) * 2 ^ 20 + x.frac / 2 ^ 32 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  generalize setWord0 x (word0 x + j * Exp_msk1) = y at *
  have hbe : y.bexp = 1023 + j := by
    show (y.bits / 2 ^ 52) % 2048 = _; rw [hbits]; omega
  have hfr : y.frac = x.frac := by show y.bits % 2 ^ 52 = _; rw [hbits]; omega
  have hsg : y.sign = false := by unfold F64.sign; rw [hbits]; simp; omega
  have hfin : y.isFinite = true := by unfold F64.isFinite; rw [hbe]; simp; omega
  have hxf : x.isFinite = true := by unfold F64.isFinite; rw [hb]; rfl
  refine ⟨hfin, by unfold F64.isZero; rw [hbe]; simp, ?_⟩
  rw [toRat_of_finite hfin, toRat_of_finite hxf, hsg, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm : y.mant = x.mant := by unfold F64.mant; rw [hbe, hb, hfr]; simp
  have hl : y.lsbExp = x.lsbExp + j := by unfold F64.lsbExp; rw [hbe, hb]; omega
  rw [hm, hl, pw_add, Rat.mul_assoc]

/-- Round to nearest is within half a grid step `2 ** g` of `q`, and the result has a grid at
least that fine, when `q` is below `2 ** (g + 53)` and either at least `2 ** (g + 52)` or in
the subnormal grid. -/
theorem ofRat_window {q : Rat} {g : Int} (hq : 0 < q) (hg : -1074 ≤ g)
    (hlo : g = -1074 ∨ pw (g + 52) ≤ q) (hhi : q < pw (g + 53)) (hlim : q < overflowLimit) :
    (ofRat q).isFinite = true ∧ Rat.abs (q - (ofRat q).toRat) ≤ pw g / 2 ∧
      g ≤ (ofRat q).lsbExp := by
  have hfin : (ofRat q).isFinite = true :=
    (ofRat_isFinite q).2 (by rw [abs_of_nonneg (Rat.le_of_lt hq)]; exact hlim)
  have hu := pw_pos g
  have hrep : ∀ N : Nat, N ≤ 2 ^ 53 → Rep binary64 ((N : Rat) * pw g) := by
    intro N hN
    by_cases hN' : N < 2 ^ 53
    · exact ⟨N, g, hN', by simp [Fmt.etiny, binary64]; omega, Or.inl rfl⟩
    · have hN2 : N = 2 ^ 52 * 2 := by omega
      refine ⟨2 ^ 52, g + 1, by decide, by simp [Fmt.etiny, binary64]; omega, Or.inl ?_⟩
      rw [hN2, Rat.natCast_mul, pw_succ]; grind
  have hnear := fun y (hy : Rep binary64 y) => ofRat_nearest_rep q hfin hy
  generalize (ofRat q) = c at *
  refine ⟨hfin, ?_, ?_⟩
  · have hs : q / pw g * pw g = q := Rat.div_mul_cancel (pw_ne g)
    generalize q / pw g = sq at hs
    have hsq0 : 0 ≤ sq := by
      have h0 : 0 * pw g < sq * pw g := by rw [hs]; simpa using hq
      exact Rat.le_of_lt (Rat.lt_of_mul_lt_mul_right h0 (Rat.le_of_lt hu))
    have ht1 : (sq.floor : Rat) ≤ sq := Rat.floor_le sq
    have ht2 : sq < ((sq.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one sq
    have ht0 : 0 ≤ sq.floor := Rat.le_floor_iff.2 (by simpa using hsq0)
    have hsq53 : sq < 2 ^ 53 := by
      have : sq * pw g < pw 53 * pw g := by rw [hs, ← pw_add, Int.add_comm]; exact hhi
      have := Rat.lt_of_mul_lt_mul_right this (Rat.le_of_lt hu)
      rwa [show pw 53 = ((2 ^ 53 : Nat) : Rat) from pw_natCast 53] at this
    generalize sq.floor = t at *
    obtain ⟨N, rfl⟩ : ∃ N : Nat, t = N := ⟨t.toNat, by omega⟩
    have hN : N < 2 ^ 53 := by
      have : (N : Rat) < ((2 ^ 53 : Nat) : Rat) := by
        have : ((N : Int) : Rat) < ((2 ^ 53 : Nat) : Rat) := by grind
        rw [Rat.intCast_natCast] at this; exact this
      exact_mod_cast this
    rw [Rat.intCast_natCast] at ht1
    have ht2' : sq < (N : Rat) + 1 := by
      have : ((N : Int) + 1 : Int) = ((N + 1 : Nat) : Int) := by omega
      rw [this, Rat.intCast_natCast] at ht2; exact_mod_cast ht2
    have n1 := hnear _ (hrep N (by omega))
    have n2 := hnear _ (hrep (N + 1) (by omega))
    have d1 : q - (N : Rat) * pw g = (sq - N) * pw g := by rw [← hs]; grind
    have d2 : q - ((N + 1 : Nat) : Rat) * pw g = -(((N : Rat) + 1 - sq) * pw g) := by
      rw [← hs]; push_cast; grind
    rw [d1, abs_of_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt hu))] at n1
    rw [d2, abs_neg, abs_of_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt hu))] at n2
    by_cases hh : sq - N ≤ 1 / 2
    · have := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt hu)
      grind
    · have hh' : (N : Rat) + 1 - sq ≤ 1 / 2 := by grind
      have := Rat.mul_le_mul_of_nonneg_right hh' (Rat.le_of_lt hu)
      grind
  · rcases hlo with h | h
    · rw [h]; exact lsbExp_ge c
    · have n0 := hnear _ (hrep (2 ^ 52) (by decide))
      have e52 : ((2 ^ 52 : Nat) : Rat) * pw g = pw (g + 52) := by
        rw [← pw_natCast, ← pw_add, Int.add_comm]; rfl
      rw [e52, abs_of_nonneg (by grind : (0 : Rat) ≤ q - pw (g + 52))] at n0
      have hc : pw (g + 52) ≤ c.toRat := by
        by_cases hcq : q ≤ c.toRat
        · exact Rat.le_trans h hcq
        · rw [abs_of_nonneg (by grind : (0 : Rat) ≤ q - c.toRat)] at n0; grind
      rw [toRat_of_finite hfin] at hc
      have hm := mant_lt c
      have hmr : (c.mant : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast hm
      have hv : (c.mant : Rat) * pw c.lsbExp < pw (c.lsbExp + 53) := by
        have p53 : pw 53 = ((2 ^ 53 : Nat) : Rat) := pw_natCast 53
        rw [pw_add, p53, Rat.mul_comm (pw c.lsbExp)]
        exact Rat.mul_lt_mul_of_pos_right hmr (pw_pos _)
      have hv0 : 0 ≤ (c.mant : Rat) * pw c.lsbExp :=
        Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))
      apply Int.not_lt.1
      intro hlt
      have hle : pw (c.lsbExp + 53) ≤ pw (g + 52) := pw_le (by omega)
      have hp := pw_pos (g + 52)
      split at hc <;> grind

/-- The two truncations in `ratio` move the quotient by less than `2 ** -52` relative to
`Ma / Mb` one way, and less than `2 ** -52` absolutely the other way. -/
theorem err_core {Ma Mb a b : Rat} (h1 : Ma ≤ a) (h2 : a < Ma + 1) (h3 : Mb ≤ b) (h4 : b < Mb + 1)
    (h5 : 4503599627370496 ≤ Mb) (h6 : 0 < Ma) :
    Ma / Mb - a / b ≤ Ma / Mb / 4503599627370496 ∧ a / b - Ma / Mb ≤ 1 / 4503599627370496 := by
  have hb0 : 0 < b := by grind
  have hM0 : 0 < Mb := by grind
  have hx : a / b * b = a := Rat.div_mul_cancel (Rat.ne_of_gt hb0)
  have hy : Ma / Mb * Mb = Ma := Rat.div_mul_cancel (Rat.ne_of_gt hM0)
  have hxp : 0 < a / b := (Rat.lt_div_iff hb0).2 (by grind)
  have hyp : 0 < Ma / Mb := (Rat.lt_div_iff hM0).2 (by grind)
  generalize a / b = x at *
  generalize Ma / Mb = y at *
  constructor
  · apply Rat.not_lt.1
    intro h
    have hxl : x < y - y / 4503599627370496 := by grind
    have f1 := Rat.mul_lt_mul_of_pos_right hxl hb0
    have f2 := Rat.mul_lt_mul_of_pos_left h4 hyp
    have f3 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt hyp)
    have f4 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hyp)
    grind
  · apply Rat.not_lt.1
    intro h
    have f5 := Rat.mul_lt_mul_of_pos_right h hM0
    have f6 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hxp)
    grind

/-- The rounding of `Ma / Mb * 2 ** K` is within 2.5 ulps of `r = a' / b' * 2 ** K`, when the
53-bit integers `Ma`, `Mb` are `a'`, `b'` truncated. -/
theorem ratio_round {Ma Mb : Nat} {a' b' r : Rat} {K : Int}
    (hMa1 : 2 ^ 52 ≤ Ma) (hMa2 : Ma < 2 ^ 53) (hMb1 : 2 ^ 52 ≤ Mb) (hMb2 : Mb < 2 ^ 53)
    (ha1 : (Ma : Rat) ≤ a') (ha2 : a' < Ma + 1) (hb1 : (Mb : Rat) ≤ b') (hb2 : b' < Mb + 1)
    (hK : K ≤ 1023) (hr : r = a' / b' * pw K) :
    (ofRat ((Ma : Rat) / Mb * pw K)).isFinite = true ∧
    Rat.abs ((ofRat ((Ma : Rat) / Mb * pw K)).toRat - r) ≤
      5 / 2 * pw (ofRat ((Ma : Rat) / Mb * pw K)).lsbExp := by
  have c52 : ((2 ^ 52 : Nat) : Rat) = 4503599627370496 := by decide +kernel
  have c53 : ((2 ^ 53 : Nat) : Rat) = 9007199254740992 := by decide +kernel
  have hA1 : (4503599627370496 : Rat) ≤ Ma := by rw [← c52]; exact Rat.natCast_le_natCast.2 hMa1
  have hA2 : (Ma : Rat) + 1 ≤ 9007199254740992 := by
    rw [← c53]; exact_mod_cast (show Ma + 1 ≤ 2 ^ 53 by omega)
  have hB1 : (4503599627370496 : Rat) ≤ Mb := by rw [← c52]; exact Rat.natCast_le_natCast.2 hMb1
  have hB2 : (Mb : Rat) + 1 ≤ 9007199254740992 := by
    rw [← c53]; exact_mod_cast (show Mb + 1 ≤ 2 ^ 53 by omega)
  have hMb0 : (0 : Rat) < Mb := by grind
  have hMa0 : (0 : Rat) < Ma := by grind
  obtain ⟨e1, e2⟩ := err_core ha1 ha2 hb1 hb2 hB1 hMa0
  have hy : (Ma : Rat) / Mb * Mb = Ma := Rat.div_mul_cancel (Rat.ne_of_gt hMb0)
  have hyp : 0 < (Ma : Rat) / Mb := (Rat.lt_div_iff hMb0).2 (by grind)
  rw [hr]
  have hP := pw_pos K
  generalize a' / b' = x at *
  generalize (Ma : Rat) / Mb = y at *
  -- the size of `y = Ma / Mb`
  have yhi : y ≤ 9007199254740991 / 4503599627370496 := by
    have f := Rat.mul_le_mul_of_nonneg_left hB1 (Rat.le_of_lt hyp)
    grind
  have hcase : (1 ≤ y ∧ y < 2) ∨ (1 / 2 ≤ y ∧ y < 1) := by
    by_cases h : (Mb : Rat) ≤ Ma
    · left; constructor
      · apply Rat.not_lt.1; intro h1
        have := Rat.mul_lt_mul_of_pos_right h1 hMb0; grind
      · apply Rat.not_le.1; intro h1
        have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hMb0); grind
    · right; constructor
      · apply Rat.not_lt.1; intro h1
        have := Rat.mul_lt_mul_of_pos_right h1 hMb0; grind
      · apply Rat.not_le.1; intro h1
        have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hMb0); grind
  -- the binade of `q = y * 2 ** K`
  obtain ⟨e0, he1, he2, he3⟩ : ∃ e0 : Int, pw e0 ≤ y * pw K ∧ y * pw K < pw (e0 + 1) ∧
      (e0 = K ∨ e0 = K - 1) := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨K, ?_, ?_, Or.inl rfl⟩
      · have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hP); grind
      · rw [pw_succ]; have := Rat.mul_lt_mul_of_pos_right h2 hP; grind
    · refine ⟨K - 1, ?_, ?_, Or.inr rfl⟩
      · have e : pw K = 2 * pw (K - 1) := by rw [← pw_succ]; congr 1; omega
        have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hP); grind
      · have e : K - 1 + 1 = K := by omega
        rw [e]; have := Rat.mul_lt_mul_of_pos_right h2 hP; grind
  -- the window and the rounding
  have hq0 : 0 < y * pw K := Rat.mul_pos hyp hP
  have hlim : y * pw K < overflowLimit := by
    have h1 : y * pw K ≤ y * pw 1023 := Rat.mul_le_mul_of_nonneg_left (pw_le hK) (Rat.le_of_lt hyp)
    have h2 : y * pw 1023 ≤ 9007199254740991 / 4503599627370496 * pw 1023 :=
      Rat.mul_le_mul_of_nonneg_right yhi (Rat.le_of_lt (pw_pos _))
    have h3 : pw 1023 = 9007199254740992 * pw 970 := by
      rw [show (1023 : Int) = ((53 : Nat) : Int) + 970 from rfl, pw_add, pw_natCast, c53]
    have h4 : overflowLimit = 18014398509481983 * pw 970 := by
      unfold overflowLimit; congr 1
    have := pw_pos 970
    grind
  have hg0 : -1074 ≤ max (e0 - 52) (-1074) := by omega
  have hglo : max (e0 - 52) (-1074) = -1074 ∨ pw (max (e0 - 52) (-1074) + 52) ≤ y * pw K := by
    by_cases h : e0 - 52 ≤ -1074
    · left; omega
    · right
      have : max (e0 - 52) (-1074) + 52 = e0 := by omega
      rw [this]; exact he1
  have hghi : y * pw K < pw (max (e0 - 52) (-1074) + 53) := by
    have := pw_le (show e0 + 1 ≤ max (e0 - 52) (-1074) + 53 by omega); grind
  obtain ⟨w1, w2, w3⟩ := ofRat_window hq0 hg0 hglo hghi hlim
  generalize hgdef : max (e0 - 52) (-1074) = g at *
  refine ⟨w1, ?_⟩
  generalize ofRat (y * pw K) = c at *
  -- the truncation error, scaled
  have t1 : (y - x) * pw K ≤ y / 4503599627370496 * pw K :=
    Rat.mul_le_mul_of_nonneg_right e1 (Rat.le_of_lt hP)
  have t2 : (x - y) * pw K ≤ 1 / 4503599627370496 * pw K :=
    Rat.mul_le_mul_of_nonneg_right e2 (Rat.le_of_lt hP)
  have hpe : pw (e0 + 1) = 9007199254740992 * pw (e0 - 52) := by
    rw [show e0 + 1 = ((53 : Nat) : Int) + (e0 - 52) by omega, pw_add, pw_natCast, c53]
  have hKe : pw K ≤ pw (e0 + 1) := pw_le (by omega)
  have hge : pw (e0 - 52) ≤ pw g := pw_le (by omega)
  have hgl : pw g ≤ pw c.lsbExp := pw_le w3
  have hpg := pw_pos g
  have u1 : y * pw K - x * pw K ≤ 2 * pw g := by grind
  have u2 : x * pw K - y * pw K ≤ 2 * pw g := by grind
  rw [abs_eq_ite] at w2 ⊢
  split at w2 <;> split <;> grind

theorem field1 {Ma Mb p P : Rat} (hp : p ≠ 0) (hM : Mb ≠ 0) : Ma * p * P / (Mb * p) = Ma / Mb * P := by
  grind

theorem field2 {Ma Mb p P : Rat} (hp : p ≠ 0) (hM : Mb ≠ 0) (hP : P ≠ 0) :
    Ma * p / (Mb * p * P⁻¹) = Ma / Mb * P := by
  grind

theorem field3 {A B P Q R : Rat} (hP : P ≠ 0) (hB : B ≠ 0) (hQR : Q * R = 1) :
    A * (P * Q) / (B * P) * R = A / B := by
  grind

theorem ratioBound_proven : RatioBound := by
  intro a b ha hb ha0 hb0 hab hba
  obtain ⟨ea, la1, la2, fa, sa, ba, ta⟩ := b2dSpec_proven a ha ha0
  obtain ⟨eb, lb1, lb2, fb, sb, bb, tb⟩ := b2dSpec_proven b hb hb0
  have hwa : 0 < a.wds := List.length_pos_iff.2 ha.ne
  have hwb : 0 < b.wds := List.length_pos_iff.2 hb.ne
  unfold ratio
  generalize hpa : b2d a = pa at *
  generalize hpb : b2d b = pb at *
  obtain ⟨da, ka⟩ := pa
  obtain ⟨db, kb⟩ := pb
  dsimp only at ea la1 la2 fa sa ba ta eb lb1 lb2 fb sb bb tb ⊢
  generalize hLa : 32 * (a.wds - 1) + ka = La at *
  generalize hLb : 32 * (b.wds - 1) + kb = Lb at *
  have hk : (ka : Int) - kb + 32 * ((a.wds : Int) - b.wds) = (La : Int) - Lb := by omega
  rw [hk]
  -- the bit lengths differ by at most 1023
  have hk1 : (La : Int) - Lb ≤ 1023 := by
    have : 2 ^ (La - 1) < 2 ^ (1023 + Lb) := by
      have := Nat.mul_lt_mul_of_pos_left lb2 (Nat.two_pow_pos 1023)
      rw [← Nat.pow_add] at this; omega
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 this
    omega
  have hk2 : (Lb : Int) - La ≤ 1023 := by
    have : 2 ^ (Lb - 1) < 2 ^ (1023 + La) := by
      have := Nat.mul_lt_mul_of_pos_left la2 (Nat.two_pow_pos 1023)
      rw [← Nat.pow_add] at this; omega
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 this
    omega
  clear hab hba
  -- the two leading-bit integers
  generalize hMa : a.val * 2 ^ 53 / 2 ^ La = Ma at ta
  generalize hMb : b.val * 2 ^ 53 / 2 ^ Lb = Mb at tb
  have hLa1 : 1 ≤ La := by
    rcases Nat.eq_zero_or_pos La with h | h
    · subst h; simp at la2; omega
    · exact h
  have hLb1 : 1 ≤ Lb := by
    rcases Nat.eq_zero_or_pos Lb with h | h
    · subst h; simp at lb2; omega
    · exact h
  have mbounds : ∀ (V L M : Nat), 1 ≤ L → 2 ^ (L - 1) ≤ V → V < 2 ^ L → V * 2 ^ 53 / 2 ^ L = M →
      2 ^ 52 ≤ M ∧ M < 2 ^ 53 ∧ M * 2 ^ L ≤ V * 2 ^ 53 ∧ V * 2 ^ 53 < (M + 1) * 2 ^ L := by
    intro V L M hL h1 h2 hM
    have hp : 2 ^ L = 2 ^ (L - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
    subst hM
    refine ⟨?_, ?_, Nat.div_mul_le_self _ _, ?_⟩
    · apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
      rw [hp]
      have := Nat.mul_le_mul_right (2 ^ 53) h1
      have e : 2 ^ 52 * (2 ^ (L - 1) * 2) = 2 ^ (L - 1) * 2 ^ 53 := by
        rw [show (2 : Nat) ^ 53 = 2 ^ 52 * 2 from rfl]; grind
      omega
    · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rw [Nat.mul_comm (2 ^ 53)]
      exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
    · have := Nat.lt_div_mul_add (a := V * 2 ^ 53) (Nat.two_pow_pos L)
      rw [Nat.add_mul, Nat.one_mul]; exact this
  obtain ⟨ma1, ma2, ma3, ma4⟩ := mbounds _ _ _ hLa1 la1 la2 hMa
  obtain ⟨mb1, mb2, mb3, mb4⟩ := mbounds _ _ _ hLb1 lb1 lb2 hMb
  generalize hK : (La : Int) - Lb = K at *
  -- the division `ratio` performs is of `Ma * 2 ** K` by `Mb`
  have hMb0 : (0 : Rat) < Mb := natCast_pos' (by omega)
  have hMa0 : (0 : Rat) < Ma := natCast_pos' (by omega)
  have hza : da.isZero = false := by unfold F64.isZero; rw [ba]; rfl
  have hzb : db.isZero = false := by unfold F64.isZero; rw [bb]; rfl
  have hq : (if 0 < K then F64.div (setWord0 da (word0 da + K.toNat * Exp_msk1)) db
      else F64.div da (setWord0 db (word0 db + (-K).toNat * Exp_msk1))) =
      ofRat ((Ma : Rat) / Mb * pw K) := by
    have hne : (Ma : Rat) / Mb * pw K ≠ 0 :=
      Rat.ne_of_gt (Rat.mul_pos ((Rat.lt_div_iff hMb0).2 (by grind)) (pw_pos K))
    by_cases hK0 : 0 < K
    · simp only [hK0, ↓reduceIte]
      obtain ⟨s1, _, s3⟩ := scale_exp sa ba (j := K.toNat) (by omega)
      rw [div_of_finite s1 fb hzb, s3, ta, tb]
      have e : (Ma : Rat) * pw (-52) * pw (K.toNat : Int) / ((Mb : Rat) * pw (-52)) =
          (Ma : Rat) / Mb * pw K := by
        have : ((K.toNat : Nat) : Int) = K := by omega
        rw [this]
        exact field1 (pw_ne (-52)) (Rat.ne_of_gt hMb0)
      rw [e]; simp [hne]
    · simp only [hK0, ↓reduceIte]
      obtain ⟨s1, s2, s3⟩ := scale_exp sb bb (j := (-K).toNat) (by omega)
      rw [div_of_finite fa s1 s2, s3, ta, tb]
      have e : (Ma : Rat) * pw (-52) / ((Mb : Rat) * pw (-52) * pw ((-K).toNat : Int)) =
          (Ma : Rat) / Mb * pw K := by
        have : (((-K).toNat : Nat) : Int) = -K := by omega
        rw [this, pw_neg K]
        exact field2 (pw_ne (-52)) (Rat.ne_of_gt hMb0) (pw_ne K)
      rw [e]; simp [hne]
  rw [hq]
  -- the truncated values, against the exact ones
  have hP52 : ∀ L : Nat, pw (L : Int) = ((2 ^ L : Nat) : Rat) := fun L => pw_natCast L
  have tr : ∀ (V L M : Nat), M * 2 ^ L ≤ V * 2 ^ 53 → V * 2 ^ 53 < (M + 1) * 2 ^ L →
      (M : Rat) ≤ (V : Rat) * pw (53 - (L : Int)) ∧ (V : Rat) * pw (53 - (L : Int)) < M + 1 := by
    intro V L M h1 h2
    have hL := pw_pos (L : Int)
    have e : (V : Rat) * pw (53 - (L : Int)) * pw (L : Int) = ((V * 2 ^ 53 : Nat) : Rat) := by
      rw [Rat.mul_assoc, ← pw_add, show 53 - (L : Int) + L = ((53 : Nat) : Int) by omega, pw_natCast,
        Rat.natCast_mul]
    constructor
    · apply Rat.le_of_mul_le_mul_right _ hL
      rw [e, hP52, ← Rat.natCast_mul]; exact_mod_cast h1
    · apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hL)
      rw [e, hP52, ← cast_succ, ← Rat.natCast_mul]; exact_mod_cast h2
  obtain ⟨r1, r2⟩ := tr _ _ _ ma3 ma4
  obtain ⟨r3, r4⟩ := tr _ _ _ mb3 mb4
  have hr : (a.val : Rat) / b.val = ((a.val : Rat) * pw (53 - (La : Int))) /
      ((b.val : Rat) * pw (53 - (Lb : Int))) * pw K := by
    have hB0 : (b.val : Rat) ≠ 0 := Rat.ne_of_gt (natCast_pos' (by omega))
    have h1 : pw (53 - (La : Int)) = pw (53 - (Lb : Int)) * pw (-K) := by
      rw [← pw_add]; congr 1; omega
    have h2 : pw (-K) * pw K = 1 := by rw [← pw_add, show -K + K = 0 by omega, pw_zero]
    rw [h1]
    exact (field3 (pw_ne _) hB0 h2).symm
  exact ratio_round ma1 ma2 mb1 mb2 r1 r2 r3 r4 (by omega) hr

end PyLean.Binary64
