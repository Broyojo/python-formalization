import PyLean.Binary64.OpenProps
import PyLean.Binary64.BigintProps
import PyLean.Binary64.Lemmas
import PyLean.Binary64.DtoaProps

/-!
# `d2b` (dtoa.c:1039-1082) writes a positive double as an odd integer times a power of two

`D2bSpec` is the Binary64 row `dtoa-d2b`; `d2bSpec_proven` below proves it.
-/

namespace PyLean.Binary64
open PyLean PyLean.Binary64

theorem or_join (z y' k : Nat) (hk0 : 0 < k) (hk : k < 32) (hy : y' < 2 ^ (32 - k)) :
    y' ||| shl32 z (32 - k) = y' + 2 ^ (32 - k) * (z % 2 ^ k) := by
  unfold shl32
  have e : (2 : Nat) ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_mod_mul_right]
  have h := Nat.shiftLeft_add_eq_or_of_lt (i := 32 - k) (b := y') hy (z % 2 ^ k)
  rw [Nat.shiftLeft_eq] at h
  rw [Nat.or_comm, ← h, Nat.mul_comm, Nat.add_comm]

theorem toRat_fields (x : F64) (hs : x.sign = false) (hf : x.isFinite = true) :
    x.toRat = (x.mant : Rat) * pw x.lsbExp := by
  unfold F64.toRat
  simp [hf, hs, dyadic_eq]

theorem d2b_inputs (x : F64) (hs : x.sign = false) :
    (let z0 := word0 x &&& Frac_mask
     let w0 := word0 x &&& 0x7fffffff
     let de := w0 / 2 ^ Exp_shift
     (if de != 0 then z0 ||| Exp_msk1 else z0) = x.mant / 2 ^ 32) ∧
    word1 x = x.mant % 2 ^ 32 ∧ (word0 x &&& 0x7fffffff) / 2 ^ Exp_shift = x.bexp := by
  obtain ⟨h1, h2, h3⟩ := word_parts x
  have hb := F64.bexp_lt x
  have hf := F64.frac_lt x
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1
  have hw : word0 x &&& 0x7fffffff = word0 x := by
    have e : (0x7fffffff : Nat) = 2 ^ 31 - 1 := by decide
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
    have : word0 x < 2 ^ 31 := by omega
    exact Nat.mod_eq_of_lt this
  have hfw := frac_word x
  refine ⟨?_, ?_, ?_⟩
  · simp only
    rw [hw, hfw]
    by_cases hd : x.bexp = 0
    · have : (word0 x / 2 ^ Exp_shift != 0) = false := by
        unfold Exp_shift; simp; omega
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold F64.mant; simp [hd]
    · have : (word0 x / 2 ^ Exp_shift != 0) = true := by
        unfold Exp_shift; simp; omega
      rw [this]; simp only [↓reduceIte]
      unfold F64.mant Exp_msk1; simp only [hd, ↓reduceIte]
      have e : (0x100000 : Nat) = 1 <<< 20 := by decide
      have := Nat.shiftLeft_add_eq_or_of_lt (i := 20) (b := x.frac / 2 ^ 32) (by omega) 1
      rw [e, Nat.or_comm, ← this, Nat.shiftLeft_eq]
      omega
  · rw [h2]; unfold F64.mant; split <;> omega
  · rw [hw]; unfold Exp_shift; omega

theorem d2b_core (M : Nat) (h0 : 0 < M) (hM : M < 2 ^ 53) :
    let z := M / 2 ^ 32
    let y := M % 2 ^ 32
    let r : List Nat × Nat :=
      if y != 0 then
        let (k, y') := lo0bits y
        if k != 0 then
          let x0 := y' ||| shl32 z (32 - k)
          let z' := z / 2 ^ k
          (if z' != 0 then [x0, z'] else [x0], k)
        else (if z != 0 then [y', z] else [y'], 0)
      else
        let (k, z') := lo0bits z
        ([z'], k + 32)
    Bigint.limbsVal r.1 * 2 ^ r.2 = M ∧ Bigint.limbsVal r.1 % 2 = 1 ∧ r.1.getLastD 0 ≠ 0 ∧
      r.1.length ≤ 2 ∧ r.1 ≠ [] ∧ (∀ l ∈ r.1, l < 2 ^ 32) := by
  intro z y r
  have hlo := lo0bitsSpec_proven
  obtain ⟨hlo0, hlo⟩ := hlo
  have hy32 : y < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hz21 : z < 2 ^ 21 := by
    have : M / 2 ^ 32 < 2 ^ 21 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
    exact this
  have hM' : M = y + 2 ^ 32 * z := by
    have := Nat.mod_add_div M (2 ^ 32); omega
  by_cases hy0 : y = 0
  · have hz0 : 0 < z := by omega
    have hz32 : z < 2 ^ 32 := by omega
    obtain ⟨h1, h2, h3⟩ := hlo z hz0 hz32
    have hr : r = ([(lo0bits z).2], (lo0bits z).1 + 32) := by
      simp only [r, hy0]; simp
    rw [hr]
    simp only [Bigint.limbsVal, List.getLastD_cons, List.getLastD_nil, List.length_cons, List.length_nil]
    refine ⟨?_, ?_, ?_, by omega, by simp, ?_⟩
    · rw [Nat.pow_add, Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc, h1]; omega
    · omega
    · omega
    · intro l hl; simp at hl; subst hl
      have : (lo0bits z).2 ≤ z := by
        calc (lo0bits z).2 = (lo0bits z).2 * 1 := (Nat.mul_one _).symm
          _ ≤ (lo0bits z).2 * 2 ^ (lo0bits z).1 :=
            Nat.mul_le_mul_left _ (Nat.one_le_two_pow)
          _ = z := h1
      omega
  · have hy0' : 0 < y := Nat.pos_of_ne_zero hy0
    obtain ⟨h1, h2, h3⟩ := hlo y hy0' hy32
    rcases hL : lo0bits y with ⟨k, y'⟩
    rw [hL] at h1 h2 h3
    dsimp only at h1 h2 h3
    have hr : r = (if k != 0 then
        (if z / 2 ^ k != 0 then [y' ||| shl32 z (32 - k), z / 2 ^ k] else [y' ||| shl32 z (32 - k)], k)
        else (if z != 0 then [y', z] else [y'], 0)) := by
      simp only [r, hL]
      have : (y != 0) = true := by simpa using hy0
      simp [this]
    rw [hr]
    by_cases hk : k = 0
    · subst hk
      have hyy : y' = y := by simpa using h1
      subst hyy
      by_cases hz : z = 0
      · simp [hz, Bigint.limbsVal]
        refine ⟨by omega, by omega, by omega, by omega⟩
      · simp [hz, Bigint.limbsVal]
        refine ⟨by omega, by omega, by omega, by omega⟩
    · have hk32 : k < 32 := h3
      have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      have hpow : (2 : Nat) ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hy'lt : y' < 2 ^ (32 - k) := by
        refine Classical.byContradiction fun hn => ?_
        have hle : 2 ^ (32 - k) ≤ y' := Nat.le_of_not_lt hn
        have := Nat.mul_le_mul_right (2 ^ k) hle
        rw [Nat.mul_comm (2 ^ (32 - k)), ← hpow, h1] at this
        omega
      have hx0 := or_join z y' k hk0 hk32 hy'lt
      have hx0lt : y' ||| shl32 z (32 - k) < 2 ^ 32 := by
        apply Nat.or_lt_two_pow
        · calc y' < 2 ^ (32 - k) := hy'lt
            _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        · unfold shl32; exact Nat.mod_lt _ (by decide)
      have hmd := Nat.mod_add_div z (2 ^ k)
      have hP2 : ∃ P', 2 ^ (32 - k) = 2 * P' := ⟨2 ^ (31 - k), by
        rw [← Nat.pow_succ']; congr 1; omega⟩
      obtain ⟨P', hP'⟩ := hP2
      have hzdiv : z / 2 ^ k ≤ z := Nat.div_le_self _ _
      have hkne : (k != 0) = true := by simpa using hk
      generalize hQ : (2 : Nat) ^ k = Q at *
      generalize hP : (2 : Nat) ^ (32 - k) = P at *
      have hPr : P * (z % Q) = 2 * (P' * (z % Q)) := by rw [hP', Nat.mul_assoc]
      have hmain : (y' + P * (z % Q) + 2 ^ 32 * (z / Q)) * Q = M := by
        rw [hM', ← h1, hpow]
        grind
      by_cases hz' : z / Q = 0
      · simp [hkne, hz', Bigint.limbsVal, hx0]
        rw [hx0] at hx0lt
        refine ⟨?_, by omega, by omega, by omega⟩
        rw [hz', Nat.mul_zero, Nat.add_zero] at hmain
        rw [hQ]; exact hmain
      · simp [hkne, hz', Bigint.limbsVal, hx0]
        rw [hx0] at hx0lt
        refine ⟨?_, by omega, by omega, by omega⟩
        rw [hQ]; exact hmain

def d2bLimbs (M : Nat) : List Nat × Nat :=
  let z := M / 2 ^ 32
  let y := M % 2 ^ 32
  if y != 0 then
    let (k, y') := lo0bits y
    if k != 0 then
      let x0 := y' ||| shl32 z (32 - k)
      let z' := z / 2 ^ k
      (if z' != 0 then [x0, z'] else [x0], k)
    else (if z != 0 then [y', z] else [y'], 0)
  else
    let (k, z') := lo0bits z
    ([z'], k + 32)

theorem d2b_eq (x : F64) (hs : x.sign = false) :
    d2b x = ({ x := (d2bLimbs x.mant).1 },
      if x.bexp != 0 then
        ((x.bexp : Int) - Bias - (P - 1) + (d2bLimbs x.mant).2, P - (d2bLimbs x.mant).2)
      else
        ((x.bexp : Int) - Bias - (P - 1) + 1 + (d2bLimbs x.mant).2,
          32 * (d2bLimbs x.mant).1.length - hi0bits ((d2bLimbs x.mant).1.getLastD 0))) := by
  obtain ⟨hz, hy, hde⟩ := d2b_inputs x hs
  simp only at hz
  have hz2 : (if (x.bexp != 0) = true then word0 x &&& Frac_mask ||| Exp_msk1
      else word0 x &&& Frac_mask) = x.mant / 2 ^ 32 := by rw [← hde]; exact hz
  unfold d2b d2bLimbs
  simp only [hy, hde, hz2]
  by_cases hb : (x.bexp != 0) = true
  · simp [hb]
  · simp [hb]


theorem limbs_bits (L : List Nat) (hne : L ≠ []) (hl : L.length ≤ 2) (hlast : L.getLastD 0 ≠ 0)
    (hlt : ∀ l ∈ L, l < 2 ^ 32) :
    2 ^ (32 * L.length - hi0bits (L.getLastD 0) - 1) ≤ Bigint.limbsVal L ∧
      Bigint.limbsVal L < 2 ^ (32 * L.length - hi0bits (L.getLastD 0)) := by
  obtain ⟨_, hh⟩ := hi0bitsSpec_proven
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, L⟩⟩⟩
  · exact absurd rfl hne
  · simp only [List.getLastD_cons, List.getLastD_nil, List.length_cons, List.length_nil] at *
    have ha := hlt a (by simp)
    obtain ⟨h1, h2, h3⟩ := hh a (by omega) ha
    have hp : 2 ^ hi0bits a * 2 ^ (32 - hi0bits a) = 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ hi0bits a * 2 ^ (31 - hi0bits a) = 2 ^ 31 := by
      rw [← Nat.pow_add]; congr 1; omega
    have e1 : 32 * (0 + 1) - hi0bits a = 32 - hi0bits a := by omega
    have e2 : 32 * (0 + 1) - hi0bits a - 1 = 31 - hi0bits a := by omega
    simp only [Bigint.limbsVal, Nat.mul_zero, Nat.add_zero, e1, e2]
    constructor
    · refine Classical.byContradiction fun hc => ?_
      have hc := Nat.lt_of_not_le hc
      have := Nat.mul_lt_mul_of_pos_left hc (Nat.two_pow_pos (hi0bits a))
      rw [Nat.mul_comm (2 ^ hi0bits a) a, hp2] at *
      omega
    · refine Classical.byContradiction fun hc => ?_
      have hc := Nat.le_of_not_lt hc
      have := Nat.mul_le_mul_left (2 ^ hi0bits a) hc
      rw [Nat.mul_comm (2 ^ hi0bits a) a, hp] at *
      omega
  · simp only [List.getLastD_cons, List.getLastD_nil, List.length_cons, List.length_nil] at *
    have ha := hlt a (by simp)
    have hb := hlt b (by simp)
    obtain ⟨h1, h2, h3⟩ := hh b (by omega) hb
    have hp : 2 ^ hi0bits b * 2 ^ (32 - hi0bits b) = 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ hi0bits b * 2 ^ (31 - hi0bits b) = 2 ^ 31 := by
      rw [← Nat.pow_add]; congr 1; omega
    have e1 : 32 * (0 + 1 + 1) - hi0bits b = 32 + (32 - hi0bits b) := by omega
    have e2 : 32 + (32 - hi0bits b) - 1 = 32 + (31 - hi0bits b) := by omega
    have hq : b < 2 ^ (32 - hi0bits b) := by
      refine Classical.byContradiction fun hc => ?_
      have hc := Nat.le_of_not_lt hc
      have := Nat.mul_le_mul_left (2 ^ hi0bits b) hc
      rw [Nat.mul_comm (2 ^ hi0bits b) b, hp] at this
      omega
    have hq2 : 2 ^ (31 - hi0bits b) ≤ b := by
      refine Classical.byContradiction fun hc => ?_
      have hc := Nat.lt_of_not_le hc
      have := Nat.mul_lt_mul_of_pos_left hc (Nat.two_pow_pos (hi0bits b))
      rw [Nat.mul_comm (2 ^ hi0bits b) b, hp2] at this
      omega
    simp only [Bigint.limbsVal, Nat.mul_zero, Nat.add_zero, e1, e2]
    simp only [Nat.pow_add]
    constructor
    · have := Nat.mul_le_mul_left (2 ^ 32) hq2
      omega
    · have := Nat.mul_le_mul_left (2 ^ 32) (show b + 1 ≤ 2 ^ (32 - hi0bits b) from hq)
      omega
  · simp at hl

theorem d2bSpec_proven : D2bSpec := by
  intro x hf hs h0
  have hM0 : 0 < x.mant := by
    unfold F64.mant F64.isZero at *
    simp at h0
    split <;> omega
  have hc := d2b_core x.mant hM0 (F64.mant_lt x)
  have hc' : Bigint.limbsVal (d2bLimbs x.mant).1 * 2 ^ (d2bLimbs x.mant).2 = x.mant ∧
      Bigint.limbsVal (d2bLimbs x.mant).1 % 2 = 1 ∧ (d2bLimbs x.mant).1.getLastD 0 ≠ 0 ∧
      (d2bLimbs x.mant).1.length ≤ 2 ∧ (d2bLimbs x.mant).1 ≠ [] ∧
      (∀ l ∈ (d2bLimbs x.mant).1, l < 2 ^ 32) := hc
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc'
  have hb := limbs_bits _ c5 c4 c3 c6
  have hl := toRat_fields x hs hf
  have hval : ∀ e : Int, e = x.lsbExp + (d2bLimbs x.mant).2 →
      ((Bigint.limbsVal (d2bLimbs x.mant).1 : Nat) : Rat) * pw e = x.toRat := by
    intro e he
    rw [he, pw_add, pw_natCast, hl, Rat.mul_comm (pw x.lsbExp), ← Rat.mul_assoc]
    congr 1
    exact_mod_cast c1
  rw [d2b_eq x hs]
  simp only [Bigint.val]
  generalize d2bLimbs x.mant = r at *
  by_cases hbx : (x.bexp != 0) = true
  · simp only [hbx, ↓reduceIte]
    have hbx' : x.bexp ≠ 0 := by simpa using hbx
    have hm : x.mant = 2 ^ 52 + x.frac := by unfold F64.mant; simp [hbx']
    have hfl := F64.frac_lt x
    have hls : x.lsbExp = (x.bexp : Int) - 1075 := by
      unfold F64.lsbExp
      have : 1 ≤ x.bexp := Nat.pos_of_ne_zero hbx'
      rw [Nat.max_eq_left this]
    have hk : r.2 < 53 := by
      have : 2 ^ r.2 ≤ x.mant := by
        rw [← c1]
        have : 1 ≤ Bigint.limbsVal r.1 := by omega
        calc 2 ^ r.2 = 1 * 2 ^ r.2 := (Nat.one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ this
      have h53 := F64.mant_lt x
      exact Classical.byContradiction fun hh => by
        have hh := Nat.le_of_not_lt hh
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hh
        omega
    refine ⟨?_, c2, ?_, ?_⟩
    · apply hval; unfold Bias P; omega
    · -- 2^(52 - k) ≤ V
      show 2 ^ ((P - r.2) - 1) ≤ _
      unfold P
      have e : (53 - r.2) - 1 = 52 - r.2 := by omega
      rw [e]
      have hp : 2 ^ (52 - r.2) * 2 ^ r.2 = 2 ^ 52 := by rw [← Nat.pow_add]; congr 1; omega
      refine Classical.byContradiction fun hh => ?_
      have hh := Nat.lt_of_not_le hh
      have := Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos r.2)
      omega
    · show _ < 2 ^ (P - r.2)
      unfold P
      have hp : 2 ^ (53 - r.2) * 2 ^ r.2 = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
      refine Classical.byContradiction fun hh => ?_
      have hh := Nat.le_of_not_lt hh
      have := Nat.mul_le_mul_right (2 ^ r.2) hh
      have h53 := F64.mant_lt x
      omega
  · simp only [hbx, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hbx
    have hls : x.lsbExp = -1074 := by unfold F64.lsbExp; rw [hbx]; decide
    refine ⟨?_, c2, hb.1, hb.2⟩
    apply hval; rw [hls, hbx]; unfold Bias P; omega
