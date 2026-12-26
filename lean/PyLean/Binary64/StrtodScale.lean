import PyLean.Binary64.DtoaShortest

/-!
`_Py_dg_strtod` keeps its approximation `rv` scaled by `2 ** bc.scale` (0 or `2*P`). `Sc S rv x`
says that `rv / 2 ** S` is the double `x`; the lemmas here read `sd2b`, `sulp` and the word tests
on `rv` as facts about `x`, and show that adding to `rv` rounds like adding to `x`.
-/

namespace PyLean.Binary64
open F64

namespace DStr

theorem mul_right_cancel' {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [← Rat.mul_div_cancel (a := a) hc, h, Rat.mul_div_cancel hc]

theorem lt_trans' {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := DS.lt_le h1 (Rat.le_of_lt h2)

theorem pw_cancel (a : Rat) (j : Int) : a * pw j * pw (-j) = a := by
  rw [Rat.mul_assoc, ← pw_add, show j + -j = 0 by omega, pw_zero, Rat.mul_one]

/-! ## Doubles by their fields -/

theorem mk_fields {B f : Nat} (hB : B < 2048) (hf : f < 2 ^ 52) :
    (ofBits (B * 2 ^ 52 + f)).sign = false ∧ (ofBits (B * 2 ^ 52 + f)).bexp = B ∧
      (ofBits (B * 2 ^ 52 + f)).frac = f := by
  have hb : (ofBits (B * 2 ^ 52 + f)).bits = B * 2 ^ 52 + f := bits_ofBits_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold F64.sign; rw [hb]; simp; omega
  · show ((ofBits (B * 2 ^ 52 + f)).bits / 2 ^ 52) % 2048 = B; rw [hb]; omega
  · show (ofBits (B * 2 ^ 52 + f)).bits % 2 ^ 52 = f; rw [hb]; omega

theorem fin_of_bexp {x : F64} (h : x.bexp < 2047) : x.isFinite = true := by
  rw [isFinite_eq]; omega

theorem bexp_of_fin {x : F64} (h : x.isFinite = true) : x.bexp < 2047 := by
  rw [isFinite_eq] at h; have := bexp_lt x; omega

theorem lsb_normal {x : F64} (h : 1 ≤ x.bexp) : x.lsbExp = (x.bexp : Int) - 1075 := by
  unfold F64.lsbExp; omega

theorem lsb_sub {x : F64} (h : x.bexp ≤ 1) : x.lsbExp = -1074 := by
  unfold F64.lsbExp; omega

theorem mant_normal {x : F64} (h : 1 ≤ x.bexp) : x.mant = 2 ^ 52 + x.frac := by
  unfold F64.mant; simp; omega

theorem mant_sub {x : F64} (h : x.bexp = 0) : x.mant = x.frac := by
  unfold F64.mant; simp [h]

theorem mant_ge {x : F64} (h : 1 ≤ x.bexp) : 2 ^ 52 ≤ x.mant := by rw [mant_normal h]; omega

/-- A double is read off its value in canonical form. -/
theorem of_val {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) {N : Nat} {e : Int}
    (hN : N < 2 ^ 53) (hc : 2 ^ 52 ≤ N ∨ e = -1074) (he : -1074 ≤ e)
    (hv : x.toRat = (N : Rat) * pw e) : x.mant = N ∧ x.lsbExp = e := by
  rw [DS.toRat_pos_eq hf hs] at hv
  have hle : x.lsbExp = e := by
    have h1 : ¬ x.lsbExp < e := by
      intro h
      rcases hc with hc | hc
      · exact canon_no_lt (mant_lt x) hc hv h
      · have := lsbExp_ge x; omega
    have h2 : ¬ e < x.lsbExp := by
      intro h
      rcases mant_canon x with hc | hc
      · exact canon_no_lt hN hc hv.symm h
      · omega
    omega
  refine ⟨?_, hle⟩
  rw [hle] at hv
  have := mul_right_cancel' (pw_ne e) hv
  exact_mod_cast this

theorem toRat_nonneg {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) : 0 ≤ x.toRat := by
  rw [DS.toRat_pos_eq hf hs]; exact mantVal_nonneg x

theorem toRat_pos {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false) :
    0 < x.toRat := by
  rw [DS.toRat_pos_eq hf hs]
  exact Rat.mul_pos (natCast_pos' (mant_pos_of_not_zero hz)) (pw_pos _)

theorem isZero_of_val0 {x : F64} (hf : x.isFinite = true) (h : x.toRat = 0) : x.isZero = true :=
  (isZero_iff_toRat hf).2 h

theorem not_zero_of_pos {x : F64} (h : 0 < x.toRat) : x.isZero = false := by
  cases hc : x.isZero
  · rfl
  · rw [toRat_of_isZero hc] at h; exact absurd h (by decide)

theorem fin_of_pos {x : F64} (h : 0 < x.toRat) : x.isFinite = true := by
  cases hc : x.isFinite
  · rw [toRat_of_not_finite hc] at h; exact absurd h (by decide)
  · rfl

theorem sign_ofRat {q : Rat} (hq : 0 ≤ q) : (ofRat q).sign = false := by
  by_cases h0 : q = 0
  · subst h0; rw [ofRat_zero]; exact zero_sign false
  · have hd : decide (q < 0) = false := decide_eq_false (Rat.not_lt.2 hq)
    rcases ofRat_cases h0 with ⟨_, h⟩ | ⟨m, e, h, _⟩
    · rw [h, hd]; decide +kernel
    · rw [h.sign, hd]

theorem ofRat_mono_rep {q z : Rat} (hf : (ofRat q).isFinite = true) (hz : Rep binary64 z) (h : z ≤ q) :
    z ≤ (ofRat q).toRat := by
  have := ofRat_nearest_rep q hf hz
  rw [abs_of_nonneg (by grind : 0 ≤ q - z)] at this
  have h2 := DS.abs_sub_ge (a := q) (b := (ofRat q).toRat)
  grind

theorem ofRat_mono_rep' {q z : Rat} (hf : (ofRat q).isFinite = true) (hz : Rep binary64 z) (h : q ≤ z) :
    (ofRat q).toRat ≤ z := by
  have := ofRat_nearest_rep q hf hz
  rw [abs_of_nonpos (by grind : q - z ≤ 0)] at this
  have h2 := DS.abs_sub_ge' (a := q) (b := (ofRat q).toRat)
  grind

theorem rep_nat {N : Nat} {e : Int} (hN : N ≤ 2 ^ 53) (he : -1074 ≤ e) : Rep binary64 ((N : Rat) * pw e) := by
  by_cases hN' : N < 2 ^ 53
  · exact ⟨N, e, hN', by simp [Fmt.etiny, binary64]; omega, Or.inl rfl⟩
  · have hN2 : N = 2 ^ 52 * 2 := by omega
    refine ⟨2 ^ 52, e + 1, by decide, by simp [Fmt.etiny, binary64]; omega, Or.inl ?_⟩
    rw [hN2, Rat.natCast_mul, pw_succ]; grind

theorem rep_pw {e : Int} (he : -1074 ≤ e) : Rep binary64 (pw e) := by
  have := rep_nat (N := 1) (by decide) he
  rwa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at this

/-! ## Shifting the exponent -/

/-- `x` with its exponent moved by `j`. -/
theorem shift_exists {y : F64} (hs : y.sign = false) (h1 : 1 ≤ y.bexp) (j : Int)
    (h2 : 1 ≤ (y.bexp : Int) + j) (h3 : (y.bexp : Int) + j < 2047) (h4 : y.bexp < 2047) :
    ∃ c : F64, c.sign = false ∧ c.isFinite = true ∧ (c.bexp : Int) = y.bexp + j ∧ c.frac = y.frac ∧
      c.toRat = y.toRat * pw j := by
  obtain ⟨a1, a2, a3⟩ := mk_fields (B := ((y.bexp : Int) + j).toNat) (f := y.frac) (by omega) (frac_lt y)
  generalize ofBits (((y.bexp : Int) + j).toNat * 2 ^ 52 + y.frac) = c at *
  have hc : (c.bexp : Int) = y.bexp + j := by omega
  have hcf : c.isFinite = true := fin_of_bexp (by omega)
  refine ⟨c, a1, hcf, hc, a3, ?_⟩
  rw [DS.toRat_pos_eq hcf a1, DS.toRat_pos_eq (fin_of_bexp h4) hs, mant_normal (by omega), mant_normal h1, a3,
    lsb_normal (by omega), lsb_normal h1, Rat.mul_assoc, ← pw_add]
  congr 2; omega

/-- Rounding commutes with a power of two while both sides are normal. -/
theorem inI_shift {x y : F64} {j : Int} {q : Rat} (hj : (y.bexp : Int) = x.bexp + j) (hfr : y.frac = x.frac)
    (hx : 1 ≤ x.bexp) (hy : 1 ≤ y.bexp) (hv : y.toRat = x.toRat * pw j)
    (hb : (x.frac = 0 → 2 ≤ x.bexp → 2 ≤ y.bexp) ∨ x.toRat ≤ q) (h : DS.InI y (q * pw j)) : DS.InI x q := by
  have hp := pw_pos j
  have hm : y.mant = x.mant := by rw [mant_normal hy, mant_normal hx, hfr]
  have hl : y.lsbExp = x.lsbExp + j := by rw [lsb_normal hy, lsb_normal hx]; omega
  have hhi : DS.hiH y = DS.hiH x * pw j := by
    unfold DS.hiH; rw [hl, ← pw_add]; congr 1; omega
  have hlo : (x.frac = 0 → 2 ≤ x.bexp → 2 ≤ y.bexp) → DS.loH y ≤ DS.loH x * pw j := by
    intro hb
    unfold DS.loH
    rw [hfr, hl]
    by_cases c1 : x.frac = 0 ∧ 2 ≤ x.bexp
    · rw [ite_eq_left c1, ite_eq_left ⟨c1.1, hb c1.1 c1.2⟩, ← pw_add]; exact pw_le (by omega)
    · rw [ite_eq_right c1, ← pw_add]; split <;> exact pw_le (by omega)
  unfold DS.InI DS.InIv at h ⊢
  rw [hm, hhi, hv] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rcases hb with hb | hb
    case inr => left; have := DS.loH_pos x; grind
    have hlo := hlo hb
    have hle : (x.toRat - DS.loH x) * pw j ≤ x.toRat * pw j - DS.loH y := by grind
    rcases h1 with h1 | ⟨h1, he⟩
    · left; exact Rat.lt_of_mul_lt_mul_right (DS.lt_le' hle h1) (Rat.le_of_lt hp)
    · have : x.toRat - DS.loH x ≤ q := Rat.le_of_mul_le_mul_right (by rw [h1]; exact hle) hp
      rcases Rat.le_iff_lt_or_eq.1 this with h | h
      · left; exact h
      · right; exact ⟨h.symm, he⟩
  · have hle : (x.toRat + DS.hiH x) * pw j = x.toRat * pw j + DS.hiH x * pw j := by grind
    rw [← hle] at h2
    rcases h2 with h2 | ⟨h2, he⟩
    · left; exact Rat.lt_of_mul_lt_mul_right h2 (Rat.le_of_lt hp)
    · right; exact ⟨mul_right_cancel' (pw_ne j) h2, he⟩

theorem bexp_ge_of_val {y : F64} (hf : y.isFinite = true) (hs : y.sign = false) {k : Nat} (hk : 1 ≤ k)
    (h : pw ((k : Int) - 1023) ≤ y.toRat) : k ≤ y.bexp := by
  apply Nat.not_lt.1
  intro hlt
  rw [DS.toRat_pos_eq hf hs] at h
  have hm : (y.mant : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast mant_lt y
  have h1 := Rat.mul_lt_mul_of_pos_right hm (pw_pos y.lsbExp)
  rw [← pw_natCast, ← pw_add] at h1
  by_cases hb : 1 ≤ y.bexp
  · have : pw (((53 : Nat) : Int) + y.lsbExp) ≤ pw ((k : Int) - 1023) := pw_le (by rw [lsb_normal hb]; omega)
    exact Rat.not_le.2 (DS.lt_le h1 this) h
  · have hb0 : y.bexp = 0 := by omega
    have hm2 : (y.mant : Rat) < ((2 ^ 52 : Nat) : Rat) := by
      rw [mant_sub hb0]; exact_mod_cast frac_lt y
    have h2 := Rat.mul_lt_mul_of_pos_right hm2 (pw_pos y.lsbExp)
    rw [← pw_natCast, ← pw_add] at h2
    have : pw (((52 : Nat) : Int) + y.lsbExp) ≤ pw ((k : Int) - 1023) := pw_le (by rw [lsb_sub (by omega)]; omega)
    exact Rat.not_le.2 (DS.lt_le h2 this) h

theorem val_ge_of_bexp {y : F64} (hf : y.isFinite = true) (hs : y.sign = false) (h1 : 1 ≤ y.bexp) :
    pw ((y.bexp : Int) - 1023) ≤ y.toRat := by
  rw [DS.toRat_pos_eq hf hs]
  have hm : ((2 ^ 52 : Nat) : Rat) ≤ (y.mant : Rat) := by exact_mod_cast mant_ge h1
  have h2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (pw_pos y.lsbExp))
  rw [← pw_natCast, ← pw_add] at h2
  rwa [show ((52 : Nat) : Int) + y.lsbExp = (y.bexp : Int) - 1023 by rw [lsb_normal h1]; omega] at h2

theorem bexp_lt_of_val {y : F64} (hf : y.isFinite = true) (hs : y.sign = false) {k : Nat}
    (h : y.toRat < pw ((k : Int) - 1023)) (hk : 1 ≤ k) : y.bexp < k := by
  apply Nat.not_le.1
  intro hle
  have := val_ge_of_bexp hf hs (by omega)
  have h2 : pw ((k : Int) - 1023) ≤ pw ((y.bexp : Int) - 1023) := pw_le (by omega)
  exact Rat.not_le.2 h (Rat.le_trans h2 this)

theorem val_lt_of_bexp {y : F64} (hf : y.isFinite = true) (hs : y.sign = false) {k : Nat} (h : y.bexp < k) :
    y.toRat < pw ((k : Int) - 1023) := by
  apply Rat.not_le.1
  intro hle
  have := bexp_ge_of_val hf hs (by omega) hle
  omega

theorem limit_lt_1024 : overflowLimit < pw 1024 := by decide +kernel
theorem pw1023_lt_limit : pw 1023 < overflowLimit := by decide +kernel

theorem shift_ofRat {q : Rat} {j : Int} (hq : 0 < q) (h1 : pw (-1022) ≤ q) (h2 : pw (-1021) ≤ q * pw j)
    (h3 : q * pw j < pw 1023) (hj1 : -1000 ≤ j) (hj2 : j ≤ 1000) (h4 : q < overflowLimit) :
    (ofRat (q * pw j)).isFinite = true ∧ (ofRat (q * pw j)).toRat = (ofRat q).toRat * pw j := by
  have hqj : 0 < q * pw j := Rat.mul_pos hq (pw_pos j)
  have fy : (ofRat (q * pw j)).isFinite = true := by
    rw [ofRat_isFinite, abs_of_nonneg (Rat.le_of_lt hqj)]; exact lt_trans' h3 pw1023_lt_limit
  have fx : (ofRat q).isFinite = true := by
    rw [ofRat_isFinite, abs_of_nonneg (Rat.le_of_lt hq)]; exact h4
  have sy := sign_ofRat (Rat.le_of_lt hqj)
  have sx := sign_ofRat (Rat.le_of_lt hq)
  have ly := ofRat_mono_rep fy (rep_pw (by omega)) h2
  have lx := ofRat_mono_rep fx (rep_pw (by omega)) h1
  have uy := ofRat_mono_rep' fy (rep_pw (by omega)) (Rat.le_of_lt h3)
  refine ⟨fy, ?_⟩
  have zx : (ofRat q).isZero = false := not_zero_of_pos (DS.lt_le (pw_pos _) lx)
  have bx : 1 ≤ (ofRat q).bexp := bexp_ge_of_val fx sx (k := 1) (by omega) lx
  have bxu := bexp_of_fin fx
  have by1 : 2 ≤ (ofRat (q * pw j)).bexp := bexp_ge_of_val fy sy (k := 2) (by omega) ly
  have byu := bexp_of_fin fy
  -- move the rounding of `q` to the scaled side
  have hbx := val_ge_of_bexp fx sx bx
  have hbx2 := val_lt_of_bexp fx sx (k := (ofRat q).bexp + 1) (by omega)
  have hin := DS.ofRat_inI fx sx zx rfl
  have key : 2 ≤ ((ofRat q).bexp : Int) + j ∧ ((ofRat q).bexp : Int) + j < 2047 := by
    constructor
    · -- `pw (-1021) ≤ q * pw j`, and `q` rounds below `pw (bexp - 1022)`
      apply Int.not_lt.1; intro hlt
      have r : Rep binary64 (pw (-1021 - j)) := rep_pw (by omega)
      have h5 : pw (-1021 - j) ≤ q := by
        refine Rat.le_of_mul_le_mul_right (c := pw j) ?_ (pw_pos j)
        rw [← pw_add]; rw [show -1021 - j + j = -1021 by omega]; exact h2
      have h6 := ofRat_mono_rep fx r h5
      have h7 : pw ((((ofRat q).bexp + 1 : Nat) : Int) - 1023) ≤ pw (-1021 - j) := pw_le (by omega)
      exact Rat.not_le.2 hbx2 (Rat.le_trans h7 h6)
    · apply Int.not_le.1; intro hge
      have r : Rep binary64 (pw (1023 - j)) := rep_pw (by omega)
      have h5 : q ≤ pw (1023 - j) := by
        refine Rat.le_of_mul_le_mul_right (c := pw j) ?_ (pw_pos j)
        rw [← pw_add]; rw [show 1023 - j + j = 1023 by omega]; exact Rat.le_of_lt h3
      have h6 := ofRat_mono_rep' fx r h5
      have h7 : pw (1023 - j) < pw (((ofRat q).bexp : Int) - 1023) := pw_lt (by omega)
      exact Rat.not_le.2 h7 (Rat.le_trans hbx h6)
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := shift_exists sx bx j (by omega) key.2 bxu
  have zc : c.isZero = false := not_zero_of_pos (by
    rw [c5]; exact Rat.mul_pos (toRat_pos fx sx zx) (pw_pos j))
  have hcc : ofRat (q * pw j) = c := by
    apply DS.inI_ofRat c2 c1 zc
    refine inI_shift (x := c) (y := ofRat q) (j := -j) (by omega) c4.symm (by omega) bx ?_ ?_ ?_
    · rw [c5, pw_cancel]
    · by_cases hb2 : 2 ≤ (ofRat q).bexp
      · left; intro _ _; exact hb2
      · by_cases hf0 : c.frac = 0
        · right
          rw [c5, DS.toRat_pos_eq fx sx, mant_normal bx, ← c4, hf0, lsb_sub (by omega)]
          refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (pw_pos j))
          rw [Nat.add_zero, ← pw_natCast, ← pw_add]; exact h1
        · left; intro h; exact absurd h hf0
    · rw [pw_cancel]; exact hin
  rw [hcc, c5]

/-! ## The scaled state -/

/-- `rv / 2 ** S` is the double `x`; both are finite with the sign bit clear. With `S = 0` they
are the same double and away from the subnormal range; with `S = 106` `rv` is away from the
overflow range. -/
structure Sc (S : Nat) (rv x : F64) : Prop where
  rf : rv.isFinite = true
  rs : rv.sign = false
  xf : x.isFinite = true
  xs : x.sign = false
  val : rv.toRat = x.toRat * pw S
  bnd : (S = 0 ∧ pw (-900) ≤ x.toRat) ∨ (S = 106 ∧ x.toRat < pw (-300))

theorem Sc.eq0 {rv x : F64} (h : Sc 0 rv x) : rv = x := by
  have hb : pw (-900) ≤ x.toRat := by rcases h.bnd with h | h; exact h.2; omega
  have hx : 0 < x.toRat := DS.lt_le (pw_pos _) hb
  have hv := h.val
  rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one] at hv
  exact toRat_inj h.rf h.xf (not_zero_of_pos (by rw [hv]; exact hx)) hv

/-- With no scaling, `x` is far from the subnormal range. -/
theorem Sc.bexp0 {rv x : F64} (h : Sc 0 rv x) : 100 ≤ x.bexp := by
  have hb : pw (-900) ≤ x.toRat := by rcases h.bnd with h | h; exact h.2; omega
  exact bexp_ge_of_val h.xf h.xs (k := 100) (by omega) (Rat.le_trans (pw_le (by omega)) hb)

theorem Sc.bexp106 {rv x : F64} (h : Sc 106 rv x) : x.bexp < 800 := by
  have hb : x.toRat < pw (-300) := by rcases h.bnd with h | h; omega; exact h.2
  exact bexp_lt_of_val h.xf h.xs (k := 800) (DS.lt_le hb (pw_le (by omega))) (by omega)

/-- With scaling, a normal `x` has the fields of `rv` with the exponent 106 lower. -/
theorem Sc.normal106 {rv x : F64} (h : Sc 106 rv x) (hx : 1 ≤ x.bexp) :
    rv.bexp = x.bexp + 106 ∧ rv.frac = x.frac := by
  have hu := h.bexp106
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := shift_exists h.xs hx 106 (by omega) (by omega) (by omega)
  have : rv = c := by
    refine toRat_inj h.rf c2 ?_ (by rw [h.val, c5]; rfl)
    apply not_zero_of_pos; rw [h.val]
    exact Rat.mul_pos (DS.lt_le (pw_pos _) (val_ge_of_bexp h.xf h.xs hx)) (pw_pos _)
  subst this
  exact ⟨by omega, c4⟩

/-- With scaling, a subnormal `x` is `rv` with the low `107 - bexp` bits (all zero) dropped. -/
theorem Sc.sub106 {rv x : F64} (h : Sc 106 rv x) (hx : x.bexp = 0) (hz : x.frac ≠ 0) :
    55 ≤ rv.bexp ∧ rv.bexp ≤ 106 ∧ 2 ^ 52 + rv.frac = x.frac * 2 ^ (107 - rv.bexp) := by
  have hv := h.val
  rw [DS.toRat_pos_eq h.xf h.xs, mant_sub hx, lsb_sub (by omega), Rat.mul_assoc, ← pw_add] at hv
  have hv : rv.toRat = (x.frac : Rat) * pw (-968) := hv
  have h1 : (1 : Rat) ≤ (x.frac : Rat) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have h2 : (x.frac : Rat) < ((2 ^ 52 : Nat) : Rat) := by exact_mod_cast frac_lt x
  have lo : pw (-968) ≤ rv.toRat := by
    rw [hv]; have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pw_pos (-968)))
    rwa [Rat.one_mul] at this
  have hi : rv.toRat < pw (-916) := by
    rw [hv]; have := Rat.mul_lt_mul_of_pos_right h2 (pw_pos (-968))
    rw [← pw_natCast, ← pw_add] at this; exact this
  have b1 : 55 ≤ rv.bexp := bexp_ge_of_val h.rf h.rs (k := 55) (by omega) lo
  have b2 : rv.bexp < 107 := bexp_lt_of_val h.rf h.rs (k := 107) hi (by omega)
  refine ⟨b1, by omega, ?_⟩
  rw [DS.toRat_pos_eq h.rf h.rs, mant_normal (by omega), lsb_normal (by omega)] at hv
  have e : pw (-968) = ((2 ^ (107 - rv.bexp) : Nat) : Rat) * pw ((rv.bexp : Int) - 1075) := by
    rw [← pw_natCast, ← pw_add]; congr 1; omega
  rw [e, ← Rat.mul_assoc] at hv
  have := mul_right_cancel' (pw_ne _) hv
  exact_mod_cast this

theorem Sc.zero106 {rv x : F64} (h : Sc 106 rv x) (hx : x.bexp = 0) (hz : x.frac = 0) :
    rv.bexp = 0 ∧ rv.frac = 0 := by
  have : x.isZero = true := (isZero_eq x).2 ⟨hx, hz⟩
  have hv := h.val
  rw [toRat_of_isZero this, Rat.zero_mul] at hv
  exact (isZero_eq rv).1 (isZero_of_val0 h.rf hv)

theorem Sc.cases {S : Nat} {rv x : F64} (h : Sc S rv x) : S = 0 ∨ S = 106 := by
  rcases h.bnd with h | h; exact Or.inl h.1; exact Or.inr h.1

theorem word_fields {x : F64} (hs : x.sign = false) :
    word1 x = x.frac % 2 ^ 32 ∧ word0 x &&& Frac_mask = x.frac / 2 ^ 32 ∧
      word0 x &&& Exp_mask = x.bexp * 2 ^ 20 ∧ (word0 x &&& Exp_mask) / 2 ^ Exp_shift = x.bexp :=
  ⟨(word_parts x).2.1, frac_word x, exp_word hs, by rw [exp_word hs]; unfold Exp_shift; omega⟩

/-! ## `sulp` -/

theorem ulpD_hasVal {x : F64} (hs : x.sign = false) (hb : 53 ≤ x.bexp) (hf : x.isFinite = true) :
    HasVal (ulpD x) (pw x.lsbExp) := by
  have h := (ulpSpec_proven x hs hb hf).1
  exact ⟨fin_of_pos (by rw [h]; exact pw_pos _), h⟩

theorem sulp_hasVal {S : Nat} {rv x : F64} (h : Sc S rv x) :
    HasVal (sulp rv S) (pw x.lsbExp * pw S) := by
  rcases h.cases with rfl | rfl
  · obtain rfl := h.eq0
    rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one]
    have := h.bexp0
    have e : sulp rv 0 = ulpD rv := by simp [sulp]
    rw [e]; exact ulpD_hasVal h.xs (by omega) h.xf
  · have hE := (word_fields h.rs).2.2.2
    unfold sulp
    rw [hE]
    by_cases hc : rv.bexp < 107
    · have h1 : x.bexp ≤ 0 := by
        apply Nat.not_lt.1; intro hx; have := (h.normal106 hx).1; omega
      have : (106 != 0 && decide (rv.bexp < 2 * P + 1)) = true := by
        simp only [P, Nat.reduceMul, Nat.reduceAdd, hc, decide_true]; rfl
      rw [this, lsb_sub (by omega), ← pw_add]
      simp only [↓reduceIte]
      unfold HasVal; decide +kernel
    · have : (106 != 0 && decide (rv.bexp < 2 * P + 1)) = false := by
        simp only [P, Nat.reduceMul, Nat.reduceAdd, hc, decide_false]; rfl
      rw [this]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : 1 ≤ x.bexp := by
        apply Nat.not_lt.1; intro hx
        by_cases hz : x.frac = 0
        · have := (h.zero106 (by omega) hz).1; omega
        · have := (h.sub106 (by omega) hz).2.1; omega
      have h2 := (h.normal106 h1).1
      have := ulpD_hasVal h.rs (by omega) h.rf
      rwa [show pw rv.lsbExp = pw x.lsbExp * pw (106 : Nat) by
        rw [← pw_add, lsb_normal (by omega), lsb_normal h1]; congr 1; omega] at this

/-! ## `sd2b` -/

theorem limbs2 {a t : Nat} (ha : a < 2 ^ 32) (ht : t < 2 ^ 32) :
    Bigint.val { x := if t == 0 then [a] else [a, t] } = a + 2 ^ 32 * t ∧
      Normal { x := if t == 0 then [a] else [a, t] } := by
  by_cases h : t = 0
  · subst h
    refine ⟨by simp [Bigint.val, Bigint.limbsVal], ⟨?_, by simp, Or.inl (by simp [Bigint.wds])⟩⟩
    intro d hd; simp at hd; omega
  · refine ⟨by simp [h, Bigint.val, Bigint.limbsVal], ⟨?_, by simp [h], Or.inr (by simp [h, Bigint.top])⟩⟩
    intro d hd; simp [h] at hd; omega

theorem or_msk {a : Nat} (h : a < 2 ^ 20) : a ||| Exp_msk1 = 2 ^ 20 + a := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 20) h 1
  rw [Nat.or_comm, show (Exp_msk1 : Nat) = 2 ^ 20 * 1 from rfl, ← this]

/-- `sd2b(&rv, bc.scale, &e)` returns the significand and exponent of `rv / 2 ** scale`. -/
theorem sd2b_sc {S : Nat} {rv x : F64} (h : Sc S rv x) :
    (sd2b rv S).1.val = x.mant ∧ (sd2b rv S).2 = x.lsbExp ∧ Normal (sd2b rv S).1 := by
  obtain ⟨w1, w2, -, w4⟩ := word_fields h.rs
  have hfl := frac_lt rv
  have hsplit : rv.frac = rv.frac % 2 ^ 32 + 2 ^ 32 * (rv.frac / 2 ^ 32) := by omega
  have ha : rv.frac % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb : rv.frac / 2 ^ 32 < 2 ^ 20 := by omega
  rcases h.cases with rfl | rfl
  · obtain rfl := h.eq0
    obtain ⟨h1, h2⟩ := sd2bSpec_proven rv h.rs h.rf
    refine ⟨h1, h2, ?_⟩
    have := h.bexp0
    unfold sd2b
    simp only [w4, w2, w1, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hlt : ¬ Etiny - 1 + (rv.bexp : Int) < Etiny := by unfold Etiny; omega
    simp only [hlt, ↓reduceIte, or_msk hb]
    exact (limbs2 ha (by omega)).2
  · unfold sd2b
    simp only [w4, w2, w1]
    by_cases hx : 1 ≤ x.bexp
    · obtain ⟨e1, e2⟩ := h.normal106 hx
      have hlt : ¬ Etiny - 1 + (rv.bexp : Int) < Etiny := by unfold Etiny; omega
      simp only [hlt, ↓reduceIte, or_msk hb]
      have c1 : ((106 : Nat) != 0 && (rv.frac % 2 ^ 32 != 0 || 2 ^ 20 + rv.frac / 2 ^ 32 != 0)) = true := by
        have : (2 ^ 20 + rv.frac / 2 ^ 32 != 0) = true := by simp
        rw [this]; simp
      have hlt2 : ¬ Etiny - 1 + (rv.bexp : Int) - ((106 : Nat) : Int) < Etiny := by unfold Etiny; omega
      simp only [c1, hlt2, ↓reduceIte]
      obtain ⟨g1, g2⟩ := limbs2 (t := 2 ^ 20 + rv.frac / 2 ^ 32) ha (by omega)
      refine ⟨?_, ?_, g2⟩
      · rw [g1, mant_normal hx, ← e2]; omega
      · rw [lsb_normal hx]; unfold Etiny; omega
    · have hx0 : x.bexp = 0 := by omega
      by_cases hz : x.frac = 0
      · obtain ⟨e1, e2⟩ := h.zero106 hx0 hz
        rw [e1, e2, mant_sub hx0, hz, lsb_sub (by omega)]
        refine ⟨by decide, by decide, (limbs2 (a := 0) (t := 0) (by decide) (by decide)).2⟩
      · obtain ⟨e1, e2, e3⟩ := h.sub106 hx0 hz
        have hlt : ¬ Etiny - 1 + (rv.bexp : Int) < Etiny := by unfold Etiny; omega
        simp only [hlt, ↓reduceIte, or_msk hb]
        have c1 : ((106 : Nat) != 0 && (rv.frac % 2 ^ 32 != 0 || 2 ^ 20 + rv.frac / 2 ^ 32 != 0)) = true := by
          have : (2 ^ 20 + rv.frac / 2 ^ 32 != 0) = true := by simp
          rw [this]; simp
        have hlt2 : Etiny - 1 + (rv.bexp : Int) - ((106 : Nat) : Int) < Etiny := by unfold Etiny; omega
        simp only [c1, hlt2, ↓reduceIte]
        have ht : (Etiny - (Etiny - 1 + (rv.bexp : Int) - ((106 : Nat) : Int))).toNat = 107 - rv.bexp := by
          unfold Etiny; omega
        rw [ht, mant_sub hx0, lsb_sub (by omega)]
        have hxf := frac_lt x
        generalize 107 - rv.bexp = t at *
        have ht1 : 1 ≤ t := by omega
        have ht2 : t ≤ 52 := by omega
        generalize hu : 2 ^ 20 + rv.frac / 2 ^ 32 = u at *
        generalize hw : rv.frac % 2 ^ 32 = w at *
        have hM : u * 2 ^ 32 + w = x.frac * 2 ^ t := by omega
        have hu21 : u < 2 ^ 21 := by omega
        have hdiv : (u * 2 ^ 32 + w) / 2 ^ t = x.frac := by
          rw [hM]; exact Nat.mul_div_cancel _ (Nat.two_pow_pos t)
        by_cases h32 : 32 ≤ t
        · simp only [h32, ↓reduceIte]
          have hdu : u / 2 ^ (t - 32) = x.frac := by
            rw [← hdiv, show 2 ^ t = 2 ^ 32 * 2 ^ (t - 32) by rw [← Nat.pow_add]; congr 1; omega,
              ← Nat.div_div_eq_div_mul]
            congr 1; omega
          have hs0 : ∀ k, shl32 0 k = 0 := by intro k; simp [shl32]
          by_cases ht32 : t - 32 = 0
          · simp only [ht32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [ht32] at hdu
            obtain ⟨g1, g2⟩ := limbs2 (a := u) (t := 0) (by omega) (by decide)
            refine ⟨?_, rfl, g2⟩
            rw [g1]; simpa using hdu
          · have c2 : (t - 32 != 0) = true := by simpa using ht32
            simp only [c2, ↓reduceIte, hs0, Nat.or_zero, Nat.zero_div, hdu]
            have hlt : x.frac < 2 ^ 32 := by
              rw [← hdu]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
            obtain ⟨g1, g2⟩ := limbs2 (a := x.frac) (t := 0) hlt (by decide)
            exact ⟨by rw [g1]; omega, rfl, g2⟩
        · simp only [h32, ↓reduceIte]
          have c2 : (t != 0) = true := by simp; omega
          simp only [c2, ↓reduceIte]
          have hq : w / 2 ^ t < 2 ^ (32 - t) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), ← Nat.pow_add, show 32 - t + t = 32 by omega]; exact ha
          rw [shl32_eq (by omega), add_or hq, show 32 - (32 - t) = t by omega]
          have hds := div_split u w (t := t) (by omega)
          rw [hdiv] at hds
          have hr : u % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
          have hlow : 2 ^ (32 - t) * (u % 2 ^ t) + w / 2 ^ t < 2 ^ 32 := by
            have := Nat.mul_le_mul_left (2 ^ (32 - t)) (show u % 2 ^ t + 1 ≤ 2 ^ t by omega)
            rw [← Nat.pow_add, show 32 - t + t = 32 by omega, Nat.mul_add] at this
            omega
          obtain ⟨g1, g2⟩ := limbs2 (t := u / 2 ^ t) hlow
            (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
          exact ⟨by rw [g1, hds]; omega, rfl, g2⟩

theorem x0_parity {b : Bigint} : b.x0 % 2 = b.val % 2 := by
  unfold Bigint.x0 Bigint.val
  cases b.x with
  | nil => rfl
  | cons d ds => simp only [List.headD_cons, Bigint.limbsVal]; omega

/-! ## Rounding on the scaled side -/

/-- The rationals whose rounding commutes with the scaling by `2 ** S`: the normal ones (or just
below `2 ** -1022`, where both sides round up to it) and the multiples of the least double. -/
def Fits (S : Nat) (q : Rat) : Prop :=
  (S = 0 ∧ pw (-900) ≤ q ∧ q < overflowLimit) ∨
    (S = 106 ∧ q < pw (-301) ∧
      (pw (-1022) - pw (-1077) ≤ q ∨ ∃ N : Nat, N ≤ 2 ^ 53 ∧ q = (N : Rat) * pw (-1074)))

def dblMin : F64 := ofBits (2 ^ 52)

theorem dblMin_facts : dblMin.isFinite = true ∧ dblMin.sign = false ∧ dblMin.isZero = false ∧
    dblMin.toRat = pw (-1022) ∧ DS.loH dblMin = pw (-1075) ∧ dblMin.bexp = 1 ∧ dblMin.frac = 0 := by
  decide +kernel

def scMin : F64 := ofBits (107 * 2 ^ 52)

theorem scMin_facts : scMin.isFinite = true ∧ scMin.sign = false ∧ scMin.isZero = false ∧
    scMin.toRat = pw (-916) ∧ DS.loH scMin = pw (-970) := by
  decide +kernel

theorem ofRat_sc {S : Nat} {q : Rat} (h : Fits S q) :
    Sc S (if q * pw S = 0 then zero false else ofRat (q * pw S)) (ofRat q) := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have hq : 0 < q := DS.lt_le (pw_pos _) h1
    rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one, ite_eq_right (Rat.ne_of_gt hq)]
    have f : (ofRat q).isFinite = true := by
      rw [ofRat_isFinite, abs_of_nonneg (Rat.le_of_lt hq)]; exact h2
    have s := sign_ofRat (Rat.le_of_lt hq)
    exact ⟨f, s, f, s, by rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one],
      Or.inl ⟨rfl, ofRat_mono_rep f (rep_pw (by omega)) h1⟩⟩
  · have hlim : pw (-301) < overflowLimit := lt_trans' (pw_lt (by omega)) pw1023_lt_limit
    have hup : q * pw 106 < pw (-195) := by
      have := Rat.mul_lt_mul_of_pos_right h1 (pw_pos 106)
      rwa [← pw_add] at this
    have hup2 : pw (-195) < pw 1023 := pw_lt (by omega)
    have fin2 : 0 ≤ q → (ofRat (q * pw 106)).isFinite = true ∧ (ofRat q).isFinite = true ∧
        (ofRat q).toRat ≤ pw (-301) := by
      intro h0
      have f2 : (ofRat q).isFinite = true := by
        rw [ofRat_isFinite, abs_of_nonneg h0]; exact lt_trans' h1 hlim
      refine ⟨?_, f2, ofRat_mono_rep' f2 (rep_pw (by omega)) (Rat.le_of_lt h1)⟩
      rw [ofRat_isFinite, abs_of_nonneg (Rat.mul_nonneg h0 (Rat.le_of_lt (pw_pos _)))]
      exact lt_trans' (lt_trans' hup hup2) pw1023_lt_limit
    have hb300 : pw (-301) < pw (-300) := pw_lt (by omega)
    show Sc 106 (if q * pw 106 = 0 then zero false else ofRat (q * pw 106)) (ofRat q)
    have fin : 0 ≤ q → q * pw 106 ≠ 0 → (ofRat (q * pw 106)).toRat = (ofRat q).toRat * pw 106 →
        Sc 106 (if q * pw 106 = 0 then zero false else ofRat (q * pw 106)) (ofRat q) := by
      intro h0 hn hv
      obtain ⟨f1, f2, f3⟩ := fin2 h0
      rw [ite_eq_right hn]
      exact ⟨f1, sign_ofRat (Rat.mul_nonneg h0 (Rat.le_of_lt (pw_pos _))), f2, sign_ofRat h0, hv,
        Or.inr ⟨rfl, DS.lt_le' f3 hb300⟩⟩
    rcases h2 with h2 | ⟨N, hN, rfl⟩
    · have hp : pw (-1077) < pw (-1022) := pw_lt (by omega)
      have hq : 0 < q := by grind
      have hqj := Rat.mul_pos hq (pw_pos 106)
      apply fin (Rat.le_of_lt hq) (Rat.ne_of_gt hqj)
      by_cases h3 : pw (-1022) ≤ q
      · refine (shift_ofRat hq h3 ?_ (lt_trans' hup hup2) (by omega) (by omega) (lt_trans' h1 hlim)).2
        have := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (pw_pos 106))
        rw [← pw_add] at this
        exact Rat.le_trans (pw_le (by omega)) this
      · have h3 : q < pw (-1022) := Rat.not_le.1 h3
        obtain ⟨a1, a2, a3, a4, a5, -, -⟩ := dblMin_facts
        obtain ⟨b1, b2, b3, b4, b5⟩ := scMin_facts
        have e1 : ofRat q = dblMin := by
          apply DS.inI_ofRat a1 a2 a3
          have hh := DS.hiH_eq dblMin
          have hp2 := pw_pos dblMin.lsbExp
          have : pw (-1077) < pw (-1075) := pw_lt (by omega)
          unfold DS.InI DS.InIv
          rw [a4, a5]
          exact ⟨Or.inl (by grind), Or.inl (by grind)⟩
        have e2 : ofRat (q * pw 106) = scMin := by
          apply DS.inI_ofRat b1 b2 b3
          have hh := DS.hiH_eq scMin
          have hp2 := pw_pos scMin.lsbExp
          have k1 := Rat.mul_lt_mul_of_pos_right h3 (pw_pos 106)
          have k2 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (pw_pos 106))
          rw [show (pw (-1022) - pw (-1077)) * pw 106 = pw (-1022) * pw 106 - pw (-1077) * pw 106 by grind,
            ← pw_add, ← pw_add] at k2
          rw [← pw_add] at k1
          have k1 : q * pw 106 < pw (-916) := k1
          have k2 : pw (-916) - pw (-971) ≤ q * pw 106 := k2
          have : pw (-971) < pw (-970) := pw_lt (by omega)
          unfold DS.InI DS.InIv
          rw [b4, b5]
          exact ⟨Or.inl (by grind), Or.inl (by grind)⟩
        rw [e1, e2, a4, b4, ← pw_add]; rfl
    · have h0 : (0 : Rat) ≤ (N : Rat) * pw (-1074) := grid_nonneg N _
      have e : (N : Rat) * pw (-1074) * pw 106 = (N : Rat) * pw (-968) := by
        rw [Rat.mul_assoc, ← pw_add]; rfl
      by_cases hn : (N : Rat) * pw (-1074) * pw 106 = 0
      · have hq : (N : Rat) * pw (-1074) = 0 := mul_right_cancel' (pw_ne 106) (by rw [hn, Rat.zero_mul])
        rw [ite_eq_left hn, hq, ofRat_zero]
        have z1 := zero_isFinite false
        have z2 := zero_sign false
        exact ⟨z1, z2, z1, z2, by rw [zero_toRat, Rat.zero_mul], Or.inr ⟨rfl, by rw [zero_toRat]; exact pw_pos _⟩⟩
      · apply fin h0 hn
        rw [ofRat_exact (rep_nat hN (by omega)) (by rw [abs_of_nonneg h0]; exact lt_trans' h1 hlim), e,
          ofRat_exact (rep_nat hN (by omega))]
        rw [← e, abs_of_nonneg (Rat.mul_nonneg h0 (Rat.le_of_lt (pw_pos _)))]
        exact lt_trans' (lt_trans' hup hup2) pw1023_lt_limit

/-- Adding to the scaled value rounds like adding to `x`. -/
theorem add_sc {S : Nat} {rv x a : F64} {A : Rat} (h : Sc S rv x) (ha : HasVal a (A * pw S))
    (hq : Fits S (x.toRat + A)) : Sc S (F64.add rv a) (ofRat (x.toRat + A)) := by
  rw [add_of_finite h.rf ha.1, h.rs, Bool.false_and, h.val, ha.2, ← Rat.add_mul]
  exact ofRat_sc hq

theorem sub_sc {S : Nat} {rv x a : F64} {A : Rat} (h : Sc S rv x) (ha : HasVal a (A * pw S))
    (hq : Fits S (x.toRat - A)) : Sc S (F64.sub rv a) (ofRat (x.toRat - A)) := by
  have e : x.toRat - A = x.toRat + -A := by grind
  unfold F64.sub
  rw [e] at hq ⊢
  refine add_sc h ?_ hq
  have := neg_hasVal ha
  rwa [Rat.neg_mul]

/-- The multiplication at the end, dtoa.c:2071-2075, undoes the scaling exactly. -/
theorem unscale {rv x : F64} (h : Sc 106 rv x) :
    F64.mul rv (mkWords (Exp_1 - 2 * P * Exp_msk1) 0) = x := by
  have hc : (mkWords (Exp_1 - 2 * P * Exp_msk1) 0).isFinite = true ∧
      (mkWords (Exp_1 - 2 * P * Exp_msk1) 0).sign = false ∧
      (mkWords (Exp_1 - 2 * P * Exp_msk1) 0).toRat = pw (-106) := by decide +kernel
  rw [mul_of_finite h.rf hc.1, h.rs, hc.2.1, hc.2.2, h.val]
  rw [show x.toRat * pw ((106 : Nat) : Int) * pw (-106) = x.toRat from pw_cancel _ 106]
  by_cases hz : x.toRat = 0
  · rw [ite_eq_left hz]
    have := eq_zero_of_isZero (isZero_of_val0 h.xf hz)
    rw [this, h.xs]; rfl
  · rw [ite_eq_right hz]
    refine ofRat_toRat h.xf ?_
    cases hc : x.isZero
    · rfl
    · exact absurd (toRat_of_isZero hc) hz

end DStr
end PyLean.Binary64
