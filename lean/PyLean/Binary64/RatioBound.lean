import PyLean.Binary64.RatioProof
import PyLean.Binary64.Lemmas
import PyLean.Binary64.BigintProps2
import PyLean.Binary64.Props

/-!
The 2.5-ulp bound for `ratio` (dtoa.c:1084-1103), part 1: `ofRat` half-ulp and lsb facts, the
top-three-limb window of a bigint (`val_window`), and the `b2d` interval (`val_interval`, `b2d_props`).
-/

namespace PyLean.Binary64

open PyLean.Binary64 PyLean.Binary64.F64 PyLean.Binary64.Bigint

theorem abs_cases' {a : Rat} : (0 ≤ a ∧ Rat.abs a = a) ∨ (a < 0 ∧ Rat.abs a = -a) := by
  by_cases h : 0 ≤ a
  · exact Or.inl ⟨h, abs_of_nonneg h⟩
  · exact Or.inr ⟨by grind, abs_of_nonpos (by grind)⟩

/-- The successor on the grid `2^l` is a number of the format (the mantissa may carry into `2^53`). -/
theorem rep_succ (M : Nat) (l : Int) (hM : M < 2 ^ 53) (hl : -1074 ≤ l) :
    Rep binary64 ((M : Rat) * pw l + pw l) := by
  by_cases h : M + 1 < 2 ^ 53
  · refine ⟨M + 1, l, ?_, ?_, Or.inl ?_⟩
    · simpa [binary64] using h
    · simpa [Fmt.etiny, binary64] using hl
    · rw [Rat.natCast_add]; grind
  · have hM1 : M + 1 = 2 ^ 53 := by omega
    refine ⟨2 ^ 52, l + 1, ?_, ?_, Or.inl ?_⟩
    · simp [binary64]
    · simp [Fmt.etiny, binary64]; omega
    · have h1 : ((M + 1 : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) := by rw [hM1]
      have h2 : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 : Nat) : Rat) := by
        rw [show (2 ^ 53 : Nat) = 2 * 2 ^ 52 by decide, Rat.natCast_mul]; rfl
      rw [Rat.natCast_add] at h1
      rw [pw_succ]
      grind

/-- The predecessor on the grid `2^l` is a number of the format. -/
theorem rep_pred (M : Nat) (l : Int) (hM : M < 2 ^ 53) (hl : -1074 ≤ l) (h1 : 1 ≤ M) :
    Rep binary64 ((M : Rat) * pw l - pw l) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  refine ⟨N, l, ?_, ?_, Or.inl ?_⟩
  · simp [binary64]; omega
  · simpa [Fmt.etiny, binary64] using hl
  · rw [Rat.natCast_add]; grind

/-- Half an ulp: for positive `Q` whose rounding is finite, `|Q - ofRat Q| ≤ 2^lsbExp / 2`. -/
theorem ofRat_half_ulp (Q : Rat) (hQ : 0 < Q) (hfin : (ofRat Q).isFinite = true) :
    2 * Rat.abs (Q - (ofRat Q).toRat) ≤ pw (ofRat Q).lsbExp := by
  have hq : Q ≠ 0 := by grind
  have hsign : (ofRat Q).sign = false := by
    rcases ofRat_cases hq with ⟨_, hinf⟩ | ⟨m, e, hdec, _, _⟩
    · exfalso
      rw [hinf] at hfin
      have : decide (Q < 0) = false := by simp; grind
      rw [this] at hfin
      revert hfin; decide +kernel
    · have := hdec.sign
      rw [this]
      simp; grind
  have hr := toRat_of_finite hfin
  rw [hsign] at hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  have hM := mant_lt (ofRat Q)
  have hl := lsbExp_ge (ofRat Q)
  have hn : ∀ y : Rat, Rep binary64 y →
      Rat.abs (Q - (ofRat Q).toRat) ≤ Rat.abs (Q - y) := fun y hy => ofRat_nearest_rep Q hfin hy
  generalize (ofRat Q).mant = M at *
  generalize (ofRat Q).lsbExp = l at *
  generalize (ofRat Q).toRat = r at *
  by_cases hle : r ≤ Q
  · have h1 := hn _ (rep_succ M l hM hl)
    have hg := pw_pos l
    rcases abs_cases' (a := Q - r) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases abs_cases' (a := Q - ((M : Rat) * pw l + pw l)) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    grind
  · have hM1 : 1 ≤ M := by
      by_cases h0 : M = 0
      · subst h0; exfalso; simp at hr; grind
      · omega
    have h1 := hn _ (rep_pred M l hM hl hM1)
    have hg := pw_pos l
    rcases abs_cases' (a := Q - r) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases abs_cases' (a := Q - ((M : Rat) * pw l - pw l)) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    grind

/-- If `2^j ≤ Q` then the grid of `ofRat Q` is at least `2^(j - 52)` (for `j ≥ -1022`). -/
theorem ofRat_lsb_ge (Q : Rat) (j : Int) (hj : -1022 ≤ j) (hQ : pw j ≤ Q)
    (hfin : (ofRat Q).isFinite = true) : j - 52 ≤ (ofRat Q).lsbExp := by
  have hq : Q ≠ 0 := by have := pw_pos j; grind
  have hsign : (ofRat Q).sign = false := by
    rcases ofRat_cases hq with ⟨_, hinf⟩ | ⟨m, e, hdec, _, _⟩
    · exfalso
      rw [hinf] at hfin
      have : decide (Q < 0) = false := by simp; have := pw_pos j; grind
      rw [this] at hfin
      revert hfin; decide +kernel
    · have := hdec.sign
      rw [this]
      simp; have := pw_pos j; grind
  have hr := toRat_of_finite hfin
  rw [hsign] at hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  have hM := mant_lt (ofRat Q)
  have hrep : Rep binary64 (pw j) := by
    refine ⟨2 ^ 52, j - 52, by simp [binary64], by simp [Fmt.etiny, binary64]; omega, Or.inl ?_⟩
    have := pw_add (j - 52) 52
    rw [show j - 52 + 52 = j by omega] at this
    rw [this, show (52 : Int) = ((52 : Nat) : Int) from rfl, pw_natCast]
    grind
  have hn := ofRat_nearest_rep Q hfin hrep
  generalize (ofRat Q).mant = M at *
  generalize (ofRat Q).lsbExp = l at *
  generalize (ofRat Q).toRat = r at *
  have hrj : pw j ≤ r := by
    rcases abs_cases' (a := Q - r) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases abs_cases' (a := Q - pw j) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> grind
  by_cases h : j - 52 ≤ l
  · exact h
  · exfalso
    have h1 : pw l ≤ pw (j - 53) := pw_le (by omega)
    have h2 : (M : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hM
    have h3 : pw j = ((2 ^ 53 : Nat) : Rat) * pw (j - 53) := by
      have := pw_add (j - 53) 53
      rw [show j - 53 + 53 = j by omega] at this
      rw [this, show (53 : Int) = ((53 : Nat) : Int) from rfl, pw_natCast]
      grind
    have h4 : (M : Rat) * pw l ≤ (M : Rat) * pw (j - 53) :=
      Rat.mul_le_mul_of_nonneg_left h1 Rat.natCast_nonneg
    have h5 : (M : Rat) * pw (j - 53) < ((2 ^ 53 : Nat) : Rat) * pw (j - 53) :=
      Rat.mul_lt_mul_of_pos_right h2 (pw_pos _)
    grind

theorem win_abs (T L : Nat) (u v : Rat) (hu1 : u * v = 1) (hv : 0 < v) (hT : (T : Rat) = L * u) :
    (T : Rat) * v ≤ L ∧ (L : Rat) < ((T : Rat) + 1) * v := by
  have h1 : (L : Rat) * u * v = L := by rw [Rat.mul_assoc, hu1, Rat.mul_one]
  rw [hT, h1]
  constructor
  · exact Rat.le_refl
  · rw [Rat.add_mul, Rat.one_mul, h1]
    grind

theorem win_pw (n : Nat) (P : Rat) (hP : P = ((2 ^ (32 * n) : Nat) : Rat)) :
    pw (-(32 * (n : Int))) * P = 1 ∧ 0 < pw (-(32 * (n : Int))) := by
  have h : pw (32 * (n : Int)) = P := by
    rw [hP, ← pw_natCast]; congr 1
  refine ⟨?_, pw_pos _⟩
  rw [pw_neg, ← h]
  have := pw_pos (32 * (n : Int))
  exact Rat.inv_mul_cancel _ (by grind)

/-- Short lists: the top-three window is the value shifted up by `2^(32 k)`, `k = 3 - length`. -/
theorem win_short_nat (x : List Nat) (hlen : x.length ≤ 3) :
    ∃ k : Nat, (k : Int) = 3 - (x.length : Int) ∧
      x.reverse.getD 0 0 * 2 ^ 64 + x.reverse.getD 1 0 * 2 ^ 32 + x.reverse.getD 2 0 =
        limbsVal x * 2 ^ (32 * k) := by
  have h64 : (2 : Nat) ^ 64 = (2 ^ 32) * (2 ^ 32) := by rw [← Nat.pow_add]
  have h96 : (2 : Nat) ^ (32 * 3) = (2 ^ 32) * (2 ^ 32) * (2 ^ 32) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  have h64' : (2 : Nat) ^ (32 * 2) = (2 ^ 32) * (2 ^ 32) := by rw [← Nat.pow_add]
  have h32 : (2 : Nat) ^ (32 * 1) = 2 ^ 32 := by rw [Nat.mul_one]
  have h0 : (2 : Nat) ^ (32 * 0) = 1 := by rw [Nat.mul_zero, Nat.pow_zero]
  obtain ⟨r, hr⟩ : ∃ r, r = x.reverse := ⟨_, rfl⟩
  have hxr : x = r.reverse := by rw [hr, List.reverse_reverse]
  rw [← hr]
  rw [hxr] at hlen ⊢
  rcases r with _ | ⟨y, _ | ⟨n1, _ | ⟨n2, rest⟩⟩⟩
  · refine ⟨3, by simp, ?_⟩
    simp only [List.getD_nil, List.reverse_nil, limbsVal, Nat.zero_mul, Nat.add_zero]
  · refine ⟨2, by simp, ?_⟩
    have e1 : ([y] : List Nat).getD 0 0 = y := rfl
    have e2 : ([y] : List Nat).getD 1 0 = 0 := rfl
    have e3 : ([y] : List Nat).getD 2 0 = 0 := rfl
    have e4 : limbsVal ([y] : List Nat).reverse = y := by
      show limbsVal [y] = _
      simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
    rw [e1, e2, e3, e4, h64]
    try rw [h64']
    generalize (2 ^ 32 : Nat) = U
    grind
  · refine ⟨1, by simp, ?_⟩
    have e1 : ([y, n1] : List Nat).getD 0 0 = y := rfl
    have e2 : ([y, n1] : List Nat).getD 1 0 = n1 := rfl
    have e3 : ([y, n1] : List Nat).getD 2 0 = 0 := rfl
    have e4 : limbsVal ([y, n1] : List Nat).reverse = n1 + 2 ^ 32 * y := by
      show limbsVal [n1, y] = _
      simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
    rw [e1, e2, e3, e4, h64]
    try rw [h32]
    generalize (2 ^ 32 : Nat) = U
    grind
  · have hrest : rest = [] := by
      have := hlen
      simp only [List.length_reverse, List.length_cons] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    refine ⟨0, by simp, ?_⟩
    have e1 : ([y, n1, n2] : List Nat).getD 0 0 = y := rfl
    have e2 : ([y, n1, n2] : List Nat).getD 1 0 = n1 := rfl
    have e3 : ([y, n1, n2] : List Nat).getD 2 0 = n2 := rfl
    have e4 : limbsVal ([y, n1, n2] : List Nat).reverse = n2 + 2 ^ 32 * (n1 + 2 ^ 32 * y) := by
      show limbsVal [n2, n1, y] = _
      simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
    rw [e1, e2, e3, e4, h64]
    try rw [h0]
    generalize (2 ^ 32 : Nat) = U
    grind

theorem val_window (x : List Nat) (hx : Limbs32 x) :
    ((x.reverse.getD 0 0 * 2 ^ 64 + x.reverse.getD 1 0 * 2 ^ 32 + x.reverse.getD 2 0 : Nat) : Rat) *
        pw (32 * ((x.length : Int) - 3)) ≤ (limbsVal x : Rat) ∧
      (limbsVal x : Rat) <
        (((x.reverse.getD 0 0 * 2 ^ 64 + x.reverse.getD 1 0 * 2 ^ 32 + x.reverse.getD 2 0 : Nat) : Rat) + 1) *
          pw (32 * ((x.length : Int) - 3)) := by
  have hp : ∀ n : Nat, pw (32 * (n : Int)) = ((2 ^ (32 * n) : Nat) : Rat) := by
    intro n
    rw [← pw_natCast]; congr 1
  by_cases hl : x.length ≤ 3
  · obtain ⟨k, hk, hT⟩ := win_short_nat x hl
    have e : pw (32 * ((x.length : Int) - 3)) = pw (-(32 * (k : Int))) := by
      congr 1; omega
    rw [e]
    obtain ⟨h1, h2⟩ := win_pw k _ rfl
    exact win_abs _ _ _ _ (by rw [Rat.mul_comm]; exact h1) h2 (by rw [hT, Rat.natCast_mul])
  · obtain ⟨r, hr⟩ : ∃ r, r = x.reverse := ⟨_, rfl⟩
    have hxr : x = r.reverse := by rw [hr, List.reverse_reverse]
    rw [← hr]
    have hlen : x.length = r.length := by rw [hr, List.length_reverse]
    rw [hlen, hxr]
    rw [hxr] at hx
    rw [hlen] at hl
    rcases r with _ | ⟨y, _ | ⟨n1, _ | ⟨n2, rest⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · have hrest : Limbs32 rest.reverse := fun d hd => hx d (by simp at hd ⊢; grind)
      have hL := limbsVal_lt rest.reverse hrest
      rw [List.length_reverse] at hL
      have hv : limbsVal (y :: n1 :: n2 :: rest).reverse =
          limbsVal rest.reverse + 2 ^ (32 * rest.length) * (y * 2 ^ 64 + n1 * 2 ^ 32 + n2) := by
        simp [List.reverse_cons, limbsVal_append, limbsVal, Nat.mul_add]
        generalize 2 ^ (32 * rest.length) = P
        grind
      rw [hv]
      have e : pw (32 * ((((y :: n1 :: n2 :: rest).length : Nat) : Int) - 3)) =
          ((2 ^ (32 * rest.length) : Nat) : Rat) := by
        rw [show 32 * ((((y :: n1 :: n2 :: rest).length : Nat) : Int) - 3) =
          32 * (rest.length : Int) by simp only [List.length_cons]; omega, hp]
      rw [e]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      generalize y * 2 ^ 64 + n1 * 2 ^ 32 + n2 = T
      generalize 2 ^ (32 * rest.length) = P at *
      generalize limbsVal rest.reverse = L at *
      have hL' : (L : Rat) < P := Rat.natCast_lt_natCast.2 hL
      rw [Rat.natCast_add, Rat.natCast_mul]
      constructor <;> grind


theorem rev_getD_lt (x : List Nat) (hx : Limbs32 x) (i : Nat) : x.reverse.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?]
  split
  · exact hx _ (List.mem_reverse.1 (List.getElem_mem _))
  · decide

theorem top_getD (a : Bigint) : a.x.reverse.getD 0 0 = a.top := by
  have h : a.x.reverse.headD 0 = a.top := by
    unfold Bigint.top
    simp [List.getLastD_eq_getLast?, ← List.head?_reverse]
  rw [← h]
  cases a.x.reverse <;> simp

/-- `b2d`'s mantissa times `2^c` brackets the value of the bigint from below, within one unit. -/
theorem val_interval (a : Bigint) (hx : Limbs32 a.x) (hy0 : 0 < a.top) :
    ((b2d a).1.mant : Rat) * pw (((32 - hi0bits a.top : Nat) : Int) + 32 * (a.wds : Int) - 85) ≤
        (a.val : Rat) ∧
      (a.val : Rat) < (((b2d a).1.mant : Rat) + 1) *
        pw (((32 - hi0bits a.top : Nat) : Int) + 32 * (a.wds : Int) - 85) := by
  have htop : a.x.reverse.getD 0 0 = a.top := top_getD a
  have hmem : ∀ i, a.x.reverse.getD i 0 < 2 ^ 32 := rev_getD_lt a.x hx
  have hy : a.top < 2 ^ 32 := htop ▸ hmem 0
  have hm := b2d_mant a hy (hmem 1) (hmem 2) hy0
  have hw := val_window a.x hx
  have hh := hi0bits_spec a.top hy
  rw [htop] at hw
  unfold Bigint.val Bigint.wds
  generalize hT : a.top * 2 ^ 64 + a.x.reverse.getD 1 0 * 2 ^ 32 + a.x.reverse.getD 2 0 = T at hm hw
  generalize hM : (b2d a).1.mant = M at hm ⊢
  generalize hs : 43 - hi0bits a.top = s at hm
  have hdm := Nat.div_add_mod T (2 ^ s)
  have hmod := Nat.mod_lt T (show 0 < 2 ^ s from Nat.two_pow_pos s)
  rw [← hm] at hdm
  have hdm' : M * 2 ^ s + T % 2 ^ s = T := by rw [Nat.mul_comm]; exact hdm
  have hpos : (0 : Nat) < 2 ^ s := Nat.two_pow_pos s
  have e : pw (((32 - hi0bits a.top : Nat) : Int) + 32 * (a.x.length : Int) - 85) =
      ((2 ^ s : Nat) : Rat) * pw (32 * ((a.x.length : Int) - 3)) := by
    rw [← pw_natCast, ← pw_add]
    congr 1
    omega
  rw [e]
  obtain ⟨hlo, hhi⟩ := hw
  have hTle : T < (M + 1) * 2 ^ s := by
    have : (M + 1) * 2 ^ s = M * 2 ^ s + 2 ^ s := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hTge : M * 2 ^ s ≤ T := by omega
  have hq := pw_pos (32 * ((a.x.length : Int) - 3))
  generalize pw (32 * ((a.x.length : Int) - 3)) = u at *
  have hTge' : ((M : Rat) * ((2 ^ s : Nat) : Rat)) ≤ T := by
    rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 hTge
  have hTle' : (T : Rat) + 1 ≤ ((M : Rat) + 1) * ((2 ^ s : Nat) : Rat) := by
    have : (T + 1 : Nat) ≤ (M + 1) * 2 ^ s := hTle
    have := Rat.natCast_le_natCast.2 this
    simpa [Rat.natCast_add, Rat.natCast_mul] using this
  have h1 := Rat.mul_le_mul_of_nonneg_right hTge' (Rat.le_of_lt hq)
  have h2 := Rat.mul_le_mul_of_nonneg_right hTle' (Rat.le_of_lt hq)
  rw [Rat.mul_assoc] at h1 h2
  constructor
  · rw [← Rat.mul_assoc]
    grind
  · rw [← Rat.mul_assoc]
    grind

theorem div_cancel_helper (M N p u : Rat) (hN : N ≠ 0) (hu : u ≠ 0) :
    M * (p * u) / (N * u) = M / N * p := by grind

/-- A positive normal double's value. -/
theorem toRat_norm (v : F64) (hb1 : 1 ≤ v.bexp) (hb : v.bexp < 2047) (hs : v.bits < 2 ^ 63) :
    v.toRat = (v.mant : Rat) * pw ((v.bexp : Int) - 1075) := by
  have hfin : v.isFinite = true := by rw [F64.isFinite_eq]; omega
  have hsg : v.sign = false := by simp [F64.sign]; exact hs
  have hl : v.lsbExp = (v.bexp : Int) - 1075 := by simp [F64.lsbExp]; omega
  rw [toRat_of_finite hfin, hsg, hl]; rfl

/-- What `b2d` returns: a positive double with exponent field `1023`, mantissa in `[2^52, 2^53)`,
and second component `32 - hi0bits top`. -/
theorem b2d_props (a : Bigint) (hx : Limbs32 a.x) (hy0 : 0 < a.top) :
    (b2d a).1.bexp = 1023 ∧ (b2d a).1.bits < 2 ^ 63 ∧ (b2d a).2 = 32 - hi0bits a.top ∧
      2 ^ 52 ≤ (b2d a).1.mant ∧ (b2d a).1.mant < 2 ^ 53 := by
  have htop : a.x.reverse.getD 0 0 = a.top := top_getD a
  have hmem : ∀ i, a.x.reverse.getD i 0 < 2 ^ 32 := rev_getD_lt a.x hx
  have hy : a.top < 2 ^ 32 := htop ▸ hmem 0
  obtain ⟨hb, hs⟩ := b2dSpecFixed_proven a hy (hmem 1) (hmem 2)
  obtain ⟨X, w1, hX, hw1, he⟩ := b2d_form a hy (hmem 1) (hmem 2) hy0
  have hB : Exp_1 ||| X < 2 ^ 30 := Nat.or_lt_two_pow (by decide)
    (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by decide)))
  have hbits : (b2d a).1.bits < 2 ^ 63 := by
    rw [he]
    unfold mkWords F64.ofBits
    simp only [Nat.reducePow] at hB hw1 ⊢
    omega
  refine ⟨hb, hbits, hs, ?_, ?_⟩
  · unfold F64.mant; rw [if_neg (by rw [hb]; decide)]; omega
  · have := F64.frac_lt (b2d a).1
    unfold F64.mant; rw [if_neg (by rw [hb]; decide)]; omega

end PyLean.Binary64
