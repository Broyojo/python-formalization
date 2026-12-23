import PyLean.MathInt.FltGammaWhole

/-!
# `lanczos_sum` (Modules/mathmodule.c:351-378)

`lanczos_sum(x)` evaluates the rational function `num(x)/den(x)` with the coefficient tables of
:318-337, by Horner's rule in `x` for `x < 5.0` and in `1/x` otherwise ("For large x, the
obvious algorithm risks overflow, so we instead rescale the denominator and numerator", :357-364).

`LanczosSumWhole` states that the coefficient tables are the doubles of the C literals (as bit
patterns, checked against `float.hex` on CPython 3.15.2), that `lanczos_sum(x)` is the quotient
of the two separate Horner evaluations, each step rounded as written, and that for every `x` the
callers can pass (`x >= 1e-20`, the cut of `m_tgamma` and `m_lgamma`) the result is finite and
positive: neither branch overflows, whatever the size of `x`.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-- `lanczos_num_coeffs` (mathmodule.c:318-332) as `float.hex` bit patterns of the literals. -/
def lanczosNumBits : List Nat :=
  [0x4215ea5143c1a49e, 0x4223fc7075f54c57, 0x4220a132818ab61a, 0x4210b0b522e8261a,
   0x41f67fc1b3a5a1e8, 0x41d57418f5d3f33f, 0x41adab0c7bb95f2a, 0x417df876f95dcc98,
   0x4145f1e95080f44c, 0x4106b6421f8787eb, 0x40bf87ac0858d804, 0x406a5a607bbc3b52,
   0x40040d931ff62705]

/-- Horner's rule in `x` over a table, from its last entry down (:365-370). -/
def hornerX (cs : List F64) (x : F64) : F64 :=
  cs.reverse.foldl (fun a c => F64.add (F64.mul a x) c) c0

/-- Horner's rule in `1/x` over a table, from its first entry up (:371-376). -/
def hornerInv (cs : List F64) (x : F64) : F64 :=
  cs.foldl (fun a c => F64.add (F64.div a x) c) c0

/-- `lanczos_sum(x)` for every finite `x > 0` (its `assert(x > 0.0)`): the tables are the C
literals; the result is `hornerX(num, x) / hornerX(den, x)` for `x < 5.0` and
`hornerInv(num, x) / hornerInv(den, x)` otherwise, every operation rounded once; and for every
`x >= 1e-20` (all `m_tgamma` and `m_lgamma` pass) it is finite and positive. -/
def LanczosSumWhole : Prop :=
  lanczos_num_coeffs = lanczosNumBits.map F64.ofBits ∧
  lanczos_den_coeffs = ([0, 39916800, 120543840, 150917976, 105258076, 45995730, 13339535,
    2637558, 357423, 32670, 1925, 66, 1] : List Int).map F64.ofInt ∧
  ∀ x : F64, x.isFinite = true → 0 < x.toRat →
    lanczos_sum x =
      (if x.toRat < 5 then F64.div (hornerX lanczos_num_coeffs x) (hornerX lanczos_den_coeffs x)
       else F64.div (hornerInv lanczos_num_coeffs x) (hornerInv lanczos_den_coeffs x)) ∧
    (c1em20.toRat ≤ x.toRat → (lanczos_sum x).isFinite = true ∧ 0 < (lanczos_sum x).toRat)

/-! ## Splitting the zipped loop -/

theorem foldl_zip_pair {α β : Type} (f : α → F64 → α) (g : β → F64 → β) :
    ∀ (as bs : List F64) (a : α) (b : β), as.length = bs.length →
      (as.zip bs).foldl (fun (nd : α × β) (c : F64 × F64) => (f nd.1 c.1, g nd.2 c.2)) (a, b) =
        (as.foldl f a, bs.foldl g b)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, a, b, h => by
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact foldl_zip_pair f g xs ys _ _ (by simpa using h)

theorem zip_reverse_eq : ∀ (as bs : List F64), as.length = bs.length →
    (as.zip bs).reverse = as.reverse.zip bs.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have h' : xs.length = ys.length := by simpa using h
    simp only [List.zip_cons_cons, List.reverse_cons]
    rw [zip_reverse_eq xs ys h', List.zip_append (by simp [h'])]
    rfl

theorem lanczos_len : lanczos_num_coeffs.length = lanczos_den_coeffs.length := by
  simp [lanczos_num_coeffs, lanczos_den_coeffs]

theorem lanczos_sum_eq (x : F64) :
    lanczos_sum x =
      (if F64.lt x c5 then F64.div (hornerX lanczos_num_coeffs x) (hornerX lanczos_den_coeffs x)
       else F64.div (hornerInv lanczos_num_coeffs x) (hornerInv lanczos_den_coeffs x)) := by
  unfold lanczos_sum hornerX hornerInv
  dsimp only
  split
  · rw [zip_reverse_eq _ _ lanczos_len,
      foldl_zip_pair (fun a c => F64.add (F64.mul a x) c) (fun a c => F64.add (F64.mul a x) c) _ _
        _ _ (by simp [lanczos_len])]
  · rw [foldl_zip_pair (fun a c => F64.add (F64.div a x) c) (fun a c => F64.add (F64.div a x) c) _ _
        _ _ lanczos_len]

/-! ## Bounds -/

theorem rep_pw {k : Int} (hk : -1074 ≤ k) : Rep binary64 (pw k) :=
  ⟨1, k, by decide, by simpa [Fmt.etiny, binary64] using hk, Or.inl (by simp)⟩

theorem lim_pw {k : Int} (hk : k ≤ 1023) : Rat.abs (pw k) < overflowLimit := by
  rw [abs_of_nonneg (Rat.le_of_lt (pw_pos _))]
  have : pw k ≤ pw 1023 := pw_le hk
  have h2 : pw 1023 < overflowLimit := by decide +kernel
  grind

theorem div_facts {a b : F64} (fa : a.isFinite = true) (fb : b.isFinite = true)
    (hb : b.isZero = false) :
    (F64.div a b).toRat = rnd (a.toRat / b.toRat) ∧
    (F64.div a b).isFinite = (ofRat (a.toRat / b.toRat)).isFinite := by
  rw [div_of_finite fa fb hb]
  split
  · rename_i h
    rw [h, rnd_zero, zero_toRat, ofRat_zero_finite, zero_isFinite]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem qlt_le' {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem div_le_iff' {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  rw [← Rat.not_lt, Rat.lt_div_iff hc, Rat.not_lt]

theorem le_div_iff' {a b c : Rat} (hc : 0 < c) : b ≤ a / c ↔ b * c ≤ a := by
  rw [← Rat.not_lt, Rat.div_lt_iff hc, Rat.not_lt]

/-- One rounded operation landing in `[lo, hi]` (both doubles in range). -/
theorem op_between {r : F64} {q lo hi : Rat} (hv : r.toRat = rnd q)
    (hf : r.isFinite = (ofRat q).isFinite) (rl : Rep binary64 lo) (rh : Rep binary64 hi)
    (ll : Rat.abs lo < overflowLimit) (lh : Rat.abs hi < overflowLimit) (h1 : lo ≤ q) (h2 : q ≤ hi) :
    r.isFinite = true ∧ lo ≤ r.toRat ∧ r.toRat ≤ hi := by
  obtain ⟨f, l, h⟩ := rnd_between rl rh ll lh h1 h2
  exact ⟨by rw [hf]; exact f, by rw [hv]; exact l, by rw [hv]; exact h⟩

theorem rep0 : Rep binary64 0 := ⟨0, 0, by decide, by decide, Or.inl (by simp)⟩
theorem lim0 : Rat.abs 0 < overflowLimit := by decide +kernel

/-- A coefficient: a finite double in `[0, 2^36]`. -/
def CoefOk (c : F64) : Prop := c.isFinite = true ∧ 0 ≤ c.toRat ∧ c.toRat ≤ pw 36

/-- A Horner step in `x` (`0 < x < 8`) from `v` in `[0, 2^K]`: `c <= v*x + c <= 2^(K+4)`. -/
theorem stepX {v x c : F64} {K : Int} (fv : v.isFinite = true) (fx : x.isFinite = true)
    (hv0 : 0 ≤ v.toRat) (hvK : v.toRat ≤ pw K) (hx0 : 0 < x.toRat) (hx8 : x.toRat < 8)
    (hc : CoefOk c) (hK36 : 36 ≤ K) (hK : K ≤ 1019) :
    (F64.add (F64.mul v x) c).isFinite = true ∧ c.toRat ≤ (F64.add (F64.mul v x) c).toRat ∧
      (F64.add (F64.mul v x) c).toRat ≤ pw (K + 4) := by
  obtain ⟨fc, c0, cK⟩ := hc
  have cK' : c.toRat ≤ pw K := Rat.le_trans cK (pw_le hK36)
  obtain ⟨m1, m2, _⟩ := mul_facts fv fx
  have h8 : pw 3 = 8 := by decide +kernel
  have e3 : pw (K + 3) = pw K * 8 := by rw [pw_add, h8]
  have e4 : pw (K + 4) = pw K * 16 := by rw [pw_add]; rw [show pw 4 = 16 by decide +kernel]
  have hp := pw_pos K
  have b1 : 0 ≤ v.toRat * x.toRat := Rat.mul_nonneg hv0 (Rat.le_of_lt hx0)
  have b2 : v.toRat * x.toRat ≤ pw (K + 3) := by
    rw [e3]
    have := Rat.mul_le_mul_of_nonneg_right hvK (Rat.le_of_lt hx0)
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hx8) (Rat.le_of_lt hp)
    grind
  obtain ⟨fm, lm, um⟩ := op_between m1 m2 rep0 (rep_pw (by omega)) lim0 (lim_pw (by omega)) b1 b2
  obtain ⟨a1, a2⟩ := add_facts fm fc
  exact op_between a1 a2 (toRat_rep fc) (rep_pw (by omega)) (abs_toRat_lt fc) (lim_pw (by omega))
    (by grind) (by rw [e4]; rw [e3] at um; grind)

/-- A Horner step in `1/x` (`x >= 1`) from `v` in `[0, 2^K]`: `c <= v/x + c <= 2^(K+1)`. -/
theorem stepInv {v x c : F64} {K : Int} (fv : v.isFinite = true) (fx : x.isFinite = true)
    (hv0 : 0 ≤ v.toRat) (hvK : v.toRat ≤ pw K) (hx1 : 1 ≤ x.toRat)
    (hc : CoefOk c) (hK36 : 36 ≤ K) (hK : K ≤ 1022) :
    (F64.add (F64.div v x) c).isFinite = true ∧ c.toRat ≤ (F64.add (F64.div v x) c).toRat ∧
      (F64.add (F64.div v x) c).toRat ≤ pw (K + 1) := by
  obtain ⟨fc, c0, cK⟩ := hc
  have cK' : c.toRat ≤ pw K := Rat.le_trans cK (pw_le hK36)
  have hxz : x.isZero = false := by
    cases h : x.isZero
    · rfl
    · rw [toRat_of_isZero h] at hx1; exact absurd hx1 (by decide)
  obtain ⟨d1, d2⟩ := div_facts fv fx hxz
  have hp := pw_pos K
  have hx0 : 0 < x.toRat := by grind
  have b1 : 0 ≤ v.toRat / x.toRat := by
    rw [le_div_iff' hx0, Rat.zero_mul]; exact hv0
  have b2 : v.toRat / x.toRat ≤ pw K := by
    rw [div_le_iff' hx0]
    have h1 := Rat.mul_le_mul_of_nonneg_left hx1 hv0
    have h2 := Rat.mul_le_mul_of_nonneg_right hvK (Rat.le_of_lt hx0)
    rw [Rat.mul_one] at h1
    exact Rat.le_trans h1 h2
  obtain ⟨fm, lm, um⟩ := op_between d1 d2 rep0 (rep_pw (by omega)) lim0 (lim_pw (by omega)) b1 b2
  obtain ⟨a1, a2⟩ := add_facts fm fc
  exact op_between a1 a2 (toRat_rep fc) (rep_pw (by omega)) (abs_toRat_lt fc) (lim_pw (by omega))
    (by grind) (by rw [pw_succ]; grind)

theorem foldX {x : F64} (fx : x.isFinite = true) (hx0 : 0 < x.toRat) (hx8 : x.toRat < 8) :
    ∀ (cs : List F64) (v : F64) (K : Int), (∀ c ∈ cs, CoefOk c) → 36 ≤ K →
      K + 4 * cs.length ≤ 1023 → v.isFinite = true → 0 ≤ v.toRat → v.toRat ≤ pw K →
      let r := cs.foldl (fun a c => F64.add (F64.mul a x) c) v
      r.isFinite = true ∧ 0 ≤ r.toRat ∧ r.toRat ≤ pw (K + 4 * cs.length)
  | [], v, K, _, _, _, fv, h0, hK => by simpa using ⟨fv, h0, hK⟩
  | c :: cs, v, K, hc, hK36, hlen, fv, h0, hvK => by
    simp only [List.length_cons] at hlen
    obtain ⟨f1, l1, u1⟩ := stepX fv fx h0 hvK hx0 hx8 (hc c (by simp)) hK36 (by omega)
    have := foldX fx hx0 hx8 cs _ (K + 4) (fun c h => hc c (by simp [h])) (by omega) (by omega) f1
      (Rat.le_trans (hc c (by simp)).2.1 l1) u1
    simp only [List.foldl_cons, List.length_cons]
    rw [show K + 4 * ((cs.length + 1 : Nat) : Int) = K + 4 + 4 * (cs.length : Int) by push_cast; omega]
    exact this

theorem foldInv {x : F64} (fx : x.isFinite = true) (hx1 : 1 ≤ x.toRat) :
    ∀ (cs : List F64) (v : F64) (K : Int), (∀ c ∈ cs, CoefOk c) → 36 ≤ K →
      K + cs.length ≤ 1023 → v.isFinite = true → 0 ≤ v.toRat → v.toRat ≤ pw K →
      let r := cs.foldl (fun a c => F64.add (F64.div a x) c) v
      r.isFinite = true ∧ 0 ≤ r.toRat ∧ r.toRat ≤ pw (K + cs.length)
  | [], v, K, _, _, _, fv, h0, hK => by simpa using ⟨fv, h0, hK⟩
  | c :: cs, v, K, hc, hK36, hlen, fv, h0, hvK => by
    simp only [List.length_cons] at hlen
    obtain ⟨f1, l1, u1⟩ := stepInv fv fx h0 hvK hx1 (hc c (by simp)) hK36 (by omega)
    have := foldInv fx hx1 cs _ (K + 1) (fun c h => hc c (by simp [h])) (by omega) (by omega) f1
      (Rat.le_trans (hc c (by simp)).2.1 l1) u1
    simp only [List.foldl_cons, List.length_cons]
    rw [show K + ((cs.length + 1 : Nat) : Int) = K + 1 + (cs.length : Int) by push_cast; omega]
    exact this

/-- The coefficient facts the bounds use, evaluated by the kernel. -/
theorem coef_facts :
    (∀ c ∈ lanczos_num_coeffs, CoefOk c) ∧ (∀ c ∈ lanczos_den_coeffs, CoefOk c) ∧
    lanczos_num_coeffs.reverse =
      lanczos_num_coeffs.reverse.dropLast ++ [lanczos_num_coeffs.head!] ∧
    pw 34 ≤ lanczos_num_coeffs.head!.toRat ∧
    lanczos_den_coeffs.reverse =
      (lanczos_den_coeffs.reverse.dropLast.dropLast ++ [F64.ofInt 39916800]) ++ [F64.ofInt 0] ∧
    (F64.ofInt 39916800).isFinite = true ∧ (F64.ofInt 39916800).toRat = 39916800 ∧
    F64.ofInt 0 = c0 ∧
    lanczos_num_coeffs = lanczos_num_coeffs.dropLast ++ [lanczos_num_coeffs.getLast!] ∧
    pw 1 ≤ lanczos_num_coeffs.getLast!.toRat ∧
    lanczos_den_coeffs = lanczos_den_coeffs.dropLast ++ [c1] ∧
    lanczos_num_coeffs.length = 13 ∧ lanczos_den_coeffs.length = 13 ∧
    c5.isFinite = true ∧ c5.toRat = 5 ∧ pw (-67) ≤ c1em20.toRat ∧
    lanczos_num_coeffs.head! ∈ lanczos_num_coeffs ∧ lanczos_num_coeffs.getLast! ∈ lanczos_num_coeffs ∧
    c1 ∈ lanczos_den_coeffs := by
  refine ⟨?_, ?_, by rfl, ?_, by rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by rfl, ?_, by rfl, by rfl, by rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  all_goals first | (unfold CoefOk; decide +kernel) | decide +kernel

theorem lanczosSumWhole_proven : LanczosSumWhole := by
  refine ⟨by decide +kernel, rfl, fun x fx hx0 => ?_⟩
  obtain ⟨cn, cd, numR, num0, denR, f398, v398, o0, numS, numL, denS, ln, ld, f5, v5, c20, mh, mg,
    m1⟩ :=
    coef_facts
  have hlt5 : F64.lt x c5 = decide (x.toRat < 5) := by rw [lt_of_finite fx f5, v5]
  refine ⟨by rw [lanczos_sum_eq, hlt5]; by_cases h : x.toRat < 5 <;> simp [h], fun hx20 => ?_⟩
  have hx67 : pw (-67) ≤ x.toRat := Rat.le_trans c20 hx20
  rw [lanczos_sum_eq, hlt5]
  by_cases h5 : x.toRat < 5
  · simp only [h5, decide_true, ↓reduceIte]
    -- numerator: twelve steps, then the last coefficient (`>= 2^34`)
    have hnum : (hornerX lanczos_num_coeffs x).isFinite = true ∧
        pw 34 ≤ (hornerX lanczos_num_coeffs x).toRat ∧
        (hornerX lanczos_num_coeffs x).toRat ≤ pw 88 := by
      unfold hornerX
      rw [numR, List.foldl_append]
      have hc : ∀ c ∈ lanczos_num_coeffs.reverse.dropLast, CoefOk c :=
        fun c h => cn c (List.mem_reverse.1 (List.dropLast_subset _ h))
      have hl : lanczos_num_coeffs.reverse.dropLast.length = 12 := by simp [ln]
      obtain ⟨f1, l1, u1⟩ := foldX fx hx0 (by grind) _ c0 36 hc (by omega) (by rw [hl]; omega)
        c0_facts.1 (by rw [c0_facts.2.2.1]; exact Rat.le_refl)
        (by rw [c0_facts.2.2.1]; exact Rat.le_of_lt (pw_pos _))
      rw [hl] at u1
      have hlast : CoefOk lanczos_num_coeffs.head! := cn _ mh
      obtain ⟨f2, l2, u2⟩ := stepX f1 fx l1 u1 hx0 (by grind) hlast (by omega) (by omega)
      simp only [List.foldl_cons, List.foldl_nil]
      exact ⟨f2, Rat.le_trans num0 l2, by simpa using u2⟩
    -- denominator: eleven steps, `39916800`, then `* x + 0.0` (`>= 2^25 * 2^-67`)
    have hden : (hornerX lanczos_den_coeffs x).isFinite = true ∧
        pw (-42) ≤ (hornerX lanczos_den_coeffs x).toRat ∧
        (hornerX lanczos_den_coeffs x).toRat ≤ pw 88 := by
      unfold hornerX
      rw [denR, List.foldl_append, List.foldl_append]
      have hc : ∀ c ∈ lanczos_den_coeffs.reverse.dropLast.dropLast, CoefOk c :=
        fun c h => cd c (List.mem_reverse.1 (List.dropLast_subset _ (List.dropLast_subset _ h)))
      have hl : lanczos_den_coeffs.reverse.dropLast.dropLast.length = 11 := by simp [ld]
      obtain ⟨f1, l1, u1⟩ := foldX fx hx0 (by grind) _ c0 36 hc (by omega) (by rw [hl]; omega)
        c0_facts.1 (by rw [c0_facts.2.2.1]; exact Rat.le_refl)
        (by rw [c0_facts.2.2.1]; exact Rat.le_of_lt (pw_pos _))
      rw [hl] at u1
      have h398 : CoefOk (F64.ofInt 39916800) :=
        ⟨f398, by rw [v398]; decide, by rw [v398]; decide +kernel⟩
      obtain ⟨f2, l2, u2⟩ := stepX f1 fx l1 u1 hx0 (by grind) h398 (by omega) (by omega)
      rw [v398] at l2
      simp only [List.foldl_cons, List.foldl_nil, o0]
      try simp only [List.foldl_cons, List.foldl_nil] at f2 l2 u2
      obtain ⟨w, hw⟩ : ∃ w, F64.add (F64.mul (List.foldl (fun a c => F64.add (F64.mul a x) c) c0
          lanczos_den_coeffs.reverse.dropLast.dropLast) x) (F64.ofInt 39916800) = w := ⟨_, rfl⟩
      rw [hw] at f2 l2 u2 ⊢
      obtain ⟨m1, m2, _⟩ := mul_facts f2 fx
      have hp25 : pw 25 ≤ (39916800 : Rat) := by decide +kernel
      have b1 : pw (-42) ≤ w.toRat * x.toRat := by
        have e : pw (-42) = pw 25 * pw (-67) := by rw [← pw_add]; rfl
        rw [e]
        have := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hp25 l2) (Rat.le_of_lt (pw_pos (-67)))
        have := Rat.mul_le_mul_of_nonneg_left hx67
          (Rat.le_trans (Rat.le_trans (Rat.le_of_lt (pw_pos 25)) hp25) l2)
        grind
      have b2 : w.toRat * x.toRat ≤ pw 87 := by
        have e : pw 87 = pw 84 * 8 := by rw [show (87 : Int) = 84 + 3 by rfl, pw_add]; rfl
        rw [e]
        have := Rat.mul_le_mul_of_nonneg_right (show w.toRat ≤ pw 84 by simpa using u2) (Rat.le_of_lt hx0)
        have := Rat.mul_le_mul_of_nonneg_left (show x.toRat ≤ 8 by grind) (Rat.le_of_lt (pw_pos 84))
        grind
      obtain ⟨fm, lm, um⟩ := op_between m1 m2 (rep_pw (by omega)) (rep_pw (by omega))
        (lim_pw (by omega)) (lim_pw (by omega)) b1 b2
      obtain ⟨a1, a2⟩ := add_facts fm c0_facts.1
      rw [c0_facts.2.2.1, Rat.add_zero] at a1 a2
      have hm : rnd (F64.mul w x).toRat = (F64.mul w x).toRat :=
        ofRat_exact (toRat_rep fm) (abs_toRat_lt fm)
      rw [a1, hm]
      refine ⟨by rw [a2, ofRat_isFinite]; exact abs_toRat_lt fm, lm, Rat.le_trans um (pw_le (by omega))⟩
    obtain ⟨nf, nl, nu⟩ := hnum
    obtain ⟨df, dl, du⟩ := hden
    have dpos : 0 < (hornerX lanczos_den_coeffs x).toRat := qlt_le' (pw_pos _) dl
    have dz : (hornerX lanczos_den_coeffs x).isZero = false := by
      cases h : (hornerX lanczos_den_coeffs x).isZero
      · rfl
      · rw [toRat_of_isZero h] at dpos; simp at dpos
    obtain ⟨q1, q2⟩ := div_facts nf df dz
    generalize (hornerX lanczos_num_coeffs x).toRat = N at nl nu q1 q2
    generalize (hornerX lanczos_den_coeffs x).toRat = D at dl du dpos q1 q2
    have b1 : pw (-54) ≤ N / D := by
      rw [le_div_iff' dpos]
      have e : pw 34 = pw (-54) * pw 88 := by rw [← pw_add]; rfl
      have := Rat.mul_le_mul_of_nonneg_left du (Rat.le_of_lt (pw_pos (-54)))
      grind
    have b2 : N / D ≤ pw 130 := by
      rw [div_le_iff' dpos]
      have e : pw 88 = pw 130 * pw (-42) := by rw [← pw_add]; rfl
      have := Rat.mul_le_mul_of_nonneg_left dl (Rat.le_of_lt (pw_pos 130))
      grind
    obtain ⟨rf, rl, _⟩ := op_between q1 q2 (rep_pw (by omega)) (rep_pw (by omega))
      (lim_pw (by omega)) (lim_pw (by omega)) b1 b2
    exact ⟨rf, qlt_le' (pw_pos _) rl⟩
  · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hx1 : 1 ≤ x.toRat := by grind
    have hfold : ∀ (cs : List F64) (c : F64), (∀ c ∈ cs, CoefOk c) → cs.length ≤ 12 →
        CoefOk c → let r := hornerInv (cs ++ [c]) x
        r.isFinite = true ∧ c.toRat ≤ r.toRat ∧ r.toRat ≤ pw 49 := by
      intro cs c hc hl hcc
      unfold hornerInv
      rw [List.foldl_append]
      obtain ⟨f1, l1, u1⟩ := foldInv fx hx1 cs c0 36 hc (by omega) (by omega) c0_facts.1
        (by rw [c0_facts.2.2.1]; exact Rat.le_refl)
        (by rw [c0_facts.2.2.1]; exact Rat.le_of_lt (pw_pos _))
      obtain ⟨f2, l2, u2⟩ := stepInv f1 fx l1 u1 hx1 hcc (by omega) (by omega)
      simp only [List.foldl_cons, List.foldl_nil]
      exact ⟨f2, l2, Rat.le_trans u2 (pw_le (by omega))⟩
    have hnl : lanczos_num_coeffs.dropLast.length ≤ 12 := by simp [ln]
    have hdl : lanczos_den_coeffs.dropLast.length ≤ 12 := by simp [ld]
    obtain ⟨nf, nl, nu⟩ := hfold _ _ (fun c h => cn c (List.dropLast_subset _ h)) hnl
      (cn _ mg)
    obtain ⟨df, dl, du⟩ := hfold _ _ (fun c h => cd c (List.dropLast_subset _ h)) hdl
      (cd _ m1)
    rw [← numS] at nf nl nu
    rw [← denS] at df dl du
    have v1 : c1.toRat = 1 := by decide +kernel
    rw [v1] at dl
    have dpos : 0 < (hornerInv lanczos_den_coeffs x).toRat := by grind
    have dz : (hornerInv lanczos_den_coeffs x).isZero = false := by
      cases h : (hornerInv lanczos_den_coeffs x).isZero
      · rfl
      · rw [toRat_of_isZero h] at dpos; simp at dpos
    obtain ⟨q1, q2⟩ := div_facts nf df dz
    have nl' := Rat.le_trans numL nl
    generalize (hornerInv lanczos_num_coeffs x).toRat = N at nl' nu q1 q2
    generalize (hornerInv lanczos_den_coeffs x).toRat = D at dl du dpos q1 q2
    have b1 : pw (-48) ≤ N / D := by
      rw [le_div_iff' dpos]
      have e : pw 1 = pw (-48) * pw 49 := by rw [← pw_add]; rfl
      have := Rat.mul_le_mul_of_nonneg_left du (Rat.le_of_lt (pw_pos (-48)))
      grind
    have b2 : N / D ≤ pw 49 := by
      rw [div_le_iff' dpos]
      have := Rat.mul_le_mul_of_nonneg_left dl (Rat.le_of_lt (pw_pos 49))
      grind
    obtain ⟨rf, rl, _⟩ := op_between q1 q2 (rep_pw (by omega)) (rep_pw (by omega))
      (lim_pw (by omega)) (lim_pw (by omega)) b1 b2
    exact ⟨rf, qlt_le' (pw_pos _) rl⟩

end PyLean.MathInt
