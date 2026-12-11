import PyLean.Decimal.ExpLog
import PyLean.Decimal.AddExact

/-!
Statements and proofs for the `_ilog` model (`ExpLog.lean`): the argument-reduction loop stops
within `ilogFuel` on every `x > 0`, `M > 0` and every `L`, and the outcome of `_ilog` is
classified for every triple of ints.

Termination: write `Y = |y|`. Each reduction step has `M + t >= 1` (for a negative `y` this is
the invariant `2*|y| < (2M-1)*2**R`, `IlogInv`), so `_sqrt_nearest` returns `s >= 1`, the divisor
`D = M + s` is at least `M + 1`, and `(2|y'| - 1)(M+1) <= 4M|y|` (`ilog_f3`). Hence `|y'| <= 2|y|`,
and when `R > L` the loop condition `|y| >> (R-L) >= M` gives `2|y'| <= 4|y| - 2**(R-L)`, so
`4|y| // 2**(R-L)` drops by at least one per pass (`ilogMeas`).
-/

namespace PyLean.Decimal

open PyLean

def sqrtMsg : String := "Both arguments to _sqrt_nearest should be positive."

/-! ## Facts about the integer helpers -/

theorem ne_bounds {a b t : Int} (hb : 0 < b) (h : NearestEven a b t) :
    -b ≤ 2 * (a - t * b) ∧ 2 * (a - t * b) ≤ b := by
  unfold NearestEven at h
  rcases h with ⟨h1, h2⟩ | ⟨h1 | h1, _⟩ <;> constructor <;> omega

theorem ne_nonneg {a b t : Int} (hb : 0 < b) (h : NearestEven a b t) (ha : 0 ≤ a) : 0 ≤ t := by
  obtain ⟨h1, h2⟩ := ne_bounds hb h
  rcases Int.lt_or_le t 0 with ht | ht
  · have : t * b ≤ -1 * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · exact ht

theorem ne_nonpos {a b t : Int} (hb : 0 < b) (h : NearestEven a b t) (ha : a ≤ 0) : t ≤ 0 := by
  obtain ⟨h1, h2⟩ := ne_bounds hb h
  rcases Int.lt_or_le 0 t with ht | ht
  · have : 1 * b ≤ t * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · exact ht

theorem rsh_ok (y R : Int) (hR : 0 ≤ R) :
    ∃ t, pyRshiftNearest y R = .ok t ∧ NearestEven y (2 ^ R.toNat) t :=
  (rshiftNearestExact_proven y R).2 hR

theorem sqrt_ok (n a : Int) (hn : 0 < n) (ha : 0 < a) : ∃ r, pySqrtNearest n a = .ok r ∧ 1 ≤ r := by
  obtain ⟨r, h, h1, h2⟩ := (sqrtNearestExact_proven n a).2 hn ha
  refine ⟨r, h, ?_⟩
  have e1 : r * (r - 1) = r * r - r := by rw [Int.mul_sub, Int.mul_one]
  have e2 : r * (r + 1) = r * r + r := by rw [Int.mul_add, Int.mul_one]
  omega

theorem div_ok (a b : Int) (hb : 0 < b) : ∃ t, pyDivNearest a b = .ok t ∧ NearestEven a b t :=
  (divNearestExact_proven a b).2.1 hb

theorem one_le_two_pow (n : Nat) : (1 : Int) ≤ 2 ^ n := by
  have := (Int.pow_pos (show (0 : Int) < 2 by decide) : (0 : Int) < 2 ^ n); omega

/-! ## One reduction step -/

/-- The invariant of the reduction loop: a negative `y` has `2*|y| < (2M-1)*2**R`. -/
def IlogInv (M y R : Int) : Prop := 0 ≤ y ∨ 2 * (-y) < (2 * M - 1) * 2 ^ R.toNat

theorem ilog_t (M y R t : Int) (hM : 1 ≤ M) (hinv : IlogInv M y R)
    (ht : NearestEven y (2 ^ R.toNat) t) : 1 ≤ M + t := by
  have hP : (0 : Int) < 2 ^ R.toNat := Int.pow_pos (by decide)
  rcases hinv with hy | hy
  · have := ne_nonneg hP ht hy; omega
  · have hb := ne_bounds hP ht
    rcases Int.lt_or_le (M + t) 1 with h | h
    · have : t * 2 ^ R.toNat ≤ (-M) * 2 ^ R.toNat := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have e : (2 * M - 1) * 2 ^ R.toNat = 2 * (M * 2 ^ R.toNat) - 2 ^ R.toNat := by
        rw [Int.sub_mul, Int.mul_assoc, Int.one_mul]
      rw [Int.neg_mul] at this
      omega
    · exact h

/-- `(2|y'| - 1)(M+1) <= 4M|y|` for `y' = _div_nearest((M*y) << 1, M + s)` with `s >= 1`, and `y'`
keeps the sign of `y`. -/
theorem ilog_f3 (M y y' s : Int) (hM : 1 ≤ M) (hs : 1 ≤ s) (h : NearestEven (M * y * 2) (M + s) y') :
    (0 ≤ y → 0 ≤ y') ∧ (y ≤ 0 → y' ≤ 0) ∧
      (2 * (y'.natAbs : Int) - 1) * (M + 1) ≤ 4 * M * (y.natAbs : Int) := by
  have hD : 0 < M + s := by omega
  have hb := ne_bounds hD h
  refine ⟨fun hy => ne_nonneg hD h (Int.mul_nonneg (Int.mul_nonneg (by omega) hy) (by decide)),
    fun hy => ne_nonpos hD h (Int.mul_nonpos_of_nonpos_of_nonneg
      (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hy) (by decide)), ?_⟩
  rcases Int.le_total 0 y with hy | hy
  · have hy' := ne_nonneg hD h (Int.mul_nonneg (Int.mul_nonneg (by omega) hy) (by decide))
    rw [Int.natAbs_of_nonneg hy, Int.natAbs_of_nonneg hy']
    have hMy : 0 ≤ M * y := Int.mul_nonneg (by omega) hy
    rcases Int.lt_or_le y' 1 with h0 | h1
    · have : y' = 0 := by omega
      subst this; grind
    · have : (2 * y' - 1) * (M + 1) ≤ (2 * y' - 1) * (M + s) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      grind
  · have hy' := ne_nonpos hD h (Int.mul_nonpos_of_nonpos_of_nonneg
      (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hy) (by decide))
    rw [Int.ofNat_natAbs_of_nonpos hy, Int.ofNat_natAbs_of_nonpos hy']
    have hMy : M * y ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hy
    rcases Int.lt_or_le (-y') 1 with h0 | h1
    · have : y' = 0 := by omega
      subst this; grind
    · have : (2 * -y' - 1) * (M + 1) ≤ (2 * -y' - 1) * (M + s) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      grind

theorem f3_double (M Y Y' : Int) (hM : 1 ≤ M) (hY : 0 ≤ Y) (h : (2 * Y' - 1) * (M + 1) ≤ 4 * M * Y) :
    Y' ≤ 2 * Y := by
  have : ¬ (2 * Y + 1 ≤ Y') := by
    intro h'
    have h2 : (4 * Y + 1) * (M + 1) ≤ (2 * Y' - 1) * (M + 1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  omega

theorem pow_succ_toNat (R : Int) (hR : 0 ≤ R) : (2 : Int) ^ (R + 1).toNat = 2 * 2 ^ R.toNat := by
  rw [show (R + 1).toNat = R.toNat + 1 by omega, Int.pow_succ, Int.mul_comm]

theorem ilog_inv_step (M y y' R : Int) (hM : 1 ≤ M) (hR : 0 ≤ R) (hinv : IlogInv M y R)
    (hs1 : 0 ≤ y → 0 ≤ y') (hF : (2 * (y'.natAbs : Int) - 1) * (M + 1) ≤ 4 * M * (y.natAbs : Int)) :
    IlogInv M y' (R + 1) := by
  rcases Int.le_total 0 y' with h | h
  · exact .inl h
  · right
    have hy : y < 0 ∨ y' = 0 := by
      rcases Int.lt_or_le y 0 with h1 | h1
      · exact .inl h1
      · exact .inr (by have := hs1 h1; omega)
    rcases hy with hy | hy
    · have hi : 2 * (-y) < (2 * M - 1) * 2 ^ R.toNat := by
        rcases hinv with h' | h'
        · omega
        · exact h'
      rw [Int.ofNat_natAbs_of_nonpos (show y ≤ 0 by omega), Int.ofNat_natAbs_of_nonpos h] at hF
      rw [pow_succ_toNat R hR]
      have hP : (1 : Int) ≤ 2 ^ R.toNat := one_le_two_pow _
      generalize hK : (2 * M - 1) * 2 ^ R.toNat = K at hi
      have hK1 : 2 * M - 1 ≤ K := by
        rw [← hK]; have := Int.mul_le_mul_of_nonneg_left hP (show 0 ≤ 2 * M - 1 by omega); omega
      have e : (2 * M - 1) * (2 * 2 ^ R.toNat) = 2 * K := by rw [← hK, Int.mul_left_comm]
      rw [e]
      rcases Int.lt_or_le (2 * -y') (2 * K) with h2 | h2
      · exact h2
      · exfalso
        have h3 : (2 * K - 1) * (M + 1) ≤ (2 * -y' - 1) * (M + 1) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h4 : M * (2 * -y) < M * K := Int.mul_lt_mul_of_pos_left hi (by omega)
        grind
    · subst hy
      have := Int.mul_pos (show 0 < 2 * M - 1 by omega)
        (Int.pow_pos (show (0 : Int) < 2 by decide) : (0 : Int) < 2 ^ (R + 1).toNat)
      omega

/-! ## The termination measure -/

/-- Passes left, bounded: while `R <= L`, the passes up to `R = L` plus `2**(L+1-R) * 2|y|`;
after that, `4|y| // 2**(R-L)`. -/
def ilogMeas (L y R : Int) : Int :=
  if R ≤ L then (L - R + 1) + 2 ^ (L + 1 - R).toNat * (2 * (y.natAbs : Int))
  else 4 * (y.natAbs : Int) / 2 ^ (R - L).toNat

theorem ilogMeas_nonneg (L y R : Int) : 0 ≤ ilogMeas L y R := by
  unfold ilogMeas
  split
  · have : (0 : Int) ≤ 2 ^ (L + 1 - R).toNat * (2 * (y.natAbs : Int)) :=
      Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) (by omega)
    omega
  · exact Int.ediv_nonneg (by omega) (Int.le_of_lt (Int.pow_pos (by decide)))

theorem ilogMeas_step (M L y y' R : Int) (hM : 1 ≤ M) (hc : ilogCond M L y R = true)
    (hF : (2 * (y'.natAbs : Int) - 1) * (M + 1) ≤ 4 * M * (y.natAbs : Int)) :
    ilogMeas L y' (R + 1) + 1 ≤ ilogMeas L y R := by
  generalize hY : (y.natAbs : Int) = Y at hF
  generalize hY' : (y'.natAbs : Int) = Y' at hF
  have hY0 : 0 ≤ Y := by omega
  have hY'0 : 0 ≤ Y' := by omega
  have hd := f3_double M Y Y' hM hY0 hF
  unfold ilogMeas
  rw [hY, hY']
  by_cases h1 : R + 1 ≤ L
  · rw [if_pos h1, if_pos (by omega)]
    rw [show (L + 1 - R).toNat = (L + 1 - (R + 1)).toNat + 1 by omega, Int.pow_succ]
    have := Int.mul_le_mul_of_nonneg_left (show 2 * Y' ≤ 2 * (2 * Y) by omega)
      (Int.le_of_lt (Int.pow_pos (show (0 : Int) < 2 by decide) : (0 : Int) < 2 ^ (L + 1 - (R + 1)).toNat))
    grind
  · by_cases h2 : R = L
    · subst h2
      rw [if_neg h1, if_pos (Int.le_refl _)]
      simp only [show R + 1 - R = 1 by omega, show R - R = 0 by omega,
        show (1 : Int).toNat = 1 from rfl, Int.pow_one]
      omega
    · rw [if_neg h1, if_neg (by omega)]
      have hRL : R > L := by omega
      have hcond : (y.natAbs : Int) / 2 ^ (R - L).toNat ≥ M := by
        simp [ilogCond, show ¬ R ≤ L by omega, hRL] at hc; omega
      rw [hY] at hcond
      rw [show (R + 1 - L).toNat = (R - L).toNat + 1 by omega, Int.pow_succ]
      generalize hP : (2 : Int) ^ (R - L).toNat = P at hcond
      have hP2 : 2 ≤ P := by
        rw [← hP, show (R - L).toNat = ((R - L).toNat - 1) + 1 by omega, Int.pow_succ]
        have : (1 : Int) ≤ 2 ^ ((R - L).toNat - 1) := one_le_two_pow _
        omega
      -- Y >= M * P
      have hq := Int.ediv_mul_le Y (show P ≠ 0 by omega)
      have hMP : M * P ≤ Y / P * P := Int.mul_le_mul_of_nonneg_right hcond (by omega)
      -- 2Y' <= 4Y - P
      have h3 : (3 * M - 1) * 2 ≤ (3 * M - 1) * P := Int.mul_le_mul_of_nonneg_left hP2 (by omega)
      have h4 : (2 * Y') * (M + 1) ≤ (4 * Y - P) * (M + 1) := by grind
      have h5 : 2 * Y' ≤ 4 * Y - P := Int.le_of_mul_le_mul_right h4 (by omega)
      have h6 : 4 * Y' / (P * 2) ≤ (2 * (4 * Y + (-1) * P)) / (2 * P) := by
        rw [Int.mul_comm P 2]
        exact Int.ediv_le_ediv (by omega) (by omega)
      rw [Int.mul_ediv_mul_of_pos _ _ (by decide), Int.add_mul_ediv_right _ _ (by omega)] at h6
      omega

/-! ## The reduction loop stops -/

theorem ilogLoop_ok (M L : Int) (hM : 1 ≤ M) : ∀ (k : Nat) (y R : Int), 0 ≤ R → IlogInv M y R →
    ilogMeas L y R < k →
    ∃ y' R', ilogLoop M L k y R = .ok (y', R') ∧ 0 ≤ R' ∧ ilogCond M L y' R' = false ∧
      IlogInv M y' R' ∧ (0 ≤ y → 0 ≤ y') ∧ (y ≤ 0 → y' ≤ 0) := by
  intro k
  induction k with
  | zero => intro y R _ _ hk; have := ilogMeas_nonneg L y R; omega
  | succ k ih =>
    intro y R hR hinv hk
    by_cases hc : ilogCond M L y R = true
    · obtain ⟨t, ht, htn⟩ := rsh_ok y R hR
      have hMt := ilog_t M y R t hM hinv htn
      obtain ⟨s, hs, hs1⟩ := sqrt_ok (M * (M + t)) M (Int.mul_pos (by omega) (by omega)) (by omega)
      obtain ⟨y', hy', hyn⟩ := div_ok (M * y * 2) (M + s) (by omega)
      obtain ⟨hpos, hneg, hF⟩ := ilog_f3 M y y' s hM hs1 hyn
      have hstep : ilogLoop M L (k + 1) y R = ilogLoop M L k y' (R + 1) := by
        simp [ilogLoop, hc, ht, hs, hy', bind, Except.bind]
      rw [hstep]
      have hm := ilogMeas_step M L y y' R hM hc hF
      obtain ⟨y'', R'', h1, h2, h3, h4, h5, h6⟩ :=
        ih y' (R + 1) (by omega) (ilog_inv_step M y y' R hM hR hinv hpos hF) (by omega)
      exact ⟨y'', R'', h1, h2, h3, h4, fun h => h5 (hpos h), fun h => h6 (hneg h)⟩
    · exact ⟨y, R, by simp [ilogLoop, hc], hR, by simpa using hc, hinv, id, id⟩

theorem ilogFuel_enough (x M L : Int) : ilogMeas L (x - M) 0 < (ilogFuel x M L : Int) := by
  unfold ilogMeas ilogFuel
  generalize hY : ((x - M).natAbs : Int) = Y
  have hY0 : 0 ≤ Y := by omega
  have hc : (((L + 1).toNat + 2 ^ (L + 2).toNat * (x - M).natAbs + 2 : Nat) : Int) =
      ((L + 1).toNat : Int) + (2 : Int) ^ (L + 2).toNat * Y + 2 := by
    rw [← hY]; simp [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [hc]
  split
  · rename_i hL
    rw [show (L + 2).toNat = (L + 1 - 0).toNat + 1 by omega, Int.pow_succ]
    have : (0 : Int) ≤ 2 ^ (L + 1 - 0).toNat * Y := Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) hY0
    grind
  · rename_i hL
    by_cases h1 : L = -1
    · subst h1; simp; omega
    · rw [show (L + 2).toNat = 0 by omega, Int.pow_zero, Int.one_mul]
      generalize hP : (2 : Int) ^ (0 - L).toNat = P
      have hP4 : 4 ≤ P := by
        rw [← hP, show (0 - L).toNat = ((0 - L).toNat - 2) + 2 by omega, Int.pow_succ, Int.pow_succ]
        have : (1 : Int) ≤ 2 ^ ((0 - L).toNat - 2) := one_le_two_pow _
        omega
      have hq := Int.ediv_mul_le (4 * Y) (show P ≠ 0 by omega)
      have hq0 : 0 ≤ 4 * Y / P := Int.ediv_nonneg (by omega) (by omega)
      have : 4 * Y / P * 4 ≤ 4 * Y / P * P := Int.mul_le_mul_of_nonneg_left hP4 hq0
      omega

/-! ## No outcome is the model's fuel running out -/

def NoFuel {α : Type} (r : Py α) : Prop := r ≠ .error .modelFuel

theorem noFuel_bind {α β : Type} {x : Py α} {f : α → Py β} (hx : NoFuel x) (hf : ∀ a, NoFuel (f a)) :
    NoFuel (x >>= f) := by
  cases x with
  | error e => simpa [NoFuel, bind, Except.bind] using hx
  | ok a => simpa [bind, Except.bind] using hf a

theorem noFuel_ok {α : Type} (a : α) : NoFuel (.ok a : Py α) := by simp [NoFuel]

theorem noFuel_div (a b : Int) : NoFuel (pyDivNearest a b) := by
  unfold pyDivNearest NoFuel; split <;> simp

theorem noFuel_rsh (a b : Int) : NoFuel (pyRshiftNearest a b) := by
  unfold pyRshiftNearest NoFuel; split <;> simp

theorem noFuel_sqrt_bad (n a : Int) (h : n ≤ 0 ∨ a ≤ 0) :
    pySqrtNearest n a = .error (.valueError sqrtMsg) := (sqrtNearestExact_proven n a).1 h

theorem noFuel_foldlM {α β : Type} (f : β → α → Py β) (hf : ∀ b a, NoFuel (f b a)) :
    ∀ (l : List α) (b : β), NoFuel (l.foldlM f b) := by
  intro l
  induction l with
  | nil => intro b; exact noFuel_ok b
  | cons a l ih =>
    intro b
    simp only [List.foldlM_cons]
    exact noFuel_bind (hf b a) ih

theorem noFuel_taylor (M L y R : Int) : NoFuel (ilogTaylor M L y R) := by
  unfold ilogTaylor taylorT lenStr floorDiv strLimit
  refine noFuel_bind (noFuel_bind ?_ fun _ => noFuel_bind ?_ fun _ => noFuel_ok _) fun T => ?_
  · split <;> simp [NoFuel, Functor.map, Except.map]
  · split <;> simp [NoFuel, Functor.map, Except.map]
  · refine noFuel_bind (noFuel_rsh _ _) fun ys => noFuel_bind (noFuel_div _ _) fun w =>
      noFuel_bind (noFuel_foldlM _ (fun _ _ => noFuel_bind (noFuel_div _ _) fun _ =>
        noFuel_bind (noFuel_div _ _) fun _ => noFuel_ok _) _ _) fun _ => noFuel_div _ _

/-- The fold of `ilogTaylor` never fails when `M > 0`. -/
theorem foldlM_ok (M yshift : Int) (hM : 0 < M) :
    ∀ (l : List Int) (w : Int), (∀ k ∈ l, 0 < k) → ∃ w', l.foldlM (taylorStep M yshift) w = .ok w' := by
  intro l
  induction l with
  | nil => intro w _; exact ⟨w, rfl⟩
  | cons k l ih =>
    intro w hk
    obtain ⟨a, ha, _⟩ := div_ok M k (hk k (List.mem_cons_self ..))
    obtain ⟨b, hb, _⟩ := div_ok (yshift * w) M hM
    obtain ⟨w', hw'⟩ := ih (a - b) (fun k' h' => hk k' (List.mem_cons_of_mem _ h'))
    refine ⟨w', ?_⟩
    rw [List.foldlM_cons]
    simp only [taylorStep, ha, hb, bind, Except.bind, pure, Except.pure]
    exact hw'

theorem downFrom_pos (T : Int) : ∀ k ∈ downFrom T, 0 < k := by
  intro k hk
  simp [downFrom] at hk
  omega

/-! ## `_ilog` -/

/-- `_ilog(x, M, L)` for every triple of ints. It never runs out of model fuel: for `x > 0`,
`M > 0` and any `L` the argument reduction (:5835-5841) stops (`ilogFuel` is enough) with a pair
`(y, R)`, `R >= 0`, that fails the loop condition, has the sign of `x - M` (zero for `x = M`) and,
when negative, `2*|y| < (2M-1)*2**R`, and the result is the Taylor part on it. Unguarded inputs:
`M <= 0` raises `_sqrt_nearest`'s ValueError in the first pass, as does `x <= 0` for `L >= 0`
(the first pass has `M*(M+y) = M*x <= 0`). After the loop, an `M` of more than 4300 digits raises
the int/str-limit ValueError of `len(str(M))`, `L = 0` raises ZeroDivisionError in the term count,
and for `L > 0` the result is an int; `_ilog(M, M, L)` is 0 for every `M > 0`, `L > 0` within the
limit. -/
def IlogExact : Prop :=
  ∀ x M L : Int,
    NoFuel (pyIlog x M L) ∧
    (M ≤ 0 → pyIlog x M L = .error (.valueError sqrtMsg)) ∧
    (0 < M → x ≤ 0 → 0 ≤ L → pyIlog x M L = .error (.valueError sqrtMsg)) ∧
    (0 < M → 0 < x → ∃ y R, ilogLoop M L (ilogFuel x M L) (x - M) 0 = .ok (y, R) ∧ 0 ≤ R ∧
      ilogCond M L y R = false ∧ IlogInv M y R ∧ (M ≤ x → 0 ≤ y) ∧ (x ≤ M → y ≤ 0) ∧
      pyIlog x M L = ilogTaylor M L y R) ∧
    (0 < M → 0 < x → maxStrDigits < numDigits M.natAbs →
      pyIlog x M L = .error (.valueError limitToStrMsg)) ∧
    (0 < M → 0 < x → numDigits M.natAbs ≤ maxStrDigits → L = 0 →
      pyIlog x M L = .error (.zeroDivisionError zeroDivMsg)) ∧
    (0 < M → 0 < x → numDigits M.natAbs ≤ maxStrDigits → 0 < L → ∃ r, pyIlog x M L = .ok r) ∧
    (0 < M → numDigits M.natAbs ≤ maxStrDigits → 0 < L → pyIlog M M L = .ok 0)

/-- The first pass when `M <= 0`, or `x <= 0` and the loop condition holds at `R = 0`. -/
theorem ilog_first_bad (x M L : Int) (k : Nat) (hc : ilogCond M L (x - M) 0 = true)
    (hbad : M ≤ 0 ∨ x ≤ 0) : ilogLoop M L (k + 1) (x - M) 0 = .error (.valueError sqrtMsg) := by
  have ht : pyRshiftNearest (x - M) 0 = .ok (x - M) := by
    have := Int.emod_lt_of_pos (x - M) (show (0 : Int) < 2 by decide)
    simp only [pyRshiftNearest, show ¬ (0 : Int) < 0 by decide, ↓reduceIte, show (0 : Int).toNat = 0 from rfl,
      Int.pow_zero, Int.ediv_one, Int.emod_one]
    rw [if_neg (by omega)]; simp
  have hs : pySqrtNearest (M * (M + (x - M))) M = .error (.valueError sqrtMsg) := by
    apply noFuel_sqrt_bad
    rcases Int.lt_or_le 0 M with hM | hM
    · left
      rw [show M + (x - M) = x by omega]
      rcases hbad with h | h
      · omega
      · exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h
    · exact .inr hM
  simp [ilogLoop, hc, ht, hs, bind, Except.bind]

theorem ilogTaylor_zero_L (M y R : Int) (hM : 0 < M) (hR : 0 ≤ R) (hl : numDigits M.natAbs ≤ maxStrDigits) :
    ilogTaylor M 0 y R = .error (.zeroDivisionError zeroDivMsg) := by
  simp [ilogTaylor, taylorT, lenStr, floorDiv, strLimit, Nat.not_lt.2 hl, bind, Except.bind, pure,
    Except.pure]

theorem ilogTaylor_ok (M L y R : Int) (hM : 0 < M) (hL : 0 < L) (hR : 0 ≤ R)
    (hl : numDigits M.natAbs ≤ maxStrDigits) :
    ∃ r, ilogTaylor M L y R = .ok r ∧ (y = 0 → r = 0) := by
  have hT : taylorT M L = .ok (-((-10 * ((numDigits M.natAbs : Int) + 0)).fdiv (3 * L))) := by
    simp [taylorT, lenStr, floorDiv, strLimit, Nat.not_lt.2 hl, bind, Except.bind, pure, Except.pure,
      show ¬ M < 0 by omega, show 3 * L ≠ 0 by omega]
  generalize hTv : -((-10 * ((numDigits M.natAbs : Int) + 0)).fdiv (3 * L)) = T at hT
  have hT1 : 1 ≤ T := by
    have hn := numDigits_pos M.natAbs
    have hd := Int.fdiv_mul_add_fmod (-10 * ((numDigits M.natAbs : Int) + 0)) (3 * L)
    have hr0 := Int.fmod_nonneg_of_pos (-10 * ((numDigits M.natAbs : Int) + 0)) (show 0 < 3 * L by omega)
    have hr1 := Int.fmod_lt_of_pos (-10 * ((numDigits M.natAbs : Int) + 0)) (show 0 < 3 * L by omega)
    generalize (-10 * ((numDigits M.natAbs : Int) + 0)).fdiv (3 * L) = q at *
    rcases Int.lt_or_le q 0 with hq | hq
    · omega
    · have : 0 ≤ q * (3 * L) := Int.mul_nonneg hq (by omega)
      omega
  obtain ⟨ys, hys, _⟩ := rsh_ok y R hR
  obtain ⟨w, hw, _⟩ := div_ok M T (by omega)
  obtain ⟨w', hw'⟩ := foldlM_ok M ys hM (downFrom T) w (downFrom_pos T)
  obtain ⟨r, hr, hrn⟩ := div_ok (w' * y) M hM
  refine ⟨r, ?_, fun hy => ?_⟩
  · simp only [ilogTaylor, hT, hys, hw, bind, Except.bind]
    rw [hw']; exact hr
  · subst hy
    rw [Int.mul_zero] at hrn
    have := ne_nonneg hM hrn (Int.le_refl 0)
    have := ne_nonpos hM hrn (Int.le_refl 0)
    omega

theorem ilogExact_proven : IlogExact := by
  intro x M L
  -- the loop on good inputs
  have hgood : 0 < M → 0 < x → ∃ y R, ilogLoop M L (ilogFuel x M L) (x - M) 0 = .ok (y, R) ∧ 0 ≤ R ∧
      ilogCond M L y R = false ∧ IlogInv M y R ∧ (M ≤ x → 0 ≤ y) ∧ (x ≤ M → y ≤ 0) := by
    intro hM hx
    have hinv : IlogInv M (x - M) 0 := by
      rcases Int.le_total M x with h | h
      · exact .inl (by omega)
      · right; simp; omega
    obtain ⟨y, R, h1, h2, h3, h4, h5, h6⟩ :=
      ilogLoop_ok M L hM (ilogFuel x M L) (x - M) 0 (Int.le_refl 0) hinv (ilogFuel_enough x M L)
    exact ⟨y, R, h1, h2, h3, h4, fun h => h5 (by omega), fun h => h6 (by omega)⟩
  have hpy : ∀ y R, ilogLoop M L (ilogFuel x M L) (x - M) 0 = .ok (y, R) →
      pyIlog x M L = ilogTaylor M L y R := by
    intro y R h; simp [pyIlog, h, bind, Except.bind]
  have hfuel : ∃ k, ilogFuel x M L = k + 1 := ⟨ilogFuel x M L - 1, by unfold ilogFuel; omega⟩
  -- the first pass on bad inputs
  have hbadc : (M ≤ 0 ∨ (x ≤ 0 ∧ 0 ≤ L)) → ilogCond M L (x - M) 0 = true := by
    intro h
    have hP : (1 : Int) ≤ 2 ^ L.toNat := one_le_two_pow _
    rcases h with h | ⟨h1, h2⟩
    · simp only [ilogCond]
      by_cases hL : 0 ≤ L
      · have : (0 : Int) ≤ ((x - M).natAbs : Int) * 2 ^ L.toNat :=
          Int.mul_nonneg (by omega) (by omega)
        simp [hL]; omega
      · have : (0 : Int) ≤ ((x - M).natAbs : Int) / 2 ^ (-L).toNat :=
          Int.ediv_nonneg (by omega) (Int.le_of_lt (Int.pow_pos (by decide)))
        simp [show ¬ 0 ≤ L by omega, show L < 0 by omega]; omega
    · have : ((x - M).natAbs : Int) * 1 ≤ ((x - M).natAbs : Int) * 2 ^ L.toNat :=
        Int.mul_le_mul_of_nonneg_left hP (by omega)
      simp [ilogCond, h2]; omega
  have hbad : (M ≤ 0 ∨ (x ≤ 0 ∧ 0 ≤ L)) → pyIlog x M L = .error (.valueError sqrtMsg) := by
    intro h
    obtain ⟨k, hk⟩ := hfuel
    have := ilog_first_bad x M L k (hbadc h) (by rcases h with h | h; exact .inl h; exact .inr h.1)
    simp [pyIlog, hk, this, bind, Except.bind]
  refine ⟨?_, fun h => hbad (.inl h), fun hM hx hL => hbad (.inr ⟨hx, hL⟩), ?_, ?_, ?_, ?_, ?_⟩
  · -- never out of fuel
    rcases Int.lt_or_le 0 M with hM | hM
    · rcases Int.lt_or_le 0 x with hx | hx
      · obtain ⟨y, R, h1, -⟩ := hgood hM hx
        rw [hpy y R h1]; exact noFuel_taylor M L y R
      · obtain ⟨k, hk⟩ := hfuel
        by_cases hc : ilogCond M L (x - M) 0 = true
        · have := ilog_first_bad x M L k hc (.inr hx)
          simp [pyIlog, hk, this, bind, Except.bind, NoFuel]
        · have h1 : ilogLoop M L (k + 1) (x - M) 0 = .ok (x - M, 0) := by simp [ilogLoop, hc]
          have : pyIlog x M L = ilogTaylor M L (x - M) 0 := by
            simp [pyIlog, hk, h1, bind, Except.bind]
          rw [this]; exact noFuel_taylor M L _ _
    · rw [hbad (.inl hM)]; simp [NoFuel]
  · intro hM hx
    obtain ⟨y, R, h1, h2, h3, h4, h5, h6⟩ := hgood hM hx
    exact ⟨y, R, h1, h2, h3, h4, h5, h6, hpy y R h1⟩
  · intro hM hx hl
    obtain ⟨y, R, h1, -⟩ := hgood hM hx
    rw [hpy y R h1]
    simp [ilogTaylor, taylorT, lenStr, strLimit, hl, bind, Except.bind]
  · intro hM hx hl hL
    obtain ⟨y, R, h1, h2, -⟩ := hgood hM hx
    rw [hpy y R h1, hL]; exact ilogTaylor_zero_L M y R hM h2 hl
  · intro hM hx hl hL
    obtain ⟨y, R, h1, h2, -⟩ := hgood hM hx
    obtain ⟨r, hr, -⟩ := ilogTaylor_ok M L y R hM hL h2 hl
    exact ⟨r, by rw [hpy y R h1]; exact hr⟩
  · intro hM hl hL
    obtain ⟨k, hk⟩ : ∃ k, ilogFuel M M L = k + 1 := ⟨ilogFuel M M L - 1, by unfold ilogFuel; omega⟩
    have hc : ilogCond M L 0 0 = false := by simp [ilogCond]; omega
    have h1 : ilogLoop M L (ilogFuel M M L) 0 0 = .ok (0, 0) := by
      rw [hk]; simp [ilogLoop, hc]
    obtain ⟨r, hr, hr0⟩ := ilogTaylor_ok M L 0 0 hM hL (Int.le_refl 0) hl
    have : pyIlog M M L = ilogTaylor M L 0 0 := by simp [pyIlog, h1, bind, Except.bind]
    rw [this, hr, hr0 rfl]

end PyLean.Decimal

/-! ## `_Log10Memoize` -/

namespace PyLean.Decimal

open PyLean

theorem noFuel_strInt (n : Int) : NoFuel (pyStrInt n) := by
  unfold pyStrInt strLimit; split <;> simp [NoFuel, bind, Except.bind, pure, Except.pure]

theorem ilog_noFuel (x M : Int) : NoFuel (pyIlog x M) := (ilogExact_proven x M 8).1

/-- An iteration with `p + extra + 2 >= 4300` raises: `M = 10**(p+extra+2)` has more than 4300
digits, so `len(str(M))` in `_ilog` raises the int/str-limit ValueError. -/
theorem getdigitsLoop_big (p extra : Int) (k : Nat) (hp : 0 ≤ p) (he : 0 ≤ extra)
    (hb : 4300 ≤ p + extra + 2) :
    getdigitsLoop p (k + 1) extra = .error (.valueError limitToStrMsg) := by
  have hM : (0 : Int) < 10 ^ (p + extra + 2).toNat := Int.pow_pos (by decide)
  have hd : maxStrDigits < numDigits ((10 : Int) ^ (p + extra + 2).toNat).natAbs := by
    rw [Int.natAbs_pow]
    have := prec_lt_numDigits (p + extra + 2).toNat (10 ^ (p + extra + 2).toNat) (by omega) (Nat.le_refl _)
    unfold maxStrDigits; simp at this ⊢; omega
  have := (ilogExact_proven (10 * 10 ^ (p + extra + 2).toNat) (10 ^ (p + extra + 2).toNat) 8).2.2.2.2.1
    hM (by omega) hd
  simp [getdigitsLoop, this, bind, Except.bind]

theorem getdigitsLoop_noFuel (p : Int) (hp : 0 ≤ p) :
    ∀ (k : Nat) (extra : Int), 0 ≤ extra → 4300 ≤ p + extra + 2 + 3 * k →
      NoFuel (getdigitsLoop p (k + 1) extra) := by
  intro k
  induction k with
  | zero => intro extra he hb; rw [getdigitsLoop_big p extra 0 hp he (by omega)]; simp [NoFuel]
  | succ k ih =>
    intro extra he hb
    unfold getdigitsLoop
    refine noFuel_bind (ilog_noFuel _ _) fun _ => noFuel_bind (noFuel_div _ _) fun _ =>
      noFuel_bind (noFuel_strInt _) fun digits => ?_
    split
    · exact noFuel_ok _
    · exact ih (extra + 3) (by omega) (by omega)

/-- `r` as `EStateM` leaves it with state `s`. -/
def liftRes {α : Type} (r : Py α) (s : List Char) : EStateM.Result PyExc (List Char) α :=
  match r with
  | .ok a => .ok a s
  | .error e => .error e s

theorem pyIntOfStr_digits (s : List Char) (hne : s ≠ []) (hd : ∀ c ∈ s, c.isDigit = true)
    (hl : s.length ≤ maxStrDigits) : pyIntOfStr s = .ok (digitsValue s : Int) := by
  obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hall : (c :: r).all Char.isDigit = true := List.all_eq_true.2 hd
  have hc : c ≠ '-' ∧ c ≠ '+' := by
    have := hd c (List.mem_cons_self ..)
    constructor <;> intro h <;> subst h <;> revert this <;> decide
  have hl' : ¬ maxStrDigits < r.length + 1 := by simp at hl; omega
  simp [pyIntOfStr, hc.1, hc.2, hall, intLimit, hl', bind, Except.bind, pure, Except.pure]

/-- `_Log10Memoize.getdigits(p)` on every cached string `st` and every int `p`: `p < 0` raises
ValueError('p should be nonnegative') with the cache unchanged; `p < len(st)` is
`int(st[:p+1])` with the cache unchanged (for a cache of ASCII digits, at most 4300 of them, the
value of its first `p+1` digits); otherwise the `while True` loop runs (it never runs out of
model fuel: once `p + extra + 2 >= 4300`, `_ilog` raises the int/str-limit ValueError of
`len(str(M))`, so `getdigits(p)` raises for `p >= 4295`), its exception propagates with the cache
unchanged, and on success the cache becomes `digits.rstrip('0')[:-1]` before
`int(self.digits[:p+1])` is taken (and kept if that raises). `__init__` stores the 47 digits
`2302585...4886`, so `getdigits(p)` for `0 <= p <= 46` is `int` of the first `p+1` of them. -/
def GetdigitsExact : Prop :=
  ∀ (st : List Char) (p : Int),
    (p < 0 → (getdigits p).run st = .error (.valueError "p should be nonnegative") st) ∧
    (0 ≤ p → p < st.length → (getdigits p).run st = liftRes (pyIntOfStr (st.take (p + 1).toNat)) st) ∧
    (0 ≤ p → p < st.length → (∀ c ∈ st, c.isDigit = true) → st.length ≤ maxStrDigits →
      (getdigits p).run st = .ok (digitsValue (st.take (p + 1).toNat) : Int) st) ∧
    (0 ≤ p → st.length ≤ p → NoFuel (getdigitsLoop p 1500 3) ∧
      (getdigits p).run st =
        match getdigitsLoop p 1500 3 with
        | .error e => .error e st
        | .ok d => liftRes (pyIntOfStr (((rstripZeros d).dropLast).take (p + 1).toNat))
            (rstripZeros d).dropLast) ∧
    (4295 ≤ p → st.length ≤ p → (getdigits p).run st = .error (.valueError limitToStrMsg) st) ∧
    log10Init.length = 47 ∧ (∀ c ∈ log10Init, c.isDigit = true) ∧
    (∀ p : Int, 0 ≤ p → p ≤ 46 →
      (getdigits p).run log10Init = .ok (digitsValue (log10Init.take (p + 1).toNat) : Int) log10Init)

theorem getdigits_small (st : List Char) (p : Int) (h0 : 0 ≤ p) (hl : p < st.length) :
    (getdigits p).run st = liftRes (pyIntOfStr (st.take (p + 1).toNat)) st := by
  simp only [getdigits, EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    show ¬ p < 0 by omega, ↓reduceIte, show ¬ (p ≥ (st.length : Int)) by omega, pure, EStateM.pure]
  unfold liftMS liftRes
  cases pyIntOfStr (st.take (p + 1).toNat) <;> rfl

theorem getdigits_large (st : List Char) (p : Int) (h0 : 0 ≤ p) (hl : st.length ≤ p) :
    (getdigits p).run st =
      match getdigitsLoop p 1500 3 with
      | .error e => .error e st
      | .ok d => liftRes (pyIntOfStr (((rstripZeros d).dropLast).take (p + 1).toNat))
          (rstripZeros d).dropLast := by
  simp only [getdigits, EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    show ¬ p < 0 by omega, ↓reduceIte, show (p ≥ (st.length : Int)) by omega, set, MonadStateOf.set,
    EStateM.set, pure, EStateM.pure]
  unfold liftMS liftRes
  cases getdigitsLoop p 1500 3 with
  | error e => rfl
  | ok d => cases pyIntOfStr ((rstripZeros d).dropLast.take (p + 1).toNat) <;> rfl

theorem getdigitsExact_proven : GetdigitsExact := by
  have hinit : log10Init.length = 47 ∧ ∀ c ∈ log10Init, c.isDigit = true := by
    refine ⟨by decide, ?_⟩
    decide
  have hsmall : ∀ (st : List Char) (p : Int), 0 ≤ p → p < st.length → (∀ c ∈ st, c.isDigit = true) →
      st.length ≤ maxStrDigits →
      (getdigits p).run st = .ok (digitsValue (st.take (p + 1).toNat) : Int) st := by
    intro st p h0 hl hd hm
    rw [getdigits_small st p h0 hl]
    rw [pyIntOfStr_digits (st.take (p + 1).toNat)
      (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
      (fun c hc => hd c (List.mem_of_mem_take hc))
      (by rw [List.length_take]; omega)]
    rfl
  intro st p
  refine ⟨fun h => ?_, getdigits_small st p, hsmall st p, fun h0 hl => ⟨?_, getdigits_large st p h0 hl⟩,
    fun h0 hl => ?_, hinit.1, hinit.2, fun p h0 h46 => hsmall log10Init p h0 (by rw [hinit.1]; omega)
      hinit.2 (by rw [hinit.1]; decide)⟩
  · simp [getdigits, EStateM.run, h, throw, throwThe, MonadExceptOf.throw, EStateM.throw, bind,
      EStateM.bind]
  · exact getdigitsLoop_noFuel p h0 1499 3 (by decide) (by omega)
  · rw [getdigits_large st p (by omega) hl, getdigitsLoop_big p 3 1499 (by omega) (by decide) (by omega)]

end PyLean.Decimal
