import PyLean.Decimal.PowExact

/-!
`Decimal._power_exact(other, p)` (_pydecimal.py:2104-2350): its loops in closed form and the whole
body over primitive terms (`PowerExactBody`).

The four loops of the body are stated by what they compute, independently of the source's
iteration, and proven to finish within the model's fuel:

* `while xc % 10 == 0: xc //= 10; xe += 1` (:2164-2166, :2170-2172, :2179-2181): for `c = w*10**v`
  with `w % 10 != 0` it ends at `(w, e + v)` (`strip10_eq`); for `c == 0` it never ends
  (`strip10_zero`: the model's fuel runs out, CPython hangs);
* `while xc % 5 == 0: xc //= 5; e -= 1` (:2252-2254), likewise (`strip5p_eq`);
* `while m % 2 == n % 2 == 0` and `while m % 5 == n % 5 == 0` (:2295-2300): from
  `y = yc / 10**K`, they leave `y` in lowest terms, `(yc / g, 10**K / g)` with
  `g = gcd(yc, 10**K)` (`yFrac_strip`);
* Newton's loop (:2313-2319), from `a = 1 << -(-_nbits(xc)//n)`: step
  `a = (a*(n-1) + xc // a**(n-1)) // n`, exit `a <= xc // a**(n-1)`. It ends at the integer
  `n`th root `r` (`r**n <= xc < (r+1)**n`) with `q, r = divmod(xc, r**(n-1))` (`rootNewton_root`):
  the start is above every `t` with `t**n <= xc`, each step stays above them (`newton_step`, by
  `n*t*a**(n-1) <= (n-1)*a**n + t**n` for `t <= a`, `bern`) and strictly decreases until the exit.
  `not (a == q and r == 0)` is then exactly `xc != r**n` (`root_check`).
-/

namespace PyLean.Decimal

open PyLean

/-! ## The stripping loops -/

theorem strip10_eq (w e : Int) (hw : w % 10 ≠ 0) :
    ∀ (v fuel : Nat), v < fuel → strip10 fuel (w * 10 ^ v) e = .ok (w, e + v)
  | _, 0, h => absurd h (by omega)
  | 0, k + 1, _ => by simp [strip10, hw]
  | v + 1, k + 1, h => by
    have h1 : w * 10 ^ (v + 1) % 10 = 0 := by
      rw [Int.pow_succ, ← Int.mul_assoc]; exact Int.mul_emod_left _ _
    have h2 : w * 10 ^ (v + 1) / 10 = w * 10 ^ v := by
      rw [Int.pow_succ, ← Int.mul_assoc]; exact Int.mul_ediv_cancel _ (by decide)
    simp only [strip10, h1, ite_true, h2]
    rw [strip10_eq w (e + 1) hw v k (by omega)]
    congr 2; omega

theorem strip10_zero : ∀ (fuel : Nat) (e : Int), strip10 fuel 0 e = .error .modelFuel
  | 0, _ => rfl
  | k + 1, e => by simp [strip10, strip10_zero k]

theorem strip10_zero' (fuel : Nat) (e : Int) : strip10 fuel ((0 : Nat) : Int) e = .error .modelFuel :=
  strip10_zero fuel e

theorem strip5p_eq (w e : Int) (hw : w % 5 ≠ 0) :
    ∀ (v fuel : Nat), v < fuel → strip5p fuel (w * 5 ^ v) e = .ok (w, e - v)
  | _, 0, h => absurd h (by omega)
  | 0, k + 1, _ => by simp [strip5p, hw]
  | v + 1, k + 1, h => by
    have h1 : w * 5 ^ (v + 1) % 5 = 0 := by
      rw [Int.pow_succ, ← Int.mul_assoc]; exact Int.mul_emod_left _ _
    have h2 : w * 5 ^ (v + 1) / 5 = w * 5 ^ v := by
      rw [Int.pow_succ, ← Int.mul_assoc]; exact Int.mul_ediv_cancel _ (by decide)
    simp only [strip5p, h1, ite_true, h2]
    rw [strip5p_eq w (e - 1) hw v k (by omega)]
    congr 2; omega

/-- `stripCommon q` ends (fuel above `m`, `q >= 2`) at `(m', n')` with `m = m'*q**v`,
`n = n'*q**v` and not both divisible by `q`. -/
theorem stripCommon_shape (q : Int) (hq : 2 ≤ q) :
    ∀ (fuel : Nat) (m n : Int), 1 ≤ m → 1 ≤ n → m.toNat < fuel →
      ∃ (m' n' : Int) (v : Nat), stripCommon q fuel m n = .ok (m', n') ∧ m = m' * q ^ v ∧
        n = n' * q ^ v ∧ ¬ (m' % q = 0 ∧ n' % q = 0) ∧ 1 ≤ m' ∧ 1 ≤ n'
  | 0, _, _, _, _, h => absurd h (by omega)
  | k + 1, m, n, hm, hn, h => by
    by_cases hd : m % q = 0 ∧ n % q = 0
    · have em := Int.emod_add_mul_ediv m q
      have en := Int.emod_add_mul_ediv n q
      rw [hd.1] at em; rw [hd.2] at en
      have hm' : 1 ≤ m / q := by
        rcases Int.lt_or_le (m / q) 1 with h1 | h1
        · have : q * (m / q) ≤ q * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · exact h1
      have hn' : 1 ≤ n / q := by
        rcases Int.lt_or_le (n / q) 1 with h1 | h1
        · have : q * (n / q) ≤ q * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · exact h1
      have hlt : (m / q).toNat < k := by
        have : q * (m / q) ≥ 2 * (m / q) := Int.mul_le_mul_of_nonneg_right hq (by omega)
        omega
      obtain ⟨m', n', v, h1, h2, h3, h4, h5, h6⟩ := stripCommon_shape q hq k (m / q) (n / q) hm' hn' hlt
      refine ⟨m', n', v + 1, ?_, ?_, ?_, h4, h5, h6⟩
      · simp only [stripCommon, hd, and_self, ite_true]; exact h1
      · rw [Int.pow_succ, ← Int.mul_assoc, ← h2]; rw [Int.mul_comm]; omega
      · rw [Int.pow_succ, ← Int.mul_assoc, ← h3]; rw [Int.mul_comm]; omega
    · refine ⟨m, n, 0, ?_, by simp, by simp, hd, hm, hn⟩
      simp only [stripCommon, hd, ite_false]

/-! ## `y` in lowest terms -/

theorem coprime_two_of_not_dvd {d : Nat} (h : ¬ 2 ∣ d) : Nat.Coprime d 2 := by
  have h1 : Nat.gcd d 2 ∣ 2 := Nat.gcd_dvd_right d 2
  have h2 : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd (by decide) h1
  have h3 : Nat.gcd d 2 ≠ 0 := by
    intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
  have h4 : Nat.gcd d 2 ≠ 2 := fun he => h (he ▸ Nat.gcd_dvd_left d 2)
  unfold Nat.Coprime; omega

theorem coprime_five_of_not_dvd {d : Nat} (h : ¬ 5 ∣ d) : Nat.Coprime d 5 := by
  have h1 : Nat.gcd d 5 ∣ 5 := Nat.gcd_dvd_right d 5
  have h2 : Nat.gcd d 5 ≤ 5 := Nat.le_of_dvd (by decide) h1
  have h3 : Nat.gcd d 5 ≠ 0 := by
    intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
  have h4 : Nat.gcd d 5 ≠ 2 := by intro he; rw [he] at h1; exact absurd h1 (by decide)
  have h4' : Nat.gcd d 5 ≠ 3 := by intro he; rw [he] at h1; exact absurd h1 (by decide)
  have h4'' : Nat.gcd d 5 ≠ 4 := by intro he; rw [he] at h1; exact absurd h1 (by decide)
  have h5 : Nat.gcd d 5 ≠ 5 := fun he => h (he ▸ Nat.gcd_dvd_left d 5)
  unfold Nat.Coprime; omega

/-- A divisor of `10**K` divisible by neither 2 nor 5 is 1. -/
theorem eq_one_of_dvd_pow10 {d K : Nat} (hd : d ∣ 10 ^ K) (h2 : ¬ 2 ∣ d) (h5 : ¬ 5 ∣ d) : d = 1 := by
  have c2 := (coprime_two_of_not_dvd h2).pow_right K
  have c5 := (coprime_five_of_not_dvd h5).pow_right K
  rw [show 10 ^ K = 2 ^ K * 5 ^ K by rw [← Nat.mul_pow]] at hd
  have h1 : d ∣ 5 ^ K := c2.dvd_of_dvd_mul_left hd
  exact Nat.eq_one_of_dvd_one (c5.dvd_of_dvd_mul_left (by rw [Nat.mul_one]; exact h1))

theorem int_pow_cast (a v : Nat) : ((a : Int)) ^ v = ((a ^ v : Nat) : Int) := (Int.natCast_pow a v).symm

/-- The two `stripCommon` loops of :2295-2300 on `(yc, 10**K)` leave `y = yc / 10**K` in lowest
terms: `(yc / g, 10**K / g)` with `g = gcd(yc, 10**K)`. -/
theorem yFrac_strip (yc K : Nat) (hy : 1 ≤ yc) (f1 : Nat) (hf1 : yc < f1) :
    ∃ m1 n1 : Int, stripCommon 2 f1 (yc : Int) ((10 : Int) ^ K) = .ok (m1, n1) ∧
      ∀ f2 : Nat, m1.toNat < f2 → stripCommon 5 f2 m1 n1 =
        .ok (((yc / Nat.gcd yc (10 ^ K) : Nat) : Int), ((10 ^ K / Nat.gcd yc (10 ^ K) : Nat) : Int)) := by
  have hK : (1 : Int) ≤ (10 : Int) ^ K := by
    have := Nat.one_le_two_pow (n := K)
    have h2 : 2 ^ K ≤ 10 ^ K := Nat.pow_le_pow_left (by decide) K
    have : ((10 ^ K : Nat) : Int) = (10 : Int) ^ K := by push_cast; rfl
    omega
  obtain ⟨m1, n1, v, h1, e1, e2, nd1, hm1, hn1⟩ :=
    stripCommon_shape 2 (by decide) f1 (yc : Int) ((10 : Int) ^ K) (by omega) hK (by simpa using hf1)
  refine ⟨m1, n1, h1, fun f2 hf2 => ?_⟩
  obtain ⟨m, n, u, h2, e3, e4, nd2, hm, hn⟩ := stripCommon_shape 5 (by decide) f2 m1 n1 hm1 hn1 hf2
  rw [h2]
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ m by omega)
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ n by omega)
  obtain ⟨M1, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ m1 by omega)
  obtain ⟨N1, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ n1 by omega)
  have E1 : yc = M1 * 2 ^ v := by exact_mod_cast e1
  have E2 : 10 ^ K = N1 * 2 ^ v := by exact_mod_cast e2
  have E3 : M1 = M * 5 ^ u := by exact_mod_cast e3
  have E4 : N1 = N * 5 ^ u := by exact_mod_cast e4
  have nd1' : ¬ (2 ∣ M1 ∧ 2 ∣ N1) := by
    intro ⟨a, b⟩; apply nd1; constructor <;> omega
  have nd2' : ¬ (5 ∣ M ∧ 5 ∣ N) := by
    intro ⟨a, b⟩; apply nd2; constructor <;> omega
  have hg : Nat.gcd M N = 1 := by
    apply eq_one_of_dvd_pow10 (K := K)
    · exact Nat.dvd_trans (Nat.gcd_dvd_right M N) ⟨5 ^ u * 2 ^ v, by rw [E2, E4, Nat.mul_assoc]⟩
    · intro h; apply nd1'
      rw [E3, E4]
      exact ⟨Nat.dvd_trans (Nat.dvd_trans h (Nat.gcd_dvd_left M N)) (Nat.dvd_mul_right M _),
        Nat.dvd_trans (Nat.dvd_trans h (Nat.gcd_dvd_right M N)) (Nat.dvd_mul_right N _)⟩
    · intro h
      exact nd2' ⟨Nat.dvd_trans h (Nat.gcd_dvd_left M N), Nat.dvd_trans h (Nat.gcd_dvd_right M N)⟩
  have hG : Nat.gcd yc (10 ^ K) = 5 ^ u * 2 ^ v := by
    rw [E1, E2, E3, E4, Nat.mul_assoc, Nat.mul_assoc, Nat.gcd_mul_right, hg, Nat.one_mul]
  have hpos : 0 < 5 ^ u * 2 ^ v := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [hG, E1, E2, E3, E4, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_div_cancel _ hpos, Nat.mul_div_cancel _ hpos]

/-! ## Newton's `n`th root -/

/-- `(k+1)*t*a**k <= k*a**(k+1) + t**(k+1)` for `t <= a` (weighted AM-GM for two points). -/
theorem bern (t a : Nat) (h : t ≤ a) : ∀ k : Nat, (k + 1) * t * a ^ k ≤ k * a ^ (k + 1) + t ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := bern t a h k
    obtain ⟨d, rfl⟩ : ∃ d, a = t + d := ⟨a - t, by omega⟩
    have hp : t ^ (k + 1) ≤ (t + d) ^ (k + 1) := Nat.pow_le_pow_left h _
    have e1 : (t + d) ^ (k + 1) = (t + d) ^ k * (t + d) := by rw [Nat.pow_succ]
    have e2 : (t + d) ^ (k + 1 + 1) = (t + d) ^ k * (t + d) * (t + d) := by rw [Nat.pow_succ, e1]
    have e3 : t ^ (k + 1 + 1) = t ^ (k + 1) * t := by rw [Nat.pow_succ]
    rw [e2, e3, e1]; rw [e1] at ih hp
    have h1 := Nat.mul_le_mul_left d hp
    have h2 := Nat.mul_le_mul_right (t + d) ih
    generalize (t + d) ^ k = R at h1 h2 ⊢
    generalize t ^ (k + 1) = P at h1 h2 ⊢
    grind

/-- One Newton step stays above every `t` with `t**n <= X`: `t <= (a*(n-1) + X//a**(n-1))//n`
for `t <= a`. -/
theorem newton_step (X n a t : Nat) (hn : 1 ≤ n) (ha : 1 ≤ a) (hta : t ≤ a) (ht : t ^ n ≤ X) :
    t ≤ (a * (n - 1) + X / a ^ (n - 1)) / n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hb := bern t a hta k
  have hak : 0 < a ^ k := Nat.pow_pos ha
  have h1 : (k + 1) * t * a ^ k ≤ X + a ^ k * (a * k) := by
    have : k * a ^ (k + 1) = a ^ k * (a * k) := by rw [Nat.pow_succ]; grind
    omega
  have h2 : (k + 1) * t ≤ (X + a ^ k * (a * k)) / a ^ k := (Nat.le_div_iff_mul_le hak).2 h1
  rw [Nat.add_mul_div_left _ _ hak] at h2
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)

theorem natCast_sub_one (n : Nat) (h : 1 ≤ n) : ((n : Int) - 1) = ((n - 1 : Nat) : Int) := by omega

/-- Newton's loop (:2313-2319) from any start `a` above every `t` with `t**n <= X`, with fuel
above `a`: it ends at the integer `n`th root `r` (`r**n <= X < (r+1)**n`), returning
`(r, X // r**(n-1), X % r**(n-1))`. -/
theorem rootNewton_root (X n : Nat) (hX : 1 ≤ X) (hn : 2 ≤ n) :
    ∀ (fuel a : Nat), a < fuel → (∀ t : Nat, t ^ n ≤ X → t ≤ a) →
      ∃ r : Nat, rootNewton (X : Int) (n : Int) fuel (a : Int) =
          .ok ((r : Int), ((X / r ^ (n - 1) : Nat) : Int), ((X % r ^ (n - 1) : Nat) : Int)) ∧
        r ^ n ≤ X ∧ X < (r + 1) ^ n
  | 0, _, h, _ => absurd h (by omega)
  | k + 1, a, h, hinv => by
    have ha : 1 ≤ a := hinv 1 (by rw [Nat.one_pow]; exact hX)
    have hd : 0 < a ^ (n - 1) := Nat.pow_pos ha
    have hip : ipow (a : Int) ((n : Int) - 1) = .ok ((a ^ (n - 1) : Nat) : Int) := by
      unfold ipow; rw [natCast_sub_one n (by omega), if_neg (by omega)]; simp
    have hd0 : ((a ^ (n - 1) : Nat) : Int) ≠ 0 := by omega
    have hq : (X : Int).fdiv ((a ^ (n - 1) : Nat) : Int) = ((X / a ^ (n - 1) : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by omega))]; simp [Int.natCast_ediv]
    have hr : (X : Int).fmod ((a ^ (n - 1) : Nat) : Int) = ((X % a ^ (n - 1) : Nat) : Int) := by
      rw [Int.fmod_eq_emod, if_pos (Or.inl (by omega))]; simp [Int.natCast_emod]
    by_cases hb : a ≤ X / a ^ (n - 1)
    · refine ⟨a, ?_, ?_, ?_⟩
      · simp only [rootNewton, hip, bind, Except.bind, hd0, ite_false, hq, hr,
          show ((a : Int) ≤ ((X / a ^ (n - 1) : Nat) : Int)) by omega, ite_true, pure, Except.pure]
      · have h1 : a * a ^ (n - 1) ≤ X / a ^ (n - 1) * a ^ (n - 1) := Nat.mul_le_mul_right _ hb
        have h2 : X / a ^ (n - 1) * a ^ (n - 1) ≤ X := Nat.div_mul_le_self X _
        have h3 : a ^ n = a * a ^ (n - 1) := by
          rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]; simp
        omega
      · rcases Nat.lt_or_ge X ((a + 1) ^ n) with h1 | h1
        · exact h1
        · exact absurd (hinv (a + 1) h1) (by omega)
    · have hlt : (a * (n - 1) + X / a ^ (n - 1)) / n < a := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have : a * (n - 1) + a = a * n := by
          rw [show n = (n - 1) + 1 by omega, Nat.mul_succ]; simp
        omega
      obtain ⟨r, h1, h2, h3⟩ := rootNewton_root X n hX hn k ((a * (n - 1) + X / a ^ (n - 1)) / n) (by omega)
        (fun t ht => newton_step X n a t (by omega) ha (hinv t ht) ht)
      refine ⟨r, ?_, h2, h3⟩
      have hstep : ((a : Int) * ((n : Int) - 1) + ((X / a ^ (n - 1) : Nat) : Int)).fdiv (n : Int) =
          (((a * (n - 1) + X / a ^ (n - 1)) / n : Nat) : Int) := by
        rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by omega)), natCast_sub_one n (by omega)]; simp [Int.natCast_ediv]
      simp only [rootNewton, hip, bind, Except.bind, hd0, ite_false, hq, hr,
        show ¬ ((a : Int) ≤ ((X / a ^ (n - 1) : Nat) : Int)) by omega, hstep]
      exact h1

/-- The start `a = 1 << -(-_nbits(xc)//n)` (:2313) is above every `t` with `t**n <= X`. -/
theorem root_start (X n : Nat) (hX : 1 ≤ X) (hn : 1 ≤ n) (t : Nat) (ht : t ^ n ≤ X) :
    t ≤ 2 ^ (-((-(bitLen X : Int)).fdiv (n : Int))).toNat := by
  generalize hc : (-((-(bitLen X : Int)).fdiv (n : Int))).toNat = c
  have hB : bitLen X ≤ c * n := by
    rw [Int.fdiv_eq_ediv] at hc
    have e := Int.emod_add_mul_ediv (-(bitLen X : Int)) (n : Int)
    have h0 := Int.emod_nonneg (-(bitLen X : Int)) (show (n : Int) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos (-(bitLen X : Int)) (show (0 : Int) < n by omega)
    simp only [show (0 : Int) ≤ n by omega, true_or, ite_true, Int.sub_zero] at hc
    generalize (-(bitLen X : Int)) / (n : Int) = Q at e hc
    have hQ : Q ≤ 0 := by
      rcases Int.lt_or_le 0 Q with h | h
      · have : (n : Int) * Q ≥ (n : Int) * 1 := Int.mul_le_mul_of_nonneg_left h (by omega)
        omega
      · exact h
    have : ((c * n : Nat) : Int) = (-Q) * n := by rw [← hc]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
    have : (-Q) * (n : Int) = -((n : Int) * Q) := by grind
    omega
  have hlt : X < 2 ^ bitLen X := by
    unfold bitLen; rw [if_neg (by omega)]; exact Nat.lt_log2_self
  have hle : 2 ^ bitLen X ≤ (2 ^ c) ^ n := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) hB
  rcases Nat.lt_or_ge (2 ^ c) t with h | h
  · have := Nat.pow_lt_pow_left h (show n ≠ 0 by omega); omega
  · exact h

/-- The integer `n`th root is unique. -/
theorem root_unique (n : Nat) (_hn : 1 ≤ n) {r s X : Nat} (h1 : r ^ n ≤ X) (h2 : X < (r + 1) ^ n)
    (h3 : s ^ n ≤ X) (h4 : X < (s + 1) ^ n) : r = s := by
  rcases Nat.lt_trichotomy r s with h | h | h
  · have := Nat.pow_le_pow_left (show r + 1 ≤ s by omega) n; omega
  · exact h
  · have := Nat.pow_le_pow_left (show s + 1 ≤ r by omega) n; omega

/-- At the end of Newton's loop, `not (a == q and r == 0)` is `X != r**n`. -/
theorem root_check (X n r : Nat) (hn : 1 ≤ n) (hr : 1 ≤ r) (h1 : r ^ n ≤ X) :
    ((r : Int) = ((X / r ^ (n - 1) : Nat) : Int) ∧ ((X % r ^ (n - 1) : Nat) : Int) = 0) ↔ X = r ^ n := by
  have hp : 0 < r ^ (n - 1) := Nat.pow_pos hr
  have e : r ^ n = r ^ (n - 1) * r := by rw [← Nat.pow_succ]; congr 1; omega
  constructor
  · intro ⟨ha, hb⟩
    have ha' : r = X / r ^ (n - 1) := by exact_mod_cast ha
    have hb' : X % r ^ (n - 1) = 0 := by exact_mod_cast hb
    have := Nat.div_add_mod X (r ^ (n - 1))
    rw [hb', ← ha'] at this; rw [e]; omega
  · intro hx
    rw [hx, e, Nat.mul_div_cancel_left _ hp, Nat.mul_mod_right]; simp

/-! ## The whole body -/

/-- The `y < 0` part of `_power_exact` (:2197-2283) with the loop `while xc % 5 == 0` (:2252-2254)
in closed form: for `xc | 5**e0` (`e0 = _nbits(xc)*28//65`) with `5**e0 // xc = w*5**u5`,
`w % 5 != 0`, it leaves `e = e0 - u5`. -/
def powerExactNegSpec (xc : Nat) (xe : Int) (yc : Nat) (ye p : Int) (u5 : Nat) : Py (Option Dec) := do
  let last := (xc : Int) % 10
  let r : Option (Int × Int × Int) ← if last = 2 ∨ last = 4 ∨ last = 6 ∨ last = 8 then do
      -- if xc & -xc != xc: return None   (xc is not a power of 2)
      if (xc : Int) ≠ 2 ^ (bitLen xc - 1) then return none
      let e : Int := bitLen xc - 1
      let emax := Int.fdiv (p * 93) 65
      if ye ≥ (← lenStr emax) then return none
      let e ← pyDecimalLshiftExact (e * yc) ye
      let xe ← pyDecimalLshiftExact (xe * yc) ye
      match e, xe with
      | some e, some xe =>
        if e > emax then return none
        pure (some (← ipow 5 e, e, xe))
      | _, _ => return none
    else if last = 5 then do
      let e0 := Int.fdiv (bitLen xc * 28) 65
      let f ← ipow 5 e0
      if (xc : Int) = 0 then throw (.zeroDivisionError "integer division or modulo by zero")
      if f.fmod xc ≠ 0 then return none
      let e := e0 - u5
      let emax := Int.fdiv (p * 10) 3
      if ye ≥ (← lenStr emax) then return none
      let e ← pyDecimalLshiftExact (e * yc) ye
      let xe ← pyDecimalLshiftExact (xe * yc) ye
      match e, xe with
      | some e, some xe =>
        if e > emax then return none
        pure (some (← ipow 2 e, e, xe))
      | _, _ => return none
    else return none
  match r with
  | none => return none
  | some (xc, e, xe) =>
    if ¬ xc > 1 then throw assertErr
    if ¬ xc % 10 ≠ 0 then throw assertErr
    let strxc ← pyStrInt xc
    if (strxc.length : Int) > p then return none
    return some (.fin false xc.toNat (-e - xe))

/-- `_power_exact(other, p)` (:2104-2350) for `self = (xs, xc0, xe0)` and
`other = (ys, yc0, ye0)`, every loop in closed form (the parameters stand for the loops'
results; `PowerExactBody` states which):

* `xc, X`: `xc0 = xc*10**k`, `xc % 10 != 0`, `X = xe0 + k` (:2164-2166); likewise `yc, Y` (:2170-2172);
* `E, l` (`xc == 1` only): `X*yc = E*10**l`, `E % 10 != 0`; the loop leaves `ye = Y + l` (:2179-2181);
* `u5`: the 5-branch of `y < 0` (`powerExactNegSpec`);
* `y = m/n` in lowest terms is `yFrac yc Y` (:2285-2300);
* `rt`: the integer `n`th root of `xc`; Newton's loop and `not (a == q and r == 0)` (:2313-2321)
  are `xc != rt**n`.

Everything else is the body as written, its callees (`len(str())`, `_decimal_lshift_exact`,
`_log10_lb`, `int()`, `str()`) composed. -/
def powerExactSpec (xs : Bool) (xc0 : Nat) (xe0 : Int) (ys : Bool) (yc0 : Nat) (ye0 : Int) (p : Int)
    (xcN : Nat) (X : Int) (ycN : Nat) (Y : Int) (E : Int) (l : Nat) (u5 rt : Nat) : Py (Option Dec) := do
  let x := Dec.fin xs xc0 xe0
  let y := Dec.fin ys yc0 ye0
  let (xc, xe) ← pure ((xcN : Int), X)
  let (ysign, yc, ye) ← pure (ys, (ycN : Int), Y)
  let yInt := isIntegerD y && !y.neg
  let selfExp : Int := match x with | .fin _ _ e => e | _ => 0
  if xc = 1 then
    -- result is 10**(xe*y)
    let (xe, ye) ← pure (E, ye + l)
    if ye < 0 then return none
    let exponent0 := xe * 10 ^ ye.toNat
    let exponent := if ysign then -exponent0 else exponent0
    let zeros ← if yInt then do
        let iy ← pyInt y
        pure (min (exponent - selfExp * iy) (p - 1))
      else pure 0
    return some (.fin false (10 ^ zeros.toNat) (exponent - zeros))
  if ysign then return ← powerExactNegSpec xcN xe ycN ye p u5
  -- y positive: y = m/n
  let xcBits : Int := bitLen xc.toNat
  let mn : Option (Int × Int) ← if ye ≥ 0 then pure (some (yc * 10 ^ ye.toNat, 1))
    else do
      if xe ≠ 0 then
        if (← lenStr (yc * xe).natAbs) ≤ -ye then return none
      if (← lenStr (yc.natAbs * xcBits)) ≤ -ye then return none
      pure (some (((yFrac ycN ye).1 : Int), ((yFrac ycN ye).2 : Int)))
  let some (m, n) := mn | return none
  let r : Option (Int × Int) ← if n > 1 then do
      if xcBits ≤ n then return none
      let rem := xe.fmod n
      let xe := xe.fdiv n
      if rem ≠ 0 then return none
      if xc ≠ (rt : Int) ^ n.toNat then return none
      pure (some ((rt : Int), xe))
    else pure (some (xc, xe))
  let some (xc, xe) := r | return none
  if xc > 1 then
    let lb ← pyLog10Lb xc
    if m > (← floorDiv (p * 100) lb) then return none
  let xc ← ipow xc m
  let xe := xe * m
  if ¬ xc > 1 then throw assertErr
  if ¬ xc % 10 ≠ 0 then throw assertErr
  let strxc ← pyStrInt xc
  if (strxc.length : Int) > p then return none
  let zeros ← if yInt then do
      let iy ← pyInt y
      pure (min (xe - selfExp * iy) (p - strxc.length))
    else pure 0
  return some (.fin false (xc.toNat * 10 ^ zeros.toNat) (xe - zeros))

/-- `_power_exact(other, p)`, the whole body.

0. Newton's loop (:2313-2319) as the body runs it, from `a = 1 << -(-_nbits(X)//n)` with fuel
   `a + 2`, for every `X >= 1` and `n >= 2`: it returns `(r, X // r**(n-1), X % r**(n-1))` for the
   integer `n`th root `r` (`r**n <= X < (r+1)**n`), never running out of fuel.

Then for every finite `self = (xs, xc0, xe0)`, `other = (ys, yc0, ye0)` and every `p`, in
source order:

1. `_WorkRep(self)` (`int(self._int)`) raises the int/str-limit `ValueError` for more than 4300
   digits, then `_WorkRep(other)` likewise;
2. outside the docstring's preconditions (:2111-2115) the source does not return: `xc0 == 0`
   (self zero) and `yc0 == 0` (other zero) never leave `while xc % 10 == 0` (:2164, :2170), and
   self numerically 1 (`xc0 = 10**k`, `xe0 = -k`) never leaves `while xe % 10 == 0` (:2179),
   since `xe*yc == 0`; the model runs out of fuel (`modelFuel`, no Python outcome);
3. otherwise (self non-zero and not 1, other non-zero), with `xc0 = xc*10**k`, `yc0 = yc*10**j`
   (`xc`, `yc` not divisible by 10), `X = xe0 + k`, `Y = ye0 + j`, the result is
   `powerExactSpec`: every branch of the body with its loops in closed form, given (only where
   the loop runs) `X*yc = E*10**l` with `E % 10 != 0` (`xc == 1`), `5**e0 // xc = w*5**u5` with
   `w % 5 != 0` (`xc | 5**e0`, `e0 = _nbits(xc)*28//65`), and `rt` the integer `n`th root of
   `xc` (`rt**n <= xc < (rt+1)**n`, `n` the denominator of `y` in lowest terms). Every loop ends
   within the model's fuel.

The sign of self is not read (`_WorkRep` keeps it and the body never uses it), so the statement
holds for either sign; the docstring requires a positive self. -/
def PowerExactBody : Prop :=
  (∀ (X n : Nat), 1 ≤ X → 2 ≤ n →
    ∃ r : Nat, rootNewton (X : Int) (n : Int)
        (((1 : Int) * 2 ^ (-(-((bitLen X : Nat) : Int)).fdiv (n : Int)).toNat).toNat + 2)
        ((1 : Int) * 2 ^ (-(-((bitLen X : Nat) : Int)).fdiv (n : Int)).toNat) =
      .ok ((r : Int), ((X / r ^ (n - 1) : Nat) : Int), ((X % r ^ (n - 1) : Nat) : Int)) ∧
      r ^ n ≤ X ∧ X < (r + 1) ^ n) ∧
  ∀ (xs : Bool) (xc0 : Nat) (xe0 : Int) (ys : Bool) (yc0 : Nat) (ye0 : Int) (p : Int),
    (maxStrDigits < numDigits xc0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error (.valueError (limitToIntMsg (numDigits xc0)))) ∧
    (numDigits xc0 ≤ maxStrDigits → maxStrDigits < numDigits yc0 → 1 ≤ xc0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error (.valueError (limitToIntMsg (numDigits yc0)))) ∧
    (numDigits xc0 ≤ maxStrDigits → xc0 = 0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error .modelFuel) ∧
    (numDigits xc0 ≤ maxStrDigits → numDigits yc0 ≤ maxStrDigits → 1 ≤ xc0 → yc0 = 0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error .modelFuel) ∧
    (∀ k : Nat, numDigits xc0 ≤ maxStrDigits → numDigits yc0 ≤ maxStrDigits → 1 ≤ yc0 →
      xc0 = 10 ^ k → xe0 + k = 0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error .modelFuel) ∧
    (∀ (xc k yc j : Nat) (E : Int) (l u5 rt : Nat),
      numDigits xc0 ≤ maxStrDigits → numDigits yc0 ≤ maxStrDigits →
      xc0 = xc * 10 ^ k → xc % 10 ≠ 0 → yc0 = yc * 10 ^ j → yc % 10 ≠ 0 → 1 ≤ xc → 1 ≤ yc →
      ¬ (xc = 1 ∧ xe0 + k = 0) →
      (xc = 1 → (xe0 + k) * yc = E * 10 ^ l ∧ E % 10 ≠ 0) →
      (xc ∣ 5 ^ (bitLen xc * 28 / 65) → ∃ w, 5 ^ (bitLen xc * 28 / 65) / xc = w * 5 ^ u5 ∧ w % 5 ≠ 0) →
      rt ^ (yFrac yc (ye0 + j)).2 ≤ xc → xc < (rt + 1) ^ (yFrac yc (ye0 + j)).2 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p =
        powerExactSpec xs xc0 xe0 ys yc0 ye0 p xc (xe0 + k) yc (ye0 + j) E l u5 rt)

/-! ## The proof -/

theorem exists_strip10 : ∀ (c : Nat), 1 ≤ c → ∃ w v : Nat, c = w * 10 ^ v ∧ w % 10 ≠ 0 ∧ 1 ≤ w
  | c, h => by
    by_cases hc : c % 10 = 0
    · obtain ⟨w, v, h1, h2, h3⟩ := exists_strip10 (c / 10) (by omega)
      exact ⟨w, v + 1, by rw [Nat.pow_succ, ← Nat.mul_assoc, ← h1]; omega, h2, h3⟩
    · exact ⟨c, 0, by simp, hc, h⟩
  decreasing_by omega

theorem strip10_nat (w v : Nat) (e : Int) (hw : w % 10 ≠ 0) :
    strip10 (numDigits (w * 10 ^ v) + 1) ((w * 10 ^ v : Nat) : Int) e = .ok ((w : Int), e + v) := by
  have hw1 : 1 ≤ w := by omega
  have hv : v < numDigits (w * 10 ^ v) + 1 := by
    have := le_numDigits (show 10 ^ v ≤ w * 10 ^ v from Nat.le_mul_of_pos_left _ hw1); omega
  rw [show ((w * 10 ^ v : Nat) : Int) = (w : Int) * 10 ^ v by push_cast; rfl]
  exact strip10_eq _ _ (by omega) v _ hv

theorem workRep_err (s : Bool) (co : Nat) (e : Int) (h : maxStrDigits < numDigits co) :
    workRep (.fin s co e) = .error (.valueError (limitToIntMsg (numDigits co))) := by
  simp only [workRep, intLimit, show numDigits co > maxStrDigits from h, if_true]; rfl

macro "pxsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, $xs,*])

theorem powerExactBody_pre (xs : Bool) (xc0 : Nat) (xe0 : Int) (ys : Bool) (yc0 : Nat) (ye0 : Int) (p : Int) :
    (maxStrDigits < numDigits xc0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error (.valueError (limitToIntMsg (numDigits xc0)))) ∧
    (numDigits xc0 ≤ maxStrDigits → maxStrDigits < numDigits yc0 → 1 ≤ xc0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error (.valueError (limitToIntMsg (numDigits yc0)))) ∧
    (numDigits xc0 ≤ maxStrDigits → xc0 = 0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error .modelFuel) ∧
    (numDigits xc0 ≤ maxStrDigits → numDigits yc0 ≤ maxStrDigits → 1 ≤ xc0 → yc0 = 0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error .modelFuel) ∧
    (∀ k : Nat, numDigits xc0 ≤ maxStrDigits → numDigits yc0 ≤ maxStrDigits → 1 ≤ yc0 →
      xc0 = 10 ^ k → xe0 + k = 0 →
      powerExact (.fin xs xc0 xe0) (.fin ys yc0 ye0) p = .error .modelFuel) := by
  refine ⟨fun h => ?_, fun h1 h2 hx => ?_, fun h1 hx => ?_, fun h1 h2 hx hy => ?_, fun k h1 h2 hy hk he => ?_⟩
  · unfold powerExact; rw [workRep_err _ _ _ h]; rfl
  · obtain ⟨w, v, rfl, hw, -⟩ := exists_strip10 xc0 hx
    unfold powerExact
    rw [workRep_ok _ _ _ h1]
    simp only [bind, Except.bind]
    rw [strip10_nat w v xe0 hw]
    simp only []
    rw [workRep_err _ _ _ h2]
  · subst hx
    unfold powerExact
    rw [workRep_ok _ _ _ h1]
    simp only [bind, Except.bind]
    rw [strip10_zero']
  · subst hy
    obtain ⟨w, v, rfl, hw, -⟩ := exists_strip10 xc0 hx
    unfold powerExact
    rw [workRep_ok _ _ _ h1]
    simp only [bind, Except.bind]
    rw [strip10_nat w v xe0 hw]
    simp only []
    rw [workRep_ok _ _ _ h2]
    simp only []
    rw [strip10_zero']
  · obtain ⟨w, v, rfl, hw, -⟩ := exists_strip10 yc0 hy
    subst hk
    have hx := strip10_nat 1 k xe0 (by decide)
    rw [Nat.one_mul] at hx
    have h0 : xe0 + (k : Int) = 0 := he
    unfold powerExact
    rw [workRep_ok _ _ _ h1]
    simp only [bind, Except.bind]
    rw [hx]
    simp only []
    rw [workRep_ok _ _ _ h2]
    simp only []
    rw [strip10_nat w v ye0 hw]
    simp only []
    rw [h0, Int.zero_mul, if_pos (by rfl)]
    rw [strip10_zero]

theorem e0_eq (B : Nat) : Int.fdiv ((B : Int) * 28) 65 = ((B * 28 / 65 : Nat) : Int) := by
  rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by decide))]; simp [Int.natCast_ediv]

theorem strip5_step (xc u5 t : Nat) (hx : 1 ≤ xc) (e0 : Int)
    (h5 : xc ∣ 5 ^ t → ∃ w, 5 ^ t / xc = w * 5 ^ u5 ∧ w % 5 ≠ 0)
    (hf : ((5 : Int) ^ t).fmod (xc : Int) = 0) :
    ∃ w : Int, strip5p (((5 : Int) ^ t).toNat + 1) (((5 : Int) ^ t).fdiv (xc : Int)) e0 = .ok (w, e0 - u5) := by
  have hc : ((5 : Int) ^ t) = ((5 ^ t : Nat) : Int) := by push_cast; rfl
  rw [hc] at hf ⊢
  rw [Int.fmod_eq_emod, if_pos (Or.inl (by omega)), Int.add_zero, ← Int.natCast_emod] at hf
  have hd : xc ∣ 5 ^ t := Nat.dvd_of_mod_eq_zero (by exact_mod_cast hf)
  obtain ⟨w, hw, hw5⟩ := h5 hd
  refine ⟨w, ?_⟩
  rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by omega)), Int.sub_zero, ← Int.natCast_ediv, hw,
    show ((w * 5 ^ u5 : Nat) : Int) = (w : Int) * 5 ^ u5 by push_cast; rfl, Int.toNat_natCast]
  have hle : 5 ^ u5 ≤ 5 ^ t := by
    have h1 : 5 ^ u5 ≤ w * 5 ^ u5 := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 5 ^ t / xc ≤ 5 ^ t := Nat.div_le_self _ _
    omega
  have hlt : u5 < 5 ^ u5 := Nat.lt_pow_self (by decide)
  exact strip5p_eq (w : Int) e0 (by omega) u5 _ (by omega)

theorem powerExactNeg_eq (xc : Nat) (xe : Int) (yc : Nat) (ye p : Int) (u5 : Nat) (hx : 1 ≤ xc)
    (h5 : xc ∣ 5 ^ (bitLen xc * 28 / 65) → ∃ w, 5 ^ (bitLen xc * 28 / 65) / xc = w * 5 ^ u5 ∧ w % 5 ≠ 0) :
    powerExactNeg (xc : Int) xe (yc : Int) ye p = powerExactNegSpec xc xe yc ye p u5 := by
  unfold powerExactNeg powerExactNegSpec
  simp only [Int.toNat_natCast]
  by_cases h1 : (xc : Int) % 10 = 2 ∨ (xc : Int) % 10 = 4 ∨ (xc : Int) % 10 = 6 ∨ (xc : Int) % 10 = 8
  · rw [if_pos h1, if_pos h1]; rfl
  rw [if_neg h1, if_neg h1]
  by_cases h2 : (xc : Int) % 10 = 5
  · rw [if_pos h2, if_pos h2, e0_eq]
    have hip : ipow 5 ((bitLen xc * 28 / 65 : Nat) : Int) = .ok ((5 : Int) ^ (bitLen xc * 28 / 65)) := by
      unfold ipow; rw [if_neg (by omega), Int.toNat_natCast]
    rw [hip]
    simp only [bind, Except.bind]
    have hx0 : ¬ ((xc : Int) = 0) := by omega
    rw [if_neg hx0, if_neg hx0]
    by_cases hf : ((5 : Int) ^ (bitLen xc * 28 / 65)).fmod (xc : Int) ≠ 0
    · rw [if_pos hf, if_pos hf]
    rw [if_neg hf, if_neg hf]
    obtain ⟨w, hw⟩ := strip5_step xc u5 _ hx ((bitLen xc * 28 / 65 : Nat) : Int) h5 (by omega)
    rw [hw]; rfl
  · rw [if_neg h2, if_neg h2]

theorem powerExactBody_main (xs : Bool) (xe0 : Int) (ys : Bool) (ye0 p : Int) (xc k yc j : Nat) (E : Int)
    (l u5 rt : Nat)
    (hdx : numDigits (xc * 10 ^ k) ≤ maxStrDigits) (hdy : numDigits (yc * 10 ^ j) ≤ maxStrDigits)
    (hxc : xc % 10 ≠ 0) (hyc : yc % 10 ≠ 0) (hx1 : 1 ≤ xc) (hy1 : 1 ≤ yc)
    (_hne1 : ¬ (xc = 1 ∧ xe0 + k = 0))
    (hE : xc = 1 → (xe0 + k) * yc = E * 10 ^ l ∧ E % 10 ≠ 0)
    (h5 : xc ∣ 5 ^ (bitLen xc * 28 / 65) → ∃ w, 5 ^ (bitLen xc * 28 / 65) / xc = w * 5 ^ u5 ∧ w % 5 ≠ 0)
    (hr1 : rt ^ (yFrac yc (ye0 + j)).2 ≤ xc) (hr2 : xc < (rt + 1) ^ (yFrac yc (ye0 + j)).2) :
    powerExact (.fin xs (xc * 10 ^ k) xe0) (.fin ys (yc * 10 ^ j) ye0) p =
      powerExactSpec xs (xc * 10 ^ k) xe0 ys (yc * 10 ^ j) ye0 p xc (xe0 + k) yc (ye0 + j) E l u5 rt := by
  unfold powerExact powerExactSpec
  rw [workRep_ok _ _ _ hdx]
  simp only [bind, Except.bind]
  rw [strip10_nat xc k xe0 hxc]
  simp only []
  rw [workRep_ok _ _ _ hdy]
  simp only []
  rw [strip10_nat yc j ye0 hyc]
  simp only [pure, Except.pure]
  by_cases hx1' : (xc : Int) = 1
  · rw [if_pos hx1', if_pos hx1']
    obtain ⟨hEq, hE10⟩ := hE (by omega)
    rw [hEq]
    have hfuel : l < numDigits (E * 10 ^ l).natAbs + 1 := by
      have h1 : (E * 10 ^ l).natAbs = E.natAbs * 10 ^ l := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      have h2 : 10 ^ l ≤ E.natAbs * 10 ^ l := Nat.le_mul_of_pos_left _ (by omega)
      have := le_numDigits h2
      rw [h1]; omega
    rw [strip10_eq E (ye0 + j) hE10 l _ hfuel]
  rw [if_neg hx1', if_neg hx1']
  by_cases hys : ys = true
  · rw [if_pos hys, if_pos hys]
    exact powerExactNeg_eq xc _ yc _ p u5 hx1 h5
  rw [if_neg hys, if_neg hys]
  have h11 : ¬ ((1 : Int) > 1) := by decide
  by_cases hY : ye0 + (j : Int) ≥ 0
  · rw [if_pos hY, if_pos hY, if_neg h11, if_neg h11]
  rw [if_neg hY, if_neg hY]
  have hyf : yFrac yc (ye0 + j) = (yc / Nat.gcd yc (10 ^ (-(ye0 + (j : Int))).toNat),
      10 ^ (-(ye0 + (j : Int))).toNat / Nat.gcd yc (10 ^ (-(ye0 + (j : Int))).toNat)) := by
    unfold yFrac; rw [if_neg (by omega)]
  rw [hyf] at hr1 hr2 ⊢
  obtain ⟨m1, n1, hs1, hs2⟩ := yFrac_strip yc (-(ye0 + (j : Int))).toNat hy1
    ((yc : Int).toNat + ((10 : Int) ^ (-(ye0 + (j : Int))).toNat).toNat + 1) (by simp only [Int.toNat_natCast]; omega)
  rw [hs1]
  simp only []
  rw [hs2 _ (by omega)]
  simp only []
  generalize (-(ye0 + (j : Int))).toNat = K at *
  generalize hNdef : 10 ^ K / Nat.gcd yc (10 ^ K) = N at *
  simp only [] at hr1 hr2
  by_cases hN' : ¬ (N : Int) > 1
  · repeat rw [if_neg hN']
  have hN : (N : Int) > 1 := by omega
  repeat rw [if_pos hN]
  by_cases hb : ((bitLen (xc : Int).toNat : Nat) : Int) ≤ (N : Int)
  · repeat rw [if_pos hb]
  repeat rw [if_neg hb]
  by_cases hm : (xe0 + (k : Int)).fmod (N : Int) ≠ 0
  · repeat rw [if_pos hm]
  repeat rw [if_neg hm]
  have hN2 : 2 ≤ N := by omega
  have hR : rootNewton (xc : Int) (N : Int)
      (((1 : Int) * 2 ^ (-(-((bitLen (xc : Int).toNat : Nat) : Int)).fdiv (N : Int)).toNat).toNat + 2)
      ((1 : Int) * 2 ^ (-(-((bitLen (xc : Int).toNat : Nat) : Int)).fdiv (N : Int)).toNat) =
      .ok ((rt : Int), ((xc / rt ^ (N - 1) : Nat) : Int), ((xc % rt ^ (N - 1) : Nat) : Int)) := by
    simp only [Int.toNat_natCast]
    generalize hc : (-(-((bitLen xc : Nat) : Int)).fdiv (N : Int)).toNat = c
    have e1 : (1 : Int) * 2 ^ c = ((2 ^ c : Nat) : Int) := by push_cast; omega
    rw [e1, Int.toNat_natCast]
    obtain ⟨r, h1, h2, h3⟩ := rootNewton_root xc N hx1 hN2 (2 ^ c + 2) (2 ^ c) (by omega)
      (fun t ht => hc ▸ root_start xc N hx1 (by omega) t ht)
    have hrr : r = rt := root_unique N (by omega) h2 h3 hr1 hr2
    subst hrr
    exact h1
  rw [hR]
  simp only []
  have hrt1 : 1 ≤ rt := by
    rcases Nat.lt_or_ge rt 1 with h | h
    · have : rt = 0 := by omega
      subst this
      have : (0 + 1) ^ N = 1 := by simp
      omega
    · exact h
  have hchk := root_check xc N rt (by omega) hrt1 hr1
  by_cases hp : xc = rt ^ N
  · have hc1 := hchk.2 hp
    have hc2 : ¬ ((xc : Int) ≠ (rt : Int) ^ (N : Int).toNat) := by
      rw [Int.toNat_natCast, hp]; push_cast; simp
    repeat rw [if_neg (show ¬ ¬ ((rt : Int) = ((xc / rt ^ (N - 1) : Nat) : Int) ∧
      ((xc % rt ^ (N - 1) : Nat) : Int) = 0) from fun h => h hc1)]
    repeat rw [if_neg hc2]
  · have hc1 : ¬ ((rt : Int) = ((xc / rt ^ (N - 1) : Nat) : Int) ∧ ((xc % rt ^ (N - 1) : Nat) : Int) = 0) :=
      fun h => hp (hchk.1 h)
    have hc2 : (xc : Int) ≠ (rt : Int) ^ (N : Int).toNat := by
      rw [Int.toNat_natCast]; intro h; apply hp; exact_mod_cast h
    repeat rw [if_pos hc1]
    repeat rw [if_pos hc2]

theorem powerExactBody_proven : PowerExactBody := by
  refine ⟨fun X n hX hn => ?_, fun xs xc0 xe0 ys yc0 ye0 p => ?_⟩
  · generalize hc : (-(-((bitLen X : Nat) : Int)).fdiv (n : Int)).toNat = c
    have e1 : (1 : Int) * 2 ^ c = ((2 ^ c : Nat) : Int) := by push_cast; omega
    rw [e1, Int.toNat_natCast]
    exact rootNewton_root X n hX hn (2 ^ c + 2) (2 ^ c) (by omega)
      (fun t ht => hc ▸ root_start X n hX (by omega) t ht)
  obtain ⟨h1, h2, h3, h4, h5⟩ := powerExactBody_pre xs xc0 xe0 ys yc0 ye0 p
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro xc k yc j E l u5 rt hdx hdy hx hxc hy hyc hx1 hy1 hne hE h5' hr1 hr2
  subst hx hy
  exact powerExactBody_main xs xe0 ys ye0 p xc k yc j E l u5 rt hdx hdy hxc hyc hx1 hy1 hne hE h5' hr1 hr2

end PyLean.Decimal
