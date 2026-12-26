import PyLean.Binary64.StrtodIter

/-!
`bigcomp` (dtoa.c:1276-1384): `dd` is the sign of the decimal value minus the midpoint above
`rv`, so the final step rounds correctly, half to even.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt Bigint

/-- The number read by digits `i, ..., i + k - 1`. -/
def digN (dig : Nat → Nat) (k i : Nat) : Nat := decAppend dig k i 0

theorem decAppend_eq (dig : Nat → Nat) : ∀ (k i v : Nat), decAppend dig k i v = v * 10 ^ k + digN dig k i := by
  intro k
  induction k with
  | zero => intro i v; simp [digN, decAppend]
  | succ k ih =>
    intro i v
    unfold digN
    simp only [decAppend]
    rw [ih, ih (i + 1) (0 * 10 + dig i), Nat.pow_succ]
    grind

theorem digN_succ (dig : Nat → Nat) (k i : Nat) : digN dig (k + 1) i = dig i * 10 ^ k + digN dig k (i + 1) := by
  rw [show digN dig (k + 1) i = decAppend dig k (i + 1) (0 * 10 + dig i) from rfl, decAppend_eq]; simp

theorem digN_add (dig : Nat → Nat) : ∀ (a b i : Nat), digN dig (a + b) i = digN dig a i * 10 ^ b + digN dig b (i + a) := by
  intro a
  induction a with
  | zero => intro b i; simp [show digN dig 0 i = 0 from rfl]
  | succ a ih =>
    intro b i
    rw [show a + 1 + b = (a + b) + 1 by omega, digN_succ, ih, digN_succ, Nat.pow_add,
      show i + 1 + a = i + (a + 1) by omega]
    grind

theorem digN_lt {dig : Nat → Nat} : ∀ (k i : Nat), (∀ j, i ≤ j → j < i + k → dig j < 10) → digN dig k i < 10 ^ k := by
  intro k
  induction k with
  | zero => intro i _; simp [show digN dig 0 i = 0 from rfl]
  | succ k ih =>
    intro i h
    rw [digN_succ, Nat.pow_succ]
    have h1 := h i (by omega) (by omega)
    have h2 := ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))
    have := Nat.mul_le_mul_right (10 ^ k) (show dig i ≤ 9 by omega)
    omega

theorem digN_last (dig : Nat → Nat) (k i : Nat) : digN dig (k + 1) i % 10 = dig (i + k) % 10 := by
  rw [digN_add, digN_succ, show digN dig 0 (i + k + 1) = 0 from rfl]
  omega

/-! ## `quorem` keeps a limb -/

theorem zeroScan_pos : ∀ (x : List Nat) (j : Nat), 1 ≤ j → 1 ≤ zeroScan x j := by
  intro x j
  induction j with
  | zero => omega
  | succ j ih =>
    intro _
    unfold zeroScan
    split
    · rename_i h; simp at h; exact ih (by omega)
    · omega

theorem quoremTrim_wds {x : List Nat} {n : Nat} (hn : 1 ≤ n) (hx : n ≤ x.length) :
    1 ≤ (quoremTrim x n).1 ∧ 1 ≤ (quoremTrim x n).2.length := by
  unfold quoremTrim
  have := zeroScan_pos x n hn
  split
  · simp only [List.length_take]; omega
  · exact ⟨hn, by simp only; omega⟩

theorem quoremSub_length (q : Nat) : ∀ (s b : List Nat) (c w : Nat), (quoremSub q s b c w).length = b.length := by
  intro s
  induction s with
  | nil => intro b c w; cases b <;> simp [quoremSub]
  | cons s ss ih =>
    intro b c w
    cases b with
    | nil => simp [quoremSub]
    | cons b bs => simp [quoremSub, ih]

/-- With at least two limbs in the divisor, a remainder is never left with none. -/
theorem quorem_wds {b S : Bigint} (hS : 2 ≤ S.wds) (hb : 1 ≤ b.wds) : 1 ≤ (quorem b S).2.wds := by
  unfold quorem
  simp only []
  split
  · exact hb
  · rename_i h
    have hbl : S.wds ≤ b.x.length := by simpa [Bigint.wds] using h
    have hblk : ∀ blk : Nat × Bigint, 1 ≤ blk.1 → 1 ≤ blk.2.wds → (0 ≤ cmp blk.2 S → blk.1 ≤ blk.2.wds) →
        1 ≤ (if 0 ≤ cmp blk.2 S then
          (b.x.getD (S.wds - 1) 0 / (S.x.getD (S.wds - 1) 0 + 1) + 1,
            ({ blk.2 with x := (quoremTrim (quoremSub 1 S.x blk.2.x 0 0) blk.1).2 } : Bigint))
          else (b.x.getD (S.wds - 1) 0 / (S.x.getD (S.wds - 1) 0 + 1), blk.2)).2.wds := by
      intro blk h1 h2 h3
      split
      · rename_i hc
        exact (quoremTrim_wds h1 (by rw [quoremSub_length]; exact h3 hc)).2
      · exact h2
    apply hblk
    · split
      · exact (quoremTrim_wds (by omega) (by rw [quoremSub_length]; omega)).1
      · simp only; omega
    · split
      · exact (quoremTrim_wds (by omega) (by rw [quoremSub_length]; omega)).2
      · exact hb
    · intro _
      split
      · unfold quoremTrim
        split
        · simp only [Bigint.wds, List.length_take, quoremSub_length]
          have : ∀ (x : List Nat) (j : Nat), zeroScan x j ≤ j := by
            intro x j
            induction j with
            | zero => simp [zeroScan]
            | succ j ih => unfold zeroScan; split <;> omega
          have := this (quoremSub (b.x.getD (S.wds - 1) 0 / (S.x.getD (S.wds - 1) 0 + 1)) S.x b.x 0 0) (S.wds - 1)
          have e1 : S.wds = S.x.length := rfl
          simp only [Bigint.wds] at this ⊢
          omega
        · simp only [Bigint.wds, quoremSub_length]; simp only [Bigint.wds] at hbl; omega
      · simp only [Bigint.wds]; simp only [Bigint.wds] at hbl; omega

theorem multadd_wds {b : Bigint} (h : 1 ≤ b.wds) (m a : Nat) : 1 ≤ (multadd b m a).wds := by
  unfold multadd Bigint.wds at *
  cases hx : b.x with
  | nil => rw [hx] at h; simp at h
  | cons d ds => simp [multaddLoop]

/-! ## The digit comparison -/

/-- `dd` has the sign of the remaining digits minus `b / d`. -/
theorem bigcompLoop_ok {dig : Nat → Nat} {nd : Nat} {d : Bigint} (hS : Normal d) (h27 : 2 ^ 27 ≤ d.top)
    (h28 : d.top < 2 ^ 28) (hdig : ∀ i, i < nd → dig i < 10) (hlast : dig (nd - 1) ≠ 0) :
    ∀ (fuel i : Nat) (b : Bigint), i < nd → nd - i ≤ fuel → Limbs32 b.x → (b.wds ≤ 1 ∨ b.top ≠ 0) →
      b.val < d.val → (digN dig (nd - i) i * d.val = b.val * 10 ^ (nd - i) → 2 ≤ d.wds ∧ 1 ≤ b.wds) →
      (0 < bigcompLoop dig nd d fuel i b ↔ b.val * 10 ^ (nd - i) < digN dig (nd - i) i * d.val) ∧
      (bigcompLoop dig nd d fuel i b = 0 ↔ digN dig (nd - i) i * d.val = b.val * 10 ^ (nd - i)) := by
  intro fuel
  induction fuel with
  | zero => intro i b h1 h2; omega
  | succ fuel ih =>
    intro i b hi hf hbl hbt hlt htie
    obtain ⟨k, hk⟩ : ∃ k, nd - i = k + 1 := ⟨nd - i - 1, by omega⟩
    obtain ⟨m1, m2⟩ := multadd_shape hbl hbt
    have hmv := multadd_val b 10 0
    have hd0 : 0 < d.val := by omega
    obtain ⟨q1, q2, q3, q4⟩ := quoremSpec_proven _ d m1 m2 hS h27 h28 (by rw [hmv]; omega)
    have hw : 2 ≤ d.wds → 1 ≤ b.wds → 1 ≤ (quorem (multadd b 10 0) d).2.wds :=
      fun h1 h2 => quorem_wds h1 (multadd_wds h2 10 0)
    unfold bigcompLoop
    simp only []
    generalize quorem (multadd b 10 0) d = qr at *
    obtain ⟨q, r⟩ := qr
    simp only at q1 q2 q3 q4 hw ⊢
    have hdiv := Nat.div_add_mod (multadd b 10 0).val d.val
    rw [← q1, ← q2, hmv] at hdiv
    have hrl : r.val < d.val := by rw [q2]; exact Nat.mod_lt _ hd0
    have htl : digN dig k (i + 1) < 10 ^ k := digN_lt k _ (fun j h1 h2 => hdig j (by omega))
    have hpk : 0 < 10 ^ k := Nat.pow_pos (by decide)
    rw [hk] at htie ⊢
    rw [digN_succ] at htie ⊢
    have eR : b.val * 10 ^ (k + 1) = q * (10 ^ k * d.val) + r.val * 10 ^ k := by
      rw [Nat.pow_succ, show b.val * (10 ^ k * 10) = (b.val * 10 + 0) * 10 ^ k by grind, ← hdiv]; grind
    have eL : (dig i * 10 ^ k + digN dig k (i + 1)) * d.val = dig i * (10 ^ k * d.val) + digN dig k (i + 1) * d.val := by
      grind
    rw [eR, eL] at htie ⊢
    have hA : r.val * 10 ^ k < 10 ^ k * d.val := by
      rw [Nat.mul_comm (10 ^ k)]; exact Nat.mul_lt_mul_of_pos_right hrl hpk
    have hB : digN dig k (i + 1) * d.val < 10 ^ k * d.val := Nat.mul_lt_mul_of_pos_right htl hd0
    generalize hC : 10 ^ k * d.val = C at *
    by_cases hdd : (dig i : Int) - (q : Int) = 0
    · have hdq : dig i = q := by omega
      have c1 : (((dig i : Int) - (q : Int)) != 0) = false := by simp [hdd]
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rw [hdq] at htie ⊢
      have htie' : digN dig k (i + 1) * d.val = r.val * 10 ^ k → 2 ≤ d.wds ∧ 1 ≤ r.wds := by
        intro h
        obtain ⟨t1, t2⟩ := htie (by rw [h])
        exact ⟨t1, hw t1 t2⟩
      have goal' : ∀ z : Int, ((0 < z ↔ r.val * 10 ^ k < digN dig k (i + 1) * d.val) ∧
          (z = 0 ↔ digN dig k (i + 1) * d.val = r.val * 10 ^ k)) →
          (0 < z ↔ q * C + r.val * 10 ^ k < q * C + digN dig k (i + 1) * d.val) ∧
          (z = 0 ↔ q * C + digN dig k (i + 1) * d.val = q * C + r.val * 10 ^ k) := by
        rintro z ⟨h1, h2⟩; exact ⟨h1.trans (by omega), h2.trans (by omega)⟩
      apply goal'
      by_cases hz : (r.x0 == 0 && r.wds == 1) = true
      · -- the remainder is zero
        simp only [hz, ↓reduceIte]
        have hr0 : r.val = 0 := by
          apply isZero_val; unfold Bigint.isZero
          simp only [Bool.and_eq_true, beq_iff_eq] at hz
          simp [hz.1, hz.2]
        rw [hr0]
        by_cases hin : i + 1 < nd
        · simp only [hin, ↓reduceIte]
          have hne : digN dig k (i + 1) ≠ 0 := by
            intro h0
            have h1 := digN_last dig (k - 1) (i + 1)
            rw [show k - 1 + 1 = k by omega, h0, show i + 1 + (k - 1) = nd - 1 by omega] at h1
            have := hdig (nd - 1) (by omega); omega
          have := Nat.mul_pos (Nat.pos_of_ne_zero hne) hd0
          constructor <;> constructor <;> intro h <;> omega
        · simp only [hin, ↓reduceIte]
          have : k = 0 := by omega
          subst this
          simp [show digN dig 0 (i + 1) = 0 from rfl]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        by_cases hin : i + 1 < nd
        · simp only [hin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hkk : nd - (i + 1) = k := by omega
          have := ih (i + 1) r hin (by omega) q3 q4 hrl (by rw [hkk]; exact htie')
          rw [hkk] at this; exact this
        · simp only [hin, decide_false, Bool.not_false, ↓reduceIte]
          have : k = 0 := by omega
          subst this
          rw [show digN dig 0 (i + 1) = 0 from rfl] at htie' ⊢
          have hr : r.val ≠ 0 := by
            intro h0
            obtain ⟨-, t2⟩ := htie' (by rw [h0]; simp)
            apply hz
            have := Dt.isZero_of_val0 q3 q4 h0
            unfold Bigint.isZero at this
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
            exact ⟨this.1, by omega⟩
          simp; omega
    · have c1 : (((dig i : Int) - (q : Int)) != 0) = true := by simp [hdd]
      simp only [c1, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne (show dig i ≠ q by omega) with h | h
      · have := Nat.mul_le_mul_right C (show dig i + 1 ≤ q from h)
        rw [Nat.add_mul] at this
        constructor <;> constructor <;> intro h <;> omega
      · have := Nat.mul_le_mul_right C (show q + 1 ≤ dig i from h)
        rw [Nat.add_mul] at this
        constructor <;> constructor <;> intro h <;> omega

/-! ## A tie has a two-limb divisor -/

theorem prime_pow_split {p a b : Nat} (hp : ∀ x y : Nat, p ∣ x * y → p ∣ x ∨ p ∣ y) (hp0 : 0 < p) (ha : ¬ p ∣ a) :
    ∀ n : Nat, p ^ n ∣ a * b → p ^ n ∣ b := by
  intro n
  induction n generalizing b with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 : p ∣ a * b := Nat.dvd_trans ⟨p ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩ h
    obtain ⟨c, rfl⟩ := (hp _ _ h1).resolve_left ha
    have h2 : p ^ n ∣ a * c := by
      obtain ⟨m, hm⟩ := h
      refine ⟨m, Nat.eq_of_mul_eq_mul_left hp0 ?_⟩
      rw [Nat.pow_succ] at hm; grind
    obtain ⟨m, rfl⟩ := ih h2
    exact ⟨m, by rw [Nat.pow_succ]; grind⟩

/-- If a number of `nd ≥ 41` digits, the last nonzero, over `10 ** nd` equals `b / d`, then `d`
does not fit in one limb. -/
theorem tie_wds {N b d nd : Nat} (hnd : 41 ≤ nd) (hN : N % 10 ≠ 0) (hd : 0 < d) (h : N * d = b * 10 ^ nd) :
    2 ^ 41 ≤ d := by
  have h2 : (2 : Nat) ^ nd ∣ N * d := ⟨b * 5 ^ nd, by rw [h, show 10 = 2 * 5 from rfl, Nat.mul_pow]; grind⟩
  have h5 : (5 : Nat) ^ nd ∣ N * d := ⟨b * 2 ^ nd, by rw [h, show 10 = 2 * 5 from rfl, Nat.mul_pow]; grind⟩
  have p2 : ∀ x y : Nat, 2 ∣ x * y → 2 ∣ x ∨ 2 ∣ y := by
    intro x y h
    have h : x * y % 2 = 0 := by omega
    have hx := Nat.mod_two_eq_zero_or_one x; have hy := Nat.mod_two_eq_zero_or_one y
    rw [Nat.mul_mod] at h
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at h <;> omega
  have p5 : ∀ x y : Nat, 5 ∣ x * y → 5 ∣ x ∨ 5 ∣ y := by
    intro x y h
    have h : x * y % 5 = 0 := by omega
    have key : ∀ a b : Fin 5, a.val * b.val % 5 = 0 → a.val = 0 ∨ b.val = 0 := by decide
    have := key ⟨x % 5, Nat.mod_lt _ (by decide)⟩ ⟨y % 5, Nat.mod_lt _ (by decide)⟩
    rw [Nat.mul_mod] at h; have := this h; simp only at this; omega
  by_cases h' : 2 ∣ N
  · have h'5 : ¬ 5 ∣ N := by omega
    have := Nat.le_of_dvd hd (prime_pow_split p5 (by decide) h'5 nd h5)
    have a1 : (2 : Nat) ^ 41 ≤ 5 ^ 41 := by decide
    have a2 : (5 : Nat) ^ 41 ≤ 5 ^ nd := Nat.pow_le_pow_right (by decide) hnd
    omega
  · have := Nat.le_of_dvd hd (prime_pow_split p2 (by decide) h' nd h2)
    have a2 : (2 : Nat) ^ 41 ≤ 2 ^ nd := Nat.pow_le_pow_right (by decide) hnd
    omega

/-! ## `bigcomp` -/

/-- `b = lshift(b, 1); b->x[0] |= 1`. -/
theorem or_one_ok {b : Bigint} (hb : Normal b) :
    let b1 := lshift b 1
    let b2 : Bigint := { b1 with x := match b1.x with | [] => [1] | d :: ds => (d ||| 1) :: ds }
    b2.val = 2 * b.val + 1 ∧ Normal b2 := by
  intro b1 b2
  have hv : b1.val = b.val * 2 := by have := lshiftValue_proven b 1 hb.limbs; simpa using this
  have hn : Normal b1 := lshift_normal hb 1
  cases hx : b1.x with
  | nil => exact absurd hx hn.ne
  | cons d ds =>
    have hb2 : b2.x = (d ||| 1) :: ds := by simp only [b2, hx]
    have hbv : b1.val = d + 2 ^ 32 * limbsVal ds := by unfold Bigint.val; rw [hx]; rfl
    have hd2 : d % 2 = 0 := by omega
    have hor : d ||| 1 = d + 1 := by
      have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) (d / 2)
      rw [show 2 ^ 1 * (d / 2) = d by omega] at this
      exact this.symm
    rw [hor] at hb2
    have hdl := hn.limbs d (by rw [hx]; simp)
    refine ⟨?_, ?_, by rw [hb2]; simp, ?_⟩
    · unfold Bigint.val at hv hbv ⊢; rw [hb2, limbsVal_cons]; omega
    · intro y hy; rw [hb2] at hy
      rcases List.mem_cons.1 hy with h | h
      · omega
      · exact hn.limbs y (by rw [hx]; simp [h])
    · cases ds with
      | nil => left; simp [Bigint.wds, hb2]
      | cons e es =>
        right
        have := hn.top
        unfold Bigint.wds Bigint.top at this
        rw [hx] at this
        unfold Bigint.top; rw [hb2]
        simpa using this

theorem ten_nat (n : Nat) : (10 : Rat) ^ (n : Int) = ((10 ^ n : Nat) : Rat) := Dk.z10_nat n

theorem ten_add (a b : Int) : (10 : Rat) ^ (a + b) = (10 : Rat) ^ a * (10 : Rat) ^ b :=
  Rat.zpow_add (by decide +kernel) a b

theorem five_add (a b : Int) : (5 : Rat) ^ (a + b) = (5 : Rat) ^ a * (5 : Rat) ^ b :=
  Rat.zpow_add (by decide +kernel) a b

/-- `bigcomp(rv, s0, bc)` returns the correctly rounded value of all the digits, when that is
`rv` or the double after it. -/
theorem bigcomp_ok {S : Nat} {rv x : F64} {dig : Nat → Nat} {e : Int} {nd nd0 : Nat} {v : Rat}
    (h : Sc S rv x) (hb : XB S x) (hnd : 41 ≤ nd) (hp5a : -1000 ≤ (nd : Int) + e) (hp5b : (nd : Int) + e ≤ 1000)
    (hdig : ∀ i, i < nd → dig i < 10) (hlast : dig (nd - 1) ≠ 0)
    (hv : v = (digN dig nd 0 : Rat) * (10 : Rat) ^ e) (h1 : x.toRat < v) (h2 : v ≤ x.toRat + 5 / 2 * DS.hiH x) :
    Res S (bigcomp rv dig { e0 := e, nd := nd, nd0 := nd0, scale := S }) (ofRat v) := by
  obtain ⟨s1, s2, s3⟩ := sd2b_sc h
  unfold bigcomp
  simp only []
  rw [s2, x0_parity, s1]
  obtain ⟨o1, o2⟩ := or_one_ok s3
  rw [s1] at o1
  generalize hB2 : ({ lshift (sd2b rv S).1 1 with
    x := match (lshift (sd2b rv S).1 1).x with | [] => [1] | d :: ds => (d ||| 1) :: ds } : Bigint) = b2 at *
  generalize hp5 : (nd : Int) + e = p5 at *
  -- the numerator and the denominator before the shifts
  have hd1 : (if 0 < p5 then (pow5mult (i2b 1) p5.toNat, b2)
      else if p5 < 0 then (i2b 1, pow5mult b2 (-p5).toNat) else (i2b 1, b2)) =
      ((if 0 < p5.toNat then pow5mult (i2b 1) p5.toNat else i2b 1),
        (if 0 < (-p5).toNat then pow5mult b2 (-p5).toNat else b2)) := by
    by_cases a1 : 0 < p5
    · have a2 : 0 < p5.toNat := by omega
      have a3 : ¬ 0 < (-p5).toNat := by omega
      simp only [a1, a2, a3, ↓reduceIte]
    · have a2 : ¬ 0 < p5.toNat := by omega
      by_cases a3 : p5 < 0
      · have a4 : 0 < (-p5).toNat := by omega
        simp only [a1, a2, a3, a4, ↓reduceIte]
      · have a4 : ¬ 0 < (-p5).toNat := by omega
        simp only [a1, a2, a3, a4, ↓reduceIte]
  rw [hd1]; simp only []
  generalize hp2 : x.lsbExp - 1 - p5 = p2 at *
  obtain ⟨bb2, dd2, hq, g1, g2, g3⟩ : ∃ bb2 dd2 : Int, (if 0 < p2 then (p2, (0 : Int)) else ((0 : Int), -p2)) = (bb2, dd2) ∧
      0 ≤ bb2 ∧ 0 ≤ dd2 ∧ bb2 - dd2 = p2 := by
    by_cases a : 0 < p2
    · exact ⟨p2, 0, by simp [a], by omega, by omega, by omega⟩
    · exact ⟨0, -p2, by simp [a], by omega, by omega, by omega⟩
  rw [hq]; simp only []
  obtain ⟨n1, n2, n3, n4⟩ := S_norm p5.toNat (by omega) dd2 g2
  have hD := (dshiftSpec_proven (if 0 < p5.toNat then pow5mult (i2b 1) p5.toNat else i2b 1) dd2).1
  generalize dshift (if 0 < p5.toNat then pow5mult (i2b 1) p5.toNat else i2b 1) dd2 = D at *
  generalize (if 0 < dd2 + (D : Int) then lshift (if 0 < p5.toNat then pow5mult (i2b 1) p5.toNat else i2b 1)
    (dd2 + (D : Int)).toNat else if 0 < p5.toNat then pow5mult (i2b 1) p5.toNat else i2b 1) = d at *
  obtain ⟨v1, v2⟩ := p5_cond o2 (k := (-p5).toNat) (by omega)
  obtain ⟨v3, v4⟩ := sh_cond v2 (k := bb2 + D) (by omega)
  rw [v1, o1] at v3
  generalize (if 0 < bb2 + (D : Int) then lshift (if 0 < (-p5).toNat then pow5mult b2 (-p5).toNat else b2)
    (bb2 + (D : Int)).toNat else if 0 < (-p5).toNat then pow5mult b2 (-p5).toNat else b2) = b at *
  -- `b / d` is the midpoint over `10 ** p5`
  have hd0 : 0 < d.val := by rw [n4]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  have hdr : (0 : Rat) < (d.val : Rat) := by exact_mod_cast hd0
  have hmid : x.toRat + DS.hiH x = ((2 * x.mant + 1 : Nat) : Rat) * pw (x.lsbExp - 1) := by
    rw [DS.toRat_pos_eq h.xf h.xs, ← DS.hiH_eq x, Rat.natCast_add, Rat.natCast_mul]
    unfold DS.hiH
    have : ((2 : Nat) : Rat) = 2 := rfl
    have : ((1 : Nat) : Rat) = 1 := rfl
    grind
  have hfr : (b.val : Rat) * (10 : Rat) ^ p5 = (x.toRat + DS.hiH x) * (d.val : Rat) := by
    have t1 : ((5 ^ p5.toNat : Nat) : Rat) = ((5 ^ (-p5).toNat : Nat) : Rat) * (5 : Rat) ^ p5 := by
      rw [← five_z, ← five_z, ← five_add]; congr 1; omega
    have t2 : pw ((bb2 + (D : Int)).toNat : Int) * pw p5 = pw (x.lsbExp - 1) * pw ((dd2 + (D : Int)).toNat : Int) := by
      rw [← pw_add, ← pw_add]; congr 1; omega
    rw [v3, n4, hmid, ten_split]
    simp only [Rat.natCast_mul]
    rw [t1, ← pw_natCast, ← pw_natCast]
    calc _ = ((2 * x.mant + 1 : Nat) : Rat) * ((5 ^ (-p5).toNat : Nat) : Rat) * (5 : Rat) ^ p5 *
          (pw ((bb2 + (D : Int)).toNat : Int) * pw p5) := by grind
      _ = _ := by rw [t2]; grind
  have h10 : (0 : Rat) < (10 : Rat) ^ p5 := Rat.zpow_pos (by decide +kernel)
  have hvr : v * ((10 ^ nd : Nat) : Rat) = (digN dig nd 0 : Rat) * (10 : Rat) ^ p5 := by
    rw [hv, ← ten_nat, Rat.mul_assoc, ← ten_add]; congr 2; omega
  have hNlt : digN dig nd 0 < 10 ^ nd := digN_lt nd 0 (fun j _ hj => hdig j (by omega))
  have hpn : (0 : Rat) < ((10 ^ nd : Nat) : Rat) := natCast_pos' (Nat.pow_pos (by decide))
  -- comparing `v` with the midpoint
  have key : (digN dig nd 0 : Rat) * (d.val : Rat) * (10 : Rat) ^ p5 = v * ((10 ^ nd : Nat) : Rat) * (d.val : Rat) := by
    rw [hvr]; grind
  have key2 : (b.val : Rat) * ((10 ^ nd : Nat) : Rat) * (10 : Rat) ^ p5 =
      (x.toRat + DS.hiH x) * ((10 ^ nd : Nat) : Rat) * (d.val : Rat) := by
    calc _ = (b.val : Rat) * (10 : Rat) ^ p5 * ((10 ^ nd : Nat) : Rat) := by grind
      _ = _ := by rw [hfr]; grind
  have hM : (0 : Rat) < ((10 ^ nd : Nat) : Rat) * (d.val : Rat) := Rat.mul_pos hpn hdr
  have cLt : b.val * 10 ^ nd < digN dig nd 0 * d.val ↔ x.toRat + DS.hiH x < v := by
    rw [← Rat.natCast_lt_natCast, Rat.natCast_mul, Rat.natCast_mul]
    constructor
    · intro h
      have := Rat.mul_lt_mul_of_pos_right h h10
      rw [key, key2, Rat.mul_assoc, Rat.mul_assoc v] at this
      exact Rat.lt_of_mul_lt_mul_right this (Rat.le_of_lt hM)
    · intro h
      have := Rat.mul_lt_mul_of_pos_right h hM
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, ← key, ← key2] at this
      exact Rat.lt_of_mul_lt_mul_right this (Rat.le_of_lt h10)
  have cEq : digN dig nd 0 * d.val = b.val * 10 ^ nd ↔ v = x.toRat + DS.hiH x := by
    rw [← Rat.natCast_inj, Rat.natCast_mul, Rat.natCast_mul]
    constructor
    · intro h
      have : v * (((10 ^ nd : Nat) : Rat) * (d.val : Rat)) = (x.toRat + DS.hiH x) * (((10 ^ nd : Nat) : Rat) * (d.val : Rat)) := by
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, ← key, ← key2, h]
      exact mul_right_cancel' (Rat.ne_of_gt hM) this
    · intro h
      apply mul_right_cancel' (Rat.ne_of_gt h10)
      rw [key, key2, h]
  -- `dd` is the sign of `v` minus the midpoint
  have hdd : ∀ dd : Int, dd = (if 0 ≤ cmp b d then -1 else bigcompLoop dig nd d (nd + 2) 0 b) →
      (0 < dd ↔ x.toRat + DS.hiH x < v) ∧ (dd = 0 ↔ v = x.toRat + DS.hiH x) := by
    intro dd hdd
    obtain ⟨m1, m2⟩ := cmp_sign v4.limbs (v4.top.imp (fun h => by omega) id) n1 (by omega)
    rw [← cLt, ← cEq]
    by_cases hc : 0 ≤ cmp b d
    · rw [hdd]; simp only [hc, ↓reduceIte]
      have a1 := Nat.mul_le_mul_right (10 ^ nd) (m1 hc)
      have a2 := Nat.mul_lt_mul_of_pos_right hNlt hd0
      rw [Nat.mul_comm (10 ^ nd)] at a2
      constructor <;> constructor <;> intro h <;> omega
    · rw [hdd]; simp only [hc, ↓reduceIte]
      have := bigcompLoop_ok n1 n2 n3 hdig hlast (nd + 2) 0 b (by omega) (by omega) v4.limbs
        (v4.top.imp (fun h => by omega) id) (m2 (by omega)) (by
          rw [Nat.sub_zero]
          intro ht
          have hw : 1 ≤ b.wds := List.length_pos_iff.2 v4.ne
          have hN : digN dig nd 0 % 10 ≠ 0 := by
            have := digN_last dig (nd - 1) 0
            rw [show nd - 1 + 1 = nd by omega, Nat.zero_add] at this
            have := hdig (nd - 1) (by omega); omega
          have h41 := tie_wds hnd hN hd0 ht
          refine ⟨?_, hw⟩
          have hlt := limbsVal_lt d.x n1.limbs
          apply Nat.not_lt.1
          intro hlt2
          have : d.x.length ≤ 1 := by unfold Bigint.wds at hlt2; omega
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 32 * d.x.length ≤ 32 by omega)
          unfold Bigint.val at h41; omega)
      rw [Nat.sub_zero] at this
      exact this
  generalize hddv : (if 0 ≤ cmp b d then (-1 : Int) else bigcompLoop dig nd d (nd + 2) 0 b) = dd at *
  obtain ⟨e1, e2⟩ := hdd dd rfl
  unfold bigcompRound
  have hx0 := toRat_nonneg h.xf h.xs
  by_cases hup : 0 < dd ∨ (dd = 0 ∧ x.mant % 2 = 1)
  · have c : (decide (0 < dd) || (dd == 0 && x.mant % 2 == 1)) = true := by
      rcases hup with h | h
      · simp [h]
      · simp [h.1, h.2]
    simp only [c, ↓reduceIte]
    rw [round_succ h.xf h.xs (v := v) (hup.imp e1.1 (fun h => ⟨e2.1 h.1, h.2⟩)) h2]
    exact add_sulp h hb
  · have c : (decide (0 < dd) || (dd == 0 && x.mant % 2 == 1)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨fun h => hup (Or.inl h), ?_⟩
      by_cases h : dd = 0
      · right; intro hm; exact hup (Or.inr ⟨h, hm⟩)
      · exact Or.inl h
    simp only [c, Bool.false_eq_true, ↓reduceIte]
    rw [round_hi h.xf h.xs (Rat.le_of_lt h1) ?_]
    · exact Or.inl h
    · by_cases h0 : dd = 0
      · right; refine ⟨e2.1 h0, ?_⟩
        have : ¬ x.mant % 2 = 1 := fun hm => hup (Or.inr ⟨h0, hm⟩)
        omega
      · left
        have a1 : ¬ x.toRat + DS.hiH x < v := fun h => hup (Or.inl (e1.2 h))
        have a2 : v ≠ x.toRat + DS.hiH x := fun h => h0 (e2.2 h)
        have := Rat.le_iff_lt_or_eq.1 (Rat.not_lt.1 a1)
        rcases this with h | h
        · exact h
        · exact absurd h a2

end DStr
end PyLean.Binary64
