import PyLean.Binary64.StrtodInit
import PyLean.Binary64.StrtodProps
import PyLean.Binary64.OpenProps

/-!
`_Py_dg_strtod` is correctly rounded: the digits, the fast path, the initial approximation, the
correction loop and `bigcomp` put together.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt Bigint

/-! ## The digits -/

/-- What the parser guarantees about the significant digits. -/
structure ParseOK (s : List Nat) (p : Parsed) : Prop where
  dig : ∀ i, i < p.nd → isDigit (sigChar s p.s0 p.nd0 i) = true
  first : 0 < p.nd → sigChar s p.s0 p.nd0 0 ≠ 48

theorem foldl_digN (dig : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun acc i => 10 * acc + dig i) 0 = digN dig n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, digN_add]
    simp only [List.foldl_cons, List.foldl_nil, digN_succ, Nat.zero_add]
    simp [show digN dig 0 (n + 1) = 0 from rfl]; omega

theorem digN_one (dig : Nat → Nat) (i : Nat) : digN dig 1 i = dig i := by
  rw [digN_succ]; simp [show digN dig 0 (i + 1) = 0 from rfl]

theorem digN_congr {f g : Nat → Nat} : ∀ (n i : Nat), (∀ j, i ≤ j → j < i + n → f j = g j) → digN f n i = digN g n i := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i h
    rw [digN_succ, digN_succ, h i (by omega) (by omega), ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]

theorem digN_zeros {f : Nat → Nat} : ∀ (n i : Nat), (∀ j, i ≤ j → j < i + n → f j = 0) → digN f n i = 0 := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i h
    rw [digN_succ, h i (by omega) (by omega), ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]
    simp

theorem firstDigits_eq (dig : Nat → Nat) (nd : Nat) :
    firstDigits dig nd = (digN dig (min (min nd 16) 9) 0, digN dig (min nd 16 - 9) 9) := by
  unfold firstDigits
  simp only []
  generalize min nd 16 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h : n < 9
    · simp only [h, ↓reduceIte]
      rw [show min (n + 1) 9 = n + 1 by omega, show min n 9 = n by omega, show n + 1 - 9 = 0 by omega,
        show n - 9 = 0 by omega, digN_add dig n 1 0, digN_succ, show digN dig 0 (0 + n + 1) = 0 from rfl]
      simp; omega
    · simp only [h, ↓reduceIte]
      rw [show min (n + 1) 9 = 9 by omega, show min n 9 = 9 by omega, show n + 1 - 9 = (n - 9) + 1 by omega,
        digN_add dig (n - 9) 1 9, digN_one, show 9 + (n - 9) = n by omega]
      simp; omega

theorem digN_ge {dig : Nat → Nat} {n : Nat} (h0 : dig 0 ≠ 0) : 10 ^ n ≤ digN dig (n + 1) 0 := by
  rw [digN_succ]
  have := Nat.mul_le_mul_right (10 ^ n) (show 1 ≤ dig 0 by omega)
  omega

/-- The double the first digits are gathered into is their exact value, rounded once if there are
16 (dtoa.c:1587-1591). -/
theorem gather_ok {dig : Nat → Nat} {k : Nat} (hk : k ≤ 16) (hdig : ∀ i, i < k → dig i < 10)
    (h1 : 1 ≤ k) (h0 : dig 0 ≠ 0) :
    (if 9 < k then F64.add (F64.mul (tens (k - 9)) (F64.ofInt (digN dig (min k 9) 0 : Nat)))
        (F64.ofInt (digN dig (k - 9) 9 : Nat)) else F64.ofInt (digN dig (min k 9) 0 : Nat)) =
      F64.ofInt (digN dig k 0 : Nat) := by
  by_cases h9 : 9 < k
  · simp only [h9, ↓reduceIte]
    rw [show min k 9 = 9 by omega]
    have hy : digN dig 9 0 < 10 ^ 9 := digN_lt 9 0 (fun j _ h => hdig j (by omega))
    have hz : digN dig (k - 9) 9 < 10 ^ (k - 9) := digN_lt _ 9 (fun j _ h => hdig j (by omega))
    have hsum := digN_add dig 9 (k - 9) 0
    rw [show 9 + (k - 9) = k by omega, Nat.zero_add] at hsum
    have hge := digN_ge (n := 8) h0
    have hp7 : 10 ^ (k - 9) ≤ 10 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    generalize digN dig 9 0 = y at *
    generalize digN dig (k - 9) 9 = z at *
    have hyv := ofInt_hasVal (n := (y : Int)) (by omega)
    have hzv := ofInt_hasVal (n := (z : Int)) (by omega)
    rw [Rat.intCast_natCast] at hyv hzv
    obtain ⟨t1, t2⟩ := tens_exact (k - 9) (by omega)
    have h5 : 5 ^ (k - 9) ≤ 5 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hN : 5 ^ (k - 9) * y < 2 ^ 53 := by
      have := Nat.mul_le_mul h5 (Nat.le_of_lt hy)
      omega
    have hprod := mul_hasVal (N := 5 ^ (k - 9) * y) (e := ((k - 9 : Nat) : Int)) ⟨t1, t2⟩ hyv hN (by omega) (by omega) (by
      rw [pw_natCast, ← Rat.natCast_mul, ← Rat.natCast_mul]; congr 1
      rw [show 10 = 5 * 2 from rfl, Nat.mul_pow]; grind)
    rw [add_of_finite hprod.1 hzv.1, hprod.2, hzv.2, ← Rat.natCast_mul, ← Rat.natCast_add, Nat.mul_comm, ← hsum]
    have hpos : digN dig k 0 ≠ 0 := by
      rw [hsum]
      have := Nat.mul_le_mul (show 1 ≤ y by omega) (Nat.one_le_pow (k - 9) 10 (by decide))
      omega
    have : ((digN dig k 0 : Nat) : Rat) ≠ 0 := by exact_mod_cast hpos
    rw [ite_eq_right this]
    unfold F64.ofInt; rw [Rat.intCast_natCast]
  · simp only [h9, ↓reduceIte]
    rw [show min k 9 = k by omega]

/-! ## The fast path in full -/

theorem ofRat_ten_split {a b : F64} {p q : Rat} (ha : HasVal a p) (hb : HasVal b q) (h : 0 < p * q) :
    F64.mul a b = ofRat (p * q) := by
  rw [mul_of_finite ha.1 hb.1, ha.2, hb.2, ite_eq_right (Rat.ne_of_gt h)]

theorem fast_ok {N nd : Nat} {e : Int} {r : F64} (h0 : 0 < N) (hN : N < 10 ^ nd)
    (h : strtodFast (F64.ofInt (N : Int)) nd e = some r) :
    r = ofRat ((N : Rat) * (10 : Rat) ^ e) ∧ (N : Rat) * (10 : Rat) ^ e < overflowLimit := by
  unfold strtodFast at h
  by_cases h15 : nd ≤ 15
  case neg => simp only [h15, ↓reduceIte] at h; cases h
  simp only [h15, ↓reduceIte] at h
  have hN15 : N < 10 ^ 15 := Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) h15)
  have hNv := ofInt_hasVal (n := (N : Int)) (by omega)
  rw [Rat.intCast_natCast] at hNv
  have hNr : (0 : Rat) < (N : Rat) := natCast_pos' h0
  have tv : ∀ i, i < 23 → HasVal (tens i) ((10 : Rat) ^ (i : Int)) := by
    intro i hi; obtain ⟨t1, t2⟩ := tens_exact i hi; exact ⟨t1, by rw [t2, ten_nat]⟩
  have hlim : e ≤ 40 → (N : Rat) * (10 : Rat) ^ e < overflowLimit := by
    intro he
    have a1 := Dk.ten_le he
    have a2 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hNr)
    have a3 : (N : Rat) ≤ ((10 ^ 15 : Nat) : Rat) := by exact_mod_cast (Nat.le_of_lt hN15)
    have a4 := Rat.mul_le_mul_of_nonneg_right a3 (Rat.le_of_lt (ten_pos 40))
    have a5 : ((10 ^ 15 : Nat) : Rat) * (10 : Rat) ^ (40 : Int) < overflowLimit := by decide +kernel
    exact DS.lt_le' (Rat.le_trans a2 a4) a5
  by_cases c0 : e = 0
  · subst c0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    refine ⟨?_, hlim (by omega)⟩
    rw [← h, ten_zero, Rat.mul_one]; unfold F64.ofInt; rw [Rat.intCast_natCast]
  have c0' : (e == 0) = false := by simpa using c0
  simp only [c0', Bool.false_eq_true, ↓reduceIte] at h
  by_cases c1 : 0 < e
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, e = n := ⟨e.toNat, by omega⟩
    simp only [c1, ↓reduceIte, Int.toNat_natCast] at h
    by_cases c2 : (n : Int) ≤ 22
    · simp only [c2, ↓reduceIte, Option.some.injEq] at h
      refine ⟨?_, hlim (by omega)⟩
      rw [← h]; exact ofRat_ten_split hNv (tv n (by omega)) (Rat.mul_pos hNr (ten_pos _))
    · simp only [c2, ↓reduceIte] at h
      by_cases c3 : (n : Int) ≤ 22 + ((15 - nd : Nat) : Int)
      · simp only [c3, ↓reduceIte, Option.some.injEq] at h
        refine ⟨?_, hlim (by omega)⟩
        have hp : N * 10 ^ (15 - nd) < 10 ^ 15 := by
          have := Nat.mul_lt_mul_of_pos_right hN (Nat.pow_pos (n := 15 - nd) (show 0 < 10 by decide))
          rwa [← Nat.pow_add, show nd + (15 - nd) = 15 by omega] at this
        have h1 := mul_hasVal (N := N * 10 ^ (15 - nd)) (e := 0) hNv (tv (15 - nd) (by omega)) (by omega) (by omega)
          (by omega) (by rw [pw_zero, Rat.mul_one, ten_nat, Rat.natCast_mul])
        have he : (N : Rat) * (10 : Rat) ^ ((15 - nd : Nat) : Int) *
            (10 : Rat) ^ ((((n : Int) - ((15 - nd : Nat) : Int)).toNat : Nat) : Int) = (N : Rat) * (10 : Rat) ^ (n : Int) := by
          rw [Rat.mul_assoc, ← ten_add]; congr 2; omega
        rw [← h, ofRat_ten_split h1 (tv ((n : Int) - ((15 - nd : Nat) : Int)).toNat (by omega))
          (by rw [he]; exact Rat.mul_pos hNr (ten_pos _)), he]
      · simp only [c3, ↓reduceIte] at h; cases h
  · simp only [c1, ↓reduceIte] at h
    by_cases c2 : -22 ≤ e
    · simp only [c2, ↓reduceIte, Option.some.injEq] at h
      refine ⟨?_, hlim (by omega)⟩
      have t := tv (-e).toNat (by omega)
      have hinv : (N : Rat) / (10 : Rat) ^ (((-e).toNat : Nat) : Int) = (N : Rat) * (10 : Rat) ^ e := by
        rw [Rat.div_def, ← Rat.zpow_neg]; congr 2; omega
      rw [← h, div_of_finite hNv.1 t.1 (not_zero_of_pos (by rw [t.2]; exact ten_pos _)), hNv.2, t.2, hinv,
        ite_eq_right (Rat.ne_of_gt (Rat.mul_pos hNr (ten_pos _)))]
    · simp only [c2, ↓reduceIte] at h; cases h

/-! ## `s2b` -/

theorem multadd_digit {b : Bigint} (hb : Normal b) {a : Nat} (ha : a < 10) : Normal (multadd b 10 a) := by
  refine ⟨multaddLoop_limbs (by decide) _ _ hb.limbs (by omega), ?_, ?_⟩
  · simp only [multadd]
    cases hx : b.x with
    | nil => exact absurd hx hb.ne
    | cons d ds => exact multaddLoop_ne _ _ _
  · simp only [multadd, Bigint.wds, Bigint.top]
    have ht := hb.top
    match hx : b.x, ht with
    | [], _ => exact absurd hx hb.ne
    | [d], _ =>
      simp only [multaddLoop]
      by_cases hq : (d * 10 + a) / 2 ^ 32 = 0
      · left
        have hq' : ((d * 10 + a) / 2 ^ 32 != 0) = false := by simpa using hq
        simp only [hq', Bool.false_eq_true, ↓reduceIte]; rfl
      · right
        have hq' : ((d * 10 + a) / 2 ^ 32 != 0) = true := by simpa using hq
        simp only [hq', ↓reduceIte]; simpa using hq
    | d :: e :: es, ht =>
      right
      have : (d :: e :: es).getLastD 0 ≠ 0 := by
        rcases ht with h | h
        · simp [Bigint.wds, hx] at h
        · simpa [Bigint.top, hx] using h
      exact multaddLoop_last (by decide) _ _ (by simp) this

theorem s2bLoop_normal {dig : Nat → Nat} : ∀ (n i : Nat) (b : Bigint), Normal b →
    (∀ j, i ≤ j → j < i + n → dig j < 10) → Normal (s2bLoop dig n i b) := by
  intro n
  induction n with
  | zero => intro i b hb _; exact hb
  | succ n ih =>
    intro i b hb h
    exact ih (i + 1) _ (multadd_digit hb (h i (by omega) (by omega))) (fun j h1 h2 => h j (by omega) (by omega))

theorem s2b_ok {dig : Nat → Nat} {nd : Nat} (hdig : ∀ i, i < nd → dig i < 10) :
    (s2b dig nd (digN dig (min nd 9) 0)).val = digN dig nd 0 ∧ Normal (s2b dig nd (digN dig (min nd 9) 0)) := by
  have hy : digN dig (min nd 9) 0 < 10 ^ 9 :=
    Nat.lt_of_lt_of_le (digN_lt _ 0 (fun j _ h => hdig j (by omega))) (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · rw [s2bValue_proven.1 dig nd _ (by omega)]
    split
    · rw [show min nd 9 = nd by omega]
    · rw [decAppend_eq, show min nd 9 = 9 by omega]
      have := digN_add dig 9 (nd - 9) 0
      rw [show 9 + (nd - 9) = nd by omega, Nat.zero_add] at this
      exact this.symm
  · unfold s2b
    simp only []
    have hn : Normal { x := [digN dig (min nd 9) 0] } := ⟨by intro d hd; simp at hd; omega, by simp, Or.inl rfl⟩
    split
    · exact hn
    · exact s2bLoop_normal _ _ _ hn (fun j h1 h2 => hdig j (by omega))

/-! ## Stripping and truncating -/

theorem strip_ok (s : List Nat) (s0 : Nat) (nd0 : Int) : ∀ n, stripZeros s s0 nd0 n ≤ n ∧
    (stripZeros s s0 nd0 n ≠ 0 → sigChar s s0 nd0 (stripZeros s s0 nd0 n - 1) ≠ 48) ∧
    (∀ i, stripZeros s s0 nd0 n ≤ i → i < n → sigChar s s0 nd0 i = 48) := by
  intro n
  induction n with
  | zero => exact ⟨Nat.le_refl _, fun h => absurd rfl h, fun i _ h => by omega⟩
  | succ n ih =>
    unfold stripZeros
    by_cases h : sigChar s s0 nd0 n = 48
    · have h' : (sigChar s s0 nd0 n != 48) = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ih.2.1, fun i h1 h2 => ?_⟩
      by_cases hi : i = n
      · rw [hi]; exact h
      · exact ih.2.2 i h1 (by omega)
    · have h' : (sigChar s s0 nd0 n != 48) = true := by simpa using h
      simp only [h', ↓reduceIte]
      exact ⟨Nat.le_refl _, fun _ => h, fun i h1 h2 => by omega⟩

/-- Clipping `nd0` to `nd` changes no digit below `nd`. -/
theorem sig_clip {s : List Nat} {s0 : Nat} {nd0 : Int} {m i : Nat} (hi : i < m) :
    sigChar s s0 (if (m : Int) < nd0 then (m : Int) else nd0) i = sigChar s s0 nd0 i := by
  unfold sigChar
  split
  · have h1 : (i : Int) < m := by omega
    have h2 : (i : Int) < nd0 := by omega
    simp only [h1, h2, ↓reduceIte]
  · rfl

/-- Cutting digits off lowers the value by less than one unit of the last digit kept. -/
theorem trunc_val {dig : Nat → Nat} {a b : Nat} (hab : a ≤ b) (hdig : ∀ i, i < b → dig i < 10) (E : Int) :
    (digN dig a 0 : Rat) * (10 : Rat) ^ (E - a) ≤ (digN dig b 0 : Rat) * (10 : Rat) ^ (E - b) ∧
    (digN dig b 0 : Rat) * (10 : Rat) ^ (E - b) ≤
      (digN dig a 0 : Rat) * (10 : Rat) ^ (E - a) + (10 : Rat) ^ (E - a) := by
  have h := digN_add dig a (b - a) 0
  rw [show a + (b - a) = b by omega, Nat.zero_add] at h
  have hlt : digN dig (b - a) a < 10 ^ (b - a) := digN_lt _ a (fun j _ hj => hdig j (by omega))
  have hp := ten_pos (E - b)
  have e1 : (10 : Rat) ^ (E - a) = ((10 ^ (b - a) : Nat) : Rat) * (10 : Rat) ^ (E - b) := by
    rw [← ten_nat, ← ten_add]; congr 1; omega
  have h1 : (digN dig (b - a) a : Rat) ≤ ((10 ^ (b - a) : Nat) : Rat) := by exact_mod_cast (Nat.le_of_lt hlt)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
  have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := digN dig (b - a) a)) (Rat.le_of_lt hp)
  rw [h, Rat.natCast_add, Rat.natCast_mul, e1]
  constructor <;> grind

/-- The value of the digits after the trailing zeros are gone. -/
theorem strip_val {f : Nat → Nat} {m n : Nat} (hmn : m ≤ n) (hz : ∀ i, m ≤ i → i < n → f i = 0) (E : Int) :
    (digN f n 0 : Rat) * (10 : Rat) ^ (E - n) = (digN f m 0 : Rat) * (10 : Rat) ^ (E - m) := by
  have h := digN_add f m (n - m) 0
  rw [show m + (n - m) = n by omega, Nat.zero_add, digN_zeros (n - m) m (fun j h1 h2 => hz j h1 (by omega)), Nat.add_zero] at h
  rw [h, Rat.natCast_mul, ← ten_nat, Rat.mul_assoc, ← ten_add]; congr 2; omega

/-! ## After the loop -/

theorem ofRat_tiny {v : Rat} (h0 : 0 ≤ v) (h : v < pw (-1075)) : ofRat v = zero false := by
  have f : (zero false).isFinite = true := by decide
  have e : (zero false).toRat = 0 := by decide +kernel
  have hh : DS.hiH (zero false) = pw (-1075) := by decide +kernel
  refine round_hi f (by decide) (by rw [e]; exact h0) (Or.inl ?_)
  rw [e, hh, Rat.zero_add]; exact h

/-- dtoa.c:1744-2075: the loop, `bigcomp` and the unscaling. -/
theorem finish_ok {ndT nd S nd0 : Nat} {e eT : Int} {bd0 : Bigint} {rv x : F64} {T v : Rat} {dig : Nat → Nat}
    (hbd : Normal bd0) (he1 : -1000 ≤ eT) (he2 : eT ≤ 1000) (hT : T = (bd0.val : Rat) * (10 : Rat) ^ eT)
    (hsc : Sc S rv x) (hst : St S 2048 x T) (htb : TB S T) (hTu : T < pw 1026) (hTs : S = 106 → T < pw (-700))
    (hv : Target ndT nd T v)
    (hbig : ndT < nd → 41 ≤ nd ∧ -1000 ≤ (nd : Int) + e ∧ (nd : Int) + e ≤ 1000 ∧ (∀ i, i < nd → dig i < 10) ∧
      dig (nd - 1) ≠ 0 ∧ v = (digN dig nd 0 : Rat) * (10 : Rat) ^ e) :
    (match strtodLoop bd0 eT ndT S 64 nd rv with
      | .cont .. => none
      | .exit .ovfl => some (F64.inf false, true)
      | .exit .undfl => some (d0, false)
      | .exit (.ret r) => some (r, false)
      | .brk rv3 bcnd =>
        some (if S != 0 then F64.mul (if ndT < bcnd then
          bigcomp rv3 dig { e0 := e, nd := bcnd, nd0 := nd0, scale := S } else rv3)
            (mkWords (Exp_1 - 2 * P * Exp_msk1) 0)
          else (if ndT < bcnd then bigcomp rv3 dig { e0 := e, nd := bcnd, nd0 := nd0, scale := S } else rv3), false)) =
      some (ofRat v, decide (overflowLimit < T)) := by
  have hTv : T ≤ v := by rcases hv with ⟨-, h⟩ | ⟨-, h, -⟩; rw [h]; exact Rat.le_refl; exact Rat.le_of_lt h
  have hgood := loop_ok hbd he1 he2 hT htb hTu hv hsc hst 59
  rw [show 59 + 5 = 64 from rfl] at hgood
  -- the unscaling
  have hun : ∀ rv', Res S rv' (ofRat v) →
      (if S != 0 then F64.mul rv' (mkWords (Exp_1 - 2 * P * Exp_msk1) 0) else rv') = ofRat v := by
    intro rv' h
    rcases h with h | ⟨h1, h2, h3⟩
    · rcases h.cases with rfl | rfl
      · exact h.eq0
      · exact unscale h
    · subst h1; rw [h2, h3]; rfl
  generalize strtodLoop bd0 eT ndT S 64 nd rv = st at *
  match st, hgood with
  | .cont _ _, h => exact h.elim
  | .exit .ovfl, h =>
    have h : overflowLimit < T := h
    simp only [h, decide_true]
    rw [ofRat_inf (Rat.le_trans (Rat.le_of_lt h) hTv)]
  | .exit .undfl, h =>
    obtain ⟨h1, h2⟩ := h
    have : ¬ overflowLimit < T := Rat.not_lt.2 h1
    simp only [this, decide_false]
    rw [h2]; rfl
  | .exit (.ret _), h => exact h.elim
  | .brk rv3 bcnd, h =>
    obtain ⟨h1, h2⟩ := h
    have hn : ¬ overflowLimit < T := Rat.not_lt.2 h1
    simp only [hn, decide_false]
    congr 2
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, hlt, y, hy, hy1, hy2⟩
    · simp only [Nat.lt_irrefl, ↓reduceIte]
      exact hun _ h2
    · simp only [hlt, ↓reduceIte]
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hbig hlt
      apply hun
      refine bigcomp_ok hy ?_ g1 g2 g3 g4 g5 g6 hy1 hy2
      -- `y` is in range since `v` is
      have hT17 : v ≤ T + T / 100000000000000000 := by
        rcases hv with h | h
        · omega
        · exact h.2.2
      have hT0 := htb.2.2
      refine near_XB (T := v) hy ⟨fun hS => Rat.le_trans (htb.1 hS) hTv, fun hS => ?_, by grind⟩ ?_
      · have h3 := hTs hS
        have : 2 * pw (-700) ≤ pw (-500) := by rw [← pw_succ]; exact pw_le (by omega)
        grind
      · have hh := DS.hiH_eq y
        have := pw_pos y.lsbExp
        unfold Near
        rw [abs_of_nonpos (by grind)]; grind

/-- The value as a rational power. -/
theorem parsedValue_eq (s : List Nat) (p : Parsed) :
    parsedValue s p = (digN (sigDig s p.s0 p.nd0) p.nd 0 : Rat) * (10 : Rat) ^ p.e := by
  unfold parsedValue
  simp only [foldl_digN]
  split
  · rw [Rat.natCast_mul, ← ten_nat]; congr 2; omega
  · rw [Rat.mkRat_eq_div, Rat.div_def, ← ten_nat, ← Rat.zpow_neg, Rat.intCast_natCast]; congr 2; omega

/-- `strtodAbs` once the digits are known to be digits. -/
theorem strtodAbs_ok {s : List Nat} {p : Parsed} (h : ParseOK s p) :
    strtodAbs s p = some (ofRat (parsedValue s p), decide (overflowLimit < headValue s p)) := by
  have hpv := parsedValue_eq s p
  by_cases hnd0 : p.nd = 0
  · have hv0 : parsedValue s p = 0 := by
      rw [hpv, hnd0, show digN (sigDig s p.s0 p.nd0) 0 0 = 0 from rfl]
      exact Rat.zero_mul _
    have hh : headValue s p = 0 := by
      unfold headValue
      rw [hnd0, show stripZeros s p.s0 p.nd0 0 = 0 from rfl]
      simp only [Nat.zero_le, ↓reduceIte]; exact hv0
    unfold strtodAbs
    have : (p.nd == 0) = true := by simpa using hnd0
    simp only [this, ↓reduceIte]
    rw [hv0, hh, ofRat_zero]
    have : ¬ overflowLimit < 0 := Rat.not_lt.2 (Rat.le_of_lt overflowLimit_pos)
    simp only [this, decide_false]; rfl
  obtain ⟨st1, st2, st3⟩ := strip_ok s p.s0 p.nd0 p.nd
  unfold strtodAbs headValue
  have hnd0' : (p.nd == 0) = false := by simpa using hnd0
  simp only [hnd0', Bool.false_eq_true, ↓reduceIte]
  generalize hnd : stripZeros s p.s0 p.nd0 p.nd = nd at *
  have hnd1 : 1 ≤ nd := by
    apply Nat.pos_of_ne_zero; intro h0
    exact h.first (by omega) (st3 0 (by omega) (by omega))
  generalize hE : p.e + (p.nd : Int) = E
  have hpe : p.e = E - p.nd := by omega
  have hee : p.e + ((p.nd : Int) - nd) = E - nd := by omega
  rw [hee]
  generalize hc0 : (if (nd : Int) < p.nd0 then (nd : Int) else p.nd0) = nd0
  have hagree : ∀ i, i < nd → sigDig s p.s0 nd0 i = sigDig s p.s0 p.nd0 i := by
    intro i hi; unfold sigDig; rw [← hc0, sig_clip hi]
  have hcagree : ∀ i, i < nd → sigChar s p.s0 nd0 i = sigChar s p.s0 p.nd0 i := by
    intro i hi; rw [← hc0, sig_clip hi]
  have hfd : ∀ i, i < p.nd → sigDig s p.s0 p.nd0 i < 10 ∧ (sigDig s p.s0 p.nd0 i = 0 → sigChar s p.s0 p.nd0 i = 48) := by
    intro i hi
    have := h.dig i hi
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    unfold sigDig; omega
  have hv : parsedValue s p = (digN (sigDig s p.s0 nd0) nd 0 : Rat) * (10 : Rat) ^ (E - nd) := by
    rw [hpv, hpe, strip_val st1 (fun i h1 h2 => by unfold sigDig; rw [st3 i h1 h2]) E,
      digN_congr nd 0 (fun j _ hj => (hagree j (by omega)).symm)]
  have hhead : (if nd ≤ STRTOD_DIGLIM then parsedValue s p
      else (((List.range 18).foldl (fun acc i => 10 * acc + sigDig s p.s0 p.nd0 i) 0 : Nat) : Rat) *
        (10 : Rat) ^ (E - 18)) =
      if nd ≤ 40 then (digN (sigDig s p.s0 nd0) nd 0 : Rat) * (10 : Rat) ^ (E - nd)
      else (digN (sigDig s p.s0 nd0) 18 0 : Rat) * (10 : Rat) ^ (E - 18) := by
    unfold STRTOD_DIGLIM
    split
    · exact hv
    · rw [foldl_digN, digN_congr 18 0 (fun j _ hj => (hagree j (by omega)).symm)]
  rw [hhead, hv]
  have hdig : ∀ i, i < nd → sigDig s p.s0 nd0 i < 10 := fun i hi => by rw [hagree i hi]; exact (hfd i (by omega)).1
  have hfirst : sigDig s p.s0 nd0 0 ≠ 0 := fun h0 => by
    rw [hagree 0 (by omega)] at h0; exact h.first (by omega) ((hfd 0 (by omega)).2 h0)
  have hlast : sigDig s p.s0 nd0 (nd - 1) ≠ 0 := fun h0 => by
    rw [hagree _ (by omega)] at h0; exact st2 (by omega) ((hfd _ (by omega)).2 h0)
  generalize hdg : sigDig s p.s0 nd0 = dig at *
  rw [firstDigits_eq]
  simp only []
  rw [gather_ok (dig := dig) (k := min nd 16) (by omega) (fun i hi => hdig i (by omega)) (by omega) hfirst]
  have hYpos : 0 < digN dig (min nd 16) 0 := by
    have := digN_ge (n := min nd 16 - 1) hfirst
    rw [show min nd 16 - 1 + 1 = min nd 16 by omega] at this
    exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) this
  have hYlt : digN dig (min nd 16) 0 < 10 ^ min nd 16 := digN_lt _ 0 (fun j _ hj => hdig j (by omega))
  have hY16 : digN dig (min nd 16) 0 < 10 ^ 16 :=
    Nat.lt_of_lt_of_le hYlt (Nat.pow_le_pow_right (by decide) (by omega))
  cases hfast : strtodFast (F64.ofInt (digN dig (min nd 16) 0 : Nat)) nd (E - nd) with
  | some r =>
    have h15 : nd ≤ 15 := by
      apply Nat.not_lt.1; intro hc
      unfold strtodFast at hfast
      have : ¬ nd ≤ 15 := by omega
      simp only [this, ↓reduceIte] at hfast; cases hfast
    rw [show min nd 16 = nd by omega] at hfast hYpos hYlt
    obtain ⟨g1, g2⟩ := fast_ok hYpos hYlt hfast
    simp only [show nd ≤ 40 by omega, ↓reduceIte]
    have : ¬ overflowLimit < (digN dig nd 0 : Rat) * (10 : Rat) ^ (E - nd) := Rat.not_lt.2 (Rat.le_of_lt g2)
    simp only [this, decide_false]
    rw [g1]
  | none =>
    simp only []
    rw [show E - (nd : Int) + ((nd : Int) - ((min nd 16 : Nat) : Int)) = E - ((min nd 16 : Nat) : Int) by omega]
    -- the digits the loop sees
    generalize hm : (if nd ≤ 40 then nd else 18) = m
    have hTeq : (if nd ≤ 40 then (digN dig nd 0 : Rat) * (10 : Rat) ^ (E - nd)
        else (digN dig 18 0 : Rat) * (10 : Rat) ^ (E - 18)) = (digN dig m 0 : Rat) * (10 : Rat) ^ (E - m) := by
      rw [← hm]; split <;> rfl
    rw [hTeq]
    have hmc : (nd ≤ 40 ∧ m = nd) ∨ (40 < nd ∧ m = 18) := by
      by_cases h40 : nd ≤ 40
      · left; rw [← hm]; simp [h40]
      · right; rw [← hm]; simp [h40]; omega
    have hmn : m ≤ nd := by omega
    have hkm : min nd 16 ≤ m := by omega
    obtain ⟨a1, a2⟩ := trunc_val hkm (fun i hi => hdig i (by omega)) E
    obtain ⟨b1, b2⟩ := trunc_val hmn hdig E
    have hrel : (digN dig m 0 : Rat) * (10 : Rat) ^ (E - m) ≤
        (digN dig (min nd 16) 0 : Rat) * (10 : Rat) ^ (E - ((min nd 16 : Nat) : Int)) +
          (digN dig (min nd 16) 0 : Rat) * (10 : Rat) ^ (E - ((min nd 16 : Nat) : Int)) / 1000000000000000 := by
      by_cases h16 : nd ≤ 16
      · have : min nd 16 = m := by omega
        rw [this]
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := digN dig m 0)) (Rat.le_of_lt (ten_pos (E - m)))
        grind
      · have h16 : min nd 16 = 16 := by omega
        rw [h16] at a2 ⊢
        have hge := digN_ge (n := 15) hfirst
        have hge : (1000000000000000 : Rat) ≤ (digN dig 16 0 : Rat) := by exact_mod_cast hge
        have := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt (ten_pos (E - ((16 : Nat) : Int))))
        grind
    have hinit := init_ok (e1 := E - ((min nd 16 : Nat) : Int)) hYpos hY16 a1 hrel
    -- the value to round against the value the loop sees
    have hTpos : 0 < (digN dig m 0 : Rat) * (10 : Rat) ^ (E - m) :=
      DS.lt_le (Rat.mul_pos (natCast_pos' hYpos) (ten_pos _)) a1
    have htarget : Target m nd ((digN dig m 0 : Rat) * (10 : Rat) ^ (E - m)) ((digN dig nd 0 : Rat) * (10 : Rat) ^ (E - nd)) := by
      by_cases h40 : nd ≤ 40
      · left; have : m = nd := by rw [← hm]; simp [h40]
        rw [this]; exact ⟨rfl, rfl⟩
      · right
        have hm18 : m = 18 := by rw [← hm]; simp [h40]
        refine ⟨by omega, ?_, ?_⟩
        · -- the last digit is not zero
          have hadd := digN_add dig m (nd - m) 0
          rw [show m + (nd - m) = nd by omega, Nat.zero_add] at hadd
          have hne : digN dig (nd - m) m ≠ 0 := by
            intro h0
            have h1 := digN_last dig (nd - m - 1) m
            rw [show nd - m - 1 + 1 = nd - m by omega, h0, show m + (nd - m - 1) = nd - 1 by omega] at h1
            have := hdig (nd - 1) (by omega); omega
          have hp := ten_pos (E - nd)
          have e1 : (10 : Rat) ^ (E - m) = ((10 ^ (nd - m) : Nat) : Rat) * (10 : Rat) ^ (E - nd) := by
            rw [← ten_nat, ← ten_add]; congr 1; omega
          rw [hadd, Rat.natCast_add, Rat.natCast_mul, e1]
          have := Rat.mul_pos (natCast_pos' (Nat.pos_of_ne_zero hne)) hp
          grind
        · rw [hm18] at b2 ⊢
          have hge := digN_ge (n := 17) hfirst
          have hge : (100000000000000000 : Rat) ≤ (digN dig 18 0 : Rat) := by exact_mod_cast hge
          have := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt (ten_pos (E - ((18 : Nat) : Int))))
          grind
    have hTv := b1
    have hst : (if 0 < E - ((min nd 16 : Nat) : Int) then
          (do return (← scaleUp (F64.ofInt (digN dig (min nd 16) 0 : Nat)) (E - ((min nd 16 : Nat) : Int)).toNat, 0))
        else if E - ((min nd 16 : Nat) : Int) < 0 then
          scaleDown (F64.ofInt (digN dig (min nd 16) 0 : Nat)) (-(E - ((min nd 16 : Nat) : Int))).toNat
        else .ok (F64.ofInt (digN dig (min nd 16) 0 : Nat), 0)) =
        scaledStart (F64.ofInt (digN dig (min nd 16) 0 : Nat)) (E - ((min nd 16 : Nat) : Int)) := rfl
    rw [hst]
    generalize scaledStart (F64.ofInt (digN dig (min nd 16) 0 : Nat)) (E - ((min nd 16 : Nat) : Int)) = start at *
    match start, hinit with
    | .error .ovfl, hi =>
      have hi : overflowLimit < _ := hi
      simp only [hi, decide_true]
      rw [ofRat_inf (Rat.le_trans (Rat.le_of_lt hi) hTv)]
    | .error .undfl, hi =>
      have hi : _ < pw (-1100) := hi
      have hn : ¬ overflowLimit < (digN dig m 0 : Rat) * (10 : Rat) ^ (E - m) :=
        Rat.not_lt.2 (Rat.le_of_lt (lt_trans' hi (lt_trans' (pw_lt (by omega)) pw1023_lt_limit)))
      simp only [hn, decide_false]
      rw [ofRat_tiny (Rat.le_trans (Rat.le_of_lt hTpos) hTv) ?_]; rfl
      have : 2 * pw (-1100) ≤ pw (-1075) := by rw [← pw_succ]; exact pw_le (by omega)
      rcases htarget with h | h <;> grind
    | .error (.ret _), hi => exact hi.elim
    | .ok (rv, S), hi =>
      obtain ⟨x, hsc, hs2, htb, hTu, hn1, hn2, hTs⟩ := hi
      simp only []
      by_cases h40 : nd ≤ 40
      · have hmnd : m = nd := by rw [← hm]; simp [h40]
        rw [hmnd] at hs2 htb hTu hTs htarget ⊢
        have hc : ¬ STRTOD_DIGLIM < nd := by unfold STRTOD_DIGLIM; omega
        simp only [hc, ↓reduceIte, hdg]
        have hs2b := s2b_ok hdig
        rw [show min nd 9 = min (min nd 16) 9 by omega] at hs2b
        exact finish_ok (nd := nd) hs2b.2 (by omega) (by omega) (by rw [hs2b.1]) hsc hs2 htb hTu hTs htarget
          (fun h => absurd h (Nat.lt_irrefl _))
      · have hm18 : m = 18 := by rw [← hm]; simp [h40]
        have hc : STRTOD_DIGLIM < nd := by unfold STRTOD_DIGLIM; omega
        simp only [hc, ↓reduceIte]
        obtain ⟨i1, -, i3⟩ := strip_ok s p.s0 nd0 18
        generalize stripZeros s p.s0 nd0 18 = it at *
        have hit : 1 ≤ it := by
          apply Nat.pos_of_ne_zero; intro h0
          have := i3 0 (by omega) (by omega)
          apply hfirst; rw [← hdg]; unfold sigDig; rw [this]
        have hdT : ∀ i, i < it → sigDig s p.s0 (if (it : Int) < nd0 then (it : Int) else nd0) i = dig i := by
          intro i hi; rw [← hdg]; unfold sigDig; rw [sig_clip hi]
        generalize sigDig s p.s0 (if (it : Int) < nd0 then (it : Int) else nd0) = digT at *
        have hy : (if it < 9 then (List.range it).foldl (fun acc i => 10 * acc + digT i) 0
            else digN dig (min (min nd 16) 9) 0) = digN digT (min it 9) 0 := by
          split
          · rw [foldl_digN, show min it 9 = it by omega]
          · rw [show min it 9 = 9 by omega, show min (min nd 16) 9 = 9 by omega]
            exact digN_congr 9 0 (fun j _ hj => (hdT j (by omega)).symm)
        rw [hy]
        have hs2b := s2b_ok (dig := digT) (nd := it) (fun i hi => by rw [hdT i hi]; exact hdig i (by omega))
        have hTv2 : (digN dig m 0 : Rat) * (10 : Rat) ^ (E - m) = (digN digT it 0 : Rat) * (10 : Rat) ^ (E - it) := by
          rw [hm18, strip_val i1 (fun i h1 h2 => by rw [← hdg]; unfold sigDig; rw [i3 i h1 h2]) E,
            digN_congr it 0 (fun j _ hj => (hdT j (by omega)).symm)]
        rw [hTv2] at hs2 htb hTu hTs htarget
        rw [show E - (nd : Int) + ((nd : Int) - it) = E - it by omega, hTv2]
        refine finish_ok (nd := nd) hs2b.2 (by omega) (by omega) (by rw [hs2b.1]) hsc hs2 htb hTu hTs ?_
          (fun _ => ⟨by omega, by omega, by omega, hdig, hlast, rfl⟩)
        rcases htarget with h | h
        · omega
        · exact Or.inr ⟨by omega, h.2⟩

/-- The number tested against the threshold is never above the value. -/
theorem headValue_le {s : List Nat} {p : Parsed} (h : ParseOK s p) : headValue s p ≤ parsedValue s p := by
  unfold headValue STRTOD_DIGLIM
  obtain ⟨h1, -, -⟩ := strip_ok s p.s0 p.nd0 p.nd
  split
  · exact Rat.le_refl
  · rw [foldl_digN, parsedValue_eq]
    have := (trunc_val (dig := sigDig s p.s0 p.nd0) (a := 18) (b := p.nd) (by omega) (fun i hi => by
      have := h.dig i hi
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
      unfold sigDig; omega) (p.e + p.nd)).1
    rwa [show p.e + (p.nd : Int) - (p.nd : Int) = p.e by omega] at this

end DStr
end PyLean.Binary64
