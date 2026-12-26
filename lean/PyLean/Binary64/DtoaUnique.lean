import PyLean.Binary64.DtoaLR

/-!
The statements about `_Py_dg_dtoa` fix what it returns. For a finite nonzero `x` each of
`ShortestResult` (mode 0 and the modes outside 0-9), `DS.Mode1Result` (mode 1), `Mode2Result`
(modes 2 and 6) and `Mode3Result` (modes 3 and 7) holds of one `DtoaOut` only, so
"`_Py_dg_dtoa` returns `o`" is equivalent to "`o` satisfies the statement" (`DtoaDetermined`):
no other digits, `decpt` or sign pass. Modes 8 and 9 are determined through mode 0's result.
Modes 4 and 5 are determined up to the one choice their quick path makes.

* `digits_unique`: digits without a leading or a trailing `0` are fixed by their value.
* `short_unique`: two shortest strings, each at least as close to `x` as the other and with an
  even last digit at a tie, read the same value.
-/

namespace PyLean.Binary64
open F64

namespace DU

open DS DF DSig DLead DLR

theorem revVal_pos : ∀ s : List Nat, AllDig s → s ≠ [] → s.getLast? ≠ some 48 → 0 < revVal s
  | [], _, h, _ => absurd rfl h
  | [d], hd, _, hl => by
    have h1 := hd d (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h1
    have : d ≠ 48 := by simpa using hl
    simp only [revVal]; omega
  | d :: e :: s, hd, _, hl => by
    have := revVal_pos (e :: s) (fun c hc => hd c (List.mem_cons_of_mem _ hc)) (by simp)
      (by simpa [List.getLast?_cons_cons] using hl)
    rw [revVal_cons]; omega

theorem tail_last {d : Nat} {s : List Nat} (h : (d :: s).getLast? ≠ some 48) : s.getLast? ≠ some 48 := by
  cases s with
  | nil => simp
  | cons e s => simpa [List.getLast?_cons_cons] using h

/-- Reversed digit strings without a leading `0` that read the same number are equal. -/
theorem revVal_inj : ∀ s t : List Nat, AllDig s → AllDig t → s.getLast? ≠ some 48 → t.getLast? ≠ some 48 →
    revVal s = revVal t → s = t
  | [], [], _, _, _, _, _ => rfl
  | [], e :: t, _, ht, _, hl, h => by
    have := revVal_pos (e :: t) ht (by simp) hl
    rw [← h] at this; simp [revVal] at this
  | d :: s, [], hs, _, hl, _, h => by
    have := revVal_pos (d :: s) hs (by simp) hl
    rw [h] at this; simp [revVal] at this
  | d :: s, e :: t, hs, ht, h1, h2, h => by
    have a := hs d (by simp)
    have b := ht e (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at a b
    rw [revVal_cons, revVal_cons] at h
    have hv : revVal s = revVal t := by omega
    have := revVal_inj s t (fun c hc => hs c (List.mem_cons_of_mem _ hc))
      (fun c hc => ht c (List.mem_cons_of_mem _ hc)) (tail_last h1) (tail_last h2) hv
    rw [this, show d = e by omega]

/-- `digitsValue` as a number times a power of ten. -/
theorem dv_eq (o : DtoaOut) :
    digitsValue o = ((revVal o.digits.reverse : Nat) : Rat) * (10 : Rat) ^ (o.decpt - (o.digits.length : Int)) := by
  have h := digitsValue_eq (o.digits.reverse, o.decpt - 1) o.sign
  simp only [List.reverse_reverse, show o.decpt - 1 + 1 = o.decpt by omega] at h
  rw [show digitsValue o = digitsValue { digits := o.digits, decpt := o.decpt, sign := o.sign } from rfl, h]
  unfold outVal
  simp only [List.length_reverse, show o.decpt - 1 + 1 = o.decpt by omega]

theorem rev_dig {o : DtoaOut} (h : ∀ c ∈ o.digits, isDigit c = true) : AllDig o.digits.reverse :=
  fun c hc => h c (List.mem_reverse.1 hc)

theorem cancel10 {A B : Rat} {e : Int} (h : A * (10 : Rat) ^ e = B * (10 : Rat) ^ e) : A = B := by
  have hp := t10_pos e
  have h1 := Rat.le_of_mul_le_mul_right (show A * (10 : Rat) ^ e ≤ B * (10 : Rat) ^ e by rw [h]; exact Rat.le_refl) hp
  have h2 := Rat.le_of_mul_le_mul_right (show B * (10 : Rat) ^ e ≤ A * (10 : Rat) ^ e by rw [h]; exact Rat.le_refl) hp
  exact Rat.le_antisymm h1 h2

/-- `A * 10 ** a = B * 10 ** b` with `a <= b` and `A % 10 != 0` forces `a = b`, `A = B`. -/
theorem sci_le {A B : Nat} {a b : Int} (hA : A % 10 ≠ 0) (hab : a ≤ b)
    (h : (A : Rat) * (10 : Rat) ^ a = (B : Rat) * (10 : Rat) ^ b) : a = b ∧ A = B := by
  rw [grid10 B hab] at h
  have h1 := Rat.natCast_inj.1 (cancel10 h)
  generalize hn : (b - a).toNat = n at h1
  cases n with
  | zero => exact ⟨by omega, by simpa using h1⟩
  | succ n => rw [Nat.pow_succ, ← Nat.mul_assoc] at h1; omega

theorem last_ne {o : DtoaOut} (hd : ∀ c ∈ o.digits, isDigit c = true) (hne : o.digits ≠ [])
    (h : NoTrailZero o) : revVal o.digits.reverse % 10 ≠ 0 := by
  have hr := rev_dig hd
  unfold NoTrailZero at h
  rw [← List.head?_reverse] at h
  have hne' : o.digits.reverse ≠ [] := by simpa using hne
  generalize o.digits.reverse = r at hr h hne'
  cases r with
  | nil => exact absurd rfl hne'
  | cons d s =>
    have a := hr d (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at a
    have : d ≠ 48 := by simpa using h
    rw [revVal_cons]; omega

/-- Nonempty digits without a leading or a trailing `0` are fixed by the value they read, and so
is `decpt`. -/
theorem digits_unique {o p : DtoaOut} (hs : o.sign = p.sign) (d1 : ∀ c ∈ o.digits, isDigit c = true)
    (d2 : ∀ c ∈ p.digits, isDigit c = true) (n1 : o.digits ≠ []) (n2 : p.digits ≠ [])
    (t1 : NoTrailZero o) (t2 : NoTrailZero p) (l1 : o.digits.head? ≠ some 48) (l2 : p.digits.head? ≠ some 48)
    (hv : digitsValue o = digitsValue p) : o = p := by
  rw [dv_eq, dv_eq] at hv
  have m1 := last_ne d1 n1 t1
  have m2 := last_ne d2 n2 t2
  have key : o.decpt - (o.digits.length : Int) = p.decpt - (p.digits.length : Int) ∧
      revVal o.digits.reverse = revVal p.digits.reverse := by
    rcases Int.le_total (o.decpt - (o.digits.length : Int)) (p.decpt - (p.digits.length : Int)) with h | h
    · exact sci_le m1 h hv
    · obtain ⟨a, b⟩ := sci_le m2 h hv.symm
      exact ⟨a.symm, b.symm⟩
  have hr := revVal_inj _ _ (rev_dig d1) (rev_dig d2) (by rw [List.getLast?_reverse]; exact l1)
    (by rw [List.getLast?_reverse]; exact l2) key.2
  have hD : o.digits = p.digits := by simpa using congrArg List.reverse hr
  have h1 := key.1
  rw [hD] at h1
  obtain ⟨a, b, c⟩ := o
  obtain ⟨a', b', c'⟩ := p
  simp only at hs hD h1
  subst hs; subst hD
  simp only [DtoaOut.mk.injEq, true_and, and_true]; omega

theorem even_rev {o : DtoaOut} (hd : ∀ c ∈ o.digits, isDigit c = true) (h : LastDigitEven o) :
    revVal o.digits.reverse % 2 = 0 := by
  have hr := rev_dig hd
  unfold LastDigitEven at h
  simp only [← List.head?_reverse] at h
  generalize o.digits.reverse = r at hr h
  cases r with
  | nil => rfl
  | cons d s =>
    have a := hr d (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at a
    have := h d rfl
    rw [revVal_cons]; omega

/-- Two different `L`-digit values, neither with a shorter form in the interval, are not both the
closest to `X` with even last digits: there is a third one between them, closer to `X`. -/
theorem no_tie {X lo hi : Rat} {ev : Bool} (hlo : 0 < lo) (hhi : 0 < hi) {A B L : Nat} {a b : Int}
    (hL : 1 ≤ L) (hA : A < 10 ^ L) (hB : B < 10 ^ L) (hA0 : 10 ^ (L - 1) ≤ A) (hB0 : 10 ^ (L - 1) ≤ B)
    (eA : A % 2 = 0) (eB : B % 2 = 0) (iA : InIv X lo hi ev ((A : Rat) * (10 : Rat) ^ a))
    (iB : InIv X lo hi ev ((B : Rat) * (10 : Rat) ^ b)) (hns : NoShortV X lo hi ev (L - 1))
    (cl : ∀ (M : Nat) (e : Int), M < 10 ^ L → InIv X lo hi ev ((M : Rat) * (10 : Rat) ^ e) →
      Rat.abs ((A : Rat) * (10 : Rat) ^ a - X) ≤ Rat.abs ((M : Rat) * (10 : Rat) ^ e - X))
    (heq : Rat.abs ((A : Rat) * (10 : Rat) ^ a - X) = Rat.abs ((B : Rat) * (10 : Rat) ^ b - X))
    (hlt : (A : Rat) * (10 : Rat) ^ a < (B : Rat) * (10 : Rat) ^ b) : False := by
  have between : ∀ (M : Nat) (e : Int), M < 10 ^ L → (A : Rat) * (10 : Rat) ^ a < (M : Rat) * (10 : Rat) ^ e →
      (M : Rat) * (10 : Rat) ^ e < (B : Rat) * (10 : Rat) ^ b → False := by
    intro M e hM h1 h2
    have hc := cl M e hM
    generalize (A : Rat) * (10 : Rat) ^ a = v1 at *
    generalize (B : Rat) * (10 : Rat) ^ b = v2 at *
    generalize (M : Rat) * (10 : Rat) ^ e = w at *
    have g1 : v1 ≤ X := by
      apply Rat.not_lt.1; intro h
      rw [abs_of_nonneg (show 0 ≤ v1 - X by grind), abs_of_nonneg (show 0 ≤ v2 - X by grind)] at heq
      grind
    have g2 : X ≤ v2 := by
      apply Rat.not_lt.1; intro h
      rw [abs_of_nonpos (show v1 - X ≤ 0 by grind), abs_of_nonpos (show v2 - X ≤ 0 by grind)] at heq
      grind
    rw [abs_of_nonpos (show v1 - X ≤ 0 by grind)] at heq hc
    rw [abs_of_nonneg (show 0 ≤ v2 - X by grind)] at heq
    by_cases hw : w ≤ X
    · have := hc (inIv_below hhi iA (Rat.le_of_lt h1) hw)
      rw [abs_of_nonpos (show w - X ≤ 0 by grind)] at this; grind
    · have := hc (inIv_above hlo iB (Rat.le_of_lt (Rat.not_le.1 hw)) (Rat.le_of_lt h2))
      rw [abs_of_nonneg (show 0 ≤ w - X by grind)] at this; grind
  have hAr : (A : Rat) < ((10 ^ L : Nat) : Rat) := by exact_mod_cast hA
  have hBr : (B : Rat) < ((10 ^ L : Nat) : Rat) := by exact_mod_cast hB
  have up1 := Rat.mul_lt_mul_of_pos_right hAr (t10_pos a)
  have up2 := Rat.mul_lt_mul_of_pos_right hBr (t10_pos b)
  rw [← Dk.z10_nat, ← t10_add] at up1 up2
  have lw1 := Rat.mul_le_mul_of_nonneg_right (show ((10 ^ (L - 1) : Nat) : Rat) ≤ (A : Rat) by exact_mod_cast hA0)
    (Rat.le_of_lt (t10_pos a))
  have lw2 := Rat.mul_le_mul_of_nonneg_right (show ((10 ^ (L - 1) : Nat) : Rat) ≤ (B : Rat) by exact_mod_cast hB0)
    (Rat.le_of_lt (t10_pos b))
  rw [← Dk.z10_nat, ← t10_add] at lw1 lw2
  by_cases hab : a = b
  · subst hab
    have h1 : A < B := by
      have := Rat.lt_of_mul_lt_mul_right hlt (Rat.le_of_lt (t10_pos a))
      exact_mod_cast this
    refine between (A + 1) a (by omega) ?_ ?_
    · exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self A) (t10_pos a)
    · exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast (show A + 1 < B by omega)) (t10_pos a)
  · by_cases hba : b < a
    · have := Dk.ten_le (show (L : Int) + b ≤ ((L - 1 : Nat) : Int) + a by omega)
      grind
    · have hle := Dk.ten_le (show (L : Int) + a ≤ ((L - 1 : Nat) : Int) + b by omega)
      have h10 : 1 < 10 ^ L := Nat.one_lt_pow (by omega) (by decide)
      have e1 : ((1 : Nat) : Rat) * (10 : Rat) ^ ((L : Int) + a) = (10 : Rat) ^ ((L : Int) + a) := by
        exact Rat.one_mul _
      by_cases hp : (10 : Rat) ^ ((L : Int) + a) = (B : Rat) * (10 : Rat) ^ b
      · by_cases hL1 : L = 1
        · subst hL1
          have h2 : ((1 : Nat) : Rat) * (10 : Rat) ^ (((1 : Nat) : Int) + a) = (B : Rat) * (10 : Rat) ^ b := by
            rw [e1]; exact hp
          have := (sci_le (by decide) (by omega) h2).2
          omega
        · exact hns 1 ((L : Int) + a) (Nat.one_lt_pow (by omega) (by decide)) (by rw [e1, hp]; exact iB)
      · refine between 1 ((L : Int) + a) h10 (by rw [e1]; exact up1) ?_
        rw [e1]
        exact Rat.lt_of_le_of_ne (Rat.le_trans hle lw2) hp

/-- What modes 0 and 1 pin (digits in the interval, none shorter in it, the closest of that
length, even at a tie) is one string. -/
theorem short_unique {X lo hi : Rat} {ev : Bool} (hlo : 0 < lo) (hhi : 0 < hi) (hX : lo < X) {o p : DtoaOut}
    (hs : o.sign = p.sign) (d1 : ∀ c ∈ o.digits, isDigit c = true) (d2 : ∀ c ∈ p.digits, isDigit c = true)
    (i1 : InIv X lo hi ev (digitsValue o)) (i2 : InIv X lo hi ev (digitsValue p))
    (n1 : NoShortV X lo hi ev (o.digits.length - 1)) (n2 : NoShortV X lo hi ev (p.digits.length - 1))
    (c1 : ClosestAccepted X (InIv X lo hi ev) o) (c2 : ClosestAccepted X (InIv X lo hi ev) p) : o = p := by
  have ne : ∀ q : DtoaOut, InIv X lo hi ev (digitsValue q) → q.digits ≠ [] := by
    intro q hq h
    rw [dv_eq, h] at hq
    obtain ⟨hq, -⟩ := hq
    simp [revVal] at hq
    grind
  have e1 := ne o i1
  have e2 := ne p i2
  have L1 := List.length_pos_iff.2 e1
  have L2 := List.length_pos_iff.2 e2
  have t1 := noTrail_of_short d1 (InIv X lo hi ev) i1 n1
  have t2 := noTrail_of_short d2 (InIv X lo hi ev) i2 n2
  have l1 := lead_of_short d1 (InIv X lo hi ev) i1 n1
  have l2 := lead_of_short d2 (InIv X lo hi ev) i2 n2
  refine digits_unique hs d1 d2 e1 e2 t1 t2 l1 l2 ?_
  have r1 := revVal_lt10 _ (rev_dig d1)
  have r2 := revVal_lt10 _ (rev_dig d2)
  rw [List.length_reverse] at r1 r2
  have v1 := even_rev d1
  have v2 := even_rev d2
  unfold ClosestAccepted at c1 c2
  rw [dv_eq] at i1 i2 c1 c2 ⊢
  rw [dv_eq p]
  generalize revVal o.digits.reverse = A at *
  generalize revVal p.digits.reverse = B at *
  generalize o.decpt - (o.digits.length : Int) = a at *
  generalize p.decpt - (p.digits.length : Int) = b at *
  have hlen : o.digits.length = p.digits.length := by
    apply Nat.le_antisymm
    · apply Nat.not_lt.1; intro h
      exact n1 B b (Nat.lt_of_lt_of_le r2 (Nat.pow_le_pow_right (by decide) (by omega))) i2
    · apply Nat.not_lt.1; intro h
      exact n2 A a (Nat.lt_of_lt_of_le r1 (Nat.pow_le_pow_right (by decide) (by omega))) i1
  rw [← hlen] at r2 n2 c2
  have A0 : 10 ^ (o.digits.length - 1) ≤ A := Nat.not_lt.1 fun h => n1 A a h i1
  have B0 : 10 ^ (o.digits.length - 1) ≤ B := Nat.not_lt.1 fun h => n1 B b h i2
  generalize o.digits.length = L at *
  have cl : ∀ {v : Rat} {P : Prop} (M : Nat) (e : Int), (Rat.abs (v - X) < Rat.abs ((M : Rat) * (10 : Rat) ^ e - X) ∨
      v = (M : Rat) * (10 : Rat) ^ e ∨ (Rat.abs (v - X) = Rat.abs ((M : Rat) * (10 : Rat) ^ e - X) ∧ P)) →
      Rat.abs (v - X) ≤ Rat.abs ((M : Rat) * (10 : Rat) ^ e - X) := by
    intro v P M e h
    rcases h with h | h | ⟨h, -⟩
    · exact Rat.le_of_lt h
    · rw [h]; exact Rat.le_refl
    · rw [h]; exact Rat.le_refl
  have q1 := c1 B b r2 i2
  have q2 := c2 A a r1 i1
  have w1 := cl B b q1
  have w2 := cl A a q2
  have heq := Rat.le_antisymm w1 w2
  apply Classical.byContradiction; intro hne
  have E1 : A % 2 = 0 := by
    rcases q1 with h | h | ⟨-, h⟩
    · rw [heq] at h; exact absurd h Rat.lt_irrefl
    · exact absurd h hne
    · exact v1 h
  have E2 : B % 2 = 0 := by
    rcases q2 with h | h | ⟨-, h⟩
    · rw [heq] at h; exact absurd h Rat.lt_irrefl
    · exact absurd h.symm hne
    · exact v2 h
  by_cases hlt : (A : Rat) * (10 : Rat) ^ a < (B : Rat) * (10 : Rat) ^ b
  · exact no_tie hlo hhi L1 r1 r2 A0 B0 E1 E2 i1 i2 n1 (fun M e hM hv => cl M e (c1 M e hM hv)) heq hlt
  · exact no_tie hlo hhi L1 r2 r1 B0 A0 E2 E1 i2 i1 n1 (fun M e hM hv => cl M e (c2 M e hM hv)) heq.symm
      (Rat.lt_of_le_of_ne (Rat.not_lt.1 hlt) (Ne.symm hne))

theorem shortest_unique {x : F64} (hx : x.isFinite = true) (hz : x.isZero = false) {o p : DtoaOut}
    (h1 : ShortestResult x o) (h2 : ShortestResult x p) : o = p := by
  obtain ⟨hs, hxa, -⟩ := Dk.abs_facts hx
  have hz' : x.abs.isZero = false := by rw [abs_isZero]; exact hz
  obtain ⟨s1, d1, i1, n1, c1⟩ := h1
  obtain ⟨s2, d2, i2, n2, c2⟩ := h2
  exact short_unique (ev := x.abs.mant % 2 == 0) (loH_pos x.abs) (pw_pos _) (lo_lt_x hxa hs hz') (s1.trans s2.symm)
    d1 d2 (ofRat_inI hxa hs hz' i1) (ofRat_inI hxa hs hz' i2) (fun M e hM h => n1 M e hM (inI_ofRat hxa hs hz' h))
    (fun M e hM h => n2 M e hM (inI_ofRat hxa hs hz' h)) (fun M e hM h => c1 M e hM (inI_ofRat hxa hs hz' h))
    (fun M e hM h => c2 M e hM (inI_ofRat hxa hs hz' h))

theorem mode1_unique {x : F64} (hx : x.isFinite = true) (hz : x.isZero = false) {o p : DtoaOut}
    (h1 : Mode1Result x o) (h2 : Mode1Result x p) : o = p := by
  obtain ⟨hs, hxa, -⟩ := Dk.abs_facts hx
  have hz' : x.abs.isZero = false := by rw [abs_isZero]; exact hz
  obtain ⟨s1, d1, i1, -, n1, c1⟩ := h1
  obtain ⟨s2, d2, i2, -, n2, c2⟩ := h2
  exact short_unique (loH_pos x.abs) (pw_pos _) (lo_lt_x hxa hs hz') (s1.trans s2.symm) d1 d2 i1 i2 n1 n2 c1 c2

/-- Half-even rounding gives one integer. -/
theorem rhe_unique {q : Rat} {M N : Int} (h1 : IsRoundHalfEven q M) (h2 : IsRoundHalfEven q N) : M = N := by
  have key : ∀ {M N : Int}, IsRoundHalfEven q M → IsRoundHalfEven q N → M < N → False := by
    intro M N ⟨a1, a2⟩ ⟨b1, b2⟩ h
    obtain ⟨p1, p2⟩ := DQR.abs_le_iff.1 a1
    obtain ⟨p3, p4⟩ := DQR.abs_le_iff.1 b1
    have h1 : ((M + 1 : Int) : Rat) ≤ (N : Rat) := Rat.intCast_le_intCast.2 (by omega)
    push_cast at h1
    have e1 : q - M = 1 / 2 := by grind
    have e2 : q - N = -(1 / 2) := by grind
    have e3 : (N : Rat) = ((M + 1 : Int) : Rat) := by push_cast; grind
    have e4 := Rat.intCast_inj.1 e3
    have m1 := a2 (by rw [e1]; decide +kernel)
    have m2 := b2 (by rw [e2]; decide +kernel)
    omega
  rcases Int.lt_trichotomy M N with h | h | h
  · exact (key h1 h2 h).elim
  · exact h
  · exact (key h2 h1 h).elim

theorem lead_ne {o : DtoaOut} (hd : ∀ c ∈ o.digits, isDigit c = true)
    (h : (10 : Rat) ^ (o.decpt - 1) ≤ digitsValue o) : o.digits.head? ≠ some 48 :=
  head_of_lower o.digits o.decpt o.sign hd h

theorem mode2_unique {x : F64} {nd : Int} {o p : DtoaOut} (h1 : Mode2Result x nd o) (h2 : Mode2Result x nd p) :
    o = p := by
  obtain ⟨s1, d1, n1, -, l1, -, ⟨E, M, a1, a2, a3, a4⟩, t1⟩ := h1
  obtain ⟨s2, d2, n2, -, l2, -, ⟨F, N, b1, b2, b3, b4⟩, t2⟩ := h2
  obtain rfl := t10_unique a1 a2 b1 b2
  obtain rfl := rhe_unique a3 b3
  exact digits_unique (s1.trans s2.symm) d1 d2 (List.length_pos_iff.1 n1) (List.length_pos_iff.1 n2) t1 t2
    (lead_ne d1 l1) (lead_ne d2 l2) (a4.trans b4.symm)

theorem mode3_unique {x : F64} {nd : Int} {o p : DtoaOut} (h1 : Mode3Result x nd o) (h2 : Mode3Result x nd p) :
    o = p := by
  obtain ⟨s1, d1, ⟨M, a3, a4⟩, t1, e1, f1⟩ := h1
  obtain ⟨s2, d2, ⟨N, b3, b4⟩, t2, e2, f2⟩ := h2
  obtain rfl := rhe_unique a4 b4
  have hv := a3.trans b3.symm
  have zero : ∀ q : DtoaOut, q.digits = [] → digitsValue q = 0 := by
    intro q h; rw [dv_eq, h]; simp [revVal]
  by_cases h1 : o.digits = [] <;> by_cases h2 : p.digits = []
  · have g1 := e1 h1
    have g2 := e2 h2
    have hs := s1.trans s2.symm
    obtain ⟨a, b, c⟩ := o
    obtain ⟨a', b', c'⟩ := p
    simp only at h1 h2 g1 g2 hs
    rw [h1, h2, g1, g2, hs]
  · have := (f2 h2).2.1
    rw [← hv, zero o h1] at this
    exact absurd (t10_pos (p.decpt - 1)) (Rat.not_lt.2 this)
  · have := (f1 h1).2.1
    rw [hv, zero p h2] at this
    exact absurd (t10_pos (o.decpt - 1)) (Rat.not_lt.2 this)
  · exact digits_unique (s1.trans s2.symm) d1 d2 h1 h2 t1 t2 (f1 h1).1 (f2 h2).1 hv

/-- One result satisfying a statement that only one `DtoaOut` satisfies characterizes the call. -/
theorem iff_of {c : Option DtoaOut} {P : DtoaOut → Prop} (h : ∃ o, c = some o ∧ P o)
    (hu : ∀ {o p}, P o → P p → o = p) (o : DtoaOut) : c = some o ↔ P o := by
  obtain ⟨p, hc, hp⟩ := h
  rw [hc]
  constructor
  · intro e; rw [← Option.some.inj e]; exact hp
  · intro ho; rw [hu ho hp]

end DU

/-- For a finite nonzero `x`, `_Py_dg_dtoa` returns `o` (digits, `decpt` and sign) exactly when
`o` satisfies the statement of its mode, so no other output passes:
* mode 0 and every mode outside 0-9 (dtoa.c:2350-2351), every `ndigits`: `ShortestResult`;
* mode 1, every `ndigits`: `DS.Mode1Result`;
* modes 2 and 6, every `ndigits`: `Mode2Result`;
* modes 3 and 7, every C `int` `ndigits`: `Mode3Result`;
* mode 8: mode 0's result if it has at most `max(1, ndigits)` digits, else `Mode2Result`;
* mode 9, `E` the decimal exponent of `|x|`: mode 0's result if it has at most
  `ndigits + E + 1` digits, else `Mode3Result`;
* modes 4 and 5 return what modes 8 and 9 do, except that when at most 14 digits are asked for
  (`Quick_max`, dtoa.c:2401) and mode 0's result fits, they may return mode 2's or mode 3's
  result instead ("possibly return a shorter string", dtoa.c:2220-2222). -/
def DtoaDetermined : Prop :=
  ∀ (x : F64) (nd : Int) (o : DtoaOut), x.isFinite = true → x.isZero = false →
    (∀ mode : Int, mode ≤ 0 ∨ 9 < mode → (_Py_dg_dtoa x mode nd = some o ↔ ShortestResult x o)) ∧
    (_Py_dg_dtoa x 1 nd = some o ↔ DS.Mode1Result x o) ∧
    (∀ mode : Int, mode = 2 ∨ mode = 6 → (_Py_dg_dtoa x mode nd = some o ↔ Mode2Result x nd o)) ∧
    (-(2 : Int) ^ 31 ≤ nd → nd < 2 ^ 31 →
      ∀ mode : Int, mode = 3 ∨ mode = 7 → (_Py_dg_dtoa x mode nd = some o ↔ Mode3Result x nd o)) ∧
    ∀ o0, ShortestResult x o0 →
      (_Py_dg_dtoa x 8 nd = some o ↔
        if (o0.digits.length : Int) ≤ max nd 1 then o = o0 else Mode2Result x nd o) ∧
      (_Py_dg_dtoa x 4 nd = some o → _Py_dg_dtoa x 8 nd = some o ∨
        ((o0.digits.length : Int) ≤ max nd 1 ∧ max nd 1 ≤ 14 ∧ Mode2Result x nd o)) ∧
      ∀ E : Int, -(2 : Int) ^ 31 ≤ nd → nd < 2 ^ 31 →
        (10 : Rat) ^ E ≤ Rat.abs x.toRat → Rat.abs x.toRat < (10 : Rat) ^ (E + 1) →
        (_Py_dg_dtoa x 9 nd = some o ↔
          if (o0.digits.length : Int) ≤ nd + E + 1 then o = o0 else Mode3Result x nd o) ∧
        (_Py_dg_dtoa x 5 nd = some o → _Py_dg_dtoa x 9 nd = some o ∨
          ((o0.digits.length : Int) ≤ nd + E + 1 ∧ nd + E + 1 ≤ 14 ∧ Mode3Result x nd o))

open DU in
theorem dtoaDetermined_proven : DtoaDetermined := by
  intro x nd o hx hz
  have h0 := fun mode hm => iff_of (DS.dtoaShortestRoundTrip_proven x mode nd hx hz hm) (shortest_unique hx hz) o
  refine ⟨h0, iff_of (DS.dtoaMode1Shortest_proven x hx hz nd) (mode1_unique hx hz) o, ?_, ?_, ?_⟩
  · intro mode hm
    refine iff_of ?_ mode2_unique o
    rcases hm with rfl | rfl
    · obtain ⟨p, E, M, h, a, b, c, d, e, f, g, i, j, k, l⟩ := dtoaMode2Correct_proven x nd hx hz
      exact ⟨p, h, a, b, c, d, j, k, ⟨E, M, e, f, g, i⟩, l⟩
    · obtain ⟨p, E, M, h, a, b, c, d, e, f, g, i, j, k, l⟩ := dtoaMode6Correct_proven x nd hx hz
      exact ⟨p, h, a, b, c, d, j, k, ⟨E, M, e, f, g, i⟩, l⟩
  · intro n0 n1 mode hm
    refine iff_of ?_ mode3_unique o
    rcases hm with rfl | rfl
    · obtain ⟨p, M, h, a, b, c, d, e⟩ := dtoaMode3AllNdigits_proven x nd hx n0 n1
      exact ⟨p, h, a, b, ⟨M, c, d⟩, (e hz).1, (e hz).2⟩
    · obtain ⟨p, M, h, a, b, c, d, e⟩ := dtoaMode7AllNdigits_proven x nd hx n0 n1
      exact ⟨p, h, a, b, ⟨M, c, d⟩, (e hz).1, (e hz).2⟩
  · intro o0 ho0
    have same : ∀ p0, _Py_dg_dtoa x 0 0 = some p0 → p0 = o0 := by
      intro p0 hp
      obtain ⟨q, hq, hs⟩ := DS.dtoaShortestRoundTrip_proven x 0 0 hx hz (by decide)
      rw [hq] at hp
      rw [← Option.some.inj hp]; exact shortest_unique hx hz hs ho0
    have h8 : _Py_dg_dtoa x 8 nd = some o ↔
        if (o0.digits.length : Int) ≤ max nd 1 then o = o0 else Mode2Result x nd o := by
      refine iff_of (P := fun o => if (o0.digits.length : Int) ≤ max nd 1 then o = o0 else Mode2Result x nd o) ?_ ?_ o
      · obtain ⟨p0, p, a, b, c⟩ := dtoaMode8_proven x nd hx hz
        obtain rfl := same p0 a
        exact ⟨p, b, c⟩
      · intro o p h1 h2
        split at h1
        · rename_i hc; rw [if_pos hc] at h2; rw [h1, h2]
        · rename_i hc; rw [if_neg hc] at h2; exact mode2_unique h1 h2
    refine ⟨h8, ?_, ?_⟩
    · intro h
      obtain ⟨p0, p, a, b, c⟩ := dtoaMode4_proven x nd hx hz
      obtain rfl := same p0 a
      obtain rfl := Option.some.inj (h.symm.trans b)
      split at c
      · rename_i hc
        rcases c with c | ⟨c, d⟩
        · left; rw [h8, if_pos hc]; exact c
        · exact Or.inr ⟨hc, c, d⟩
      · rename_i hc; left; rw [h8, if_neg hc]; exact c
    · intro E n0 n1 hE1 hE2
      have h9 : _Py_dg_dtoa x 9 nd = some o ↔
          if (o0.digits.length : Int) ≤ nd + E + 1 then o = o0 else Mode3Result x nd o := by
        refine iff_of (P := fun o => if (o0.digits.length : Int) ≤ nd + E + 1 then o = o0 else Mode3Result x nd o)
          ?_ ?_ o
        · obtain ⟨p0, p, a, b, c⟩ := dtoaMode9_proven x nd E hx hz n0 n1 hE1 hE2
          obtain rfl := same p0 a
          exact ⟨p, b, c⟩
        · intro o p h1 h2
          split at h1
          · rename_i hc; rw [if_pos hc] at h2; rw [h1, h2]
          · rename_i hc; rw [if_neg hc] at h2; exact mode3_unique h1 h2
      refine ⟨h9, ?_⟩
      intro h
      obtain ⟨p0, p, a, b, c⟩ := dtoaMode5_proven x nd E hx hz n0 n1 hE1 hE2
      obtain rfl := same p0 a
      obtain rfl := Option.some.inj (h.symm.trans b)
      split at c
      · rename_i hc
        rcases c with c | ⟨c, d⟩
        · left; rw [h9, if_pos hc]; exact c
        · exact Or.inr ⟨hc, c, d⟩
      · rename_i hc; left; rw [h9, if_neg hc]; exact c

end PyLean.Binary64
