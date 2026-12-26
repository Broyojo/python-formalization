import PyLean.Binary64.DtoaQuick
import PyLean.Binary64.OpenProps

/-!
`_Py_dg_dtoa` in mode 3 rounds half to even (`DtoaFixedValue`, the value part of `DtoaFixedCorrect` in `DtoaLead.lean`), path by path. The
floating-point quick path is stated here as `DtoaQuickRounds` and proven in
`DtoaQuickRound.lean`; `dtoaFixedValue_of_quick : DtoaQuickRounds → DtoaFixedValue` proves the rest.

* `bumpUp_val`, `strip_val`: `bump_up`/`roundoff` (dtoa.c:2520-2528, :2775-2782) add one unit
  in the last place, carrying through nines, and the trailing-zero strip keeps the value.
* `fixedDigits_val`: the bignum loop (dtoa.c:2756-2787) gives the half-even rounding of
  `b / S` scaled to `ilim` digits: `quorem` gives each digit exactly, and the final test
  `j1 = cmp(2b, S)` with the parity of the last digit is round half to even.
* `smallIntDigits_val`: the same for the small-integer loop (dtoa.c:2510-2539), where every
  `dval` operation is exact.
* `dtoaBig3_val`: the whole multiple-precision path in mode 3, with the `k_check` fix-up and
  the no-digit / single-`1` cases for `ilim <= 0` (dtoa.c:2645-2663, `fcvt_neg`, `fcvt_zero`).
* `bigPath3_val`, `dtoaFixedCorrect_of_quick`: the call, from the `k` estimate to `finish`.
-/

namespace PyLean.Binary64
open F64 Bigint

namespace DF

/-- Reversed ASCII digits read as a natural number (the head is the last digit). -/
def revVal : List Nat → Nat
  | [] => 0
  | d :: s => 10 * revVal s + (d - 48)

/-- The value of reversed digits `s` with `decpt = k + 1`. -/
def outVal (r : List Nat × Int) : Rat :=
  (revVal r.1 : Rat) * (10 : Rat) ^ (r.2 + 1 - (r.1.length : Int))

def AllDig (s : List Nat) : Prop := ∀ c ∈ s, isDigit c = true

theorem t10_add (a b : Int) : (10 : Rat) ^ (a + b) = (10 : Rat) ^ a * (10 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b

theorem t10_pos (a : Int) : (0 : Rat) < (10 : Rat) ^ a := Rat.zpow_pos (by decide)

theorem t10_one : (10 : Rat) ^ (1 : Int) = 10 := by decide +kernel

theorem t10_succ (a : Int) : (10 : Rat) ^ a = 10 * (10 : Rat) ^ (a - 1) := by
  conv => lhs; rw [show a = 1 + (a - 1) by omega]
  rw [t10_add, t10_one]

theorem t10_eq {a b : Int} (h : a = b) : (10 : Rat) ^ a = (10 : Rat) ^ b := by rw [h]

theorem allDig_cons {d : Nat} {s : List Nat} (hd : isDigit d = true) (hs : AllDig s) :
    AllDig (d :: s) := by
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with hc | hc
  · subst hc; exact hd
  · exact hs c hc

/-- `bump_up` adds one unit in the last place. -/
theorem bumpUp_val : ∀ (s : List Nat) (k : Int), s ≠ [] → AllDig s →
    outVal (bumpUp s k) = ((revVal s : Rat) + 1) * (10 : Rat) ^ (k + 1 - (s.length : Int))
  | [], _, h, _ => absurd rfl h
  | d :: ds, k, _, hd => by
    have hd0 := hd d (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd0
    unfold bumpUp
    by_cases h57 : d = 57
    · subst h57
      simp only [beq_self_eq_true, ↓reduceIte]
      cases ds with
      | nil =>
        simp only [outVal, revVal, List.length_cons, List.length_nil]
        rw [t10_eq (show k + 1 + 1 - ((0 + 1 : Nat) : Int) = (k + 1 - ((0 + 1 : Nat) : Int)) + 1 by omega),
          t10_add, t10_one]
        push_cast
        grind
      | cons e es =>
        simp only
        rw [bumpUp_val (e :: es) k (by simp) (fun c hc => hd c (by simp [hc]))]
        simp only [revVal, List.length_cons]
        rw [t10_eq (show k + 1 - ((es.length + 1 : Nat) : Int) =
          (k + 1 - ((es.length + 1 + 1 : Nat) : Int)) + 1 by omega), t10_add, t10_one]
        push_cast
        grind
    · have hne : (d == 57) = false := by simpa using h57
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      simp only [outVal, revVal, List.length_cons]
      have e : d + 1 - 48 = (d - 48) + 1 := by omega
      rw [e]
      push_cast
      grind

/-- The trailing-zero strip keeps the value. -/
theorem strip_val : ∀ (s : List Nat) (k : Int), outVal (stripTrailingZeros s, k) = outVal (s, k)
  | [], _ => rfl
  | d :: ds, k => by
    unfold stripTrailingZeros
    by_cases h : d = 48
    · subst h
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
      have := strip_val ds k
      unfold stripTrailingZeros at this
      rw [this]
      simp only [outVal, revVal, List.length_cons, Nat.sub_self, Nat.add_zero]
      rw [t10_eq (show k + 1 - (ds.length : Int) = (k + 1 - ((ds.length + 1 : Nat) : Int)) + 1 by omega),
        t10_add, t10_one]
      push_cast
      grind
    · have hne : (d == 48) = false := by simpa using h
      simp [List.dropWhile_cons, hne]

/-! ## Round half to even -/

theorem rhe_exact (M : Int) : IsRoundHalfEven (M : Rat) M := by
  unfold IsRoundHalfEven
  rw [Rat.sub_self, abs_of_nonneg (Rat.le_refl)]
  exact ⟨by decide +kernel, fun h => absurd h (by decide +kernel)⟩

theorem rhe_of_eq {q : Rat} {M : Int} (h : q = M) : IsRoundHalfEven q M := by
  rw [h]; exact rhe_exact M

/-- The last step of both digit loops: with the rest `r = B1 / Sv` in `[0, 1)`, round up when
`2 * B1 > Sv`, or `2 * B1 = Sv` and the last digit is odd; otherwise keep it. -/
theorem rhe_step (M0 : Int) (B1 Sv : Nat) (hS : 0 < Sv) (hB : B1 < Sv) :
    ((Sv < 2 * B1 ∨ (2 * B1 = Sv ∧ M0 % 2 = 1)) →
      IsRoundHalfEven ((M0 : Rat) + (B1 : Rat) / (Sv : Rat)) (M0 + 1)) ∧
    (¬ (Sv < 2 * B1 ∨ (2 * B1 = Sv ∧ M0 % 2 = 1)) →
      IsRoundHalfEven ((M0 : Rat) + (B1 : Rat) / (Sv : Rat)) M0) := by
  have hSp : (0 : Rat) < (Sv : Rat) := by exact_mod_cast hS
  have hSne : (Sv : Rat) ≠ 0 := Rat.ne_of_gt hSp
  generalize hr : (B1 : Rat) / (Sv : Rat) = r
  have hrS : r * (Sv : Rat) = (B1 : Rat) := by rw [← hr]; exact Rat.div_mul_cancel hSne
  have hB0 : (0 : Rat) ≤ (B1 : Rat) := by exact_mod_cast Nat.zero_le _
  have hr0 : 0 ≤ r := by
    apply Rat.not_lt.1; intro c
    have := Rat.mul_lt_mul_of_pos_right c hSp
    grind
  have hBS : (B1 : Rat) < (Sv : Rat) := by exact_mod_cast hB
  have hr1 : r < 1 := by
    apply Rat.not_le.1; intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hSp)
    rw [Rat.one_mul, hrS] at this
    exact absurd hBS (Rat.not_lt.2 this)
  -- the comparisons of `2 * B1` with `Sv` are those of `r` with `1/2`
  have hlt : Sv < 2 * B1 ↔ 1 / 2 < r := by
    constructor
    · intro h
      have h' : (Sv : Rat) < 2 * (B1 : Rat) := by exact_mod_cast h
      rw [← hrS] at h'
      apply Rat.not_le.1; intro c
      have := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt hSp)
      grind
    · intro h
      have := Rat.mul_lt_mul_of_pos_right h hSp
      rw [hrS] at this
      have h' : (Sv : Rat) < 2 * (B1 : Rat) := by grind
      exact_mod_cast h'
  have heq : 2 * B1 = Sv ↔ r = 1 / 2 := by
    constructor
    · intro h
      have h' : 2 * (B1 : Rat) = (Sv : Rat) := by exact_mod_cast h
      rw [← hrS] at h'
      have : (2 * r - 1) * (Sv : Rat) = 0 := by grind
      rcases Rat.mul_eq_zero.1 this with h1 | h1
      · grind
      · exact absurd h1 hSne
    · intro h
      rw [h] at hrS
      have h' : 2 * (B1 : Rat) = (Sv : Rat) := by grind
      exact_mod_cast h'
  rw [hlt, heq]
  unfold IsRoundHalfEven
  constructor
  · intro h
    have e : (M0 : Rat) + r - ((M0 + 1 : Int) : Rat) = r - 1 := by push_cast; grind
    rw [e, abs_of_nonpos (by grind)]
    refine ⟨?_, fun h2 => ?_⟩
    · rcases h with h | h
      · grind
      · rw [h.1]; decide +kernel
    rcases h with h | h
    · grind
    · omega
  · intro h
    have e : (M0 : Rat) + r - (M0 : Rat) = r := by grind
    rw [e, abs_of_nonneg hr0]
    refine ⟨?_, fun h2 => ?_⟩
    · apply Rat.not_lt.1; intro c
      apply h; left; exact c
    · have : ¬ M0 % 2 = 1 := fun h3 => h (Or.inr ⟨h2, h3⟩)
      omega

/-- `B / Sv` splits into the quotient and the rest. -/
theorem div_split (B Sv : Nat) (hS : 0 < Sv) :
    (B : Rat) / (Sv : Rat) = ((B / Sv : Nat) : Rat) + ((B % Sv : Nat) : Rat) / (Sv : Rat) := by
  have hSne : (Sv : Rat) ≠ 0 := by
    have : (0 : Rat) < (Sv : Rat) := by exact_mod_cast hS
    exact Rat.ne_of_gt this
  have h := Nat.div_add_mod B Sv
  have hR : (B : Rat) = (Sv : Rat) * ((B / Sv : Nat) : Rat) + ((B % Sv : Nat) : Rat) := by
    exact_mod_cast h.symm
  rw [hR, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_comm (Sv : Rat), Rat.mul_assoc,
    Rat.mul_inv_cancel _ hSne, Rat.mul_one]

/-! ## Bigints -/

theorem val0_of_isZero {b : Bigint} (h : b.isZero = true) : b.val = 0 := by
  obtain ⟨s, x⟩ := b
  match x, h with
  | [], _ => rfl
  | [d], h =>
    simp [Bigint.isZero, Bigint.x0, Bigint.wds] at h
    simp [Bigint.val, limbsVal, h]
  | d :: e :: es, h =>
    simp [Bigint.isZero, Bigint.wds] at h

theorem normal_of_nonzero {b : Bigint} (hl : Limbs32 b.x) (ht : b.wds ≤ 1 ∨ b.top ≠ 0)
    (hz : b.isZero = false) : Normal b := by
  have hne : b.x ≠ [] := by
    intro h
    have : b.isZero = true := by
      simp [Bigint.isZero, Bigint.x0, Bigint.wds, h]
    rw [this] at hz; cases hz
  refine ⟨hl, hne, ?_⟩
  rcases ht with h | h
  · left; have := List.length_pos_iff.2 hne; unfold Bigint.wds at *; omega
  · right; exact h

/-! ## Trailing zeros

The returned string has no trailing `0` ("trailing zeros are suppressed from the returned
string", dtoa.c:2201-2203). On the reversed buffer the model keeps, the last digit is the head.
Every exit of every digit loop either strips the zeros (dtoa.c:2484-2485, :2533-2535,
:2785-2786), bumps the last digit (`bump_up`/`roundoff`, :2520-2527, :2775-2782), or stops on
a zero rest right after a nonzero digit. -/

/-- The reversed digit buffer does not end in `0` (its head is the last digit). -/
def HeadOK (s : List Nat) : Prop := s.head? ≠ some 48

/-- Every character is at least `'0'`. -/
def Ge48 (s : List Nat) : Prop := ∀ c ∈ s, 48 ≤ c

theorem ge48_of_allDig {s : List Nat} (h : AllDig s) : Ge48 s := fun c hc => by
  have := h c hc
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem ge48_cons {d : Nat} {s : List Nat} (hd : 48 ≤ d) (hs : Ge48 s) : Ge48 (d :: s) := by
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with hc | hc
  · rw [hc]; exact hd
  · exact hs c hc

theorem ge48_nil : Ge48 [] := fun c hc => by simp at hc

theorem headOK_nil : HeadOK [] := by simp [HeadOK]

theorem headOK_one : HeadOK [49] := by simp [HeadOK]

theorem isZero_false_of_val_pos {b : Bigint} (h : 0 < b.val) : b.isZero = false := by
  cases hz : b.isZero
  · rfl
  · have := val0_of_isZero hz; omega

/-- What `finish` hands back from a reversed buffer with no last `0`. -/
theorem noTrail_of_head {r : List Nat × Int} (h : HeadOK r.1) (sign : Bool) :
    NoTrailZero { digits := r.1.reverse, decpt := r.2 + 1, sign } := by
  unfold NoTrailZero; simp only [List.getLast?_reverse]; exact h

/-- `bump_up` and `roundoff` (dtoa.c:2520-2527, :2775-2782) end in a digit they raised, or
in the `1` of a carry out of all nines: never in `0`. -/
theorem bumpUp_head : ∀ (s : List Nat) (k : Int), Ge48 s → HeadOK (bumpUp s k).1
  | [], k, _ => by simp [bumpUp, HeadOK]
  | d :: ds, k, h => by
    unfold bumpUp
    by_cases h57 : d = 57
    · subst h57
      simp only [beq_self_eq_true, ↓reduceIte]
      cases ds with
      | nil => simp [HeadOK]
      | cons e es =>
        simp only
        exact bumpUp_head (e :: es) k (fun c hc => h c (List.mem_cons_of_mem _ hc))
    · have hne : (d == 57) = false := by simpa using h57
      have h48 := h d (by simp)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, HeadOK, List.head?_cons, ne_eq,
        Option.some.injEq]
      omega

/-- The strip `while(*--s == '0'); s++;` (dtoa.c:2484-2485, :2785-2786) leaves no `0` last. -/
theorem strip_head : ∀ s : List Nat, HeadOK (stripTrailingZeros s)
  | [] => by simp [stripTrailingZeros, HeadOK]
  | d :: ds => by
    unfold stripTrailingZeros
    by_cases h : d = 48
    · subst h
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
      exact strip_head ds
    · have hne : (d == 48) = false := by simpa using h
      simp [List.dropWhile_cons, hne, HeadOK, h]

/-- `quorem` returns the quotient digit `0` only with `b` untouched (dtoa.c:1141-1205: the
first subtraction runs only for `q != 0` (:1164), the second only with `q++` (:1182-1183)). -/
theorem quorem_q0 (b S : Bigint) : (quorem b S).1 = 0 → (quorem b S).2 = b := by
  unfold quorem
  dsimp only
  split
  · intro _; rfl
  · split
    · split
      · intro h; simp at h
      · intro h; simp_all <;> omega
    · split
      · intro h; simp at h
      · intro _; rfl

/-- `multadd(b, 10, 0)` of a nonzero `b` is nonzero (in the `b->x[0]`/`b->wds` sense). -/
theorem multadd10_isZero {b : Bigint} (h : b.isZero = false) : (multadd b 10 0).isZero = false := by
  obtain ⟨sg, x⟩ := b
  match x, h with
  | [], h => simp [Bigint.isZero, Bigint.x0, Bigint.wds] at h
  | [d], h =>
    have hd : d ≠ 0 := by simpa [Bigint.isZero, Bigint.x0, Bigint.wds] using h
    simp [multadd, multaddLoop, Bigint.isZero, Bigint.x0, Bigint.wds]
    intro hm
    apply Nat.le_of_not_lt; intro hlt
    rw [Nat.mod_eq_of_lt hlt] at hm
    exact hd (by omega)
  | d :: e :: es, _ => simp [multadd, multaddLoop, Bigint.isZero, Bigint.wds]

/-- The bignum digit loop of dtoa.c:2756-2787 never returns a last `0`: the exit on a zero
rest (:2758-2759) follows a nonzero digit, since a digit `0` leaves `b` as it was, and the
other exits strip or round off. -/
theorem fixedDigits_head (S : Bigint) (ilim : Int) : ∀ (fuel i : Nat) (b : Bigint) (s : List Nat)
    (k : Int) (r : List Nat × Int), Ge48 s → b.isZero = false →
    fixedDigits S ilim fuel i b s k = some r → HeadOK r.1 := by
  intro fuel
  induction fuel with
  | zero => intro i b s k r _ _ h; simp [fixedDigits] at h
  | succ f ih =>
    intro i b s k r hs hb h
    unfold fixedDigits at h
    have hq0 := quorem_q0 b S
    generalize quorem b S = qr at h hq0
    obtain ⟨q, b1⟩ := qr
    simp only at h hq0
    have hs' : Ge48 ((q + 48) :: s) := ge48_cons (by omega) hs
    split at h
    · rename_i hz
      cases h
      simp only [HeadOK, List.head?_cons, ne_eq, Option.some.injEq]
      intro hq
      have hq' : q = 0 := by omega
      rw [hq0 hq', hb] at hz
      cases hz
    · rename_i hz
      have hz' : b1.isZero = false := by simpa using hz
      split at h
      · split at h
        · cases h; exact bumpUp_head _ _ hs'
        · cases h; exact strip_head _
      · exact ih (i + 1) _ _ k r hs' (multadd10_isZero hz') h

/-- The "generate `ilim` digits" quick loop (dtoa.c:2474-2490) exits only through `bump_up`
or the strip of :2484-2485. -/
theorem quickDigits_head (eps : F64) : ∀ (fuel : Nat) (ilim0 : Int) (i : Nat) (u : F64) (s : List Nat)
    (k : Int) (r : List Nat × Int), Ge48 s → quickDigits eps fuel ilim0 i u s k = some r →
    HeadOK r.1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [quickDigits] at h
  | succ f ih =>
    intro ilim0 i u s k r hs h
    unfold quickDigits at h
    simp only at h
    have hs' : Ge48 ((48 + u.truncInt.toNat) :: s) := ge48_cons (by omega) hs
    generalize (48 + u.truncInt.toNat) :: s = s' at h hs'
    generalize F64.sub u (F64.ofInt u.truncInt) = u1 at h
    have fin : (if F64.gt u1 (F64.add dHalf eps) then some (bumpUp s' k)
        else if F64.lt u1 (F64.sub dHalf eps) then some (stripTrailingZeros s', k) else none) = some r →
        HeadOK r.1 := by
      intro h'
      cases g1 : F64.gt u1 (F64.add dHalf eps) <;> cases g2 : F64.lt u1 (F64.sub dHalf eps) <;>
        simp only [g1, g2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at h' <;>
        first | (subst h'; exact bumpUp_head _ _ hs') | (subst h'; exact strip_head _)
    cases hz : u1.isZero <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    · cases hi : ((i : Int) == ilim0) <;> simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      · exact ih _ _ _ _ _ _ hs' h
      · exact fin h
    · simp only [beq_self_eq_true, ↓reduceIte] at h
      exact fin h

/-- The quick path outside the `leftright` modes (dtoa.c:2401-2497 with `leftright == 0`)
returns no last `0`: `one_digit` (`1`), `no_digits` (empty), or the loop above. -/
theorem dtoaQuick_head (u0 : F64) (k0 ilim0 ilim1 nd : Int) (kc : Bool) (r : List Nat × Int)
    (h : dtoaQuick u0 k0 ilim0 ilim1 nd kc = some r) : HeadOK r.1 := by
  unfold dtoaQuick at h
  generalize quickScale u0 k0 = Q at h
  obtain ⟨u1, ie1⟩ := Q
  simp only at h
  have tail : ∀ (u2 : F64) (ieps : Nat) (ilim k : Int),
      (let eps0 := F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7)
       let eps1 := setWord0 eps0 (word0 eps0 + 2 ^ 32 - (P - 1) * Exp_msk1)
       if ilim == 0 then
         let u3 := F64.sub u2 (F64.ofInt 5)
         if F64.gt u3 eps1 then some ([49], k + 1)
         else if F64.lt u3 eps1.neg then some ([], -1 - nd)
         else none
       else
         let eps2 := F64.mul eps1 (tens (ilim - 1).toNat)
         quickDigits eps2 (ilim.toNat + 1) ilim 1 u2 [] k) = some r → HeadOK r.1 := by
    intro u2 ieps ilim k ht
    simp only at ht
    split at ht
    · split at ht
      · cases ht; exact headOK_one
      · split at ht
        · cases ht; exact headOK_nil
        · cases ht
    · exact quickDigits_head _ _ _ _ _ _ _ _ ge48_nil ht
  by_cases hc : (kc && F64.lt u1 d1 && decide (0 < ilim0)) = true
  · rw [if_pos hc] at h
    by_cases hil : ilim1 ≤ 0
    · rw [if_pos hil] at h; simp at h
    · rw [if_neg hil] at h
      exact tail _ _ _ _ h
  · rw [if_neg hc] at h
    exact tail _ _ _ _ h

/-! ## The bignum digit loop -/

open Dt in
/-- The digit loop of dtoa.c:2756-2787 rounds half to even. Entering step `i` with digits `s`
already written and `b / S < 10`, with `n` more steps to go to `ilim`, the result is
`M * 10 ** (k + 1 - ilim)` with `M` the half-even rounding of `(10 * s + b / S) * 10 ** n`. -/
theorem fixedDigits_val {S : Bigint} (hS : Normal S) (h27 : 2 ^ 27 ≤ S.top) (h28 : S.top < 2 ^ 28)
    (ilim : Int) : ∀ (n fuel i : Nat) (b : Bigint) (s : List Nat) (k : Int), n < fuel →
    Limbs32 b.x → (b.wds ≤ 1 ∨ b.top ≠ 0) → b.val < 10 * S.val → AllDig s →
    s.length + 1 = i → ilim = (i : Int) + n →
    ∃ r, fixedDigits S ilim fuel i b s k = some r ∧ AllDig r.1 ∧ ∃ M : Int,
      outVal r = (M : Rat) * (10 : Rat) ^ (k + 1 - ilim) ∧
      IsRoundHalfEven ((((revVal s * 10 : Nat) : Rat) + (b.val : Rat) / (S.val : Rat)) *
        (10 : Rat) ^ (n : Int)) M := by
  have hSpos : 0 < S.val := val_pos_of_top hS.limbs (by omega)
  intro n
  induction n with
  | zero =>
    intro fuel i b s k hf hl ht hb hs hi hil
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold fixedDigits
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨hq1, hv, hl1, ht1⟩ := hq
    simp only at hq1 hv hl1 ht1 ⊢
    have hq10 : q < 10 := by rw [hq1]; exact (Nat.div_lt_iff_lt_mul hSpos).2 (by omega)
    have hdig : isDigit (q + 48) = true := by simp [isDigit]; omega
    have hs' := allDig_cons hdig hs
    have hrv : revVal ((q + 48) :: s) = revVal s * 10 + q := by
      simp only [revVal]; omega
    have hsplit := div_split b.val S.val hSpos
    rw [← hq1, ← hv] at hsplit
    have hT : (((revVal s * 10 : Nat) : Rat) + (b.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ ((0 : Nat) : Int)
        = (((revVal ((q + 48) :: s) : Nat) : Int) : Rat) + (b1.val : Rat) / (S.val : Rat) := by
      rw [hsplit, hrv]; simp only [Int.natCast_zero, Rat.zpow_zero, Rat.mul_one]; push_cast; grind
    have hlen : k + 1 - (((q + 48) :: s).length : Int) = k + 1 - ilim := by simp; omega
    have hB1 : b1.val < S.val := by rw [hv]; exact Nat.mod_lt _ hSpos
    split
    · rename_i hz
      have h0 := val0_of_isZero hz
      refine ⟨_, rfl, hs', (revVal ((q + 48) :: s) : Int), ?_, ?_⟩
      · simp only [outVal]; rw [hlen]; push_cast; rfl
      · have z : ((0 : Nat) : Rat) / (S.val : Rat) = 0 := by rw [Rat.div_def]; simp
        rw [hT, h0, z, Rat.add_zero]; exact rhe_exact _
    · rename_i hz
      have hz' : b1.isZero = false := by simpa using hz
      have hil' : ilim ≤ (i : Int) := by omega
      simp only [hil', decide_true, ↓reduceIte]
      have hb1n := normal_of_nonzero hl1 ht1 hz'
      have hb2n := lshift_normal hb1n 1
      have hb2v : (lshift b1 1).val = 2 * b1.val := by
        rw [lshiftValue_proven _ _ hl1]; omega
      obtain ⟨c1, c2, c3⟩ := cmpSpec_proven (lshift b1 1) S hb2n hS
      rw [hb2v] at c1 c2 c3
      obtain ⟨hup, hdn⟩ := rhe_step (revVal ((q + 48) :: s) : Int) b1.val S.val hSpos hB1
      have hpar : ((revVal ((q + 48) :: s) : Nat) : Int) % 2 = 1 ↔ (q + 48) % 2 = 1 := by
        rw [hrv]; omega
      split
      · rename_i hc
        have hc' : S.val < 2 * b1.val ∨ (2 * b1.val = S.val ∧ ((revVal ((q + 48) :: s) : Nat) : Int) % 2 = 1) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with hc | ⟨hc, hd⟩
          · left; exact c3.1 hc
          · right; exact ⟨c2.1 hc, hpar.2 hd⟩
        refine ⟨_, rfl, (D2.bumpUp_ok _ k (by simp) hs').1, (revVal ((q + 48) :: s) : Int) + 1, ?_, ?_⟩
        · rw [bumpUp_val _ k (by simp) hs', hlen]; push_cast; rfl
        · rw [hT]; exact hup hc'
      · rename_i hc
        have hc' : ¬ (S.val < 2 * b1.val ∨ (2 * b1.val = S.val ∧ ((revVal ((q + 48) :: s) : Nat) : Int) % 2 = 1)) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
            not_and] at hc
          intro h
          rcases h with h | ⟨h1, h2⟩
          · exact hc.1 (c3.2 h)
          · exact hc.2 (c2.2 h1) (hpar.1 h2)
        refine ⟨_, rfl, (D2.strip_ok _ hs').1, (revVal ((q + 48) :: s) : Int), ?_, ?_⟩
        · rw [strip_val]; simp only [outVal]; rw [hlen]; push_cast; rfl
        · rw [hT]; exact hdn hc'
  | succ n ih =>
    intro fuel i b s k hf hl ht hb hs hi hil
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold fixedDigits
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨hq1, hv, hl1, ht1⟩ := hq
    simp only at hq1 hv hl1 ht1 ⊢
    have hq10 : q < 10 := by rw [hq1]; exact (Nat.div_lt_iff_lt_mul hSpos).2 (by omega)
    have hdig : isDigit (q + 48) = true := by simp [isDigit]; omega
    have hs' := allDig_cons hdig hs
    have hrv : revVal ((q + 48) :: s) = revVal s * 10 + q := by
      simp only [revVal]; omega
    have hsplit := div_split b.val S.val hSpos
    rw [← hq1, ← hv] at hsplit
    have hB1 : b1.val < S.val := by rw [hv]; exact Nat.mod_lt _ hSpos
    have hT : (((revVal s * 10 : Nat) : Rat) + (b.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int)
        = ((revVal ((q + 48) :: s) : Nat) + (b1.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int) := by
      rw [hsplit, hrv]; push_cast; grind
    split
    · rename_i hz
      have h0 := val0_of_isZero hz
      refine ⟨_, rfl, hs', (revVal ((q + 48) :: s) : Int) * ((10 ^ (n + 1) : Nat) : Int), ?_, ?_⟩
      · simp only [outVal]
        rw [t10_eq (show k + 1 - (((q + 48) :: s).length : Int) = ((n + 1 : Nat) : Int) + (k + 1 - ilim) by
          simp; omega), t10_add, Rat.zpow_natCast]
        push_cast; grind
      · have z : ((0 : Nat) : Rat) / (S.val : Rat) = 0 := by rw [Rat.div_def]; simp
        rw [hT, h0, z, Rat.add_zero]
        apply rhe_of_eq; rw [Rat.zpow_natCast]; push_cast; rfl
    · have hil' : ¬ (ilim ≤ (i : Int)) := by omega
      simp only [hil', decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨sl, st⟩ := multadd_shape hl1 ht1
      obtain ⟨r, hr, hd, M, hM1, hM2⟩ := ih f (i + 1) (multadd b1 10 0) ((q + 48) :: s) k (by omega) sl st
        (by rw [multadd_val]; omega) hs' (by simp; omega) (by omega)
      refine ⟨r, hr, hd, M, hM1, ?_⟩
      rw [hT]
      rw [multadd_val] at hM2
      have e : (((revVal ((q + 48) :: s) * 10 : Nat) : Rat) + ((b1.val * 10 + 0 : Nat) : Rat) / (S.val : Rat)) *
          (10 : Rat) ^ ((n : Nat) : Int) =
          ((revVal ((q + 48) :: s) : Nat) + (b1.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int) := by
        rw [t10_eq (show ((n + 1 : Nat) : Int) = 1 + ((n : Nat) : Int) by omega), t10_add, t10_one]
        push_cast
        rw [Rat.div_def, Rat.div_def]
        grind
      rw [← e]; exact hM2

/-! ## The small-integer loop -/

open D2 in
/-- The small-integer loop of dtoa.c:2510-2539 rounds half to even. `u` and `ds` hold the
integers `U < 10 * D` and `D < 2 ** 48`, so every `dval` operation is exact; the loop runs `n`
more steps to `ilim`, or stops early once the rest is zero, which happens within the fuel when
`D` divides `U * 10 ** m` for some `m` below it. -/
theorem smallIntDigits_val {ds : F64} {D : Nat} (hd : HasVal ds (D : Rat)) (hD1 : 1 ≤ D)
    (hD48 : D < 2 ^ 48) (ilim : Int) :
    ∀ (n fuel i : Nat) (u : F64) (s : List Nat) (k : Int) (U : Nat),
    (n < fuel ∨ ∃ m, m < fuel ∧ D ∣ U * 10 ^ m) →
    HasVal u (U : Rat) → U < 10 * D → AllDig s → s.length + 1 = i → ilim = (i : Int) + n →
    AllDig (smallIntDigits ds ilim fuel i u s k).1 ∧
    ∃ M : Int, outVal (smallIntDigits ds ilim fuel i u s k) = (M : Rat) * (10 : Rat) ^ (k + 1 - ilim) ∧
      IsRoundHalfEven ((((revVal s * 10 : Nat) : Rat) + (U : Rat) / (D : Rat)) * (10 : Rat) ^ (n : Int)) M := by
  have hDpos : 0 < D := by omega
  intro n
  induction n with
  | zero =>
    intro fuel i u s k U hf hu hU hs hi hil
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by rcases hf with h | ⟨m, h, -⟩ <;> omega⟩
    simp only [smallIntDigits]
    rw [smallInt_step hu hd hD1 hD48 hU]
    have hL : U / D < 10 := (Nat.div_lt_iff_lt_mul hDpos).2 (by omega)
    have hsplit := div_split U D hDpos
    have hmod : U % D = U - U / D * D := by have := Nat.div_add_mod U D; rw [Nat.mul_comm] at this; omega
    have hB1 : U % D < D := Nat.mod_lt _ hDpos
    generalize hLL : U / D = L at hL hsplit hmod ⊢
    generalize hBB : U % D = B1 at hsplit hmod hB1
    have hLD : HasVal (F64.mul (F64.ofInt (L : Int)) ds) ((L : Rat) * (D : Rat)) :=
      mul_hasVal (nat_hasVal_ofInt L (by omega)) hd (N := L * D) (e := 0)
        (by have := Nat.mul_le_mul_right D (show L ≤ 9 by omega); omega) (by decide)
        (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; rfl)
    have hLDle : L * D ≤ U := by rw [← hLL]; exact Nat.div_mul_le_self U D
    have h1 : HasVal (F64.sub u (F64.mul (F64.ofInt (L : Int)) ds)) ((B1 : Nat) : Rat) := by
      have := sub_hasVal hu hLD (N := B1) (e := 0) (by omega) (by decide) (by decide) (by
        rw [pw_zero, Rat.mul_one]
        have : B1 + L * D = U := by omega
        have : ((B1 : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
        grind)
      obtain ⟨a, b⟩ := this
      refine ⟨a, ?_⟩
      rw [b]
      have : B1 + L * D = U := by omega
      have : ((B1 : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
      grind
    have hdig : isDigit (48 + (L : Int).toNat) = true := by simp [isDigit]; omega
    have hs' := allDig_cons hdig hs
    have hrv : revVal ((48 + (L : Int).toNat) :: s) = revVal s * 10 + L := by
      simp only [revVal]; omega
    have hT : (((revVal s * 10 : Nat) : Rat) + (U : Rat) / (D : Rat)) * (10 : Rat) ^ ((0 : Nat) : Int)
        = (((revVal ((48 + (L : Int).toNat) :: s) : Nat) : Int) : Rat) + (B1 : Rat) / (D : Rat) := by
      rw [hsplit, hrv]; simp only [Int.natCast_zero, Rat.zpow_zero, Rat.mul_one]; push_cast; grind
    have hlen : k + 1 - (((48 + (L : Int).toNat) :: s).length : Int) = k + 1 - ilim := by simp; omega
    rw [isZero_of_hasVal h1]
    by_cases hz : B1 = 0
    · have hz' : decide (((B1 : Nat) : Rat) = 0) = true := by simp [hz]
      simp only [hz', ↓reduceIte]
      refine ⟨hs', (revVal ((48 + (L : Int).toNat) :: s) : Int), ?_, ?_⟩
      · simp only [outVal]; rw [hlen]; push_cast; rfl
      · have z : ((0 : Nat) : Rat) / (D : Rat) = 0 := by rw [Rat.div_def]; simp
        rw [hT, hz, z, Rat.add_zero]; exact rhe_exact _
    · have hz' : decide (((B1 : Nat) : Rat) = 0) = false := by
        simp only [decide_eq_false_iff_not]; exact_mod_cast hz
      have hii : ((i : Int) == ilim) = true := by simp; omega
      simp only [hz', hii, Bool.false_eq_true, ↓reduceIte]
      have h2 := add_hasVal h1 h1 (N := 2 * B1) (e := 0) (by omega) (by decide) (by decide)
        (by rw [pw_zero, Rat.mul_one]; push_cast; grind)
      rw [gt_hasVal h2 hd, eq_hasVal h2 hd]
      obtain ⟨hup, hdn⟩ := rhe_step (revVal ((48 + (L : Int).toNat) :: s) : Int) B1 D hDpos hB1
      have hpar : ((revVal ((48 + (L : Int).toNat) :: s) : Nat) : Int) % 2 = 1 ↔ (L : Int) % 2 = 1 := by
        rw [hrv]; omega
      have hgt : (D : Rat) < (B1 : Rat) + (B1 : Rat) ↔ D < 2 * B1 := by
        constructor
        · intro h; have : (D : Rat) < ((2 * B1 : Nat) : Rat) := by push_cast; grind
          exact_mod_cast this
        · intro h; have : (D : Rat) < ((2 * B1 : Nat) : Rat) := by exact_mod_cast h
          push_cast at this; grind
      have heq : (B1 : Rat) + (B1 : Rat) = (D : Rat) ↔ 2 * B1 = D := by
        constructor
        · intro h; have : ((2 * B1 : Nat) : Rat) = (D : Rat) := by push_cast; grind
          exact_mod_cast this
        · intro h; have : ((2 * B1 : Nat) : Rat) = (D : Rat) := by exact_mod_cast h
          push_cast at this; grind
      split
      · rename_i hc
        have hc' : D < 2 * B1 ∨ (2 * B1 = D ∧ ((revVal ((48 + (L : Int).toNat) :: s) : Nat) : Int) % 2 = 1) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with hc | ⟨hc, hd⟩
          · left; exact hgt.1 hc
          · right; exact ⟨heq.1 hc, hpar.2 hd⟩
        refine ⟨(D2.bumpUp_ok _ k (by simp) hs').1, (revVal ((48 + (L : Int).toNat) :: s) : Int) + 1, ?_, ?_⟩
        · rw [bumpUp_val _ k (by simp) hs', hlen]; push_cast; rfl
        · rw [hT]; exact hup hc'
      · rename_i hc
        have hc' : ¬ (D < 2 * B1 ∨ (2 * B1 = D ∧ ((revVal ((48 + (L : Int).toNat) :: s) : Nat) : Int) % 2 = 1)) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
            not_and] at hc
          intro h
          rcases h with h | ⟨h1, h2⟩
          · exact hc.1 (hgt.2 h)
          · exact hc.2 (heq.2 h1) (hpar.1 h2)
        refine ⟨(D2.strip_ok _ hs').1, (revVal ((48 + (L : Int).toNat) :: s) : Int), ?_, ?_⟩
        · have := strip_val ((48 + (L : Int).toNat) :: s) k
          unfold stripTrailingZeros at this
          rw [this]; simp only [outVal]; rw [hlen]; push_cast; rfl
        · rw [hT]; exact hdn hc'
  | succ n ih =>
    intro fuel i u s k U hf hu hU hs hi hil
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by rcases hf with h | ⟨m, h, -⟩ <;> omega⟩
    simp only [smallIntDigits]
    rw [smallInt_step hu hd hD1 hD48 hU]
    have hL : U / D < 10 := (Nat.div_lt_iff_lt_mul hDpos).2 (by omega)
    have hsplit := div_split U D hDpos
    have hmod : U % D = U - U / D * D := by have := Nat.div_add_mod U D; rw [Nat.mul_comm] at this; omega
    have hB1 : U % D < D := Nat.mod_lt _ hDpos
    have hdm := Nat.div_add_mod U D
    generalize hLL : U / D = L at hL hsplit hmod hdm ⊢
    generalize hBB : U % D = B1 at hsplit hmod hB1 hdm
    have hLD : HasVal (F64.mul (F64.ofInt (L : Int)) ds) ((L : Rat) * (D : Rat)) :=
      mul_hasVal (nat_hasVal_ofInt L (by omega)) hd (N := L * D) (e := 0)
        (by have := Nat.mul_le_mul_right D (show L ≤ 9 by omega); omega) (by decide)
        (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; rfl)
    have h1 : HasVal (F64.sub u (F64.mul (F64.ofInt (L : Int)) ds)) ((B1 : Nat) : Rat) := by
      have := sub_hasVal hu hLD (N := B1) (e := 0) (by omega) (by decide) (by decide) (by
        rw [pw_zero, Rat.mul_one]
        have : B1 + L * D = U := by rw [Nat.mul_comm] at hdm; omega
        have : ((B1 : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
        grind)
      obtain ⟨a, b⟩ := this
      refine ⟨a, ?_⟩
      rw [b]
      have : B1 + L * D = U := by rw [Nat.mul_comm] at hdm; omega
      have : ((B1 : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
      grind
    have hdig : isDigit (48 + (L : Int).toNat) = true := by simp [isDigit]; omega
    have hs' := allDig_cons hdig hs
    have hrv : revVal ((48 + (L : Int).toNat) :: s) = revVal s * 10 + L := by
      simp only [revVal]; omega
    have hT : (((revVal s * 10 : Nat) : Rat) + (U : Rat) / (D : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int)
        = ((revVal ((48 + (L : Int).toNat) :: s) : Nat) + (B1 : Rat) / (D : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int) := by
      rw [hsplit, hrv]; push_cast; grind
    rw [isZero_of_hasVal h1]
    by_cases hz : B1 = 0
    · have hz' : decide (((B1 : Nat) : Rat) = 0) = true := by simp [hz]
      simp only [hz', ↓reduceIte]
      refine ⟨hs', (revVal ((48 + (L : Int).toNat) :: s) : Int) * ((10 ^ (n + 1) : Nat) : Int), ?_, ?_⟩
      · simp only [outVal]
        rw [t10_eq (show k + 1 - (((48 + (L : Int).toNat) :: s).length : Int) = ((n + 1 : Nat) : Int) + (k + 1 - ilim) by
          simp; omega), t10_add, Rat.zpow_natCast]
        push_cast; grind
      · have z : ((0 : Nat) : Rat) / (D : Rat) = 0 := by rw [Rat.div_def]; simp
        rw [hT, hz, z, Rat.add_zero]
        apply rhe_of_eq; rw [Rat.zpow_natCast]; push_cast; rfl
    · have hz' : decide (((B1 : Nat) : Rat) = 0) = false := by
        simp only [decide_eq_false_iff_not]; exact_mod_cast hz
      have hii : ((i : Int) == ilim) = false := by simp; omega
      simp only [hz', hii, Bool.false_eq_true, ↓reduceIte]
      have h10 := mul_hasVal h1 (nat_hasVal_ofInt 10 (by decide)) (N := 10 * B1) (e := 0)
        (by omega) (by decide) (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; grind)
      have h10' : HasVal ((u.sub ((ofInt (L : Int)).mul ds)).mul (ofInt 10)) (((B1 * 10 : Nat) : Rat)) := by
        obtain ⟨t1, t2⟩ := h10
        exact ⟨t1, by
          have t2' : ((u.sub ((ofInt (L : Int)).mul ds)).mul (ofInt 10)).toRat = ((B1 : Nat) : Rat) * ((10 : Nat) : Rat) := t2
          rw [t2']; push_cast; rfl⟩
      have hf' : n < f ∨ ∃ m, m < f ∧ D ∣ (B1 * 10) * 10 ^ m := by
        rcases hf with h | ⟨m, hm, hdv⟩
        · left; omega
        · right
          cases m with
          | zero =>
            exfalso; apply hz
            simp only [Nat.pow_zero, Nat.mul_one] at hdv
            rw [← hBB]; exact Nat.mod_eq_zero_of_dvd hdv
          | succ m =>
            refine ⟨m, by omega, ?_⟩
            have e : U * 10 ^ (m + 1) = D * (L * 10 ^ (m + 1)) + (B1 * 10) * 10 ^ m := by
              rw [← hdm, Nat.pow_succ]
              simp only [Nat.add_mul, Nat.mul_assoc]
              rw [Nat.mul_comm 10 (10 ^ m)]
            rw [e] at hdv
            exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hdv
      obtain ⟨hd, M, hM1, hM2⟩ := ih f (i + 1) _ ((48 + (L : Int).toNat) :: s) k (B1 * 10) hf' h10'
        (by omega) hs' (by simp; omega) (by omega)
      refine ⟨hd, M, hM1, ?_⟩
      rw [hT]
      have e : (((revVal ((48 + (L : Int).toNat) :: s) * 10 : Nat) : Rat) + ((B1 * 10 : Nat) : Rat) / (D : Rat)) *
          (10 : Rat) ^ ((n : Nat) : Int) =
          ((revVal ((48 + (L : Int).toNat) :: s) : Nat) + (B1 : Rat) / (D : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int) := by
        rw [t10_eq (show ((n + 1 : Nat) : Int) = 1 + ((n : Nat) : Int) by omega), t10_add, t10_one]
        push_cast
        rw [Rat.div_def, Rat.div_def]
        grind
      rw [← e]; exact hM2

open D2 in
/-- The small-integer loop (dtoa.c:2510-2539) returns no last `0`, for every `ilim`: the
`!dval(&u)` exit (:2514-2516) follows a nonzero digit (a digit `0` leaves the integer
`u = U > 0` as it was), and the `i == ilim` exit bumps or strips (:2517-2537). It stops on a
zero rest within the fuel when `D` divides `U * 10 ** m` for some `m` below it. -/
theorem smallInt_head {ds : F64} {D : Nat} (hd : HasVal ds (D : Rat)) (hD1 : 1 ≤ D)
    (hD48 : D < 2 ^ 48) (ilim : Int) :
    ∀ (fuel i : Nat) (u : F64) (s : List Nat) (k : Int) (U m : Nat),
    m < fuel → D ∣ U * 10 ^ m → HasVal u (U : Rat) → 0 < U → U < 10 * D → Ge48 s →
    HeadOK (smallIntDigits ds ilim fuel i u s k).1 := by
  have hDpos : 0 < D := by omega
  intro fuel
  induction fuel with
  | zero => intro i u s k U m hm; omega
  | succ f ih =>
    intro i u s k U m hm hdv hu hU0 hU hs
    simp only [smallIntDigits]
    rw [smallInt_step hu hd hD1 hD48 hU]
    have hL : U / D < 10 := (Nat.div_lt_iff_lt_mul hDpos).2 (by omega)
    have hB1 : U % D < D := Nat.mod_lt _ hDpos
    have hdm := Nat.div_add_mod U D
    generalize hLL : U / D = L at hL hdm ⊢
    generalize hBB : U % D = B1 at hB1 hdm
    have hLD : HasVal (F64.mul (F64.ofInt (L : Int)) ds) ((L : Rat) * (D : Rat)) :=
      mul_hasVal (nat_hasVal_ofInt L (by omega)) hd (N := L * D) (e := 0)
        (by have := Nat.mul_le_mul_right D (show L ≤ 9 by omega); omega) (by decide)
        (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; rfl)
    have h1 : HasVal (F64.sub u (F64.mul (F64.ofInt (L : Int)) ds)) ((B1 : Nat) : Rat) := by
      have := sub_hasVal hu hLD (N := B1) (e := 0) (by omega) (by decide) (by decide) (by
        rw [pw_zero, Rat.mul_one]
        have : B1 + L * D = U := by rw [Nat.mul_comm] at hdm; omega
        have : ((B1 : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
        grind)
      obtain ⟨a, b⟩ := this
      refine ⟨a, ?_⟩
      rw [b]
      have : B1 + L * D = U := by rw [Nat.mul_comm] at hdm; omega
      have : ((B1 : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
      grind
    have hs' : Ge48 ((48 + (L : Int).toNat) :: s) := ge48_cons (by omega) hs
    rw [isZero_of_hasVal h1]
    by_cases hz : B1 = 0
    · have hz' : decide (((B1 : Nat) : Rat) = 0) = true := by simp [hz]
      simp only [hz', ↓reduceIte]
      have hL1 : 1 ≤ L := by
        rcases Nat.eq_zero_or_pos L with h | h
        · rw [h, hz] at hdm; omega
        · exact h
      simp only [HeadOK, List.head?_cons, ne_eq, Option.some.injEq]
      omega
    · have hz' : decide (((B1 : Nat) : Rat) = 0) = false := by
        simp only [decide_eq_false_iff_not]; exact_mod_cast hz
      simp only [hz', Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · exact bumpUp_head _ _ hs'
        · exact strip_head ((48 + (L : Int).toNat) :: s)
      · have h10 := mul_hasVal h1 (nat_hasVal_ofInt 10 (by decide)) (N := 10 * B1) (e := 0)
          (by omega) (by decide) (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; grind)
        have h10' : HasVal ((u.sub ((ofInt (L : Int)).mul ds)).mul (ofInt 10)) (((B1 * 10 : Nat) : Rat)) := by
          obtain ⟨t1, t2⟩ := h10
          exact ⟨t1, by
            have t2' : ((u.sub ((ofInt (L : Int)).mul ds)).mul (ofInt 10)).toRat =
              ((B1 : Nat) : Rat) * ((10 : Nat) : Rat) := t2
            rw [t2']; push_cast; rfl⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
          cases m with
          | zero =>
            exfalso; apply hz
            simp only [Nat.pow_zero, Nat.mul_one] at hdv
            rw [← hBB]; exact Nat.mod_eq_zero_of_dvd hdv
          | succ m => exact ⟨m, rfl⟩
        have hf' : D ∣ (B1 * 10) * 10 ^ m' := by
          have e : U * 10 ^ (m' + 1) = D * (L * 10 ^ (m' + 1)) + (B1 * 10) * 10 ^ m' := by
            rw [← hdm, Nat.pow_succ]
            simp only [Nat.add_mul, Nat.mul_assoc]
            rw [Nat.mul_comm 10 (10 ^ m')]
          rw [e] at hdv
          exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hdv
        exact ih (i + 1) _ ((48 + (L : Int).toNat) :: s) k (B1 * 10) m' (by omega) hf' h10'
          (by omega) (by omega) hs'

/-! ## No digits, or a single `1` (mode 3 with `ilim <= 0`) -/

/-- `ilim < 0`: `x * 10 ** ndigits` is below `1/10`, so it rounds to `0`. -/
theorem fcvt_neg (B Sv : Nat) (hS : 0 < Sv) (hB : B < 10 * Sv) {ilim : Int} (hil : ilim < 0) :
    IsRoundHalfEven ((B : Rat) / (Sv : Rat) * (10 : Rat) ^ (ilim - 1)) 0 := by
  have hSp : (0 : Rat) < (Sv : Rat) := by exact_mod_cast hS
  have hSne : (Sv : Rat) ≠ 0 := Rat.ne_of_gt hSp
  have hY0 : 0 ≤ (B : Rat) / (Sv : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (Rat.inv_pos.2 hSp))
  have hY1 : (B : Rat) / (Sv : Rat) < 10 := by
    have h : (B : Rat) < 10 * (Sv : Rat) := by exact_mod_cast hB
    apply Rat.not_le.1; intro c
    have := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt hSp)
    rw [Rat.div_mul_cancel hSne] at this
    exact absurd h (Rat.not_lt.2 this)
  have hp := Dk.ten_le (show ilim - 1 ≤ -2 by omega)
  have hp2 : (10 : Rat) ^ (-2 : Int) = 1 / 100 := by decide +kernel
  rw [hp2] at hp
  have hp0 := t10_pos (ilim - 1)
  generalize (B : Rat) / (Sv : Rat) = Y at hY0 hY1
  generalize (10 : Rat) ^ (ilim - 1) = P at hp hp0
  have h1 : Y * P ≤ Y * (1 / 100) := Rat.mul_le_mul_of_nonneg_left hp hY0
  have h2 : Y * (1 / 100) < 1 / 10 := by grind
  have h3 : 0 ≤ Y * P := Rat.mul_nonneg hY0 (Rat.le_of_lt hp0)
  unfold IsRoundHalfEven
  have e : Y * P - ((0 : Int) : Rat) = Y * P := by rw [Rat.intCast_zero]; grind
  rw [e, abs_of_nonneg h3]
  exact ⟨by grind, fun h => by grind⟩

/-- `ilim = 0`: `x * 10 ** ndigits = (B / Sv) / 10` rounds to `1` exactly when `B > 5 * Sv`
(a tie rounds to the even `0`). -/
theorem fcvt_zero (B Sv : Nat) (hS : 0 < Sv) (hB : B < 10 * Sv) :
    (B ≤ 5 * Sv → IsRoundHalfEven ((B : Rat) / (Sv : Rat) * (10 : Rat) ^ ((0 : Int) - 1)) 0) ∧
    (¬ B ≤ 5 * Sv → IsRoundHalfEven ((B : Rat) / (Sv : Rat) * (10 : Rat) ^ ((0 : Int) - 1)) 1) := by
  obtain ⟨hup, hdn⟩ := rhe_step 0 B (10 * Sv) (by omega) hB
  have hSne : (Sv : Rat) ≠ 0 := by
    have : (0 : Rat) < (Sv : Rat) := by exact_mod_cast hS
    exact Rat.ne_of_gt this
  have e : (B : Rat) / (Sv : Rat) * (10 : Rat) ^ ((0 : Int) - 1) =
      ((0 : Int) : Rat) + (B : Rat) / ((10 * Sv : Nat) : Rat) := by
    have h10 : (10 : Rat) ^ ((0 : Int) - 1) = 1 / 10 := by decide +kernel
    rw [h10]; push_cast
    rw [Rat.div_def (B : Rat) (10 * (Sv : Rat)), Rat.inv_mul_rev (10 : Rat) (Sv : Rat)]
    grind
  rw [e]
  constructor
  · intro h; apply hdn; intro c; rcases c with c | ⟨c, d⟩
    · omega
    · simp at d
  · intro h; have := hup (Or.inl (by omega)); simpa using this

theorem outVal_nil (k : Int) : outVal ([], k) = ((0 : Int) : Rat) * (10 : Rat) ^ (k + 1) := by
  simp [outVal, revVal]

theorem outVal_one (k : Int) : outVal ([49], k + 1) = ((1 : Int) : Rat) * (10 : Rat) ^ (k + 1) := by
  simp only [outVal, revVal, List.length_cons, List.length_nil]
  rw [t10_eq (show k + 1 + 1 - ((0 + 1 : Nat) : Int) = k + 1 by omega)]
  simp

/-! ## The multiple-precision path in mode 3 -/

open Dt D2 in
/-- The multiple-precision path, dtoa.c:2543-2787, in mode 3 (`leftright == 0`): when
`X = b0 * 5 ** b5 * 2 ** (b2 - s2) / 5 ** s5` is below 10, it returns `M * 10 ** (k0 + 1 - ilim0)`
with `M` the half-even rounding of `X * 10 ** (ilim0 - 1)`, through the `k_check` fix-up
(dtoa.c:2631-2642), the no-digit and one-digit cases (:2645-2663) and the digit loop. -/
theorem dtoaBig3_val (u : F64) (b0 : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (b20 s20 : Int) (b5 s5 : Nat) (k0 ilim0 nd : Int) (hb0 : Normal b0)
    (hb20 : 0 ≤ b20) (hs20 : 0 ≤ s20) (hs5 : s5 ≤ 1000) (hb5 : b5 < 1024)
    (hlt : ((b0.val * 5 ^ b5 : Nat) : Rat) * pw (b20 - s20) < 10 * ((5 ^ s5 : Nat) : Rat))
    (hil : ilim0 ≤ 1300) :
    ∃ r, dtoaBig u 3 b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 (ilim0 - 1) nd = some r ∧
      AllDig r.1 ∧ (0 < b0.val → HeadOK r.1) ∧ ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (k0 + 1 - ilim0) ∧
      IsRoundHalfEven (((b0.val * 5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) *
        (10 : Rat) ^ (ilim0 - 1)) M := by
  unfold dtoaBig
  simp only [show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 3) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false, Bool.and_true]
  have e5 : (if 0 < b5 then (pow5mult b0 b5, i2b 1) else (b0, i2b 1)) =
      ((if 0 < b5 then pow5mult b0 b5 else b0), i2b 1) := by split <;> rfl
  rw [e5]
  simp only
  have hb1n : Normal (if 0 < b5 then pow5mult b0 b5 else b0) := by
    split
    · exact pow5mult_normal hb0 hb5
    · exact hb0
  have hb1v : (if 0 < b5 then pow5mult b0 b5 else b0).val = b0.val * 5 ^ b5 := by
    split
    · exact pow5multValue_proven _ _ hb5
    · rename_i h; rw [show b5 = 0 by omega]; simp
  have hb1p : 0 < b0.val → 0 < (if 0 < b5 then pow5mult b0 b5 else b0).val := fun h => by
    rw [hb1v]; exact Nat.mul_pos h (Nat.pow_pos (by decide))
  generalize (if 0 < b5 then pow5mult b0 b5 else b0) = b1 at hb1n hb1v hb1p ⊢
  rw [← hb1v] at hlt ⊢
  clear hb1v hb0
  have hT : ∀ T : Int × Int × Int,
      (if (decide (0 < b20) && decide (0 < s20)) = true then
        (b20 - min b20 s20, b20 - min b20 s20, s20 - min b20 s20) else (b20, b20, s20)) = T →
      0 ≤ T.1 ∧ 0 ≤ T.2.2 ∧ T.1 - T.2.2 = b20 - s20 ∧ T.2.2 ≤ s20 := by
    intro T hT; subst hT; split <;> simp <;> omega
  generalize hTT : (if (decide (0 < b20) && decide (0 < s20)) = true then
        (b20 - min b20 s20, b20 - min b20 s20, s20 - min b20 s20) else (b20, b20, s20)) = T
  obtain ⟨hb23, hs23, hd23, hs23le⟩ := hT T hTT
  obtain ⟨b23, m21, s23⟩ := T
  simp only at hb23 hs23 hd23 hs23le ⊢
  obtain ⟨hS1n, h27, h28, hS1v⟩ := S_norm s5 (by omega) s23 hs23
  generalize (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)) = S1 at hS1n h27 h28 hS1v ⊢
  have hD32 := (dshiftSpec_proven (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23).1
  generalize dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 = D at hS1v hD32 ⊢
  have hb2n : Normal (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1) := by
    split
    · exact lshift_normal hb1n _
    · exact hb1n
  have hb2v : (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1).val =
      b1.val * 2 ^ (b23 + (D : Int)).toNat := by
    split
    · exact lshiftValue_proven _ _ hb1n.limbs
    · rename_i h; rw [show (b23 + (D : Int)).toNat = 0 by omega]; simp
  generalize (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1) = b2 at hb2n hb2v ⊢
  have hb2p : 0 < b0.val → 0 < b2.val := fun h => by
    rw [hb2v]; exact Nat.mul_pos (hb1p h) (Nat.two_pow_pos _)
  have hSpos : 0 < S1.val := by rw [hS1v]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  -- `b2 / S1 = X`
  have hX : (b2.val : Rat) / (S1.val : Rat) = (b1.val : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) := by
    rw [hb2v, hS1v]
    have e1 : ((b1.val * 2 ^ (b23 + (D : Int)).toNat : Nat) : Rat) =
        (b1.val : Rat) * pw (b20 - s20) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add]
      congr 2; omega
    have e2 : ((5 ^ s5 * 2 ^ (s23 + (D : Int)).toNat : Nat) : Rat) =
        ((5 ^ s5 : Nat) : Rat) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [pw_natCast]; push_cast; rfl
    rw [e1, e2]
    have hp := pw_pos ((s23 + (D : Int)).toNat : Int)
    have hpne : pw ((s23 + (D : Int)).toNat : Int) ≠ 0 := Rat.ne_of_gt hp
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    grind
  have hlt2 : b2.val < 10 * S1.val := by
    rw [hb2v, hS1v]
    have e1 : ((b1.val * 2 ^ (b23 + (D : Int)).toNat : Nat) : Rat) =
        (b1.val : Rat) * pw (b20 - s20) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add]
      congr 2; omega
    have e2 : ((10 * (5 ^ s5 * 2 ^ (s23 + (D : Int)).toNat) : Nat) : Rat) =
        10 * ((5 ^ s5 : Nat) : Rat) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [pw_natCast]; push_cast; rw [Rat.mul_assoc]
    have := Rat.mul_lt_mul_of_pos_right hlt (pw_pos ((s23 + (D : Int)).toNat : Int))
    rw [← e1, ← e2] at this
    exact Rat.natCast_lt_natCast.1 this
  rw [← hX]
  have hSne : (S1.val : Rat) ≠ 0 := by
    have : (0 : Rat) < (S1.val : Rat) := by exact_mod_cast hSpos
    exact Rat.ne_of_gt this
  -- the `k_check` fix-up keeps `b / S * 10 ** (ilim - 1)` and `k + 1 - ilim`
  have hQ : ∀ Q : Bigint × Bigint × Int × Int,
      (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, i2b 1, k0 - 1, ilim0 - 1)
        else (b2, i2b 1, k0, ilim0)) = Q →
      Normal Q.1 ∧ Q.1.val < 10 * S1.val ∧ Q.2.2.1 + 1 - Q.2.2.2 = k0 + 1 - ilim0 ∧ Q.2.2.2 ≤ ilim0 ∧
      (Q.1.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ (Q.2.2.2 - 1) =
        (b2.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ (ilim0 - 1) := by
    intro Q hQ; subst hQ
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := ((cmpSpec_proven b2 S1 hb2n hS1n).1).1 h.2
      refine ⟨multadd_normal hb2n (by decide) (by decide), by rw [multadd_val]; omega, by dsimp only; omega,
        by dsimp only; omega, ?_⟩
      dsimp only
      rw [multadd_val, t10_eq (show ilim0 - 1 = 1 + (ilim0 - 1 - 1) by omega), t10_add, t10_one]
      push_cast
      rw [Rat.div_def, Rat.div_def]
      grind
    · exact ⟨hb2n, hlt2, rfl, Int.le_refl _, rfl⟩
  generalize hQQ : (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, i2b 1, k0 - 1, ilim0 - 1)
        else (b2, i2b 1, k0, ilim0)) = Q
  obtain ⟨qn, qv, qk, qil, qY⟩ := hQ Q hQQ
  have hQp : 0 < b2.val → 0 < Q.1.val := by
    rw [← hQQ]
    split
    · intro h; rw [multadd_val]; omega
    · exact id
  obtain ⟨b3, mh, k, ilim⟩ := Q
  simp only at qn qv qk qil qY hQp ⊢
  rw [← qY, ← qk]
  by_cases hneg : ilim ≤ 0
  · simp only [hneg, decide_true, Bool.true_and, ↓reduceIte]
    by_cases hn : ilim < 0
    · simp only [hn, decide_true, ↓reduceIte]
      refine ⟨_, rfl, fun c hc => by simp at hc, fun _ => headOK_nil, 0, ?_, fcvt_neg b3.val S1.val hSpos qv hn⟩
      rw [outVal_nil]; simp
    · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : ilim = 0 := by omega
      subst h0
      obtain ⟨c1, c2, c3⟩ := cmpSpec_proven b3 (multadd S1 5 0) qn (multadd_normal hS1n (by decide) (by decide))
      rw [multadd_val] at c1 c2 c3
      obtain ⟨z0, z1⟩ := fcvt_zero b3.val S1.val hSpos qv
      by_cases hc : cmp b3 (multadd S1 5 0) ≤ 0
      · have hc' : b3.val ≤ 5 * S1.val := by
          rcases Int.lt_or_eq_of_le hc with h | h
          · have := c1.1 h; omega
          · have := c2.1 h; omega
        simp only [hc, ↓reduceIte]
        refine ⟨_, rfl, fun c hc => by simp at hc, fun _ => headOK_nil, 0, ?_, z0 hc'⟩
        rw [outVal_nil]; simp
      · have hc' : ¬ b3.val ≤ 5 * S1.val := by
          intro h; apply hc
          rcases Nat.lt_or_eq_of_le h with h | h
          · exact Int.le_of_lt (c1.2 (by omega))
          · exact Int.le_of_eq (c2.2 (by omega))
        simp only [hc, ↓reduceIte]
        refine ⟨_, rfl, fun c hc => by simp at hc; subst hc; decide, fun _ => headOK_one, 1, ?_, z1 hc'⟩
        rw [outVal_one]; simp
  · simp only [hneg, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n, hn⟩ : ∃ n : Nat, ilim = 1 + n := ⟨(ilim - 1).toNat, by omega⟩
    obtain ⟨r, hr, hd, M, hM1, hM2⟩ := fixedDigits_val hS1n h27 h28 ilim n 1300 1 b3 [] k (by omega)
      qn.limbs (by rcases qn.top with h | h <;> omega) qv (fun c hc => by simp at hc) rfl (by omega)
    refine ⟨r, hr, hd, fun h0 => fixedDigits_head S1 ilim 1300 1 b3 [] k r ge48_nil
      (isZero_false_of_val_pos (hQp (hb2p h0))) hr, M, hM1, ?_⟩
    rw [t10_eq (show ilim - 1 = (n : Int) by omega)]
    have e : ((revVal [] * 10 : Nat) : Rat) = 0 := by simp [revVal]
    rw [e, Rat.zero_add] at hM2
    exact hM2

/-! ## Plumbing: what `_Py_dg_dtoa` hands back, and the scales -/

theorem foldr_revVal : ∀ s : List Nat,
    s.foldr (fun d acc => 10 * acc + (d - 48)) 0 = revVal s
  | [] => rfl
  | d :: s => by simp only [List.foldr_cons, revVal]; rw [foldr_revVal s]

/-- The value `digitsValue` reads off what `finish` builds is `outVal`. -/
theorem digitsValue_eq (r : List Nat × Int) (sign : Bool) :
    digitsValue { digits := r.1.reverse, decpt := r.2 + 1, sign } = outVal r := by
  unfold digitsValue outVal
  simp only [List.foldl_reverse, List.length_reverse]
  rw [foldr_revVal]
  generalize r.2 + 1 - (r.1.length : Int) = e
  split
  · rename_i h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Dk.z10_nat]; simp
  · rename_i h
    obtain ⟨m, hm⟩ : ∃ m : Nat, e = -(m : Int) := ⟨(-e).toNat, by omega⟩
    subst hm
    rw [Rat.mkRat_eq_div, Dk.z10_neg]
    simp only [Int.neg_neg, Int.toNat_natCast]
    rw [Rat.div_def]; push_cast; rfl

theorem digitsValue_zero (sign : Bool) : digitsValue { digits := [48], decpt := 1, sign } = 0 := by
  cases sign <;> decide +kernel

/-- `mode3Limits` does not wrap for the `ndigits` and `k` that occur. -/
theorem mode3_eq {nd k : Int} (h1 : -1000 ≤ nd) (h2 : nd ≤ 1000) (h3 : -1000 ≤ k) (h4 : k ≤ 1000) :
    mode3Limits nd k = (nd + k + 1, nd + k, nd) := by
  have hc : clampNdigits nd = nd := by
    unfold clampNdigits precisionMax
    have c1 : ¬ nd > 2147483647 - 1024 := by omega
    have c2 : ¬ nd < -(2147483647 - 1024) := by omega
    simp only [c1, c2, ↓reduceIte]
  have hw : ∀ n : Int, -2147483648 ≤ n → n < 2147483648 → wrap32 n = n := by
    intro n h1 h2
    unfold wrap32
    have e31 : (2 : Int) ^ 31 = 2147483648 := by decide
    have e32 : (2 : Int) ^ 32 = 4294967296 := by decide
    rw [e31, e32, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have e1 := hw (k + 1) (by omega) (by omega)
  have e2 := hw (nd + (k + 1)) (by omega) (by omega)
  have e3 := hw (nd + (k + 1) - 1) (by omega) (by omega)
  unfold mode3Limits
  simp only [hc, e1, e2, e3, Prod.mk.injEq]
  exact ⟨by omega, by omega, trivial⟩

/-- The ratio `b / S` the multiple-precision path starts from is `x / 10 ** k`. -/
theorem scales_val (bbits : Nat) (be i1 k : Int) (b : Nat) (hi : i1 = be + bbits - 1) :
    ((b * 5 ^ (D2.scalesOf bbits i1 k).2.2.1 : Nat) : Rat) *
      pw ((D2.scalesOf bbits i1 k).1 - (D2.scalesOf bbits i1 k).2.1) /
      ((5 ^ (D2.scalesOf bbits i1 k).2.2.2 : Nat) : Rat) = (b : Rat) * pw be * (10 : Rat) ^ (-k) := by
  have hj : (bbits : Int) - i1 - 1 = -be := by omega
  unfold D2.scalesOf
  simp only [hj]
  have hA : ∀ AB : Int × Int, (if 0 ≤ -be then (0, -be) else (- -be, 0)) = AB → AB.1 - AB.2 = be := by
    intro AB h; subst h; split <;> simp <;> omega
  have a3 := hA _ rfl
  generalize (if 0 ≤ -be then (0, -be) else (- -be, 0)) = AB at a3
  obtain ⟨b2a, s2a⟩ := AB
  simp only at a3 ⊢
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp only [Int.toNat_natCast]
    rw [show b2a - (s2a + (m : Int)) = be + -(m : Int) by omega, pw_add, Dk.z10_neg, pw_neg, pw_natCast]
    have e10 : ((10 ^ m : Nat) : Rat) = ((5 ^ m : Nat) : Rat) * ((2 ^ m : Nat) : Rat) := by
      rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]; push_cast; rfl
    rw [e10, Rat.inv_mul_rev, Rat.div_def]
    grind
  · simp only [hk, ↓reduceIte, Nat.pow_zero]
    obtain ⟨m, hm⟩ : ∃ m : Nat, k = -(m : Int) := ⟨(-k).toNat, by omega⟩
    subst hm
    simp only [Int.neg_neg, Int.toNat_natCast]
    rw [show b2a - -(m : Int) - s2a = be + (m : Int) by omega, pw_add, Dk.z10_nat, pw_natCast]
    have e10 : ((10 ^ m : Nat) : Rat) = ((5 ^ m : Nat) : Rat) * ((2 ^ m : Nat) : Rat) := by
      rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]; push_cast; rfl
    rw [e10, Rat.div_def]
    push_cast
    grind

/-! ## The tail of `_Py_dg_dtoa`: the small-integer loop or the bignum path -/

open D2 Dt in
/-- `bigPathV` in mode 3 (dtoa.c:2501-2787) rounds half to even, for `x = b * 2 ** be` below
`10 ** (k + 1)`, the `ilim = ndigits + k + 1` of mode 3, and `ilim <= 1300` (the fuel of the
digit loop). -/
theorem bigPath3_val (x : F64) (b : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (i1 k nd : Int) (sign : Bool) (uf : x.isFinite = true) (hDn : Normal b)
    (hxv : x.toRat = (b.val : Rat) * pw be) (hK : x.toRat < (10 : Rat) ^ (k + 1))
    (ti : i1 = be + bbits - 1) (hbe' : -1074 ≤ be) (hk0 : -324 ≤ k) (hk1 : k ≤ 308)
    (hk2 : 1 ≤ k → -52 ≤ be) (hsm : 0 ≤ be → 0 ≤ k) (hnk : nd + k + 1 ≤ 1300) :
    ∃ r : List Nat × Int, bigPathV x 3 b be bbits denorm kc (scalesOf bbits i1 k).1
      (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k
      (nd + k + 1) (nd + k) nd sign = some { digits := r.1.reverse, decpt := r.2 + 1, sign } ∧
      AllDig r.1 ∧ (0 < b.val → HeadOK r.1) ∧ ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (-nd) ∧
        IsRoundHalfEven (x.toRat * (10 : Rat) ^ nd) M := by
  have hexp : (10 : Rat) ^ nd = (10 : Rat) ^ (-k) * (10 : Rat) ^ (nd + k + 1 - 1) := by
    rw [← t10_add]; congr 1; omega
  have hkil : k + 1 - (nd + k + 1) = -nd := by omega
  unfold bigPathV
  by_cases hc : (0 ≤ be && k ≤ Int_max) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hbe, hk14⟩ := hc
    unfold Int_max at hk14
    have hk00 := hsm hbe
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk00
    obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le hbe
    simp only [Int.toNat_natCast]
    obtain ⟨tf', tv'⟩ := tens_exact m (by omega)
    have hD48 : 10 ^ m < 2 ^ 48 := by
      have : 10 ^ m ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hU : x.toRat = ((b.val * 2 ^ E : Nat) : Rat) := by
      rw [hxv, pw_natCast]; push_cast; rfl
    have hUlt : b.val * 2 ^ E < 10 * 10 ^ m := by
      rw [hU, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, Dk.z10_nat] at hK
      have := Rat.natCast_lt_natCast.1 hK
      rw [Nat.pow_succ] at this; omega
    have hDpos : 0 < 10 ^ m := Nat.pow_pos (by decide)
    -- `U / D * 10 ** (ilim - 1)` is `x * 10 ** ndigits`
    have hT : ((b.val * 2 ^ E : Nat) : Rat) / ((10 ^ m : Nat) : Rat) * (10 : Rat) ^ (nd + (m : Int) + 1 - 1) =
        x.toRat * (10 : Rat) ^ nd := by
      rw [hexp, hU, Rat.div_def, ← Dk.z10_neg]; grind
    by_cases hz : (decide (nd < 0) && decide (nd + (m : Int) + 1 ≤ 0)) = true
    · rw [if_pos hz]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      by_cases hneg : nd + (m : Int) + 1 < 0
      · simp only [hneg, decide_true, Bool.true_or, ↓reduceIte]
        refine ⟨([], -1 - nd), rfl, fun c hc => by simp at hc, fun _ => headOK_nil, 0, ?_, ?_⟩
        · rw [outVal_nil]; simp
        · rw [← hT]; exact fcvt_neg _ _ hDpos hUlt hneg
      · have h0 : nd + (m : Int) + 1 = 0 := by omega
        have hneg' : decide (nd + (m : Int) + 1 < 0) = false := by simp; omega
        have h5 : HasVal (F64.mul (F64.ofInt 5) (tens m)) (((5 * 10 ^ m : Nat) : Rat)) := by
          have := mul_hasVal (nat_hasVal_ofInt 5 (by decide)) ⟨tf', tv'⟩ (N := 5 * 10 ^ m) (e := 0)
            (by omega) (by decide) (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; rfl)
          obtain ⟨a, c⟩ := this
          refine ⟨a, ?_⟩
          have c' : ((F64.ofInt 5).mul (tens m)).toRat = ((5 : Nat) : Rat) * ((10 ^ m : Nat) : Rat) := c
          rw [c']; push_cast; rfl
        rw [hneg', Bool.false_or, le_of_finite uf h5.1, h5.2, hU]
        obtain ⟨z0, z1⟩ := fcvt_zero (b.val * 2 ^ E) (10 ^ m) hDpos hUlt
        rw [h0, hU] at hT
        by_cases hle : b.val * 2 ^ E ≤ 5 * 10 ^ m
        · have : decide (((b.val * 2 ^ E : Nat) : Rat) ≤ ((5 * 10 ^ m : Nat) : Rat)) = true := by
            simp only [decide_eq_true_eq]; exact_mod_cast hle
          simp only [this, ↓reduceIte]
          refine ⟨([], -1 - nd), rfl, fun c hc => by simp at hc, fun _ => headOK_nil, 0, ?_, ?_⟩
          · rw [outVal_nil]; simp
          · rw [← hT]; exact z0 hle
        · have : decide (((b.val * 2 ^ E : Nat) : Rat) ≤ ((5 * 10 ^ m : Nat) : Rat)) = false := by
            simp only [decide_eq_false_iff_not]; intro c; exact hle (by exact_mod_cast c)
          simp only [this, Bool.false_eq_true, ↓reduceIte]
          refine ⟨([49], (m : Int) + 1), rfl, fun c hc => by simp at hc; subst hc; decide, fun _ => headOK_one,
            1, ?_, ?_⟩
          · rw [outVal_one, t10_eq (show (m : Int) + 1 = -nd by omega)]
          · rw [← hT]; exact z1 hle
    · rw [if_neg hz]
      have hil : 1 ≤ nd + (m : Int) + 1 := by simp at hz; omega
      obtain ⟨n, hn⟩ : ∃ n : Nat, nd + (m : Int) + 1 = 1 + n := ⟨(nd + m).toNat, by omega⟩
      obtain ⟨hd, M, hM1, hM2⟩ := smallIntDigits_val (D := 10 ^ m) ⟨tf', tv'⟩ (Nat.one_le_pow _ _ (by decide))
        hD48 (nd + (m : Int) + 1) n 40 1 x [] (m : Int) (b.val * 2 ^ E)
        (Or.inr ⟨m, by omega, Nat.dvd_mul_left _ _⟩) ⟨uf, hU⟩ hUlt (fun c hc => by simp at hc) rfl hn
      refine ⟨_, rfl, hd, fun hb0 => smallInt_head ⟨tf', tv'⟩ (Nat.one_le_pow _ _ (by decide)) hD48
        (nd + (m : Int) + 1) 40 1 x [] (m : Int) (b.val * 2 ^ E) m (by omega) (Nat.dvd_mul_left _ _) ⟨uf, hU⟩
        (Nat.mul_pos hb0 (Nat.two_pow_pos _)) hUlt ge48_nil, M, by rw [hM1, hkil], ?_⟩
      rw [← hT, t10_eq (show nd + (m : Int) + 1 - 1 = (n : Int) by omega)]
      have e : ((revVal [] * 10 : Nat) : Rat) = 0 := by simp [revVal]
      rw [e, Rat.zero_add] at hM2
      exact hM2
  · rw [if_neg hc]
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scales_ok bbits be i1 k b.val ti hbe' hk0 (by omega) hk2
      (by rw [← hxv]; exact hK)
    obtain ⟨r, hr, hd, hh, M, hM1, hM2⟩ := dtoaBig3_val x b be bbits denorm kc (scalesOf bbits i1 k).1
      (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k
      (nd + k + 1) nd hDn s1 s2 s4 s5 s6 (by omega)
    rw [show nd + k + 1 - 1 = nd + k by omega] at hr
    rw [hr]
    refine ⟨r, rfl, hd, hh, M, by rw [hM1, hkil], ?_⟩
    rw [scales_val bbits be i1 k b.val ti, ← hxv, Rat.mul_assoc, ← hexp] at hM2
    exact hM2

/-! ## The whole call -/

/-- The floating-point quick path of mode 3 (dtoa.c:2401-2497), when it
returns digits (it falls back to the bignum path when its error test is unsure), returns the
half-even rounding of `x * 10 ** ndigits`, for every `ndigits`. Stated for the `k` and `k_check` that `_Py_dg_dtoa`
computes (dtoa.c:2320-2330) and the `ilim = ndigits + k + 1`, `ilim1 = ilim - 1` of mode 3,
taken when `0 <= ilim <= Quick_max`. -/
def DtoaQuickRounds : Prop :=
  ∀ (x : F64) (nd : Int), x.isFinite = true → x.sign = false → x.isZero = false →
    ∀ (k : Int) (kc : Bool),
    D2.kOf x (D2.tripOf x (d2b x).2.1 (d2b x).2.2).1 (D2.tripOf x (d2b x).2.1 (d2b x).2.2).2.1 = (k, kc) →
    0 ≤ nd + k + 1 → nd + k + 1 ≤ 14 →
    ∀ r, dtoaQuick x k (nd + k + 1) (nd + k) nd kc = some r →
      AllDig r.1 ∧ ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (-nd) ∧
        IsRoundHalfEven (x.toRat * (10 : Rat) ^ nd) M

open D2 Dt Dk in
/-- `DtoaFixedValue` holds once the quick path does (for `|x|`: dtoa.c:2251-2258 sets
`*sign` and clears the sign bit before anything else): the zero, small-integer and bignum
paths are proven here, and the call always returns (the quick path falls back to the bignum
path, which returns within its fuel because `k` is never too small and `ilim <= 632`). -/
theorem dtoaFixedValue_of_quick (hq : DtoaQuickRounds) : DtoaFixedValue := by
  intro x nd hx hn0 hn1
  obtain ⟨us, uf, uv⟩ := abs_facts hx
  have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
  rw [dtoa_eqV3]
  unfold dtoaV
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte]
  have hzz : x.abs.isZero = x.isZero := by
    obtain ⟨-, h2, h3⟩ := abs_fields x
    unfold F64.isZero; rw [h2, h3]
  by_cases hz : x.abs.isZero = true
  · rw [if_pos hz]
    refine ⟨_, 0, rfl, rfl, fun c hc => by simp at hc; subst hc; decide, by rw [digitsValue_zero]; simp, ?_,
      fun h => by rw [← hzz, hz] at h; cases h⟩
    rw [← uv, toRat_of_isZero hz, Rat.zero_mul]; exact rhe_exact 0
  rw [if_neg hz]
  have hz' : x.abs.isZero = false := by simpa using hz
  rw [← uv]
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz'
  have hK := k_ns uf us hz'
  have hlow := pw_le_toRat uf us hz'
  have hk308 := (DQ.k_margin uf us hz').2
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x.abs uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz'
  have hbe := be_ge uf us hz'
  have hq' := fun k kc => hq x.abs nd uf us hz' k kc
  clear hq
  generalize hT : tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2 = T at tf t1 t2 ti ti0 ti1 hK hq' hk308 ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 hK hq' hk308 ⊢
  obtain ⟨ku1, ku2⟩ := k_up x.abs tf t1 t2 ti0 ti1
  have hknn : 0 ≤ i1 → 1 ≤ x.abs.toRat → 0 ≤ (kOf x.abs d2' i1).1 := fun h0 h1 =>
    k_nonneg uf h1 tf t1 t2 h0 ti1
  generalize hKK : kOf x.abs d2' i1 = KK at hK hq' ku1 ku2 hk308 hknn ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at hK hq' ku1 ku2 hk308 hknn ⊢
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    grind
  have hL : limitsOf 3 nd k = (nd + k + 1, nd + k, nd) := by
    simp only [limitsOf, show ((3 : Nat) == 2) = false from rfl, show ((3 : Nat) == 3) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    exact mode3_eq (by omega) (by omega) (by omega) (by omega)
  rw [hL]
  simp only
  generalize hDD : d2b x.abs = D at hDn hD1 hD3 hD4 hbe ti ⊢
  obtain ⟨b, be, bbits⟩ := D
  simp only at hDn hD1 hD3 hD4 hbe ti ⊢
  have hbb53 : bbits ≤ 53 := by have := bbits_le uf us hz'; rw [hDD] at this; exact this
  have hk2 : 1 ≤ k → -52 ≤ be := by
    intro h; have := mt ku2 (by omega); omega
  have hx0 : 0 ≤ x.abs.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x.abs
  rw [abs_of_nonneg hx0] at hD1
  have hbe' : -1074 ≤ be := by have : -1074 ≤ x.abs.lsbExp := by unfold F64.lsbExp; omega
                               omega
  have hbb : 1 ≤ bbits := by
    rcases Nat.eq_zero_or_pos bbits with h | h
    · subst h; simp at hD4; omega
    · exact h
  have hsm : 0 ≤ be → 0 ≤ k := by
    intro h
    apply hknn (by omega)
    obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← hD1, pw_natCast]
    have hb1 : 1 ≤ b.val := Nat.le_trans (Nat.one_le_two_pow) hD3
    have : 1 ≤ b.val * 2 ^ E := Nat.le_trans hb1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    exact_mod_cast this
  obtain ⟨r0, hr0, hd0, hh0, M0, hM01, hM02⟩ := bigPath3_val x.abs b be bbits denorm kc i1 k nd x.sign uf hDn
    hD1.symm hK ti hbe' hk0 hk308 hk2 hsm (by omega)
  have hb0 : 0 < b.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hD3
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    split
    · rename_i r hr
      obtain ⟨hd, M, hM1, hM2⟩ := hq' k kc rfl hc.1 (by unfold Quick_max at hc; omega) r hr
      exact ⟨_, M, rfl, rfl, fun c hc => hd c (List.mem_reverse.1 hc), by rw [digitsValue_eq]; exact hM1, hM2,
        fun _ => noTrail_of_head (dtoaQuick_head _ _ _ _ _ _ r hr) _⟩
    · exact ⟨_, M0, hr0, rfl, fun c hc => hd0 c (List.mem_reverse.1 hc), by rw [digitsValue_eq]; exact hM01, hM02,
        fun _ => noTrail_of_head (hh0 hb0) _⟩
  · exact ⟨_, M0, hr0, rfl, fun c hc => hd0 c (List.mem_reverse.1 hc), by rw [digitsValue_eq]; exact hM01, hM02,
      fun _ => noTrail_of_head (hh0 hb0) _⟩

end DF

end PyLean.Binary64
