import PyLean.LongObj.FloatConv

/-!
Proofs about `FloatConv`: `_PyLong_Frexp` + `PyLong_AsDouble` give the correctly rounded
double of every int, and `PyLong_FromDouble` truncates every finite double exactly.
-/

namespace PyLean.LongObj.FloatConv

open PyLean PyLean.MathInt PyLean.Binary64 PyLean.LongObj

/-! ## The half-even correction -/

theorem corr_ge (i : Nat) (hi : i < 8) : -(i : Int) ≤ halfEvenCorrection i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem corr_spec (q g : Nat) (hg : g < 4) :
    (((4 * q + g : Nat) : Int) + halfEvenCorrection ((4 * q + g) % 8)).toNat
      = 4 * (if g = 3 ∨ (g = 2 ∧ q % 2 = 1) then q + 1 else q) := by
  have h8 : (4 * q + g) % 8 = 4 * (q % 2) + g := by omega
  rw [h8]
  rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq | hq <;> rw [hq] <;>
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3) with rfl | rfl | rfl | rfl <;>
  simp [halfEvenCorrection] <;> omega

theorem and7 (d : Nat) : d &&& 7 = d % 8 := Nat.and_two_pow_sub_one_eq_mod d 3

theorem frexpRound_val (d : Nat) (t : List Nat) :
    val (frexpRound (d :: t)) =
      ((val (d :: t) : Int) + halfEvenCorrection (val (d :: t) % 8)).toNat := by
  simp only [frexpRound, val_cons, and7]
  have hm : (d + 2 ^ 30 * val t) % 8 = d % 8 := by omega
  rw [hm]
  have := corr_ge (d % 8) (Nat.mod_lt _ (by decide))
  have : (d % 8 : Nat) ≤ d := Nat.mod_le _ _
  omega

theorem or_one_eq' (x : Nat) : x ||| 1 = 2 * (x / 2) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2 * (x / 2) + 1) / 2 = x / 2 by omega]
    simp

/-! ## What `x_digits` holds -/

/-- The value `_PyLong_Frexp` rounds, before the correction: `n` shifted to 55 bits, with
the sticky bit for a right shift. -/
def x0 (n b : Nat) : Nat :=
  if b ≤ 55 then n * 2 ^ (55 - b)
  else n / 2 ^ (b - 55) + (if (n / 2 ^ (b - 55)) % 2 = 0 ∧ n % 2 ^ (b - 55) ≠ 0 then 1 else 0)

theorem frexpLeft_val {ds : List Nat} (hd : IsDigits ds) {sd sb : Nat} (hsb : sb < 30) :
    frexpLeft ds sd sb ≠ [] ∧ val (frexpLeft ds sd sb) = val ds * 2 ^ (30 * sd + sb) := by
  obtain ⟨_, hlen, _, hv⟩ := vLshiftGo_spec hsb ds 0 hd (Nat.two_pow_pos _)
  unfold frexpLeft
  generalize vLshiftGo sb ds 0 = p at *
  obtain ⟨r, rem⟩ := p
  simp only at hlen hv ⊢
  refine ⟨by simp, ?_⟩
  rw [val_append, val_append, val_replicate_zero]
  simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.length_replicate,
    List.length_append, hlen]
  have e : 2 ^ (30 * (sd + ds.length)) = 2 ^ (30 * sd) * 2 ^ (30 * ds.length) := by
    rw [Nat.mul_add, Nat.pow_add]
  rw [e, Nat.mul_assoc, ← Nat.mul_add, hv, Nat.pow_add]
  grind

theorem frexpDigits_left {ds : List Nat} (hd : IsDigits ds) {b : Nat} (hb : b ≤ 55) :
    frexpDigits ds b ≠ [] ∧ val (frexpDigits ds b) = val ds * 2 ^ (55 - b) := by
  simp only [frexpDigits, frexpBits, hb, ↓reduceIte]
  have := frexpLeft_val hd (sd := (55 - b) / 30) (Nat.mod_lt (55 - b) (by decide : 30 > 0))
  rw [Nat.div_add_mod] at this
  exact this

/-- `frexpRight` keeps `V / 2 ^ s` and folds the bits below into the sticky bit,
`s = 30 * sd + sb`. -/
theorem frexpRight_val {ds : List Nat} (hd : IsDigits ds) {sd sb : Nat} (hsb : sb < 30)
    (hsdL : sd < ds.length) :
    frexpRight ds sd sb ≠ [] ∧ val (frexpRight ds sd sb) =
      val ds / 2 ^ (30 * sd + sb) + (if (val ds / 2 ^ (30 * sd + sb)) % 2 = 0 ∧
        val ds % 2 ^ (30 * sd + sb) ≠ 0 then 1 else 0) := by
  have hdrop := isDigits_drop hd sd
  obtain ⟨_, hlen, hrem, hv⟩ := vRshiftGo_spec hsb (ds.drop sd) hdrop
  have htl : (ds.take sd).length = sd := by simp; omega
  have hT := val_lt (isDigits_take hd sd)
  rw [htl] at hT
  have hsplit := val_take_add_drop ds sd
  rw [htl] at hsplit
  have hst := stickyOf_zero_iff (ds.take sd)
  unfold frexpRight
  generalize vRshiftGo sb (ds.drop sd) = p at *
  obtain ⟨z, rem⟩ := p
  simp only at hlen hv hrem ⊢
  have hzlen : z.length = ds.length - sd := by rw [hlen]; simp
  match z, hzlen, hv with
  | [], hz, _ => simp at hz; omega
  | d :: t, _, hv =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    generalize hT' : val (ds.take sd) = T at *
    generalize hV : val ds = V at *
    generalize hZ : val (d :: t) = Z at *
    generalize hS : 30 * sd + sb = s
    have hP : 2 ^ s = 2 ^ (30 * sd) * 2 ^ sb := by rw [← hS, Nat.pow_add]
    have hVe : V = 2 ^ s * Z + (T + 2 ^ (30 * sd) * rem) := by
      rw [hsplit, ← hv, hP]; grind
    have hlow : T + 2 ^ (30 * sd) * rem < 2 ^ s := by
      rw [hP]
      have : 2 ^ (30 * sd) * rem ≤ 2 ^ (30 * sd) * (2 ^ sb - 1) := Nat.mul_le_mul_left _ (by omega)
      have h1 : 2 ^ (30 * sd) * (2 ^ sb - 1) + 2 ^ (30 * sd) = 2 ^ (30 * sd) * 2 ^ sb := by
        have := Nat.two_pow_pos sb
        rw [Nat.mul_sub, Nat.mul_one]
        have : 2 ^ (30 * sd) ≤ 2 ^ (30 * sd) * 2 ^ sb := Nat.le_mul_of_pos_right _ this
        omega
      omega
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos _
    have hdiv : V / 2 ^ s = Z := by
      rw [hVe, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlow]; simp
    have hmod : V % 2 ^ s = T + 2 ^ (30 * sd) * rem := by
      rw [hVe, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
    have hsticky : (rem ≠ 0 ∨ stickyOf (ds.take sd) 0 ≠ 0) ↔ V % 2 ^ s ≠ 0 := by
      rw [hmod]
      simp only [ne_eq, hst]
      have := Nat.two_pow_pos (30 * sd)
      constructor
      · rintro (h | h) <;> intro h0
        · have : 2 ^ (30 * sd) * rem = 0 := by omega
          exact h ((Nat.mul_eq_zero.1 this).resolve_left (by omega))
        · omega
      · intro h
        by_cases hr : rem = 0
        · right; subst hr; simpa using h
        · left; exact hr
    have hZd : Z % 2 = d % 2 := by rw [← hZ, val_cons]; omega
    rw [hdiv]
    by_cases hs1 : rem ≠ 0 ∨ stickyOf (ds.take sd) 0 ≠ 0
    · have h2 := hsticky.1 hs1
      simp only [hs1, ↓reduceIte, val_cons, or_one_eq']
      rw [← hZ, val_cons] at hZd ⊢
      by_cases he : d % 2 = 0
      · have : (d + 2 ^ 30 * val t) % 2 = 0 := by omega
        simp only [this, ne_eq, h2, not_false_eq_true, and_self, ↓reduceIte]; omega
      · have : ¬ (d + 2 ^ 30 * val t) % 2 = 0 := by omega
        simp only [this, false_and, ↓reduceIte]; omega
    · have h2 : ¬ V % 2 ^ s ≠ 0 := fun h => hs1 (hsticky.2 h)
      simp only [hs1, ↓reduceIte, h2, and_false, Nat.add_zero]
      exact hZ

/-! ## The correction rounds half to even -/

theorem round_match (q r D g : Nat) (hg : g < 4) (h3 : D < 2 * r ↔ g = 3) (h2 : 2 * r = D ↔ g = 2) :
    (((4 * q + g : Nat) : Int) + halfEvenCorrection ((4 * q + g) % 8)).toNat = 4 * Binary64.roundInt q r D := by
  rw [corr_spec q g hg]
  unfold Binary64.roundInt
  by_cases c3 : g = 3
  · have : D < 2 * r := h3.2 c3
    simp [c3, this]
  · have n3 : ¬ D < 2 * r := fun h => c3 (h3.1 h)
    by_cases c2 : g = 2
    · have : 2 * r = D := h2.2 c2
      simp [c2, this, n3]
      all_goals (rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h | h <;> simp [h])
    · have n2 : ¬ 2 * r = D := fun h => c2 (h2.1 h)
      simp [c2, c3, n2, n3]

/-- `x0` corrected is four times the integer `roundPos` rounds `n` to, at the scale
`b - 53` of a `b`-bit `n`. -/
theorem x0_round (n b : Nat) :
    ((x0 n b : Int) + halfEvenCorrection (x0 n b % 8)).toNat =
      4 * Binary64.roundInt (divPow2 n 1 ((b : Int) - 53)).1 (divPow2 n 1 ((b : Int) - 53)).2.1
        (divPow2 n 1 ((b : Int) - 53)).2.2 := by
  unfold divPow2
  by_cases hb : b ≤ 53
  · have e1 : (-((b : Int) - 53)).toNat = 53 - b := by omega
    have e2 : ((b : Int) - 53).toNat = 0 := by omega
    simp only [e1, e2, Nat.pow_zero, Nat.mul_one, Nat.div_one, Nat.mod_one]
    have hx : x0 n b = 4 * (n * 2 ^ (53 - b)) + 0 := by
      unfold x0
      have : 55 - b = 53 - b + 2 := by omega
      simp only [show b ≤ 55 by omega, ↓reduceIte, this, Nat.pow_add]; grind
    rw [hx]
    exact round_match _ _ _ _ (by decide) (by omega) (by omega)
  · have e1 : (-((b : Int) - 53)).toNat = 0 := by omega
    have e2 : ((b : Int) - 53).toNat = b - 53 := by omega
    simp only [e1, e2, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    by_cases h54 : b = 54
    · subst h54
      have hx : x0 n 54 = 4 * (n / 2 ^ 1) + 2 * (n % 2 ^ 1) := by unfold x0; simp <;> omega
      rw [hx]
      exact round_match _ _ _ _ (by omega) (by simp <;> omega) (by simp <;> omega)
    by_cases h55 : b = 55
    · subst h55
      have hx : x0 n 55 = 4 * (n / 2 ^ 2) + n % 2 ^ 2 := by unfold x0; simp <;> omega
      rw [hx]
      exact round_match _ _ _ _ (by omega) (by simp <;> omega) (by simp <;> omega)
    · have hnb : ¬ b ≤ 55 := by omega
      generalize hs : b - 55 = s
      have hk : b - 53 = s + 2 := by omega
      rw [hk]
      unfold x0
      simp only [hnb, ↓reduceIte, hs]
      have hP : 0 < 2 ^ s := Nat.two_pow_pos s
      rw [show 2 ^ (s + 2) = 4 * 2 ^ s by rw [Nat.pow_add]; omega]
      generalize 2 ^ s = P at *
      have hQ := Nat.div_add_mod n P
      have hl := Nat.mod_lt n hP
      generalize n / P = Q at *
      generalize n % P = l at *
      have h4 := Nat.div_add_mod Q 4
      have hh4 : Q % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize Q / 4 = q at *
      generalize Q % 4 = h at *
      have hn : n = 4 * P * q + (P * h + l) := by rw [← hQ, ← h4]; grind
      have hPh : P * h ≤ P * 3 := Nat.mul_le_mul_left _ (by omega)
      have hlt : P * h + l < 4 * P := by omega
      have hdiv : n / (4 * P) = q := by
        rw [hn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt]; simp
      have hmod : n % (4 * P) = P * h + l := by
        rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod]
      have key : ∃ g, g < 4 ∧ Q + (if Q % 2 = 0 ∧ l ≠ 0 then 1 else 0) = 4 * q + g ∧
          (4 * P < 2 * (P * h + l) ↔ g = 3) ∧ (2 * (P * h + l) = 4 * P ↔ g = 2) := by
        rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl <;>
          by_cases hl0 : l = 0
        · have : Q % 2 = 0 := by omega
          exact ⟨0, by omega, by simp [this, hl0]; omega, by omega, by omega⟩
        · have : Q % 2 = 0 := by omega
          exact ⟨1, by omega, by simp [this, hl0]; omega, by omega, by omega⟩
        · have : Q % 2 = 1 := by omega
          exact ⟨1, by omega, by simp [this, hl0]; omega, by omega, by omega⟩
        · have : Q % 2 = 1 := by omega
          exact ⟨1, by omega, by simp [this, hl0]; omega, by omega, by omega⟩
        · have : Q % 2 = 0 := by omega
          exact ⟨2, by omega, by simp [this, hl0]; omega, by omega, by omega⟩
        · have : Q % 2 = 0 := by omega
          exact ⟨3, by omega, by simp [this, hl0]; omega, by omega, by omega⟩
        · have : Q % 2 = 1 := by omega
          exact ⟨3, by omega, by simp [this, hl0]; omega, by omega, by omega⟩
        · have : Q % 2 = 1 := by omega
          exact ⟨3, by omega, by simp [this, hl0]; omega, by omega, by omega⟩
      obtain ⟨g, hg, hx, h3, h2⟩ := key
      rw [hx]
      exact round_match _ _ _ _ hg h3 h2


end PyLean.LongObj.FloatConv
