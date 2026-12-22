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


/-! ## `digitsToDouble` is exact -/

/-- A natural that binary64 holds: below `2 ^ 53`, up to `2 ^ 55` and a multiple of 4, or up
to `2 ^ 56` and a multiple of 8. -/
def OkV (V : Nat) : Prop := V < 2 ^ 53 ∨ (V ≤ 2 ^ 55 ∧ V % 4 = 0) ∨ (V ≤ 2 ^ 56 ∧ V % 8 = 0)

theorem okV_grid {V : Nat} (h : OkV V) : ∃ (N : Nat) (e : Int), N < 2 ^ 53 ∧ 0 ≤ e ∧ e ≤ 4 ∧
    (V : Rat) = (N : Rat) * pw e := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨V, 0, h, by omega, by omega, by rw [pw_zero, Rat.mul_one]⟩
  rotate_left
  · by_cases h3 : V < 2 ^ 56
    · refine ⟨V / 8, 3, by omega, by omega, by omega, ?_⟩
      rw [show (3 : Int) = ((3 : Nat) : Int) from rfl, pw_natCast, ← Rat.natCast_mul]
      congr 1; omega
    · refine ⟨2 ^ 52, 4, by omega, by omega, by omega, ?_⟩
      rw [show (4 : Int) = ((4 : Nat) : Int) from rfl, pw_natCast, ← Rat.natCast_mul]
      congr 1; omega
  · by_cases h3 : V < 2 ^ 55
    · refine ⟨V / 4, 2, by omega, by omega, by omega, ?_⟩
      rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, pw_natCast, ← Rat.natCast_mul]
      congr 1; omega
    · refine ⟨2 ^ 52, 3, by omega, by omega, by omega, ?_⟩
      rw [show (3 : Int) = ((3 : Nat) : Int) from rfl, pw_natCast, ← Rat.natCast_mul]
      congr 1; omega

theorem cdbl_hasVal {V : Nat} (h : OkV V) : HasVal (cdbl (V : Int)) (V : Rat) := by
  obtain ⟨N, e, hN, he0, he3, hv⟩ := okV_grid h
  unfold cdbl F64.ofInt
  rw [Rat.intCast_natCast, hv]
  exact ofRat_grid_pos hN (by omega) (by omega)

theorem baseD_hasVal : HasVal baseD ((2 ^ 30 : Nat) : Rat) := by
  have := cdbl_hasVal (V := 2 ^ 30) (Or.inl (by decide))
  exact this

/-- The `dx` loop over the digits below the top one, high first. -/
theorem fold_hasVal : ∀ (lower : List Nat) (P : Nat) (dx : F64), HasVal dx (P : Rat) →
    OkV (P * 2 ^ (30 * lower.length) + val lower.reverse) →
    HasVal (lower.foldl (fun (dx : F64) (d : Nat) => F64.add (F64.mul dx baseD) (cdbl d)) dx)
      ((P * 2 ^ (30 * lower.length) + val lower.reverse : Nat) : Rat)
  | [], P, dx, h, _ => by simpa using h
  | d :: rest, P, dx, h, hok => by
    simp only [List.foldl_cons]
    have hlen : (d :: rest).length = rest.length + 1 := rfl
    have hval : val (d :: rest).reverse = val rest.reverse + 2 ^ (30 * rest.length) * d := by
      rw [List.reverse_cons, val_append, List.length_reverse]; simp
    have hF : P * 2 ^ (30 * (d :: rest).length) + val (d :: rest).reverse =
        (P * 2 ^ 30 + d) * 2 ^ (30 * rest.length) + val rest.reverse := by
      rw [hlen, hval, Nat.mul_add 30, Nat.pow_add]; grind
    rw [hF] at hok ⊢
    have hF2 : OkV ((P * 2 ^ 30 + d) * 2 ^ (30 * rest.length) + val rest.reverse) := hok
    have hbig : (P * 2 ^ 30 + d) * 2 ^ (30 * rest.length) ≤ 2 ^ 56 := by
      rcases hok with h | h | h <;> omega
    have hpos := Nat.two_pow_pos (30 * rest.length)
    have hP' : P * 2 ^ 30 + d ≤ 2 ^ 56 := by
      have : (P * 2 ^ 30 + d) * 1 ≤ (P * 2 ^ 30 + d) * 2 ^ (30 * rest.length) :=
        Nat.mul_le_mul_left _ hpos
      omega
    have hPs : P ≤ 2 ^ 26 := by omega
    -- the multiplication `dx * PyLong_BASE`
    have hm := mul_hasVal h baseD_hasVal (N := P) (e := 30) (by omega) (by omega) (by omega)
      (by rw [show (30 : Int) = ((30 : Nat) : Int) from rfl, pw_natCast])
    -- the addition of the digit
    have hokP : OkV (P * 2 ^ 30 + d) := by
      cases rest with
      | nil => simpa using hF2
      | cons e r =>
        left
        have : 2 ^ 30 ≤ 2 ^ (30 * (e :: r).length) :=
          Nat.pow_le_pow_right (by decide) (by simp; omega)
        have : (P * 2 ^ 30 + d) * 2 ^ 30 ≤ (P * 2 ^ 30 + d) * 2 ^ (30 * (e :: r).length) :=
          Nat.mul_le_mul_left _ this
        omega
    obtain ⟨N, e, hN, he0, he3, hv⟩ := okV_grid hokP
    have hd : HasVal (cdbl (d : Int)) (d : Rat) :=
      cdbl_hasVal (by unfold OkV at hokP ⊢; omega)
    have ha := add_hasVal hm hd (N := N) (e := e) hN (by omega) (by omega)
      (by rw [← hv]; push_cast; rfl)
    have ha' : HasVal (F64.add (F64.mul dx baseD) (cdbl (d : Int))) ((P * 2 ^ 30 + d : Nat) : Rat) := by
      have e : (P : Rat) * ((2 ^ 30 : Nat) : Rat) + (d : Rat) = ((P * 2 ^ 30 + d : Nat) : Rat) := by
        push_cast; rfl
      rw [e] at ha; exact ha
    exact fold_hasVal rest (P * 2 ^ 30 + d) _ ha' hF2

theorem digitsToDouble_hasVal {xs : List Nat} (hne : xs ≠ []) (hok : OkV (val xs)) :
    HasVal (digitsToDouble xs) (val xs : Rat) := by
  unfold digitsToDouble
  have hr : xs.reverse ≠ [] := by simpa using hne
  match hx : xs.reverse, hr with
  | top :: lower, _ =>
    have hxs : xs = lower.reverse ++ [top] := by
      rw [← List.reverse_reverse xs, hx]; simp
    have hv : val xs = top * 2 ^ (30 * lower.length) + val lower.reverse := by
      rw [hxs, val_append, List.length_reverse]; simp; grind
    rw [hv] at hok ⊢
    have htop : OkV top := by
      cases lower with
      | nil => simpa using hok
      | cons e r =>
        left
        have : 2 ^ 30 ≤ 2 ^ (30 * (e :: r).length) :=
          Nat.pow_le_pow_right (by decide) (by simp; omega)
        have : top * 2 ^ 30 ≤ top * 2 ^ (30 * (e :: r).length) := Nat.mul_le_mul_left _ this
        rcases hok with h | h | h <;> omega
    exact fold_hasVal lower top _ (cdbl_hasVal htop) hok

/-! ## Constants -/

theorem scale_hasVal : HasVal (F64.mul lit4 exp2MantDig) ((2 ^ 55 : Nat) : Rat) := by
  unfold HasVal; decide +kernel

theorem one_hasVal : HasVal F64.one 1 := by unfold HasVal; decide +kernel

theorem half_hasVal : HasVal litHalf ((1 : Nat) * pw (-1)) := dHalf_hasVal


/-! ## `_PyLong_Frexp` -/

/-- The integer `n` rounds to at the scale `2 ^ (b - 53)` of its bit length `b`. -/
def rnd (n : Nat) : Nat :=
  Binary64.roundInt (divPow2 n 1 (((Nat.log2 n + 1 : Nat) : Int) - 53)).1
    (divPow2 n 1 (((Nat.log2 n + 1 : Nat) : Int) - 53)).2.1
    (divPow2 n 1 (((Nat.log2 n + 1 : Nat) : Int) - 53)).2.2

theorem roundExp_int {n : Nat} (hn : 0 < n) :
    roundExp binary64 n 1 = ((Nat.log2 n + 1 : Nat) : Int) - 53 := by
  have hle := Nat.log2_self_le (n := n) (by omega)
  unfold roundExp floorLog2Q
  have h1 : Nat.log2 1 = 0 := by decide
  have e1 : (((Nat.log2 n : Nat) : Int) - ((0 : Nat) : Int)).toNat = Nat.log2 n := by omega
  have e2 : (-(((Nat.log2 n : Nat) : Int) - ((0 : Nat) : Int))).toNat = 0 := by omega
  simp only [h1, e1, e2, Nat.pow_zero, Nat.mul_one, Nat.one_mul, hle, ↓reduceIte]
  simp [binary64, Fmt.etiny]
  omega

theorem roundedInt_int {n : Nat} (hn : 0 < n) : roundedInt binary64 n 1 = rnd n := by
  unfold roundedInt rnd; rw [roundExp_int hn]

theorem rnd_bounds {n : Nat} (hn : 0 < n) : 2 ^ 52 ≤ rnd n ∧ rnd n ≤ 2 ^ 53 := by
  obtain ⟨hq1, hq2⟩ := quotient_bounds binary64 (by decide) hn (by decide : 0 < 1)
  rw [roundExp_int hn] at hq1 hq2
  have hq2' : 2 ^ 52 ≤ (divPow2 n 1 (((Nat.log2 n + 1 : Nat) : Int) - 53)).1 := by
    rcases hq2 with h | h
    · simp [binary64, Fmt.etiny] at h; omega
    · exact h
  have hq1' : (divPow2 n 1 (((Nat.log2 n + 1 : Nat) : Int) - 53)).1 < 2 ^ 53 := hq1
  unfold rnd
  rcases roundInt_cases (divPow2 n 1 (((Nat.log2 n + 1 : Nat) : Int) - 53)).1
    (divPow2 n 1 (((Nat.log2 n + 1 : Nat) : Int) - 53)).2.1
    (divPow2 n 1 (((Nat.log2 n + 1 : Nat) : Int) - 53)).2.2 with
    ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> omega

/-- `frexpDigits` holds `x0`. -/
theorem frexpDigits_x0 {n : Nat} (hn : 0 < n) :
    frexpDigits (digitsOf n) (Nat.log2 n + 1) ≠ [] ∧
      val (frexpDigits (digitsOf n) (Nat.log2 n + 1)) = x0 n (Nat.log2 n + 1) := by
  have hd := digitsOf_digits n
  have hv := val_digitsOf n
  by_cases hb : Nat.log2 n + 1 ≤ 55
  · obtain ⟨h1, h2⟩ := frexpDigits_left hd hb
    refine ⟨h1, ?_⟩
    rw [h2, hv]; unfold x0; simp [hb]
  · have hlt : n < 2 ^ (30 * (digitsOf n).length) := by
      have := val_lt hd; rwa [hv] at this
    have hbl : Nat.log2 n + 1 ≤ 30 * (digitsOf n).length := by
      have := (Nat.log2_lt (n := n) (k := 30 * (digitsOf n).length) (by omega)).2 hlt
      omega
    have hs : 30 * ((Nat.log2 n + 1 - 55) / 30) + (Nat.log2 n + 1 - 55) % 30 = Nat.log2 n + 1 - 55 :=
      Nat.div_add_mod _ _
    simp only [frexpDigits, frexpBits, hb, ↓reduceIte]
    obtain ⟨h1, h2⟩ := frexpRight_val hd (sd := (Nat.log2 n + 1 - 55) / 30)
      (Nat.mod_lt (Nat.log2 n + 1 - 55) (by decide : 30 > 0)) (by omega)
    refine ⟨h1, ?_⟩
    rw [h2, hs, hv]; unfold x0; simp [hb]

theorem rat_scale (R : Nat) :
    ((4 * R : Nat) : Rat) / ((2 ^ 55 : Nat) : Rat) = (R : Rat) * pw (-53) := by
  have h4 : ((4 * R : Nat) : Rat) = (R : Rat) * pw 2 := by
    rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, pw_natCast, ← Rat.natCast_mul, Nat.mul_comm]
  have h55 : ((2 ^ 55 : Nat) : Rat) = pw 55 := by
    rw [show (55 : Int) = ((55 : Nat) : Int) from rfl, pw_natCast]
  rw [h4, h55, Rat.div_def, Rat.mul_assoc, ← pw_sub]; rfl

theorem rat_one_iff (R : Nat) : (R : Rat) * pw (-53) = 1 ↔ R = 2 ^ 53 := by
  have h53 : ((2 ^ 53 : Nat) : Rat) = pw 53 := by
    rw [show (53 : Int) = ((53 : Nat) : Int) from rfl, pw_natCast]
  have hinv : pw 53 * pw (-53) = 1 := by rw [← pw_add]; rfl
  constructor
  · intro h
    have : (R : Rat) = ((2 ^ 53 : Nat) : Rat) := by
      rw [h53]
      calc (R : Rat) = (R : Rat) * pw (-53) * pw 53 := by
            rw [Rat.mul_assoc, Rat.mul_comm (pw (-53)), hinv, Rat.mul_one]
        _ = pw 53 := by rw [h, Rat.one_mul]
    exact Rat.natCast_inj.1 this
  · intro h; rw [h, h53, hinv]

/-- `_PyLong_Frexp` of a non-zero int: the significand is `rnd n / 2 ^ 53` with the exponent the
bit length `b`, or `0.5` with `b + 1` when the rounding carried to `2 ^ 53`. -/
theorem frexp_spec (a : Int) (ha : a ≠ 0) :
    (frexp (Long.ofInt a)).2 = (if rnd a.natAbs = 2 ^ 53 then Nat.log2 a.natAbs + 2
        else Nat.log2 a.natAbs + 1) ∧
    HasVal (frexp (Long.ofInt a)).1
      (if a < 0 then -(if rnd a.natAbs = 2 ^ 53 then (1 : Nat) * pw (-1) else (rnd a.natAbs : Rat) * pw (-53))
       else (if rnd a.natAbs = 2 ^ 53 then (1 : Nat) * pw (-1) else (rnd a.natAbs : Rat) * pw (-53))) := by
  have hn : 0 < a.natAbs := by omega
  generalize hN : a.natAbs = n at *
  have hb : numBits (Long.ofInt a) = Nat.log2 n + 1 := by
    rw [numBits_spec, hN]; unfold bitLength; simp; omega
  have hlen : (Long.ofInt a).ds.length ≠ 0 := by
    simp only [Long.ofInt, hN, length_digitsOf]
    intro h; have := (digitsOf_eq_nil (V := n)).1 (by rw [← length_digitsOf] at h; exact List.eq_nil_of_length_eq_zero h); omega
  have hds : (Long.ofInt a).ds = digitsOf n := by simp [Long.ofInt, hN]
  have hneg : (Long.ofInt a).neg = decide (a < 0) := rfl
  obtain ⟨hne, hx⟩ := frexpDigits_x0 hn
  generalize hxs : frexpDigits (digitsOf n) (Nat.log2 n + 1) = xs at hne hx
  obtain ⟨d, t, rfl⟩ : ∃ d t, xs = d :: t := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons d t => exact ⟨d, t, rfl⟩
  have hX : val (frexpRound (d :: t)) = 4 * rnd n := by
    rw [frexpRound_val, hx, x0_round]; rfl
  obtain ⟨hR1, hR2⟩ := rnd_bounds hn
  have hok : OkV (val (frexpRound (d :: t))) := by right; left; rw [hX]; omega
  have hdx := digitsToDouble_hasVal (by simp [frexpRound]) hok
  rw [hX] at hdx
  have hdiv : HasVal (F64.div (digitsToDouble (frexpRound (d :: t))) (F64.mul lit4 exp2MantDig))
      ((rnd n : Rat) * pw (-53)) := by
    rw [← rat_scale]
    by_cases hc : rnd n = 2 ^ 53
    · exact div_hasVal hdx scale_hasVal (by simp) (N := 2 ^ 52) (e := -52) (by decide) (by decide)
        (by decide) (by rw [rat_scale, hc, show (-52 : Int) = 1 + -53 from rfl, pw_add]; simp; grind)
    · exact div_hasVal hdx scale_hasVal (by simp) (N := rnd n) (e := -53) (by omega) (by decide)
        (by decide) (rat_scale _)
  have heq := eq_hasVal hdiv one_hasVal
  unfold frexp
  have hlen' : ¬ (digitsOf n).length = 0 := by rw [← hds]; exact hlen
  simp only [hb, hds, hlen', ↓reduceIte, hxs, heq, hneg]
  by_cases hc : rnd n = 2 ^ 53
  · have h1 : decide ((rnd n : Rat) * pw (-53) = 1) = true := by simp [(rat_one_iff _).2 hc]
    rw [h1]
    simp only [↓reduceIte, hc]
    refine ⟨by first | trivial | omega, ?_⟩
    by_cases hs : a < 0
    · simp only [hs, decide_true, ↓reduceIte]; exact neg_hasVal half_hasVal
    · simp only [hs, decide_false, ↓reduceIte, Bool.false_eq_true]; exact half_hasVal
  · have h1 : decide ((rnd n : Rat) * pw (-53) = 1) = false := by
      simp only [decide_eq_false_iff_not]; exact fun h => hc ((rat_one_iff _).1 h)
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte, hc]
    refine ⟨by first | trivial | rfl, ?_⟩
    by_cases hs : a < 0
    · simp only [hs, decide_true, ↓reduceIte]; exact neg_hasVal hdiv
    · simp only [hs, decide_false, ↓reduceIte, Bool.false_eq_true]; exact hdiv

/-! ## `PyLong_AsDouble` and `long_float` -/

theorem ofInt_encode {a : Int} (ha : a ≠ 0) :
    F64.ofInt a = F64.ofBits (binary64.encode (decide (a < 0)) (roundPos binary64 a.natAbs 1)) := by
  unfold F64.ofInt
  have h : (a : Rat) ≠ 0 := by
    intro h0; apply ha; exact_mod_cast h0
  rw [F64.ofRat_of_ne h, Rat.num_intCast, Rat.den_intCast]
  have : decide ((a : Rat) < 0) = decide (a < 0) := by
    simp only [decide_eq_decide]; exact_mod_cast Iff.rfl
  rw [this]

theorem roundPos_int {n : Nat} (hn : 0 < n) :
    roundPos binary64 n 1 =
      if rnd n = 2 ^ 53 then
        (if 1023 < ((Nat.log2 n + 1 : Nat) : Int) - 53 + 1 + 52 then none
         else some (2 ^ 52, ((Nat.log2 n + 1 : Nat) : Int) - 53 + 1))
      else
        (if 1023 < ((Nat.log2 n + 1 : Nat) : Int) - 53 + 52 then none
         else some (rnd n, ((Nat.log2 n + 1 : Nat) : Int) - 53)) := by
  unfold roundPos
  rw [roundExp_int hn]
  show (if (1023 : Int) < (if rnd n = 2 ^ 53 then ((2 ^ 52, ((Nat.log2 n + 1 : Nat) : Int) - 53 + 1) : Nat × Int)
      else (rnd n, ((Nat.log2 n + 1 : Nat) : Int) - 53)).2 + ((52 : Nat) : Int) then none
    else some (if rnd n = 2 ^ 53 then ((2 ^ 52, ((Nat.log2 n + 1 : Nat) : Int) - 53 + 1) : Nat × Int)
      else (rnd n, ((Nat.log2 n + 1 : Nat) : Int) - 53))) = _
  split <;> simp_all

theorem ldexp_val {x : F64} {q : Rat} (hx : HasVal x q) (hq : q ≠ 0) {n : Nat} (hn : n ≤ 2200) :
    F64.ldexp x (n : Int) = F64.ofRat (q * pw (n : Int)) := by
  obtain ⟨hf, rfl⟩ := hx
  have hz : x.isZero = false := by
    cases h : x.isZero
    · rfl
    · exact absurd (F64.toRat_of_isZero h) hq
  have h1 : ¬ (2200 < (n : Int)) := by omega
  have h2 : ¬ ((n : Int) < -2200) := by omega
  simp only [F64.ldexp, hf, hz, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, h1, h2,
    dyadic_eq]
  rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]

/-- The rounded datum: the finite encoding of `(m, e)` is what `ofRat` of its value gives. -/
theorem ofRat_decoded {neg : Bool} {m : Nat} {e : Int} (h1 : m < 2 ^ 53) (h2 : -1074 ≤ e)
    (h3 : 2 ^ 52 ≤ m) (h4 : e ≤ 971) :
    F64.ofRat (if neg then -((m : Rat) * pw e) else (m : Rat) * pw e) =
      F64.ofBits (binary64.encode neg (some (m, e))) ∧
    (F64.ofBits (binary64.encode neg (some (m, e)))).isInf = false := by
  have hd := F64.encode_decode neg h1 h2 (Or.inl h3) h4
  have hz : (F64.ofBits (binary64.encode neg (some (m, e)))).isZero = false := by
    cases h : (F64.ofBits (binary64.encode neg (some (m, e)))).isZero
    · rfl
    · have := F64.mant_eq_zero_of_zero h; rw [hd.mant] at this; omega
  refine ⟨?_, F64.isInf_false_of_finite hd.finite⟩
  rw [← F64.toRat_decoded hd]
  exact F64.ofRat_toRat hd.finite hz

theorem pw_mul_pw (a b : Int) : pw a * pw b = pw (a + b) := (pw_add a b).symm

theorem asDouble_int (a : Int) : asDouble (.int (Long.ofInt a)) = Binary64.PyLong_AsDouble a := by
  unfold asDouble Binary64.PyLong_AsDouble
  by_cases hc : a.natAbs < 2 ^ 30
  · have h1 : (Long.ofInt a).isCompact = true := by rw [Long.isCompact_ofInt]; simp [hc]
    have hv := ofInt_hasVal (n := a) (by omega)
    simp only [h1, ↓reduceIte, Long.medium_ofInt hc, cdbl, F64.isInf_false_of_finite hv.1,
      Bool.false_eq_true]
  · have h1 : (Long.ofInt a).isCompact = false := by rw [Long.isCompact_ofInt]; simp [hc]
    have ha : a ≠ 0 := by omega
    have hn : 0 < a.natAbs := by omega
    obtain ⟨he, hx⟩ := frexp_spec a ha
    obtain ⟨hR1, hR2⟩ := rnd_bounds hn
    have hlog : 30 ≤ Nat.log2 a.natAbs := by
      have : ¬ Nat.log2 a.natAbs < 30 := fun h => hc ((Nat.log2_lt (by omega)).1 h)
      omega
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    generalize frexp (Long.ofInt a) = p at he hx
    obtain ⟨x, e⟩ := p
    simp only at he hx ⊢
    rw [ofInt_encode ha, roundPos_int hn]
    generalize Nat.log2 a.natAbs = L at *
    by_cases hr : rnd a.natAbs = 2 ^ 53
    · simp only [hr, ↓reduceIte] at he hx ⊢
      subst he
      by_cases hov : L + 2 > 1024
      · have : (1023 : Int) < ((L + 1 : Nat) : Int) - 53 + 1 + 52 := by omega
        simp only [hov, ↓reduceIte, this, F64.encode_none, F64.inf_isInf]
      · have : ¬ (1023 : Int) < ((L + 1 : Nat) : Int) - 53 + 1 + 52 := by omega
        simp only [hov, ↓reduceIte, this]
        obtain ⟨hq, hinf⟩ := ofRat_decoded (neg := decide (a < 0)) (m := 2 ^ 52)
          (e := ((L + 1 : Nat) : Int) - 53 + 1) (by decide) (by omega) (by omega) (by omega)
        rw [hinf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hq0 : (if a < 0 then -((1 : Nat) * pw (-1)) else ((1 : Nat) : Rat) * pw (-1)) ≠ 0 := by
          have := pw_pos (-1); split <;> simp <;> grind
        rw [ldexp_val hx hq0 (n := L + 2) (by omega), ← hq]
        have hv : ((1 : Nat) : Rat) * pw (-1) * pw ((L + 2 : Nat) : Int) =
            ((2 ^ 52 : Nat) : Rat) * pw (((L + 1 : Nat) : Int) - 53 + 1) := by
          rw [show (2 ^ 52 : Nat) = 2 ^ (52 : Nat) from rfl, ← pw_natCast, pw_mul_pw,
            show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, pw_mul_pw]
          congr 1; omega
        congr 1
        by_cases hs : a < 0
        · simp only [hs, decide_true, ↓reduceIte]; rw [← hv]; grind
        · simp only [hs, decide_false, ↓reduceIte, Bool.false_eq_true]; rw [hv]
    · simp only [hr, ↓reduceIte] at he hx ⊢
      subst he
      by_cases hov : L + 1 > 1024
      · have : (1023 : Int) < ((L + 1 : Nat) : Int) - 53 + 52 := by omega
        simp only [hov, ↓reduceIte, this, F64.encode_none, F64.inf_isInf]
      · have : ¬ (1023 : Int) < ((L + 1 : Nat) : Int) - 53 + 52 := by omega
        simp only [hov, ↓reduceIte, this]
        obtain ⟨hq, hinf⟩ := ofRat_decoded (neg := decide (a < 0)) (m := rnd a.natAbs)
          (e := ((L + 1 : Nat) : Int) - 53) (by omega) (by omega) hR1 (by omega)
        rw [hinf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hR0 : (0 : Rat) < (rnd a.natAbs : Rat) := natCast_pos' (by omega)
        have hq0 : (if a < 0 then -((rnd a.natAbs : Rat) * pw (-53)) else (rnd a.natAbs : Rat) * pw (-53)) ≠ 0 := by
          have := Rat.mul_pos hR0 (pw_pos (-53)); split <;> grind
        rw [ldexp_val hx hq0 (n := L + 1) (by omega), ← hq]
        have hv : (rnd a.natAbs : Rat) * pw (-53) * pw ((L + 1 : Nat) : Int) =
            (rnd a.natAbs : Rat) * pw (((L + 1 : Nat) : Int) - 53) := by
          rw [Rat.mul_assoc, pw_mul_pw]; congr 2
        congr 1
        by_cases hs : a < 0
        · simp only [hs, decide_true, ↓reduceIte]; rw [← hv]; grind
        · simp only [hs, decide_false, ↓reduceIte, Bool.false_eq_true]; rw [hv]


/-! ## `PyLong_FromDouble` -/

theorem intMax_hasVal : HasVal intMax ((2 ^ 63 : Nat) : Rat) := by
  unfold HasVal intMax cdbl; decide +kernel

theorem mod_grid (Mu E0 K : Nat) : ∃ Mu', Mu' ≤ Mu ∧ (Mu * 2 ^ E0) % 2 ^ K = Mu' * 2 ^ E0 := by
  by_cases h : K ≤ E0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have : 2 ^ K ∣ Mu * 2 ^ E0 := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 h) _
    rw [Nat.zero_mul]
    exact Nat.mod_eq_zero_of_dvd this
  · refine ⟨Mu % 2 ^ (K - E0), Nat.mod_le _ _, ?_⟩
    have : 2 ^ K = 2 ^ (K - E0) * 2 ^ E0 := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mul_mod_mul_right]

theorem pw_nat_mul (M E : Nat) : ((M * 2 ^ E : Nat) : Rat) = (M : Rat) * pw (E : Int) := by
  rw [pw_natCast, Rat.natCast_mul]

/-- The digit loop: from `frac = U / 2 ^ (30 k)` it stores the `k + 1` digits of `U`. -/
theorem fdLoop_spec (k : Nat) : ∀ (frac : F64) (U Mu E0 : Nat),
    HasVal frac ((U : Rat) * pw (-((30 * k : Nat) : Int))) → U < 2 ^ (30 * (k + 1)) →
    U = Mu * 2 ^ E0 → Mu < 2 ^ 53 → 30 * k ≤ E0 + 1074 → E0 ≤ 971 →
    val (fdLoop (k + 1) frac) = U ∧ IsDigits (fdLoop (k + 1) frac) ∧
      (fdLoop (k + 1) frac).length = k + 1 := by
  induction k with
  | zero =>
    intro frac U Mu E0 hv hU hUe hMu hk hE
    have ht : frac.truncInt = ((U / 2 ^ (30 * 0) : Nat) : Int) := by
      rw [truncInt_of_nonneg hv (grid_nonneg _ _), floor_nat_pw]
    have hU1 : U < 2 ^ 30 := by simpa using hU
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at ht
    unfold fdLoop
    have hbits : u32 frac.truncInt.toNat = U := by
      rw [ht, Int.toNat_natCast]; unfold u32; exact Nat.mod_eq_of_lt (Nat.lt_trans hU1 (by decide))
    simp only [hbits, fdLoop, List.nil_append, val_cons, val_nil, Nat.mul_zero, Nat.add_zero,
      List.length_singleton, Nat.zero_add, and_true, true_and]
    exact isDigits_cons.2 ⟨hU1, isDigits_nil⟩
  | succ k' ih =>
    intro frac U Mu E0 hv hU hUe hMu hk hE
    have ht : frac.truncInt = ((U / 2 ^ (30 * (k' + 1)) : Nat) : Int) := by
      rw [truncInt_of_nonneg hv (grid_nonneg _ _), floor_nat_pw]
    have hB : U / 2 ^ (30 * (k' + 1)) < 2 ^ 30 := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]; rw [show 30 * (k' + 1) + 30 = 30 * (k' + 1 + 1) by omega]; exact hU
    have hbits : u32 frac.truncInt.toNat = U / 2 ^ (30 * (k' + 1)) := by
      rw [ht, Int.toNat_natCast]; unfold u32; exact Nat.mod_eq_of_lt (Nat.lt_trans hB (by decide))
    unfold fdLoop
    simp only [hbits]
    generalize hBdef : U / 2 ^ (30 * (k' + 1)) = B at *
    obtain ⟨Mu', hMu', hmod⟩ := mod_grid Mu E0 (30 * (k' + 1))
    rw [← hUe] at hmod
    have hsplit := nat_split U (30 * (k' + 1))
    rw [hBdef] at hsplit
    have hBv := cdbl_hasVal (V := B) (Or.inl (by omega))
    have hsubq : (U : Rat) * pw (-((30 * (k' + 1) : Nat) : Int)) - ((B : Int) : Rat) =
        (Mu' : Rat) * pw ((E0 : Int) - ((30 * (k' + 1) : Nat) : Int)) := by
      rw [hsplit, hmod, pw_nat_mul, Rat.intCast_natCast, Rat.mul_assoc, ← pw_add]
      grind
    have hsub := sub_hasVal hv hBv (N := Mu') (e := (E0 : Int) - ((30 * (k' + 1) : Nat) : Int))
      (by omega) (by omega) (by omega) hsubq
    have hldq : ((U : Rat) * pw (-((30 * (k' + 1) : Nat) : Int)) - ((B : Int) : Rat)) * pw 30 =
        (Mu' : Rat) * pw ((E0 : Int) - ((30 * (k' + 1) : Nat) : Int) + 30) := by
      rw [hsubq, Rat.mul_assoc, ← pw_add]
    have hld := ldexp_hasVal hsub (n := 30) (by decide) (by decide) (N := Mu')
      (e := (E0 : Int) - ((30 * (k' + 1) : Nat) : Int) + 30) (by omega) (by omega) (by omega) hldq
    have hval' : ((U : Rat) * pw (-((30 * (k' + 1) : Nat) : Int)) - (B : Rat)) * pw 30 =
        ((U % 2 ^ (30 * (k' + 1)) : Nat) : Rat) * pw (-((30 * k' : Nat) : Int)) := by
      rw [hsplit]
      have : ((B : Nat) : Rat) + ((U % 2 ^ (30 * (k' + 1)) : Nat) : Rat) * pw (-((30 * (k' + 1) : Nat) : Int))
          - (B : Rat) = ((U % 2 ^ (30 * (k' + 1)) : Nat) : Rat) * pw (-((30 * (k' + 1) : Nat) : Int)) := by
        grind
      rw [this, Rat.mul_assoc, ← pw_add]
      congr 2; omega
    rw [hval'] at hld
    have hU' : U % 2 ^ (30 * (k' + 1)) < 2 ^ (30 * (k' + 1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
    obtain ⟨ih1, ih2, ih3⟩ := ih _ (U % 2 ^ (30 * (k' + 1))) Mu' E0 hld hU' hmod
      (by omega) (by omega) hE
    refine ⟨?_, isDigits_append.2 ⟨ih2, isDigits_cons.2 ⟨hB, isDigits_nil⟩⟩, by simp [ih3]⟩
    rw [val_append, ih1, ih3]
    simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
    rw [← hBdef]
    exact Nat.mod_add_div U _

theorem normal_of_big {l : List Nat} (hd : IsDigits l) (hne : l ≠ [])
    (hbig : 2 ^ (30 * (l.length - 1)) ≤ val l) : Normal l := by
  obtain ⟨init, last, rfl⟩ := (List.eq_nil_or_concat l).resolve_left hne
  simp only [List.concat_eq_append] at *
  apply normal_concat
  intro h0
  subst h0
  have hi := val_lt (isDigits_append.1 hd).1
  rw [val_append] at hbig
  simp at hbig
  omega

/-- The magnitude path: a finite `dval >= 2 ** 63` gives the canonical int of its value. -/
theorem fromDoubleMag_spec {dval : F64} {Q : Rat} (hv : HasVal dval Q)
    (hQ : ((2 ^ 63 : Nat) : Rat) ≤ Q) :
    ∃ T : Nat, Q = (T : Rat) ∧ fromDoubleMag dval = .ok (Long.ofInt (T : Int)) := by
  obtain ⟨hf, hq⟩ := hv
  have hQpos : (0 : Rat) < Q := by have := natCast_pos' (n := 2 ^ 63) (by decide); grind
  have hgrid := grid_nonneg dval.mant dval.lsbExp
  have hsign : dval.sign = false := by
    have := F64.toRat_of_finite hf
    cases hs : dval.sign
    · rfl
    · rw [hs] at this; simp only [↓reduceIte] at this; grind
  have hQe : Q = (dval.mant : Rat) * pw dval.lsbExp := by
    rw [← hq, F64.toRat_of_finite hf, hsign]; rfl
  have hz : dval.isZero = false := by
    cases h : dval.isZero
    · rfl
    · have := F64.toRat_of_isZero h; grind
  have hM := F64.mant_lt dval
  have hMpos := F64.mant_pos_of_not_zero hz
  have hEle := F64.lsbExp_le dval hf
  generalize hMd : dval.mant = M at *
  generalize hEd : dval.lsbExp = E at *
  have hE11 : 11 ≤ E := by
    apply Int.not_lt.1
    intro hlt
    have h1 : pw E ≤ pw 10 := pw_le (by omega)
    have h2 : (M : Rat) * pw E ≤ (M : Rat) * pw 10 := Rat.mul_le_mul_of_nonneg_left h1 Rat.natCast_nonneg
    have h3 : (M : Rat) * pw 10 = ((M * 2 ^ 10 : Nat) : Rat) := (pw_nat_mul M 10).symm
    have h4 : ((M * 2 ^ 10 : Nat) : Rat) < ((2 ^ 63 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.2 (by omega)
    grind
  obtain ⟨e, rfl⟩ : ∃ e : Nat, E = (e : Int) := ⟨E.toNat, by omega⟩
  refine ⟨M * 2 ^ e, by rw [hQe, pw_nat_mul], ?_⟩
  obtain ⟨hfr, hex⟩ := frexp_hasVal hf hz
  rw [hsign, hMd] at hfr
  rw [hMd, hEd] at hex
  simp only [Bool.false_eq_true, ↓reduceIte] at hfr
  unfold fromDoubleMag
  generalize F64.frexp dval = p at hfr hex
  obtain ⟨frac, expo⟩ := p
  simp only at hfr hex ⊢
  subst hex
  generalize hb : Nat.log2 M + 1 = bm at *
  have hbm : bm ≤ 53 := by
    have := (Nat.log2_lt (n := M) (k := 53) (by omega)).2 hM; omega
  have hMlow : 2 ^ (bm - 1) ≤ M := by
    have := Nat.log2_self_le (n := M) (by omega); rw [show bm - 1 = Nat.log2 M by omega]; exact this
  have hMhigh : M < 2 ^ bm := by rw [← hb]; exact Nat.lt_log2_self
  -- the digit count
  generalize hK : e + bm = K
  have hexpo : (e : Int) + ((bm : Nat) : Int) = (K : Int) := by omega
  rw [hexpo]
  have hnd : (((K : Int) - 1) / 30 + 1).toNat = (K - 1) / 30 + 1 := by omega
  have hr : ((K : Int) - 1) % 30 + 1 = (((K - 1) % 30 + 1 : Nat) : Int) := by omega
  rw [hnd, hr, longAlloc_ok (by unfold maxLongDigits; omega)]
  simp only
  generalize hkd : (K - 1) / 30 = k
  generalize hrd : (K - 1) % 30 + 1 = r
  have hKr : K = 30 * k + r := by omega
  have hr30 : 1 ≤ r ∧ r ≤ 30 := by omega
  -- the first `ldexp`
  have hldq : (M : Rat) * pw (-((bm : Nat) : Int)) * pw ((r : Nat) : Int) =
      (M : Rat) * pw ((r : Int) - bm) := by
    rw [Rat.mul_assoc, ← pw_add]; congr 2; omega
  have hld := ldexp_hasVal hfr (n := ((r : Nat) : Int)) (by omega) (by omega) (N := M)
    (e := (r : Int) - bm) hM (by omega) (by omega) hldq
  have hval : (M : Rat) * pw (-((bm : Nat) : Int)) * pw ((r : Nat) : Int) =
      ((M * 2 ^ e : Nat) : Rat) * pw (-((30 * k : Nat) : Int)) := by
    rw [hldq, pw_nat_mul, Rat.mul_assoc, ← pw_add]; congr 2; omega
  rw [hval] at hld
  have hT : M * 2 ^ e < 2 ^ (30 * (k + 1)) := by
    have : M * 2 ^ e < 2 ^ bm * 2 ^ e := Nat.mul_lt_mul_of_pos_right hMhigh (Nat.two_pow_pos e)
    have h2 : 2 ^ bm * 2 ^ e ≤ 2 ^ (30 * (k + 1)) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨h1, h2, h3⟩ := fdLoop_spec k _ (M * 2 ^ e) M e hld hT rfl hM (by omega) (by omega)
  have hTlow : 2 ^ (30 * k) ≤ M * 2 ^ e := by
    have : 2 ^ (bm - 1) * 2 ^ e ≤ M * 2 ^ e := Nat.mul_le_mul_right _ hMlow
    have h2 : 2 ^ (30 * k) ≤ 2 ^ (bm - 1) * 2 ^ e := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hne : fdLoop (k + 1) (F64.ldexp frac ((r : Nat) : Int)) ≠ [] := by
    intro h; rw [h] at h3; simp at h3
  have hn := normal_of_big h2 hne (by rw [h3, h1]; simpa using hTlow)
  rw [Long.ofInt_natCast, ← h1, digitsOf_unique h2 hn]


theorem floor_bound {q : Rat} {P : Nat} (h1 : -(P : Rat) < q) (h2 : q < (P : Rat)) :
    q.floor.natAbs ≤ P := by
  have a1 := Rat.floor_le q
  have a2 := Rat.lt_floor_add_one q
  rw [Rat.intCast_add] at a2
  have e1 : ((1 : Int) : Rat) = 1 := rfl
  rw [e1] at a2
  have h3 : (q.floor : Rat) < ((P : Int) : Rat) := by
    rw [Rat.intCast_natCast]; grind
  have h4 : ((-(P : Int) - 1 : Int) : Rat) < (q.floor : Rat) := by
    rw [Rat.intCast_sub, Rat.intCast_neg, Rat.intCast_natCast, e1]; grind
  have := Rat.intCast_lt_intCast.1 h3
  have := Rat.intCast_lt_intCast.1 h4
  omega

theorem floor_small {q : Rat} (h1 : -((2 ^ 63 : Nat) : Rat) < q) (h2 : q < ((2 ^ 63 : Nat) : Rat)) :
    q.floor.natAbs ≤ 2 ^ 63 := floor_bound h1 h2

theorem trunc_small {x : F64} (h1 : -((2 ^ 63 : Nat) : Rat) < x.toRat)
    (h2 : x.toRat < ((2 ^ 63 : Nat) : Rat)) : x.truncInt.natAbs ≤ 2 ^ 64 := by
  unfold F64.truncInt F64.floorInt F64.ceilInt
  split
  · rw [Rat.ceil_eq_neg_floor_neg, Int.natAbs_neg]
    have := floor_small (q := -x.toRat) (by grind) (by grind)
    omega
  · have := floor_small h1 h2; omega

theorem intMax_facts : intMax.isNaN = false ∧ intMax.isInf = false ∧ intMax.sign = false ∧
    (F64.neg intMax).isNaN = false ∧ (F64.neg intMax).isInf = false := by
  unfold intMax cdbl; decide +kernel

/-- `PyLong_FromDouble` agrees with the specification `Binary64.PyLong_FromDouble`: truncation
toward zero, `OverflowError` for an infinity, `ValueError` for a NaN. -/
theorem fromDouble_spec (x : F64) :
    fromDouble x = (match Binary64.PyLong_FromDouble x with
      | .ok n => .ok (Long.ofInt n) | .error e => .error e) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := intMax_facts
  unfold fromDouble Binary64.PyLong_FromDouble
  rcases F64.classify x with hf | hi | hn
  · have hx := hasVal_self hf
    have hI := F64.isInf_false_of_finite hf
    have hN := F64.isNaN_false_of_finite hf
    rw [lt_hasVal (neg_hasVal intMax_hasVal) hx, lt_hasVal hx intMax_hasVal]
    simp only [hI, hN, Bool.false_eq_true, ↓reduceIte]
    by_cases hfast : -((2 ^ 63 : Nat) : Rat) < x.toRat ∧ x.toRat < ((2 ^ 63 : Nat) : Rat)
    · simp only [hfast, decide_true, Bool.and_self, ↓reduceIte]
      rw [fromCInt_spec (trunc_small hfast.1 hfast.2)]
    · have hd : (decide (-((2 ^ 63 : Nat) : Rat) < x.toRat) && decide (x.toRat < ((2 ^ 63 : Nat) : Rat))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h : -((2 ^ 63 : Nat) : Rat) < x.toRat
        · right; exact fun h' => hfast ⟨h, h'⟩
        · left; exact h
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [lt_hasVal hx (hasVal_zero false)]
      by_cases hs : x.toRat < 0
      · simp only [hs, decide_true, ↓reduceIte]
        have hbig : ((2 ^ 63 : Nat) : Rat) ≤ -x.toRat := by
          have : ¬ (-((2 ^ 63 : Nat) : Rat) < x.toRat) := by
            intro h; apply hfast; refine ⟨h, ?_⟩; have := natCast_pos' (n := 2 ^ 63) (by decide); grind
          grind
        obtain ⟨T, hT, hmag⟩ := fromDoubleMag_spec (neg_hasVal hx) hbig
        rw [hmag]
        have hT0 : 0 < T := by
          have := natCast_pos' (n := 2 ^ 63) (by decide)
          have : (0 : Rat) < (T : Rat) := by grind
          exact Rat.natCast_pos.1 this
        have htr : x.truncInt = -(T : Int) := truncInt_of_int (by push_cast; grind)
        simp only [htr, Long.ofInt_neg]
      · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hbig : ((2 ^ 63 : Nat) : Rat) ≤ x.toRat := by
          have : ¬ (x.toRat < ((2 ^ 63 : Nat) : Rat)) := by
            intro h; apply hfast; refine ⟨?_, h⟩; have := natCast_pos' (n := 2 ^ 63) (by decide); grind
          grind
        obtain ⟨T, hT, hmag⟩ := fromDoubleMag_spec hx hbig
        rw [hmag]
        have htr : x.truncInt = (T : Int) := truncInt_of_int (by rw [hT]; rfl)
        simp only [htr]
  · have hn : x.isNaN = false := by
      have h1 := (F64.isInf_eq x).1 hi
      cases h : x.isNaN
      · rfl
      · have := (F64.isNaN_eq x).1 h; omega
    have hc : (F64.lt (F64.neg intMax) x && F64.lt x intMax) = false := by
      simp only [F64.lt, i1, i2, i4, i5, hn, hi, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_true, Bool.false_and, Bool.not_false, Bool.and_false]
      cases x.sign <;> rfl
    simp only [hc, hi, Bool.false_eq_true, ↓reduceIte]
  · have hi : x.isInf = false := by
      cases h : x.isInf
      · rfl
      · have h1 := (F64.isInf_eq x).1 h
        have := (F64.isNaN_eq x).1 hn; omega
    have hc : (F64.lt (F64.neg intMax) x && F64.lt x intMax) = false := by
      simp [F64.lt, hn]
    simp only [hc, hi, hn, Bool.false_eq_true, ↓reduceIte]


/-! ## Registry statements -/

/-- `_PyLong_Frexp`, longobject.c:3455-3561, as its comment promises: for `a == 0` the result is
`0.0` with `e = 0`; otherwise `x` is finite, `0.5 <= |x| < 1`, and `x * 2 ** e` is `a` rounded to
`DBL_MANT_DIG` significant bits, ties to even. The rounded value is `roundedInt binary64 n 1 *
2 ** roundExp binary64 n 1` for `n = |a|`: `Binary64.Round` proves it a nearest 53-bit number to
`n` (`rounded_nearest`) and the even one on a tie (`rounded_tie`); `roundExp` is never below the
subnormal limit here, so no exponent clamps it. -/
def FrexpExact : Prop :=
  frexp (Long.ofInt 0) = (F64.zero false, 0) ∧
  ∀ a : Int, a ≠ 0 →
    (frexp (Long.ofInt a)).1.isFinite = true ∧
    (frexp (Long.ofInt a)).1.toRat * pw ((frexp (Long.ofInt a)).2 : Int) =
      (if a < 0 then -1 else 1) *
        ((roundedInt binary64 a.natAbs 1 : Rat) * pw (roundExp binary64 a.natAbs 1)) ∧
    pw (-1) ≤ Rat.abs (frexp (Long.ofInt a)).1.toRat ∧ Rat.abs (frexp (Long.ofInt a)).1.toRat < 1

theorem frexpExact_proven : FrexpExact := by
  refine ⟨by decide, ?_⟩
  intro a ha
  have hn : 0 < a.natAbs := by omega
  obtain ⟨he, hx⟩ := frexp_spec a ha
  obtain ⟨hR1, hR2⟩ := rnd_bounds hn
  rw [roundedInt_int hn, roundExp_int hn]
  generalize frexp (Long.ofInt a) = p at he hx
  obtain ⟨x, e⟩ := p
  simp only at he hx ⊢
  obtain ⟨hf, hv⟩ := hx
  refine ⟨hf, ?_, ?_⟩
  · rw [hv, he]
    generalize Nat.log2 a.natAbs = L
    by_cases hr : rnd a.natAbs = 2 ^ 53
    · simp only [hr, ↓reduceIte]
      have hv1 : ((1 : Nat) : Rat) * pw (-1) * pw ((L + 2 : Nat) : Int) =
          ((2 ^ 53 : Nat) : Rat) * pw (((L + 1 : Nat) : Int) - 53) := by
        rw [show (2 ^ 53 : Nat) = 2 ^ (53 : Nat) from rfl, ← pw_natCast, pw_mul_pw,
          show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, pw_mul_pw]
        congr 1; omega
      split <;> grind
    · simp only [hr, ↓reduceIte]
      have hv1 : (rnd a.natAbs : Rat) * pw (-53) * pw ((L + 1 : Nat) : Int) =
          (rnd a.natAbs : Rat) * pw (((L + 1 : Nat) : Int) - 53) := by
        rw [Rat.mul_assoc, pw_mul_pw]; congr 2
      split <;> grind
  · rw [hv]
    have key : pw (-1) ≤ (if rnd a.natAbs = 2 ^ 53 then (1 : Nat) * pw (-1) else (rnd a.natAbs : Rat) * pw (-53)) ∧
        (if rnd a.natAbs = 2 ^ 53 then (1 : Nat) * pw (-1) else (rnd a.natAbs : Rat) * pw (-53)) < 1 := by
      by_cases hr : rnd a.natAbs = 2 ^ 53
      · simp only [hr, ↓reduceIte]
        have : pw (-1) < 1 := by
          have := pw_lt (a := -1) (b := 0) (by decide); rwa [pw_zero] at this
        refine ⟨by rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]; exact Rat.le_refl, ?_⟩
        rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]; exact this
      · simp only [hr, ↓reduceIte]
        have e1 : pw (-1) = ((2 ^ 52 : Nat) : Rat) * pw (-53) := by
          rw [show (2 ^ 52 : Nat) = 2 ^ (52 : Nat) from rfl, ← pw_natCast, pw_mul_pw]; rfl
        have e2 : (1 : Rat) = ((2 ^ 53 : Nat) : Rat) * pw (-53) := by
          rw [show (2 ^ 53 : Nat) = 2 ^ (53 : Nat) from rfl, ← pw_natCast, pw_mul_pw]; rfl
        refine ⟨?_, ?_⟩
        · rw [e1]
          exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hR1) (Rat.le_of_lt (pw_pos _))
        · rw [e2]
          exact (Rat.mul_lt_mul_right (pw_pos _)).2 (Rat.natCast_lt_natCast.2 (by omega))
    have hnn : 0 ≤ (if rnd a.natAbs = 2 ^ 53 then (1 : Nat) * pw (-1) else (rnd a.natAbs : Rat) * pw (-53)) := by
      split
      · exact grid_nonneg _ _
      · exact grid_nonneg _ _
    split
    · rw [F64.abs_neg, abs_of_nonneg hnn]; exact key
    · rw [abs_of_nonneg hnn]; exact key

/-- `PyLong_AsDouble`, longobject.c:3563-3596, and `long_float`, :5954-5961: `NULL` is
`PyErr_BadInternalCall`, a non-int is `TypeError('an integer is required')`, and every int `a`
gives `Binary64.PyLong_AsDouble a`: `F64.ofInt a`, the nearest double with ties to even
(`F64.ofRat_nearest`, `F64.ofRat_tie`), or `OverflowError('int too large to convert to float')`
exactly when that is an infinity (`|a| >= 2 ** 1024 - 2 ** 970`, `F64.ofRat_isInf`). -/
def AsDoubleExact : Prop :=
  asDouble .null = .error badCall ∧
  asDouble .notInt = .error (.typeError "an integer is required") ∧
  ∀ a : Int, asDouble (.int (Long.ofInt a)) = Binary64.PyLong_AsDouble a ∧
    longFloat (Long.ofInt a) = Binary64.PyLong_AsDouble a

theorem asDoubleExact_proven : AsDoubleExact := by
  refine ⟨rfl, rfl, fun a => ⟨asDouble_int a, ?_⟩⟩
  unfold longFloat; rw [asDouble_int a]
  cases Binary64.PyLong_AsDouble a <;> rfl

/-- `PyLong_FromDouble`, longobject.c:469-521: an infinity raises `OverflowError('cannot convert
float infinity to integer')`, a NaN `ValueError('cannot convert float NaN to integer')`, and every
other double gives the canonical int of its value truncated toward zero
(`Binary64.PyLong_FromDouble`), through the `long` fast path and through the digit loop alike. -/
def FromDoubleExact : Prop :=
  ∀ x : F64, fromDouble x = (match Binary64.PyLong_FromDouble x with
    | .ok n => .ok (Long.ofInt n) | .error e => .error e)

theorem fromDoubleExact_proven : FromDoubleExact := fromDouble_spec


end PyLean.LongObj.FloatConv

namespace PyLean.LongObj

open PyLean.Registry

def entriesFloat : List Entry := [
  { id := "longobj-frexp", pyFile := "Objects/longobject.c", pyFns := ["_PyLong_Frexp"]
    statement := "_PyLong_Frexp(0) is (0.0, 0); for every other int a it returns a finite x and e with 0.5 <= |x| < 1 and x * 2**e equal to a rounded to 53 significant bits, ties to even, through the shift into x_digits, the sticky bit, half_even_correction, the dx loop, the division by 4.0 * 2**53 and the dx == 1.0 carry."
    source := "comment at longobject.c:3455-3458", status := .proven
    prop := ``FloatConv.FrexpExact, thm := some ``FloatConv.frexpExact_proven
    notes := "FloatConv.frexp mirrors :3468-3561 on Binary64.F64: frexpLeft is :3515-3523 and frexpRight :3524-3542 (v_lshift; v_rshift and the sticky loop), the zero case :3483-3487, frexpRound is :3546, digitsToDouble the loop at :3547-3549 with F64.add/F64.mul, then F64.div by F64.mul 4.0 EXP2_DBL_MANT_DIG (:3552), F64.eq with 1.0 (:3553-3557) and the sign (:3560). The proof shows every double step exact (FloatConv.digitsToDouble_hasVal) and the correction equal to Binary64.roundInt at the scale bit_length - 53 (FloatConv.x0_round). Rejected wrong functions, through float(), which calls it, on 3.15.2: truncating instead of rounding (float(2**54+3) is 18014398509481988.0, not ...984), rounding ties up (float(2**53+1) is 9007199254740992.0 and float(2**54+2) is 18014398509481984.0), dropping the carry so x = 1.0 (then |x| < 1 fails, and float(2**1024-2**970) would be finite; it raises), returning (a rounded, 0) (fails 0.5 <= |x|). Difftest fn as_double." },
  { id := "longobj-as-double-rounds", pyFile := "Objects/longobject.c", pyFns := ["PyLong_AsDouble", "long_float"]
    statement := "PyLong_AsDouble(NULL) is SystemError, a non-int is TypeError('an integer is required'), and for every int a both PyLong_AsDouble(a) and float(a) are a rounded to the nearest double, ties to even, or OverflowError('int too large to convert to float') exactly when that rounds to infinity; the compact fast path and the _PyLong_Frexp path agree."
    source := "comment at longobject.c:3563-3564", status := .proven
    prop := ``FloatConv.AsDoubleExact, thm := some ``FloatConv.asDoubleExact_proven
    notes := "FloatConv.asDouble mirrors :3567-3596 (NULL, PyLong_Check, the compact (double)medium_value, _PyLong_Frexp, exponent > DBL_MAX_EXP, ldexp) and longFloat :5954-5961. The right-hand side Binary64.PyLong_AsDouble is F64.ofInt, nearest-even by F64.ofRat_nearest/ofRat_tie. Rejected wrong functions, each on 3.15.2 through _testlimitedcapi.pylong_asdouble and float(): TypeError for NULL (None passes NULL: SystemError 'Objects/longobject.c:3573: bad argument to internal function'); converting a float argument (1.5 gives TypeError 'an integer is required'); overflow only from 2**1024 on (2**1024-2**970 and its negative raise, 2**1024-2**970-1 gives 1.7976931348623157e+308); ties away from zero (2**53+1 gives 9007199254740992.0); truncation (2**54+3 gives 18014398509481988.0). Difftest fns as_double, as_double_capi." },
  { id := "longobj-from-double", pyFile := "Objects/longobject.c", pyFns := ["PyLong_FromDouble"]
    statement := "PyLong_FromDouble(x) is OverflowError('cannot convert float infinity to integer') for an infinity, ValueError('cannot convert float NaN to integer') for a NaN, and otherwise the canonical int of x truncated toward zero, on the (long) fast path inside (-2**63, 2**63) and through frexp, ldexp and the digit loop outside it."
    source := "comment at longobject.c:471-480; int() docs: truncates toward zero", status := .proven
    prop := ``FloatConv.FromDoubleExact, thm := some ``FloatConv.fromDoubleExact_proven
    notes := "FloatConv.fromDouble mirrors :469-521 on Binary64.F64: the comparison with -int_max and int_max (int_max is (double)2**63), the C truncation, isinf before isnan, the sign, frexp, ndig, long_alloc, ldexp and the loop bits = (digit)frac; frac -= bits; frac = ldexp(frac, 30) (fdLoop), and _PyLong_FlipSign. The proof shows each frac exact (FloatConv.fdLoop_spec). Rejected wrong functions, on 3.15.2: rounding (int(2.5) is 2), flooring (int(-2.5) is -2), NaN as OverflowError (int(nan) is ValueError), infinity as ValueError (OverflowError), a fast path closed at -2**63 that loses the sign (int(-2.0**63) is -9223372036854775808). Difftest fn from_double." },
  { id := "longobj-true-divide-rounds", pyFile := "Objects/longobject.c", pyFns := ["long_true_divide"]
    statement := "a / b is the correctly rounded quotient, and raises OverflowError exactly when that rounds to infinity."
    source := "comment at longobject.c:4601", status := .open
    prop := ``TrueDivideRounds
    notes := "FloatConv.trueDivideF mirrors longobject.c:4607-4861 on Binary64.F64 (fast path :4728-4739, the diff and shift checks :4741-4758, tdShift :4760-4801, the x_divrem / inplace_divrem1 step, extra_bits rounding :4825-4838, the overflow test :4845-4847 and ldexp :4848); difftest true_div agrees 3 seeds x 17000. Open: the theorem that it equals ofRat (a/b) with OverflowError exactly when that rounds past DBL_MAX is not proven (needs the subnormal shift, the inexact sticky bit and the extra_bits half-even rounding reduced to Binary64.roundInt, as frexp_spec does for _PyLong_Frexp); TrueDivideRounds still states it over the older Cplx.Dbl mirror." }
]

end PyLean.LongObj
