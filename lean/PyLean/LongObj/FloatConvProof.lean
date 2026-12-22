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

/-- A natural that binary64 holds: below `2 ^ 53`, or up to `2 ^ 55` and a multiple of 4. -/
def OkV (V : Nat) : Prop := V < 2 ^ 53 ∨ (V ≤ 2 ^ 55 ∧ V % 4 = 0)

theorem okV_grid {V : Nat} (h : OkV V) : ∃ (N : Nat) (e : Int), N < 2 ^ 53 ∧ 0 ≤ e ∧ e ≤ 3 ∧
    (V : Rat) = (N : Rat) * pw e := by
  rcases h with h | ⟨h1, h2⟩
  · exact ⟨V, 0, h, by omega, by omega, by rw [pw_zero, Rat.mul_one]⟩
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
    have hbig : (P * 2 ^ 30 + d) * 2 ^ (30 * rest.length) ≤ 2 ^ 55 := by
      rcases hok with h | h <;> omega
    have hpos := Nat.two_pow_pos (30 * rest.length)
    have hP' : P * 2 ^ 30 + d ≤ 2 ^ 55 := by
      have : (P * 2 ^ 30 + d) * 1 ≤ (P * 2 ^ 30 + d) * 2 ^ (30 * rest.length) :=
        Nat.mul_le_mul_left _ hpos
      omega
    have hPs : P ≤ 2 ^ 25 := by omega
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
        rcases hok with h | h <;> omega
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
  have hok : OkV (val (frexpRound (d :: t))) := by right; rw [hX]; omega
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


end PyLean.LongObj.FloatConv
