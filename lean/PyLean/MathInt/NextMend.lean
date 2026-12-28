import PyLean.MathInt.FltNext

/-! `math.nextafter`, Modules/mathmodule.c:2853-2965, CPython 3.15.2, by the place of each float in the
order of all floats. -/

namespace PyLean.MathInt.NextMend

open PyLean PyLean.Binary64 PyLean.Binary64.F64 PyLean.MathInt

/-- The place of a float that is not a NaN: both zeros at 0, the least subnormal at 1, each float one
place above the next lower one, inf last; the negative ones mirrored. -/
def place (x : F64) : Int := if x.sign then -((x.bits % 2 ^ 63 : Nat) : Int) else (x.bits % 2 ^ 63 : Nat)

/-- The direction from `x` to `y`. -/
def dir (x y : F64) : Int := if place x < place y then 1 else -1

/-- `place` is the order of the floats, and only a zero has its place with another float (its other
sign). For x and y converted from the arguments, x first:
steps left out or None: a NaN gives a NaN; equal values give y; else the float one place from x
towards y, where a zero has the sign of x.
steps an int: an error of its `__index__` passes; a negative one is ValueError; 0 gives x, a NaN x or y
gives itself, x first; steps that reach y or pass it give y; else the float that many places from x
towards y, where a zero has the sign of x. -/
def NextafterOf (next : Arg → Arg → Option Arg → Py F64) : Prop :=
  (∀ x y : F64, x.isNaN = false → y.isNaN = false →
    (F64.lt x y = true ↔ place x < place y) ∧ (F64.eq x y = true ↔ place x = place y) ∧
    (place x = place y → x.sign = y.sign → x = y)) ∧
  (∀ ox oy s e, convDouble ox = .error e → next ox oy s = .error e) ∧
  (∀ ox oy s x e, convDouble ox = .ok x → convDouble oy = .error e → next ox oy s = .error e) ∧
  ∀ ox oy x y, convDouble ox = .ok x → convDouble oy = .ok y →
    ((x.isNaN = true ∨ y.isNaN = true) → ∃ r, next ox oy none = .ok r ∧ r.isNaN = true) ∧
    (x.isNaN = false → y.isNaN = false →
      (place x = place y → next ox oy none = .ok y) ∧
      (place x ≠ place y → ∃ r, next ox oy none = .ok r ∧ r.isNaN = false ∧ place r = place x + dir x y ∧
        (place r = 0 → r.sign = x.sign))) ∧
    (∀ s e, _PyNumber_Index s = .error e → next ox oy (some s) = .error e) ∧
    ∀ s n, _PyNumber_Index s = .ok n →
      (n < 0 → next ox oy (some s) = .error (.valueError "steps must be a non-negative integer")) ∧
      (n = 0 → next ox oy (some s) = .ok x) ∧
      (0 < n → x.isNaN = true → next ox oy (some s) = .ok x) ∧
      (0 < n → x.isNaN = false → y.isNaN = true → next ox oy (some s) = .ok y) ∧
      (0 < n → x.isNaN = false → y.isNaN = false →
        ((place y - place x).natAbs ≤ n → next ox oy (some s) = .ok y) ∧
        (n < (place y - place x).natAbs → ∃ r, next ox oy (some s) = .ok r ∧ r.isNaN = false ∧
          place r = place x + n * dir x y ∧ (place r = 0 → r.sign = x.sign)))

def Nextafter : Prop := NextafterOf math_nextafter

/-! ### `place` is the order -/

theorem sign_iff (x : F64) : x.sign = true ↔ 2 ^ 63 ≤ x.bits := by simp [F64.sign]

theorem nan_iff (x : F64) : x.isNaN = true ↔ 2047 * 2 ^ 52 < x.bits % 2 ^ 63 := by
  rw [isNaN_eq]; unfold bexp frac; have := x.isLt; omega

theorem fin_iff (x : F64) : x.isFinite = true ↔ x.bits % 2 ^ 63 < 2047 * 2 ^ 52 := by
  rw [isFinite_eq]; unfold bexp; have := x.isLt; omega

theorem inf_iff (x : F64) : x.isInf = true ↔ x.bits % 2 ^ 63 = 2047 * 2 ^ 52 := by
  rw [isInf_eq]; unfold bexp frac; have := x.isLt; omega

/-- The value of the magnitude `m`. -/
def val (m : Nat) : Rat := (ofBits m).toRat

theorem val_lt {a b : Nat} (hb : b < 2047 * 2 ^ 52) (h : a < b) : val a < val b := by
  have step : ∀ m, m + 1 < 2047 * 2 ^ 52 → val m < val (m + 1) := by
    intro m hm
    have hbits : (ofBits m).bits = m := bits_ofBits_of_lt (by omega)
    have hs : (ofBits m).sign = false := by
      cases hc : (ofBits m).sign with
      | false => rfl
      | true => rw [sign_iff, hbits] at hc; omega
    have hf : (ofBits m).isFinite = true := by rw [fin_iff, hbits]; omega
    have h1 := (succ_value hs hf (by rw [hbits]; omega)).2.1
    rw [hbits] at h1
    unfold val
    rw [h1]
    have := pw_pos (ofBits m).lsbExp
    grind
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - a - 1, by omega⟩
  clear h
  induction k with
  | zero => exact step a hb
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := step (a + 1 + k) (by omega)
    grind

theorem val_zero : val 0 = 0 := by decide +kernel

theorem toRat_val {x : F64} (hf : x.isFinite = true) :
    x.toRat = if x.sign then -val (x.bits % 2 ^ 63) else val (x.bits % 2 ^ 63) := by
  have hlt := x.isLt
  cases hs : x.sign with
  | false =>
    have : ¬ 2 ^ 63 ≤ x.bits := by rw [← sign_iff, hs]; simp
    have e : ofBits (x.bits % 2 ^ 63) = x := by ext; rw [bits_ofBits_of_lt (by omega)]; omega
    simp [val, e]
  | true =>
    have h1 : 2 ^ 63 ≤ x.bits := by rw [← sign_iff, hs]
    have e : ofBits (x.bits % 2 ^ 63) = x.neg := by
      ext; unfold F64.neg; rw [if_pos h1, bits_ofBits_of_lt (by omega), bits_ofBits_of_lt (by omega)]; omega
    simp only [val, e, ite_true, toRat_neg]
    grind

theorem val_nonneg {m : Nat} (h : m < 2047 * 2 ^ 52) : 0 ≤ val m ∧ (val m = 0 ↔ m = 0) := by
  by_cases h0 : m = 0
  · subst h0; simp [val_zero]
  · have := val_lt h (show 0 < m by omega)
    rw [val_zero] at this
    exact ⟨Rat.le_of_lt this, fun e => by rw [e] at this; exact absurd this Rat.lt_irrefl, fun e => absurd e h0⟩

theorem place_finite {x y : F64} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (x.toRat < y.toRat ↔ place x < place y) ∧ (x.toRat = y.toRat ↔ place x = place y) := by
  rw [toRat_val hx, toRat_val hy]
  unfold place
  rw [fin_iff] at hx hy
  generalize x.bits % 2 ^ 63 = a at *
  generalize y.bits % 2 ^ 63 = b at *
  obtain ⟨a1, a2⟩ := val_nonneg hx
  obtain ⟨b1, b2⟩ := val_nonneg hy
  have tri : (a < b ∧ val a < val b) ∨ (a = b ∧ val a = val b) ∨ (b < a ∧ val b < val a) := by
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inl ⟨h, val_lt hy h⟩
    · exact .inr (.inl ⟨h, by rw [h]⟩)
    · exact .inr (.inr ⟨h, val_lt hx h⟩)
  have za : a = 0 ∨ 0 < val a := by
    by_cases h : a = 0
    · exact .inl h
    · right; have : val a ≠ 0 := fun e => h (a2.1 e); grind
  have zb : b = 0 ∨ 0 < val b := by
    by_cases h : b = 0
    · exact .inl h
    · right; have : val b ≠ 0 := fun e => h (b2.1 e); grind
  have za' : a = 0 → val a = 0 := a2.2
  have zb' : b = 0 → val b = 0 := b2.2
  cases x.sign <;> cases y.sign <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> grind

theorem order (x y : F64) (hx : x.isNaN = false) (hy : y.isNaN = false) :
    (F64.lt x y = true ↔ place x < place y) ∧ (F64.eq x y = true ↔ place x = place y) := by
  have nx : ¬ 2047 * 2 ^ 52 < x.bits % 2 ^ 63 := by rw [← nan_iff, hx]; simp
  have ny : ¬ 2047 * 2 ^ 52 < y.bits % 2 ^ 63 := by rw [← nan_iff, hy]; simp
  by_cases ix : x.bits % 2 ^ 63 = 2047 * 2 ^ 52 <;> by_cases iy : y.bits % 2 ^ 63 = 2047 * 2 ^ 52
  · have h1 := (inf_iff x).2 ix
    have h2 := (inf_iff y).2 iy
    unfold place F64.lt F64.eq
    simp only [hx, hy, h1, h2, ix, iy]
    cases x.sign <;> cases y.sign <;> simp
  · have h1 := (inf_iff x).2 ix
    have h2 : y.isInf = false := by cases h : y.isInf with | false => rfl | true => exact absurd ((inf_iff y).1 h) iy
    unfold place F64.lt F64.eq
    simp only [hx, hy, h1, h2, ix]
    cases x.sign <;> cases y.sign <;> simp <;> omega
  · have h1 := (inf_iff y).2 iy
    have h2 : x.isInf = false := by cases h : x.isInf with | false => rfl | true => exact absurd ((inf_iff x).1 h) ix
    unfold place F64.lt F64.eq
    simp only [hx, hy, h1, h2, iy]
    cases x.sign <;> cases y.sign <;> simp <;> omega
  · have fx : x.isFinite = true := (fin_iff x).2 (by omega)
    have fy : y.isFinite = true := (fin_iff y).2 (by omega)
    have := place_finite fx fy
    rw [lt_of_finite fx fy, eq_of_finite fx fy]
    simpa using this

/-! ### The two paths -/

theorem place_eq (x : F64) : place x = if 2 ^ 63 ≤ x.bits then -((x.bits % 2 ^ 63 : Nat) : Int) else (x.bits % 2 ^ 63 : Nat) := by
  unfold place; by_cases h : 2 ^ 63 ≤ x.bits
  · rw [if_pos ((sign_iff x).2 h), if_pos h]
  · rw [if_neg (by rw [sign_iff]; exact h), if_neg h]

theorem notNan_iff (x : F64) : x.isNaN = false ↔ x.bits % 2 ^ 63 ≤ 2047 * 2 ^ 52 := by
  have := nan_iff x
  cases h : x.isNaN with
  | false => rw [h] at this; simp at this; simp; omega
  | true => rw [h] at this; simp at this; simp; omega

theorem sign_eq (x y : F64) : x.sign = y.sign ↔ (2 ^ 63 ≤ x.bits ↔ 2 ^ 63 ≤ y.bits) := by
  rw [← sign_iff, ← sign_iff]; cases x.sign <;> cases y.sign <;> simp

theorem top_bit (x : F64) : x.bits.testBit 63 = x.sign := by
  have := x.isLt
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold F64.sign
  congr 1
  apply propext
  constructor <;> intro h <;> omega

theorem and_top (a : Nat) : a &&& 2 ^ 63 = if a.testBit 63 then 2 ^ 63 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : 63 = i
  · subst h; cases a.testBit 63 <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> decide
  · cases a.testBit 63 <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_two_pow, h] <;> simp

theorem dir_cases (x y : F64) : (place x < place y ∧ dir x y = 1) ∨ (¬ place x < place y ∧ dir x y = -1) := by
  unfold dir; by_cases h : place x < place y <;> simp [h]

theorem xor_sign (x y : F64) : ((x.bits ^^^ y.bits) &&& 2 ^ 63 != 0) = (x.sign != y.sign) := by
  rw [and_top, Nat.testBit_xor, top_bit, top_bit]
  cases x.sign <;> cases y.sign <;> decide

theorem and_or (y : F64) (k : Nat) (hk : k < 2 ^ 63) :
    ((y.bits &&& 2 ^ 63) ||| k) = (if 2 ^ 63 ≤ y.bits then 2 ^ 63 else 0) + k := by
  rw [and_top, top_bit]
  by_cases h : 2 ^ 63 ≤ y.bits
  · rw [(sign_iff y).2 h, if_pos h]
    have := Nat.two_pow_add_eq_or_of_lt hk 1
    simp only [ite_true]
    rw [Nat.mul_one] at this
    omega
  · have : y.sign = false := by cases hs : y.sign with | false => rfl | true => exact absurd ((sign_iff y).1 hs) h
    rw [this, if_neg h]; simp

/-- A float made from bits below 2^64. -/
theorem made (n : Nat) (hn : n < 2 ^ 64) : (ofBits n).bits = n := bits_ofBits_of_lt hn

/-- What is asked of a result, in bits. -/
def Good (x r : F64) (p : Int) : Prop := r.isNaN = false ∧ place r = p ∧ (place r = 0 → r.sign = x.sign)

theorem good_of (x : F64) (n : Nat) (hn : n < 2 ^ 64) (p : Int) (h1 : n % 2 ^ 63 ≤ 2047 * 2 ^ 52)
    (h2 : (if 2 ^ 63 ≤ n then -((n % 2 ^ 63 : Nat) : Int) else (n % 2 ^ 63 : Nat)) = p)
    (h3 : p = 0 → (2 ^ 63 ≤ n ↔ 2 ^ 63 ≤ x.bits)) : Good x (ofBits n) p := by
  have hp : place (ofBits n) = p := by rw [place_eq, made n hn]; exact h2
  exact ⟨by rw [notNan_iff, made n hn]; exact h1, hp, fun h => by rw [sign_eq, made n hn]; exact h3 (hp ▸ h)⟩

theorem one_step (x y : F64) (hx : x.isNaN = false) (hy : y.isNaN = false) (hp : place x ≠ place y) :
    Good x (F64.nextafter x y) (place x + dir x y) := by
  obtain ⟨o1, o2⟩ := order x y hx hy
  have heq : F64.eq x y = false := by cases h : F64.eq x y with | false => rfl | true => exact absurd (o2.1 h) hp
  have lx := x.isLt
  have ly := y.isLt
  have nx := (notNan_iff x).1 hx
  have ny := (notNan_iff y).1 hy
  have ys := sign_iff y
  have xs := sign_iff x
  rw [place_eq, place_eq] at hp o1
  unfold F64.nextafter dir
  simp only [hx, hy, Bool.or_false, Bool.false_eq_true, ite_false, heq]
  rw [place_eq x, place_eq y]
  by_cases hz : x.isZero = true
  · have hz' : x.bits % 2 ^ 63 = 0 := by
      have := (isZero_eq x).1 hz
      unfold bexp frac at this; omega
    rw [if_pos hz]
    by_cases h : 2 ^ 63 ≤ y.bits
    · rw [if_pos (ys.2 h)]
      apply good_of <;> omega
    · rw [if_neg (fun e => h (ys.1 e))]
      apply good_of <;> omega
  · have hz' : x.bits % 2 ^ 63 ≠ 0 := by
      intro h; apply hz; rw [isZero_eq]; unfold bexp frac; omega
    rw [if_neg hz]
    cases hl : F64.lt x y <;> cases hs : x.sign <;> rw [hl] at o1 <;> rw [hs] at xs <;>
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, false_iff, true_iff, bne_iff_ne, ne_eq,
        not_false_eq_true, reduceCtorEq] at o1 xs ⊢ <;>
      (apply good_of <;> omega)

theorem steps_path (x y : F64) (u : Nat) (hu : 0 < u) (hx : x.isNaN = false) (hy : y.isNaN = false) (g : F64 → Prop)
    (h1 : (place y - place x).natAbs ≤ u → g y)
    (h2 : ∀ r, u < (place y - place x).natAbs → Good x r (place x + u * dir x y) → g r) :
    g (if x.bits == y.bits then x
      else
        let signBit : Nat := 2 ^ 63
        let ax := x.bits % signBit
        let ay := y.bits % signBit
        if (x.bits ^^^ y.bits) &&& signBit != 0 then
          if ax + ay ≤ u then y
          else if ax < u then F64.ofBits ((y.bits &&& signBit) ||| (u - ax))
          else F64.ofBits (x.bits - u)
        else if ay < ax then
          if u ≤ ax - ay then F64.ofBits (x.bits - u) else y
        else
          if u ≤ ay - ax then F64.ofBits (x.bits + u) else y) := by
  have lx := x.isLt
  have ly := y.isLt
  have nx := (notNan_iff x).1 hx
  have ny := (notNan_iff y).1 hy
  simp only [xor_sign]
  have px := place_eq x
  have py := place_eq y
  by_cases he : x.bits = y.bits
  · have : x = y := F64.ext he
    rw [if_pos (by simpa using he), this]
    exact h1 (by rw [this]; simp)
  rw [if_neg (by simpa using he)]
  by_cases hs : x.sign = y.sign
  · have hs' := (sign_eq x y).1 hs
    rw [if_neg (by simp [hs])]
    by_cases hc : y.bits % 2 ^ 63 < x.bits % 2 ^ 63
    · rw [if_pos hc]
      by_cases hd : u ≤ x.bits % 2 ^ 63 - y.bits % 2 ^ 63
      · rw [if_pos hd]
        by_cases hq : u = x.bits % 2 ^ 63 - y.bits % 2 ^ 63
        · have : F64.ofBits (x.bits - u) = y := by apply F64.ext; rw [made _ (by omega)]; omega
          rw [this]; exact h1 (by omega)
        · apply h2 _ (by omega)
          rcases dir_cases x y with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d2]
          all_goals (apply good_of <;> (try split) <;> omega)
      · rw [if_neg hd]; exact h1 (by omega)
    · rw [if_neg hc]
      by_cases hd : u ≤ y.bits % 2 ^ 63 - x.bits % 2 ^ 63
      · rw [if_pos hd]
        by_cases hq : u = y.bits % 2 ^ 63 - x.bits % 2 ^ 63
        · have : F64.ofBits (x.bits + u) = y := by apply F64.ext; rw [made _ (by omega)]; omega
          rw [this]; exact h1 (by omega)
        · apply h2 _ (by omega)
          rcases dir_cases x y with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d2]
          all_goals (apply good_of <;> (try split) <;> omega)
      · rw [if_neg hd]; exact h1 (by omega)
  · have hs' : ¬ (2 ^ 63 ≤ x.bits ↔ 2 ^ 63 ≤ y.bits) := fun h => hs ((sign_eq x y).2 h)
    rw [if_pos (by simpa using hs)]
    by_cases hd : x.bits % 2 ^ 63 + y.bits % 2 ^ 63 ≤ u
    · rw [if_pos hd]; exact h1 (by omega)
    · rw [if_neg hd]
      by_cases ha : x.bits % 2 ^ 63 < u
      · rw [if_pos ha, and_or y _ (by omega)]
        apply h2 _ (by omega)
        rcases dir_cases x y with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d2]
        all_goals (apply good_of <;> (repeat' split) <;> omega)
      · rw [if_neg ha]
        apply h2 _ (by omega)
        rcases dir_cases x y with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d2]
        all_goals (apply good_of <;> (try split) <;> omega)

theorem nextafter_proven : Nextafter := by
  refine ⟨fun x y hx hy => ⟨(order x y hx hy).1, (order x y hx hy).2, fun hp hs => ?_⟩, fun ox oy s e h => ?_,
    fun ox oy s x e h1 h2 => ?_, fun ox oy x y h1 h2 => ⟨fun hn => ?_, fun hx hy => ⟨fun hp => ?_, fun hp => ?_⟩,
      fun s e he => ?_, fun s n hi => ?_⟩⟩
  · rw [place_eq, place_eq] at hp
    rw [sign_eq] at hs
    have := x.isLt
    have := y.isLt
    apply F64.ext
    by_cases h : 2 ^ 63 ≤ x.bits
    · rw [if_pos h, if_pos (hs.1 h)] at hp; have := hs.1 h; omega
    · rw [if_neg h, if_neg (fun e => h (hs.2 e))] at hp; have : ¬ 2 ^ 63 ≤ y.bits := fun e => h (hs.2 e); omega
  · simp [math_nextafter, h, bind, Except.bind]
  · simp [math_nextafter, h1, h2, bind, Except.bind]
  · refine ⟨F64.qnan, ?_, by decide +kernel⟩
    have : F64.nextafter x y = F64.qnan := by unfold F64.nextafter; rcases hn with h | h <;> simp [h]
    simp [math_nextafter, h1, h2, bind, Except.bind, this]
  · have : F64.nextafter x y = y := by unfold F64.nextafter; simp [hx, hy, (order x y hx hy).2.2 hp]
    simp [math_nextafter, h1, h2, bind, Except.bind, this]
  · obtain ⟨g1, g2, g3⟩ := one_step x y hx hy hp
    exact ⟨F64.nextafter x y, by simp [math_nextafter, h1, h2, bind, Except.bind], g1, g2, g3⟩
  · simp [math_nextafter, h1, h2, he, bind, Except.bind]
  · refine ⟨fun hn => ?_, fun hn => ?_, fun hn hx => ?_, fun hn hx hy => ?_, fun hn hx hy => ?_⟩
    · simp [math_nextafter, h1, h2, hi, bind, Except.bind, hn]
    · subst hn; simp [math_nextafter, h1, h2, hi, bind, Except.bind, UINT64_MAX]
    all_goals
      have hn' : ¬ n < 0 := by omega
      obtain ⟨u, hu⟩ : ∃ u : Nat, u = if (UINT64_MAX : Int) ≤ n then UINT64_MAX else n.toNat := ⟨_, rfl⟩
      have hu0 : 0 < u := by rw [hu]; unfold UINT64_MAX; split <;> omega
      have hu1 : (u == 0) = false := by simpa using (by omega : u ≠ 0)
    · simp [math_nextafter, h1, h2, hi, bind, Except.bind, hn', ← hu, hu1, hx]
    · simp [math_nextafter, h1, h2, hi, bind, Except.bind, hn', ← hu, hu1, hx, hy]
    · have lx := x.isLt
      have ly := y.isLt
      have hd : (place y - place x).natAbs < UINT64_MAX := by
        have nx := (notNan_iff x).1 hx
        have ny := (notNan_iff y).1 hy
        rw [place_eq, place_eq]; unfold UINT64_MAX; omega
      have run := steps_path x y u hu0 hx hy
        (fun r => ((place y - place x).natAbs ≤ n → r = y) ∧
          (n < (place y - place x).natAbs → r.isNaN = false ∧ place r = place x + n * dir x y ∧ (place r = 0 → r.sign = x.sign)))
        (fun h => ⟨fun _ => rfl, fun h' => by exfalso; rw [hu] at h; split at h <;> omega⟩)
        (fun r h hg => ⟨fun h' => by exfalso; rw [hu] at h; split at h <;> omega, fun h' => by
          have : (u : Int) = n := by rw [hu]; split <;> omega
          rw [← this]; exact hg⟩)
      have e : math_nextafter ox oy (some s) = .ok (if x.bits == y.bits then x
          else
            let signBit : Nat := 2 ^ 63
            let ax := x.bits % signBit
            let ay := y.bits % signBit
            if (x.bits ^^^ y.bits) &&& signBit != 0 then
              if ax + ay ≤ u then y
              else if ax < u then F64.ofBits ((y.bits &&& signBit) ||| (u - ax))
              else F64.ofBits (x.bits - u)
            else if ay < ax then
              if u ≤ ax - ay then F64.ofBits (x.bits - u) else y
            else
              if u ≤ ay - ax then F64.ofBits (x.bits + u) else y) := by
        simp only [math_nextafter, h1, h2, hi, bind, Except.bind, hn', ite_false, ← hu, hu1, Bool.false_eq_true, hx, hy]
        repeat' split
        all_goals rfl
      rw [e]
      exact ⟨fun h => by rw [run.1 h], fun h => ⟨_, rfl, run.2 h⟩⟩

/-! ### Wrong functions -/

def tiny : F64 := ofBits 1

theorem facts {next : Arg → Arg → Option Arg → Py F64} (h : NextafterOf next) :
    (∃ r, next (.float (F64.zero false)) (.float (ofBits 5)) none = .ok r ∧ place r = 1) ∧
    (∃ r, next (.float (F64.zero false)) (.float (ofBits 5)) (some (.int 2)) = .ok r ∧ place r = 2) ∧
    next (.float (F64.zero false)) (.float (ofBits 5)) (some (.int 9)) = .ok (ofBits 5) := by
  have h1 := h.2.2.2 (.float (F64.zero false)) (.float (ofBits 5)) _ _ rfl rfl
  obtain ⟨r, a1, _, a3, _⟩ := (h1.2.1 (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)
  have h2 := (h1.2.2.2 (.int 2) 2 rfl).2.2.2.2 (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨q, b1, _, b3, _⟩ := h2.2 (by decide +kernel)
  have h3 := (h1.2.2.2 (.int 9) 9 rfl).2.2.2.2 (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨r, a1, a3.trans (by decide +kernel)⟩, ⟨q, b1, b3.trans (by decide +kernel)⟩, h3.1 (by decide +kernel)⟩

def placeOf (r : Py F64) : Option Int := r.toOption.map place

/-- `y` without steps and `x` with them (the review's). -/
theorem ends_wrong : ¬ NextafterOf (fun ox oy s => match s with | none => convDouble oy | some _ => convDouble ox) := fun h => by
  obtain ⟨r, e, p⟩ := (facts h).1
  have := congrArg placeOf e
  simp only [placeOf, Except.toOption, Option.map, p] at this
  exact absurd this (by decide +kernel)
/-- One step whatever `steps` is. -/
theorem single_wrong : ¬ NextafterOf (fun ox oy _ => math_nextafter ox oy none) := fun h => by
  obtain ⟨r, e, p⟩ := (facts h).2.1
  have := congrArg placeOf e
  simp only [placeOf, Except.toOption, Option.map, p] at this
  exact absurd this (by decide +kernel)
/-- No stop at `y`: always towards +inf. -/
theorem past_wrong : ¬ NextafterOf (fun ox _ s => math_nextafter ox (.float (F64.inf false)) s) := fun h =>
  absurd (congrArg placeOf (facts h).2.2) (by decide +kernel)
/-- `y` for a zero step count, as for steps that reach `y`. -/
theorem zeroSteps_wrong : ¬ NextafterOf (fun ox oy s => match s with
    | some (.int 0) => convDouble oy
    | s => math_nextafter ox oy s) := fun h =>
  absurd (congrArg placeOf (((h.2.2.2 (.float (F64.zero false)) (.float (ofBits 5)) _ _ rfl rfl).2.2.2 (.int 0) 0 rfl).2.1 rfl))
    (by decide +kernel)

end PyLean.MathInt.NextMend
