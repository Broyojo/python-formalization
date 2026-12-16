import PyLean.Binary64.Exact
import PyLean.Binary64.OpenProps

/-!
`PyFloat_Pack2`, `Objects/floatobject.c:1895-2000`, and `PyFloat_Unpack2`, :2090-2143
(CPython 3.15.2), on every input: the pack is round to nearest, ties to even, in binary16
(`roundPos binary16`, the rounding whose nearest and tie properties `Round.lean` proves for
every format), with `OverflowError` exactly where that rounding overflows; the unpack reads
every 16-bit pattern as its binary16 value; and the two invert each other on all 65536
patterns in both byte orders.
-/

namespace PyLean.Binary64

open PyLean F64

/-! ## `roundPos` through the integer part -/

theorem nat_eq_of_floor {q B : Nat} {w : Rat} (h1 : (q : Rat) ≤ w) (h2 : w < (q : Rat) + 1)
    (h3 : (B : Rat) ≤ w) (h4 : w < (B : Rat) + 1) : q = B := by
  have a : (q : Rat) < ((B + 1 : Nat) : Rat) := by rw [cast_succ]; grind
  have b : (B : Rat) < ((q + 1 : Nat) : Rat) := by rw [cast_succ]; grind
  have := Rat.natCast_lt_natCast.1 a
  have := Rat.natCast_lt_natCast.1 b
  omega

/-- `roundPos f n d`, read off the integer part `B` and the rest `F` of `(n / d) / 2 ^ e`. -/
theorem roundPos_by_floor (f : Fmt) {n d : Nat} (hd : 0 < d) {B : Nat}
    (hB1 : (B : Rat) ≤ (n : Rat) / d / pw (roundExp f n d))
    (hB2 : (n : Rat) / d / pw (roundExp f n d) < (B : Rat) + 1) :
    roundPos f n d =
      (let F := (n : Rat) / d / pw (roundExp f n d) - B
       let q' := if 1 / 2 < F ∨ (F = 1 / 2 ∧ B % 2 = 1) then B + 1 else B
       let r : Nat × Int :=
         if q' = 2 ^ f.p then (2 ^ (f.p - 1), roundExp f n d + 1) else (q', roundExp f n d)
       if (f.emax : Int) < r.2 + ((f.p - 1 : Nat) : Int) then none else some r) := by
  obtain ⟨hD, hr, hQ⟩ := divPow2_spec (n := n) hd (roundExp f n d)
  obtain ⟨hx0, hx1, hup, htie, hdown⟩ := frac_facts hD hr
  have hq : (divPow2 n d (roundExp f n d)).1 = B := by
    apply nat_eq_of_floor (w := (n : Rat) / d / pw (roundExp f n d)) _ _ hB1 hB2
    · rw [← hQ]; grind
    · rw [← hQ]; grind
  have hF : (n : Rat) / d / pw (roundExp f n d) - B =
      ((divPow2 n d (roundExp f n d)).2.1 : Rat) / ((divPow2 n d (roundExp f n d)).2.2 : Nat) := by
    rw [← hQ, hq]; grind
  have hround : roundInt (divPow2 n d (roundExp f n d)).1 (divPow2 n d (roundExp f n d)).2.1
      (divPow2 n d (roundExp f n d)).2.2 =
      (if 1 / 2 < (n : Rat) / d / pw (roundExp f n d) - B ∨
        ((n : Rat) / d / pw (roundExp f n d) - B = 1 / 2 ∧ B % 2 = 1) then B + 1 else B) := by
    rw [hF]
    rcases roundInt_cases (divPow2 n d (roundExp f n d)).1 (divPow2 n d (roundExp f n d)).2.1
      (divPow2 n d (roundExp f n d)).2.2 with ⟨c1, e⟩ | ⟨c1, c2, e⟩ | ⟨c1, c2, e⟩ | ⟨c1, c2, e⟩
    · rw [e, hq, if_pos (Or.inl (hup c1))]
    · rw [e, hq, if_pos (Or.inr ⟨htie c1, by rw [← hq]; exact c2⟩)]
    · rw [e, hq, if_neg]
      intro h
      rcases h with h | ⟨_, h⟩
      · rw [htie c1] at h; exact absurd h (Rat.lt_irrefl)
      · rw [← hq] at h; omega
    · rw [e, hq, if_neg]
      have := hdown c1 c2
      intro h
      rcases h with h | ⟨h, _⟩ <;> grind
  show (let e := roundExp f n d
    let t := divPow2 n d e
    let q' := roundInt t.1 t.2.1 t.2.2
    let r : Nat × Int := if q' = 2 ^ f.p then (2 ^ (f.p - 1), e + 1) else (q', e)
    if (f.emax : Int) < r.2 + ((f.p - 1 : Nat) : Int) then none else some r) = _
  simp only [hround]

/-- `⌊log₂ v⌋` is unique. -/
theorem floorLog2_unique {v : Rat} {a c : Int} (h1 : pw a ≤ v) (h2 : v < pw (a + 1)) (h3 : pw c ≤ v)
    (h4 : v < pw (c + 1)) : a = c := by
  rcases Int.lt_trichotomy a c with h | h | h
  · have := pw_le (show a + 1 ≤ c by omega); grind
  · exact h
  · have := pw_le (show c + 1 ≤ a by omega); grind

theorem roundExp16 {n d : Nat} (hn : 0 < n) (hd : 0 < d) {e1 : Int}
    (h1 : pw e1 ≤ (n : Rat) / d) (h2 : (n : Rat) / d < pw (e1 + 1)) :
    roundExp binary16 n d = max (e1 - 10) (-24) := by
  obtain ⟨a, b⟩ := floorLog2Q_spec hn hd
  have := floorLog2_unique a b h1 h2
  unfold roundExp
  rw [this]
  rfl

theorem c1024_hasVal : HasVal (F64.ofBits 0x4090000000000000) ((1024 : Nat) : Rat) := by
  unfold HasVal; decide +kernel

theorem half_eq : ((1 : Nat) : Rat) * pw (-1) = 1 / 2 := by decide +kernel

theorem pw_div {v : Rat} (a b : Int) : v * pw a / pw b = v * pw (a - b) := by
  rw [Rat.div_def, ← pw_neg, Rat.mul_assoc, ← pw_add]; rfl

/-! ## Pack, finite branch -/

/-- `roundPos binary16` once the rounding direction `up` is known: the carry out of the
eleven bits at `2048`, and overflow past `emax = 15`. -/
def round16 (up : Bool) (B : Nat) (e : Int) : Option (Nat × Int) :=
  let q' := if up then B + 1 else B
  let r : Nat × Int := if q' = 2048 then (1024, e + 1) else (q', e)
  if (15 : Int) < r.2 + 10 then none else some r

theorem roundPos16_eq {n d : Nat} (hd : 0 < d) {B : Nat}
    (hB1 : (B : Rat) ≤ (n : Rat) / d / pw (roundExp binary16 n d))
    (hB2 : (n : Rat) / d / pw (roundExp binary16 n d) < (B : Rat) + 1) :
    roundPos binary16 n d = round16 (decide (1 / 2 < (n : Rat) / d / pw (roundExp binary16 n d) - B ∨
      ((n : Rat) / d / pw (roundExp binary16 n d) - B = 1 / 2 ∧ B % 2 = 1))) B (roundExp binary16 n d) := by
  rw [roundPos_by_floor binary16 hd hB1 hB2]
  unfold round16
  generalize (n : Rat) / d / pw (roundExp binary16 n d) - B = F
  generalize roundExp binary16 n d = e
  by_cases h : 1 / 2 < F ∨ (F = 1 / 2 ∧ B % 2 = 1) <;> simp only [h, decide_true, decide_false,
    ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- What the packed fields are for a rounded `(m, e)`: a subnormal (or zero) below `2 ** 10`,
otherwise the biased exponent `e + 25` and the ten fraction bits. -/
def fields16 (r : Nat × Int) : Nat × Nat :=
  if r.1 < 1024 then (0, r.1) else ((r.2 + 25).toNat, r.1 - 1024)

/-- The rounding tail of floatobject.c:1962-1976 with `f2`, `e` given. -/
def pack2Tail (f2 : F64) (e2 : Int) : Py (Nat × Nat) :=
  let f3 := F64.mul f2 (F64.ofBits 0x4090000000000000)
  let bits := f3.truncInt.toNat
  let d := F64.sub f3 (F64.ofInt bits)
  if F64.gt d dHalf || (F64.eq d dHalf && bits % 2 == 1) then
    let b1 := bits + 1
    if b1 == 1024 then
      let e3 := e2 + 1
      if e3 == 31 then pack2Overflow else .ok (e3.toNat, 0)
    else .ok (e2.toNat, b1)
  else .ok (e2.toNat, bits)

/-- `pack2Tail` once the direction `up` and the truncated `bits` are known. -/
def tail16 (up : Bool) (bits : Nat) (e2 : Int) : Py (Nat × Nat) :=
  if up then
    if bits + 1 == 1024 then
      if e2 + 1 == 31 then pack2Overflow else .ok ((e2 + 1).toNat, 0)
    else .ok (e2.toNat, bits + 1)
  else .ok (e2.toNat, bits)

theorem pack2Finite_unfold (x : F64) : pack2Finite x =
    (if 16 ≤ (F64.frexp x).2 - 1 then pack2Overflow
     else if (F64.frexp x).2 - 1 < -25 then pack2Tail d0 0
     else if (F64.frexp x).2 - 1 < -14 then
       pack2Tail (F64.ldexp (F64.mul (F64.frexp x).1 d2) (14 + ((F64.frexp x).2 - 1))) 0
     else pack2Tail (F64.sub (F64.mul (F64.frexp x).1 d2) d1) ((F64.frexp x).2 - 1 + 15)) := by
  unfold pack2Finite
  generalize F64.frexp x = p
  obtain ⟨f0, e0⟩ := p
  dsimp only
  by_cases h1 : 16 ≤ e0 - 1 <;> simp only [h1, ↓reduceIte]
  by_cases h2 : e0 - 1 < -25 <;> simp only [h2, ↓reduceIte]
  · rfl
  by_cases h3 : e0 - 1 < -14 <;> simp only [h3, ↓reduceIte] <;> rfl

/-- The rounding decision of floatobject.c:1967, once `f3` holds `N * 2 ^ e3 < 2048` exactly. -/
theorem pack2_tail {f3 : F64} {N : Nat} {e3 : Int} (hf3 : HasVal f3 ((N : Rat) * pw e3)) (hN : N < 2 ^ 53)
    (he3 : -1074 ≤ e3) (hlt : (N : Rat) * pw e3 < 2048) :
    ∃ B3 : Nat, (B3 : Rat) ≤ (N : Rat) * pw e3 ∧ (N : Rat) * pw e3 < (B3 : Rat) + 1 ∧
      (let bits := f3.truncInt.toNat
       let d := F64.sub f3 (F64.ofInt bits)
       (F64.gt d dHalf || (F64.eq d dHalf && bits % 2 == 1))) =
        decide (1 / 2 < (N : Rat) * pw e3 - B3 ∨ ((N : Rat) * pw e3 - B3 = 1 / 2 ∧ B3 % 2 = 1)) ∧
      f3.truncInt.toNat = B3 := by
  have hw : (N : Rat) * pw e3 < ((2 ^ 53 : Nat) : Rat) := by
    have : (2048 : Rat) < ((2 ^ 53 : Nat) : Rat) := by decide
    grind
  obtain ⟨B, ht, hB1, hB2, hsub⟩ := trunc_frac hf3 hN he3 hw
  refine ⟨B, hB1, hB2, ?_, by rw [ht]; rfl⟩
  simp only [ht, Int.toNat_natCast]
  rw [gt_hasVal hsub dHalf_hasVal, eq_hasVal hsub dHalf_hasVal, half_eq]
  by_cases h1 : 1 / 2 < (N : Rat) * pw e3 - B <;> by_cases h2 : (N : Rat) * pw e3 - B = 1 / 2 <;>
    by_cases h3 : B % 2 = 1 <;> simp [h1, h2, h3]

/-- The model's tail is `tail16` of the integer part and the rest of the exact `f * 1024`. -/
theorem pack2Tail_spec {f2 : F64} (e2 : Int) {N : Nat} {e3 : Int}
    (hf3 : HasVal (F64.mul f2 (F64.ofBits 0x4090000000000000)) ((N : Rat) * pw e3)) (hN : N < 2 ^ 53)
    (he3 : -1074 ≤ e3) (hlt : (N : Rat) * pw e3 < 2048) :
    ∃ B3 : Nat, (B3 : Rat) ≤ (N : Rat) * pw e3 ∧ (N : Rat) * pw e3 < (B3 : Rat) + 1 ∧
      pack2Tail f2 e2 = tail16 (decide (1 / 2 < (N : Rat) * pw e3 - B3 ∨
        ((N : Rat) * pw e3 - B3 = 1 / 2 ∧ B3 % 2 = 1))) B3 e2 := by
  obtain ⟨B3, hB1, hB2, hcond, hbits⟩ := pack2_tail hf3 hN he3 hlt
  refine ⟨B3, hB1, hB2, ?_⟩
  unfold pack2Tail tail16
  simp only at hcond
  simp only [hbits] at hcond ⊢
  rw [hcond]

theorem caseB_eq : tail16 false 0 0 = match round16 false 0 (-24) with
    | none => pack2Overflow
    | some r => .ok (fields16 r) := by decide

theorem caseC_eq (u : Bool) {B : Nat} (hB : B < 1024) : tail16 u B 0 = match round16 u B (-24) with
    | none => pack2Overflow
    | some r => .ok (fields16 r) := by
  cases u
  · have h1 : ¬ B = 2048 := by omega
    have c : ¬ ((15 : Int) < -24 + 10) := by decide
    simp only [tail16, round16, fields16, Bool.false_eq_true, ↓reduceIte, h1, hB, c]
    rfl
  · by_cases h : B + 1 = 1024
    · have h1 : (B + 1 == 1024) = true := by simp [h]
      simp only [tail16, round16, fields16, ↓reduceIte, h1, h]
      rfl
    · have h1 : (B + 1 == 1024) = false := by simp; omega
      have h2 : ¬ B + 1 = 2048 := by omega
      have h3 : B + 1 < 1024 := by omega
      have c : ¬ ((15 : Int) < -24 + 10) := by decide
      simp only [tail16, round16, fields16, ↓reduceIte, h1, h2, h3, Bool.false_eq_true, c]
      rfl

theorem caseD_eq (u : Bool) {B3 : Nat} {e1 : Int} (hB : B3 < 1024) (h1 : -14 ≤ e1) (h2 : e1 < 16) :
    tail16 u B3 (e1 + 15) = match round16 u (B3 + 1024) (e1 - 10) with
    | none => pack2Overflow
    | some r => .ok (fields16 r) := by
  cases u
  · have a1 : ¬ B3 + 1024 = 2048 := by omega
    have a2 : ¬ (15 : Int) < e1 - 10 + 10 := by omega
    have a3 : ¬ B3 + 1024 < 1024 := by omega
    simp only [tail16, round16, fields16, Bool.false_eq_true, ↓reduceIte, a1, a2, a3]
    have : (e1 - 10 + 25).toNat = (e1 + 15).toNat := by omega
    rw [this, show B3 + 1024 - 1024 = B3 by omega]
  · by_cases h : B3 + 1 = 1024
    · have a1 : (B3 + 1 == 1024) = true := by simp [h]
      have a2 : B3 + 1 + 1024 = 2048 := by omega
      simp only [tail16, round16, fields16, ↓reduceIte, a1, a2]
      by_cases he : e1 = 15
      · subst he
        simp only [show ((15 : Int) + 15 + 1 == 31) = true by decide, ↓reduceIte]
        rfl
      · have a3 : (e1 + 15 + 1 == 31) = false := by simp; omega
        have a4 : ¬ (15 : Int) < e1 - 10 + 1 + 10 := by omega
        simp only [a3, a4, Bool.false_eq_true, ↓reduceIte, show ¬ (1024 < 1024) by decide]
        have : (e1 - 10 + 1 + 25).toNat = (e1 + 15 + 1).toNat := by omega
        rw [this]
    · have a1 : (B3 + 1 == 1024) = false := by simp; omega
      have a2 : ¬ B3 + 1024 + 1 = 2048 := by omega
      have a3 : ¬ (15 : Int) < e1 - 10 + 10 := by omega
      have a4 : ¬ B3 + 1024 + 1 < 1024 := by omega
      simp only [tail16, round16, fields16, ↓reduceIte, a1, a2, a3, a4, Bool.false_eq_true]
      have : (e1 - 10 + 25).toNat = (e1 + 15).toNat := by omega
      rw [this, show B3 + 1024 + 1 - 1024 = B3 + 1 by omega]

theorem natCast_sub' {a k : Nat} (h : k ≤ a) : ((a - k : Nat) : Rat) = (a : Rat) - (k : Rat) := by
  have : ((a - k : Nat) : Rat) + (k : Rat) = (a : Rat) := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel h]
  grind

/-- `PyFloat_Pack2` on a positive finite double, floatobject.c:1927-1977: overflow exactly
when `roundPos binary16` overflows, otherwise the fields of the rounded value. -/
theorem pack2Finite_spec {y : F64} (hf : y.isFinite = true) (hz : y.isZero = false) (hs : y.sign = false) :
    pack2Finite y = match roundPos binary16 y.toRat.num.natAbs y.toRat.den with
      | none => pack2Overflow
      | some r => .ok (fields16 r) := by
  have hM := mant_pos_of_not_zero hz
  have hv : y.toRat = (y.mant : Rat) * pw y.lsbExp := by rw [toRat_of_finite hf, hs]; rfl
  have hvpos : 0 < y.toRat := by rw [hv]; exact Rat.mul_pos (natCast_pos' hM) (pw_pos _)
  obtain ⟨hn, hd, hnd⟩ := natAbs_div_den (Rat.ne_of_gt hvpos)
  rw [if_neg (Rat.not_lt.2 (Rat.le_of_lt hvpos))] at hnd
  generalize y.toRat.num.natAbs = n at hn hnd
  generalize y.toRat.den = d at hd hnd
  obtain ⟨hfr1, hfr2⟩ := frexp_hasVal hf hz
  rw [hs] at hfr1
  simp only [Bool.false_eq_true, ↓reduceIte] at hfr1
  generalize hb : Nat.log2 y.mant + 1 = b at hfr1 hfr2
  have hMb : y.mant < 2 ^ b := by rw [← hb]; exact Nat.lt_log2_self
  have hbM : 2 ^ (b - 1) ≤ y.mant := by
    rw [← hb, Nat.add_sub_cancel]; exact Nat.log2_self_le (by omega)
  have hb53 : b ≤ 53 := by have := (Nat.log2_lt (by omega)).2 (mant_lt y); omega
  have hb1 : 1 ≤ b := by omega
  have hlo : pw (y.lsbExp + b - 1) ≤ y.toRat := by
    rw [hv, show y.lsbExp + (b : Int) - 1 = ((b - 1 : Nat) : Int) + y.lsbExp by omega, pw_add, pw_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hbM) (Rat.le_of_lt (pw_pos _))
  have hhi : y.toRat < pw (y.lsbExp + b - 1 + 1) := by
    rw [hv, show y.lsbExp + (b : Int) - 1 + 1 = (b : Int) + y.lsbExp by omega, pw_add, pw_natCast]
    exact (Rat.mul_lt_mul_right (pw_pos _)).2 (Rat.natCast_lt_natCast.2 hMb)
  rw [← hnd] at hlo hhi hv
  have hL := lsbExp_ge y
  have hf1v : (y.mant : Rat) * pw (-(b : Int)) * ((2 : Nat) : Rat) = (y.mant : Rat) * pw (1 - (b : Int)) := by
    rw [show (1 : Int) - b = -(b : Int) + 1 by omega, pw_succ]
    have : ((2 : Nat) : Rat) = 2 := rfl
    rw [this]; grind
  have hd2 : HasVal d2 ((2 : Nat) : Rat) := d2_hasVal
  have hf1 := mul_hasVal hfr1 hd2 (mant_lt y) (by omega) (by omega) hf1v
  rw [hf1v] at hf1
  rw [pack2Finite_unfold, hfr2]
  generalize (F64.frexp y).1 = m0 at hf1
  have hE : y.lsbExp + (b : Int) - 1 = y.lsbExp + b - 1 := rfl
  generalize he1 : y.lsbExp + (b : Int) - 1 = e1 at hlo hhi
  have hre := roundExp16 hn hd hlo hhi
  by_cases h16 : 16 ≤ e1
  · -- overflow, :1944-1946
    rw [if_pos h16]
    have hR : roundPos binary16 n d = none := by
      unfold roundPos
      simp only [hre, show binary16.p = 11 from rfl, show binary16.emax = 15 from rfl]
      generalize roundInt _ _ _ = q'
      by_cases hq : q' = 2 ^ 11
      · simp only [hq, ↓reduceIte]
        rw [if_pos (by omega)]
      · simp only [hq, ↓reduceIte]
        rw [if_pos (by omega)]
    rw [hR]
  rw [if_neg h16]
  have hwv : ∀ e : Int, (n : Rat) / d / pw e = (y.mant : Rat) * pw (y.lsbExp - e) := by
    intro e; rw [hv, pw_div]
  by_cases h25 : e1 < -25
  · -- underflow to zero, :1947-1951
    rw [if_pos h25]
    have hre' : roundExp binary16 n d = -24 := by rw [hre]; omega
    have hw : (n : Rat) / d / pw (roundExp binary16 n d) < 1 / 2 := by
      rw [hre', Rat.div_def, ← pw_neg]
      have h1 : pw (e1 + 1) * pw (-(-24)) ≤ 1 / 2 := by
        rw [← pw_add, ← half_eq, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
        exact pw_le (by omega)
      have h2 := (Rat.mul_lt_mul_right (pw_pos (-(-24)))).2 hhi
      grind
    have hw0 : 0 ≤ (n : Rat) / d / pw (roundExp binary16 n d) := by
      rw [hwv]; exact grid_nonneg _ _
    rw [roundPos16_eq hd (B := 0) (by simpa using hw0) (by simp; grind)]
    have hdec : decide (1 / 2 < (n : Rat) / d / pw (roundExp binary16 n d) - ((0 : Nat) : Rat) ∨
        ((n : Rat) / d / pw (roundExp binary16 n d) - ((0 : Nat) : Rat) = 1 / 2 ∧ 0 % 2 = 1)) = false := by
      apply decide_eq_false
      intro h
      rcases h with h | ⟨_, h⟩
      · simp at h; grind
      · omega
    rw [hdec, hre']
    have hm := mul_hasVal d0_hasVal c1024_hasVal (N := 0) (e := 0) (by decide) (by decide) (by decide)
      (by simp)
    have hm' : HasVal (F64.mul d0 (F64.ofBits 0x4090000000000000)) (((0 : Nat) : Rat) * pw 0) := by
      have e : (0 : Rat) * ((1024 : Nat) : Rat) = ((0 : Nat) : Rat) * pw 0 := by simp
      rw [← e]; exact hm
    obtain ⟨B3, hB1, hB2, hT⟩ := pack2Tail_spec 0 hm' (by decide) (by decide)
      (by simp; exact (by decide +kernel : (0 : Rat) < 2048))
    have hB0 : B3 = 0 := by
      have h3 : (B3 : Rat) ≤ 0 := by simpa using hB1
      have := Rat.natCast_le_natCast.1 (show (B3 : Rat) ≤ ((0 : Nat) : Rat) by simpa using h3)
      omega
    subst hB0
    have hdec2 : decide (1 / 2 < ((0 : Nat) : Rat) * pw 0 - ((0 : Nat) : Rat) ∨
        (((0 : Nat) : Rat) * pw 0 - ((0 : Nat) : Rat) = 1 / 2 ∧ 0 % 2 = 1)) = false := by
      decide +kernel
    rw [hT, hdec2]
    exact caseB_eq
  rw [if_neg h25]
  by_cases h14 : e1 < -14
  · -- gradual underflow, :1952-1956
    rw [if_pos h14]
    have hre' : roundExp binary16 n d = -24 := by rw [hre]; omega
    have hq2 : (y.mant : Rat) * pw (1 - (b : Int)) * pw (14 + e1) = (y.mant : Rat) * pw (y.lsbExp + 14) := by
      rw [Rat.mul_assoc, ← pw_add]; congr 2; omega
    have hf2 := ldexp_hasVal hf1 (n := 14 + e1) (by omega) (by omega) (mant_lt y) (by omega) (by omega) hq2
    rw [hq2] at hf2
    have hq3 : (y.mant : Rat) * pw (y.lsbExp + 14) * ((1024 : Nat) : Rat) =
        (y.mant : Rat) * pw (y.lsbExp + 24) := by
      have : ((1024 : Nat) : Rat) = pw 10 := by have := pw_natCast 10; simpa using this.symm
      rw [this, Rat.mul_assoc, ← pw_add]; congr 2; omega
    have hf3 := mul_hasVal hf2 c1024_hasVal (mant_lt y) (by omega) (by omega) hq3
    rw [hq3] at hf3
    have hwC : (n : Rat) / d / pw (-24) = (y.mant : Rat) * pw (y.lsbExp + 24) := by
      rw [hwv]; congr 2 <;> omega
    have hlt : (y.mant : Rat) * pw (y.lsbExp + 24) < 1024 := by
      rw [← hwC, Rat.div_def, ← pw_neg]
      have h1 : pw (e1 + 1) * pw (-(-24)) ≤ 1024 := by
        rw [← pw_add]
        have : pw 10 = 1024 := by have := pw_natCast 10; simpa using this
        rw [← this]; exact pw_le (by omega)
      have h2 := (Rat.mul_lt_mul_right (pw_pos (-(-24)))).2 hhi
      grind
    obtain ⟨B3, hB1, hB2, hT⟩ := pack2Tail_spec 0 hf3 (mant_lt y) (by omega) (by grind)
    have hB3 : B3 < 1024 := by
      have : (B3 : Rat) < ((1024 : Nat) : Rat) := by
        have : ((1024 : Nat) : Rat) = 1024 := rfl
        grind
      exact Rat.natCast_lt_natCast.1 this
    rw [roundPos16_eq hd (B := B3) (by rw [hre', hwC]; exact hB1) (by rw [hre', hwC]; exact hB2), hre', hwC,
      hT]
    exact caseC_eq _ hB3
  · -- normal, :1957-1960
    rw [if_neg h14]
    have hre' : roundExp binary16 n d = e1 - 10 := by rw [hre]; omega
    have hsubv : (y.mant : Rat) * pw (1 - (b : Int)) - 1 = ((y.mant - 2 ^ (b - 1) : Nat) : Rat) * pw (1 - (b : Int)) := by
      rw [natCast_sub' hbM]
      have : ((2 ^ (b - 1) : Nat) : Rat) * pw (1 - (b : Int)) = 1 := by
        rw [← pw_natCast, ← pw_add, show ((b - 1 : Nat) : Int) + (1 - (b : Int)) = 0 by omega, pw_zero]
      grind
    have hN : y.mant - 2 ^ (b - 1) < 2 ^ 53 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mant_lt y)
    have hf2 := sub_hasVal hf1 d1_hasVal hN (by omega) (by omega) hsubv
    rw [hsubv] at hf2
    have hq3 : ((y.mant - 2 ^ (b - 1) : Nat) : Rat) * pw (1 - (b : Int)) * ((1024 : Nat) : Rat) =
        ((y.mant - 2 ^ (b - 1) : Nat) : Rat) * pw (11 - (b : Int)) := by
      have : ((1024 : Nat) : Rat) = pw 10 := by have := pw_natCast 10; simpa using this.symm
      rw [this, Rat.mul_assoc, ← pw_add]; congr 2; omega
    have hf3 := mul_hasVal hf2 c1024_hasVal hN (by omega) (by omega) hq3
    rw [hq3] at hf3
    -- w = v / 2 ^ (e1 - 10) = mant * 2 ^ (11 - b) = f3 + 1024
    have hwD : (n : Rat) / d / pw (e1 - 10) = ((y.mant - 2 ^ (b - 1) : Nat) : Rat) * pw (11 - (b : Int)) + 1024 := by
      rw [hwv, natCast_sub' hbM]
      have : ((2 ^ (b - 1) : Nat) : Rat) * pw (11 - (b : Int)) = 1024 := by
        rw [← pw_natCast, ← pw_add, show ((b - 1 : Nat) : Int) + (11 - (b : Int)) = 10 by omega]
        have := pw_natCast 10; simpa using this
      rw [show y.lsbExp - (e1 - 10) = 11 - (b : Int) by omega]
      grind
    have hlt : ((y.mant - 2 ^ (b - 1) : Nat) : Rat) * pw (11 - (b : Int)) < 1024 := by
      have hm2 : y.mant - 2 ^ (b - 1) < 2 ^ (b - 1) := by
        have : 2 ^ b = 2 * 2 ^ (b - 1) := by
          rw [show b = b - 1 + 1 by omega, Nat.pow_succ]; simp; omega
        omega
      have h1 := (Rat.mul_lt_mul_right (pw_pos (11 - (b : Int)))).2 (Rat.natCast_lt_natCast.2 hm2)
      have : ((2 ^ (b - 1) : Nat) : Rat) * pw (11 - (b : Int)) = 1024 := by
        rw [← pw_natCast, ← pw_add, show ((b - 1 : Nat) : Int) + (11 - (b : Int)) = 10 by omega]
        have := pw_natCast 10; simpa using this
      grind
    obtain ⟨B3, hB1, hB2, hT⟩ := pack2Tail_spec (e1 + 15) hf3 hN (by omega) (by grind)
    have hB3 : B3 < 1024 := by
      have : (B3 : Rat) < ((1024 : Nat) : Rat) := by
        have : ((1024 : Nat) : Rat) = 1024 := rfl
        grind
      exact Rat.natCast_lt_natCast.1 this
    have hcast : (((B3 + 1024 : Nat)) : Rat) = (B3 : Rat) + 1024 := by
      rw [Rat.natCast_add]; rfl
    have hF : (n : Rat) / d / pw (e1 - 10) - ((B3 + 1024 : Nat) : Rat) =
        ((y.mant - 2 ^ (b - 1) : Nat) : Rat) * pw (11 - (b : Int)) - (B3 : Rat) := by
      rw [hwD, hcast]; grind
    have hpar : (B3 + 1024) % 2 = B3 % 2 := by omega
    rw [roundPos16_eq hd (B := B3 + 1024) (by rw [hre', hwD, hcast]; grind)
      (by rw [hre', hwD, hcast]; grind), hre', hF, hpar, hT]
    exact caseD_eq _ hB3 (by omega) (by omega)

/-! ## Pack, every double -/

theorem or_fields (B E S : Nat) (hB : B < 1024) (hE : E < 32) (hS : S ≤ 1) :
    B ||| (E * 1024) ||| (S * 2 ^ 15) = S * 2 ^ 15 + E * 1024 + B := by
  have h1 : B ||| (E * 1024) = 2 ^ 10 * E + B := by
    rw [Nat.or_comm, show E * 1024 = 2 ^ 10 * E by omega]
    exact (Nat.two_pow_add_eq_or_of_lt (by omega) E).symm
  have h2 : (2 ^ 10 * E + B) ||| S * 2 ^ 15 = 2 ^ 15 * S + (2 ^ 10 * E + B) := by
    rw [Nat.or_comm, show S * 2 ^ 15 = 2 ^ 15 * S by omega]
    exact (Nat.two_pow_add_eq_or_of_lt (by omega) S).symm
  rw [h1, h2]; omega

theorem encode16 (neg : Bool) (m : Nat) (e : Int) :
    binary16.encode neg (some (m, e)) = (if neg then 2 ^ 15 else 0) +
      (if m < 2 ^ 10 then m else (e + 25).toNat * 2 ^ 10 + (m - 2 ^ 10)) := by
  show (if m < 2 ^ 10 then (if neg then 2 ^ 15 else 0) + m
    else (if neg then 2 ^ 15 else 0) + (e + ((10 : Nat) : Int) + ((15 : Nat) : Int)).toNat * 2 ^ 10
      + (m - 2 ^ 10)) = _
  have : e + ((10 : Nat) : Int) + ((15 : Nat) : Int) = e + 25 := by omega
  rw [this]
  split <;> omega

/-- The bit pattern the finite branch writes, for a rounded `(m, e)`. -/
theorem finish16 (s : Bool) {m : Nat} {e : Int} (hm : m < 2 ^ 11) (he : -24 ≤ e)
    (hc : 2 ^ 10 ≤ m ∨ e = -24) (hmax : e + 10 ≤ 15) :
    (fields16 (m, e)).2 ||| ((fields16 (m, e)).1 * 1024) ||| ((if s then 1 else 0) * 2 ^ 15) =
      binary16.encode s (some (m, e)) := by
  rw [encode16]
  by_cases h : m < 1024
  · have hf : fields16 (m, e) = (0, m) := by simp [fields16, h]
    rw [hf]
    dsimp only
    rw [or_fields _ _ _ h (by decide) (by split <;> decide)]
    have : m < 2 ^ 10 := h
    simp only [this, ↓reduceIte]
    split <;> omega
  · have hf : fields16 (m, e) = ((e + 25).toNat, m - 1024) := by simp [fields16, h]
    rw [hf]
    dsimp only
    rw [or_fields _ _ _ (by omega) (by omega) (by split <;> decide)]
    have : ¬ m < 2 ^ 10 := h
    simp only [this, ↓reduceIte]
    split <;> omega

theorem nan_payload_bits (x : F64) : (x.bits &&& 0xffc0000000000) / 2 ^ 42 = x.frac / 2 ^ 42 := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow,
    show (0xffc0000000000 : Nat) >>> 42 = 2 ^ 10 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  unfold frac
  rw [show (2 : Nat) ^ 52 = 2 ^ 42 * 2 ^ 10 by decide, Nat.mod_mul_right_div_self]

/-- `PyFloat_Pack2` on every double, in both byte orders, floatobject.c:1895-2000:

* a zero packs to the zero of its sign (:1904-1908);
* an infinity to the infinity of its sign (:1909-1913);
* a NaN to the NaN of its sign whose ten fraction bits are bits 51-42 of the double's
  fraction, or `0x200` (quiet, no payload) when those are all zero (:1914-1926);
* any other double to `binary16.encode` of `roundPos binary16 |x|`, the binary16 number
  nearest `|x|` with ties to even, with the sign of `x`, and to
  `OverflowError('float too large to pack with e format')` exactly when that rounding
  overflows (`|x| ≥ 65520`). -/
def Pack2Exact : Prop :=
  ∀ (x : F64) (le : Bool),
    (x.isZero = true → PyFloat_Pack2 x le = .ok (layout 2 (if x.sign then 0x8000 else 0) le)) ∧
    (x.isInf = true → PyFloat_Pack2 x le = .ok (layout 2 (if x.sign then 0xfc00 else 0x7c00) le)) ∧
    (x.isNaN = true → PyFloat_Pack2 x le = .ok (layout 2 ((if x.sign then 0x8000 else 0) + 0x7c00 +
      (if x.frac / 2 ^ 42 = 0 then 0x200 else x.frac / 2 ^ 42)) le)) ∧
    (x.isFinite = true → x.isZero = false →
      PyFloat_Pack2 x le = match roundPos binary16 x.toRat.num.natAbs x.toRat.den with
        | none => .error (.overflowError "float too large to pack with e format")
        | some r => .ok (layout 2 (binary16.encode x.sign (some r)) le))

theorem pack2Exact_proven : Pack2Exact := by
  intro x le
  refine ⟨fun hz => ?_, fun hi => ?_, fun hn => ?_, fun hf hz => ?_⟩
  · simp only [PyFloat_Pack2, hz, ↓reduceIte]
    congr 2
    cases x.sign <;> decide
  · have hz : x.isZero = false := by
      have := (isInf_eq x).1 hi; unfold isZero; simp; omega
    have hlt : F64.lt x d0 = x.sign := by
      cases hs : x.sign <;> simp [F64.lt, not_nan_of_inf hi, hi, hs, isNaN_false_of_finite d0_isFinite,
        isInf_false_of_finite d0_isFinite]
    simp only [PyFloat_Pack2, hz, hi, Bool.false_eq_true, ↓reduceIte, hlt]
    congr 2
    cases x.sign <;> decide
  · have hz : x.isZero = false := by
      have := (isNaN_eq x).1 hn; unfold isZero; simp; omega
    have hi : x.isInf = false := not_inf_of_nan hn
    simp only [PyFloat_Pack2, hz, hi, hn, Bool.false_eq_true, ↓reduceIte, nan_payload_bits]
    congr 2
    have hp : x.frac / 2 ^ 42 < 1024 := by have := frac_lt x; omega
    generalize x.frac / 2 ^ 42 = p at hp ⊢
    by_cases h0 : p = 0
    · subst h0
      cases x.sign <;> decide
    · have : (p == 0) = false := by simp [h0]
      simp only [this, h0, Bool.false_eq_true, ↓reduceIte]
      rw [or_fields _ _ _ hp (by decide) (by split <;> decide)]
      split <;> omega
  · have hi := isInf_false_of_finite hf
    have hn := isNaN_false_of_finite hf
    have hlt := lt_d0_sign hf hz
    simp only [PyFloat_Pack2, hz, hi, hn, Bool.false_eq_true, ↓reduceIte, hlt]
    -- the magnitude
    have hy : ∃ y : F64, (if x.sign then x.neg else x) = y ∧ y.isFinite = true ∧ y.isZero = false ∧
        y.sign = false ∧ y.toRat.num.natAbs = x.toRat.num.natAbs ∧ y.toRat.den = x.toRat.den := by
      cases hs : x.sign
      · exact ⟨x, rfl, hf, hz, hs, rfl, rfl⟩
      · refine ⟨x.neg, rfl, by rw [neg_isFinite]; exact hf, by rw [neg_isZero]; exact hz,
          by rw [(neg_fields x).1, hs]; rfl, ?_, ?_⟩
        · rw [toRat_neg, Rat.neg_num, Int.natAbs_neg]
        · rw [toRat_neg, Rat.neg_den]
    obtain ⟨y, hye, hyf, hyz, hys, hyn, hyd⟩ := hy
    simp only [hye]
    rw [pack2Finite_spec hyf hyz hys, hyn, hyd]
    have hq0 : x.toRat ≠ 0 := fun h => by rw [(isZero_iff_toRat hf).2 h] at hz; cases hz
    obtain ⟨hn0, hd0, _⟩ := natAbs_div_den hq0
    rcases hR : roundPos binary16 x.toRat.num.natAbs x.toRat.den with _ | ⟨m, e⟩
    · rfl
    · obtain ⟨h1, h2, h3, h4, _, _⟩ := roundPos_some binary16 (by decide) hn0 hd0 hR
      simp only
      congr 2
      exact finish16 x.sign h1 (by simpa [Fmt.etiny, binary16] using h2)
        (by simpa [Fmt.etiny, binary16] using h3) (by simpa [binary16] using h4)

/-! ## Unpack -/

theorem byte_layout2 (v : Nat) (h : v < 2 ^ 16) (le : Bool) : unlayout (layout 2 v le) le = v := by
  cases le <;> simp [unlayout, layout, List.range, List.range.loop] <;> omega

/-- The fields of a binary16 pattern. -/
theorem view16 (v : Nat) (h : v < 2 ^ 16) :
    binary16.view v =
      if (v / 2 ^ 10) % 32 = 31 then
        (if v % 2 ^ 10 = 0 then View.inf (decide (2 ^ 15 ≤ v)) else View.nan (decide (2 ^ 15 ≤ v)) (v % 2 ^ 10))
      else if (v / 2 ^ 10) % 32 = 0 then View.finite (decide (2 ^ 15 ≤ v)) (v % 2 ^ 10) (-24)
      else View.finite (decide (2 ^ 15 ≤ v)) (2 ^ 10 + v % 2 ^ 10) ((((v / 2 ^ 10) % 32 : Nat) : Int) - 25) := by
  have hm : v % 2 ^ 16 = v := Nat.mod_eq_of_lt h
  unfold Fmt.view
  simp only [show binary16.width - 1 = 15 from rfl, show binary16.width = 16 from rfl,
    show binary16.p - 1 = 10 from rfl, show binary16.bexpMax + 1 = 32 from rfl,
    show binary16.bexpMax = 31 from rfl, show binary16.etiny = -24 from rfl, hm]
  have : ∀ x : Int, x + -24 - 1 = x - 25 := by intro x; omega
  simp only [this]

/-- `PyFloat_Unpack2` on every 16-bit pattern, in both byte orders, floatobject.c:2090-2143
(3.15.2: unchanged from 3.14 except `INFINITY` for `Py_INFINITY`): a NaN keeps its sign and
puts its ten fraction bits at bits 51-42 of the double (a signaling half stays signaling),
an infinity keeps its sign, and a finite pattern `±m * 2 ** e` becomes the double with that
exact value and sign, `-0.0` included. -/
def Unpack2Exact : Prop :=
  ∀ (h : Nat) (le : Bool), h < 2 ^ 16 →
    match binary16.view h with
    | .nan neg p => PyFloat_Unpack2 (layout 2 h le) le =
        F64.ofBits ((if neg then 2 ^ 63 else 0) + 0x7ff0000000000000 + p * 2 ^ 42)
    | .inf neg => PyFloat_Unpack2 (layout 2 h le) le = F64.inf neg
    | .finite neg m e => (PyFloat_Unpack2 (layout 2 h le) le).isFinite = true ∧
        (PyFloat_Unpack2 (layout 2 h le) le).sign = neg ∧
        (PyFloat_Unpack2 (layout 2 h le) le).toRat = (if neg then -((m : Rat) * pw e) else (m : Rat) * pw e)

theorem sign_of_pos {y : F64} {q : Rat} (h : HasVal y q) (hq : 0 < q) : y.sign = false := by
  obtain ⟨hf, rfl⟩ := h
  rw [toRat_of_finite hf] at hq
  cases hs : y.sign
  · rfl
  · rw [hs] at hq
    have := mantVal_nonneg y
    simp only [↓reduceIte] at hq
    grind

theorem unpack_sign_bit (h : Nat) (hh : h < 2 ^ 16) : ((h / 256 / 128) % 2 == 1) = decide (2 ^ 15 ≤ h) := by
  by_cases hc : 2 ^ 15 ≤ h
  · have : (h / 256 / 128) % 2 = 1 := by omega
    simp [this, hc]
  · have : (h / 256 / 128) % 2 = 0 := by omega
    simp [this, hc]

theorem unpack_exp_bits (h : Nat) : (h / 256 &&& 0x7C) / 4 = (h / 2 ^ 10) % 32 := by
  rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, show (0x7C : Nat) >>> 2 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.div_div_eq_div_mul]

theorem unpack_frac_bits (h : Nat) : ((h / 256 &&& 0x03) * 256) ||| (h % 256) = h % 2 ^ 10 := by
  rw [show (0x03 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (h / 256 % 2 ^ 2) * 256 = 2 ^ 8 * (h / 256 % 2 ^ 2) by omega,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  omega

theorem div_ofInt_zero : F64.div (F64.ofInt ((0 : Nat) : Int)) (F64.ofBits 0x4090000000000000) = zero false := by
  decide +kernel

theorem unpack2Exact_proven : Unpack2Exact := by
  intro h le hh
  rw [view16 h hh]
  unfold PyFloat_Unpack2
  simp only [byte_layout2 h hh le, unpack_sign_bit h hh, unpack_exp_bits, unpack_frac_bits]
  generalize hs : decide (2 ^ 15 ≤ h) = neg
  have hf : h % 2 ^ 10 < 1024 := Nat.mod_lt _ (by decide)
  have he : (h / 2 ^ 10) % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize h % 2 ^ 10 = f at hf ⊢
  generalize (h / 2 ^ 10) % 32 = ex at he ⊢
  by_cases h31 : ex = 31
  · subst h31
    by_cases h0 : f = 0
    · subst h0; simp
    · have : (f == 0) = false := by simp [h0]
      simp only [this, h0, Bool.false_eq_true, ↓reduceIte, show ((31 : Nat) == 0x1f) = true by decide]
      congr 1
      cases neg <;> simp <;> omega
  have hne : (ex == 0x1f) = false := by simp; omega
  simp only [h31, hne, Bool.false_eq_true, ↓reduceIte]
  have hfv := ofInt_hasVal (n := ((f : Nat) : Int)) (by show f < 2 ^ 53; omega)
  have hq0 : (((f : Nat) : Int) : Rat) / ((1024 : Nat) : Rat) = (f : Rat) * pw (-10) := by
    rw [Rat.intCast_natCast]
    have : ((1024 : Nat) : Rat) = pw 10 := by have := pw_natCast 10; simpa using this.symm
    rw [this, Rat.div_def, ← pw_neg]
  have hx0 := div_hasVal hfv c1024_hasVal (by decide) (N := f) (e := -10) (by omega) (by omega) (by omega) hq0
  rw [hq0] at hx0
  -- the final sign flip
  have hfin : ∀ (x2 : F64) (q : Rat), HasVal x2 q → x2.sign = false →
      ((if neg = true then x2.neg else x2).isFinite = true ∧ (if neg = true then x2.neg else x2).sign = neg ∧
        (if neg = true then x2.neg else x2).toRat = (if neg = true then -q else q)) := by
    intro x2 q hx hsx
    obtain ⟨hxf, hxv⟩ := hx
    cases neg
    · simp [hxf, hsx, hxv]
    · simp only [↓reduceIte]
      refine ⟨by rw [neg_isFinite]; exact hxf, by rw [(neg_fields x2).1, hsx]; rfl, by rw [toRat_neg, hxv]⟩
  by_cases h0 : ex = 0
  · subst h0
    simp only [show ((0 : Nat) == 0) = true by decide, ↓reduceIte]
    have hq : (f : Rat) * pw (-10) * pw (-14) = (f : Rat) * pw (-24) := by
      rw [Rat.mul_assoc, ← pw_add]; rfl
    have hx2 := ldexp_hasVal hx0 (n := -14) (by omega) (by omega) (N := f) (e := -24) (by omega) (by omega)
      (by omega) hq
    rw [hq] at hx2
    have hsx : (F64.ldexp (F64.div (F64.ofInt ((f : Nat) : Int)) (F64.ofBits 0x4090000000000000)) (-14)).sign
        = false := by
      by_cases hf0 : f = 0
      · subst hf0; rw [div_ofInt_zero]; decide +kernel
      · exact sign_of_pos hx2 (Rat.mul_pos (natCast_pos' (by omega)) (pw_pos _))
    exact hfin _ _ hx2 hsx
  · have hne0 : (ex == 0) = false := by simp; omega
    simp only [hne0, h0, Bool.false_eq_true, ↓reduceIte]
    have hq1 : (f : Rat) * pw (-10) + ((1 : Nat) : Rat) = ((2 ^ 10 + f : Nat) : Rat) * pw (-10) := by
      have : ((2 ^ 10 : Nat) : Rat) * pw (-10) = 1 := by
        rw [← pw_natCast, ← pw_add]; rfl
      rw [Rat.natCast_add]; grind
    have hd1 : HasVal d1 ((1 : Nat) : Rat) := d1_hasVal
    have hx1 := add_hasVal hx0 hd1 (N := 2 ^ 10 + f) (e := -10) (by omega) (by omega) (by omega) hq1
    rw [hq1] at hx1
    have hq2 : ((2 ^ 10 + f : Nat) : Rat) * pw (-10) * pw ((ex : Int) - 15) =
        ((2 ^ 10 + f : Nat) : Rat) * pw ((ex : Int) - 25) := by
      rw [Rat.mul_assoc, ← pw_add]; congr 2; omega
    have hx2 := ldexp_hasVal hx1 (n := (ex : Int) - 15) (by omega) (by omega) (N := 2 ^ 10 + f)
      (e := (ex : Int) - 25) (by omega) (by omega) (by omega) hq2
    rw [hq2] at hx2
    exact hfin _ _ hx2 (sign_of_pos hx2 (Rat.mul_pos (natCast_pos' (by omega)) (pw_pos _)))

/-! ## Round trip -/

theorem pack2RoundTrip_proven : Pack2RoundTrip := by
  intro b hb le
  have hb16 : b < 2 ^ 16 := hb
  have hu := unpack2Exact_proven b le hb16
  have hP := pack2Exact_proven (PyFloat_Unpack2 (layout 2 b le) le) le
  generalize PyFloat_Unpack2 (layout 2 b le) le = y at hu hP
  rw [view16 b hb16] at hu
  have hf : b % 2 ^ 10 < 1024 := Nat.mod_lt _ (by decide)
  by_cases h31 : (b / 2 ^ 10) % 32 = 31
  · simp only [h31, ↓reduceIte] at hu
    by_cases h0 : b % 2 ^ 10 = 0
    · simp only [h0, ↓reduceIte] at hu
      subst hu
      rw [hP.2.1 (inf_isInf _)]
      congr 2
      have : (F64.inf (decide (2 ^ 15 ≤ b))).sign = decide (2 ^ 15 ≤ b) := by
        cases hc : decide (2 ^ 15 ≤ b) <;> decide +kernel
      rw [this]
      by_cases hc : 2 ^ 15 ≤ b <;> simp [hc] <;> omega
    · simp only [h0, ↓reduceIte] at hu
      subst hu
      generalize hS : decide (2 ^ 15 ≤ b) = S at hP ⊢
      have hbits : (F64.ofBits ((if S = true then 2 ^ 63 else 0) + 0x7ff0000000000000 + b % 2 ^ 10 * 2 ^ 42)).bits =
          (if S = true then 2 ^ 63 else 0) + 0x7ff0000000000000 + b % 2 ^ 10 * 2 ^ 42 :=
        bits_ofBits_of_lt (by split <;> omega)
      have hn : (F64.ofBits ((if S = true then 2 ^ 63 else 0) + 0x7ff0000000000000 + b % 2 ^ 10 * 2 ^ 42)).isNaN
          = true := by
        rw [isNaN_eq]; unfold bexp frac; rw [hbits]; split <;> omega
      rw [hP.2.2.1 hn]
      congr 2
      unfold F64.sign frac; rw [hbits]
      cases S <;> simp at hS ⊢ <;> (repeat' split) <;> omega
  · simp only [h31, ↓reduceIte] at hu
    -- finite
    have hfin : ∀ (m : Nat) (e : Int), m < 2 ^ 11 → -24 ≤ e → (2 ^ 10 ≤ m ∨ e = -24) → e + 10 ≤ 15 →
        b = (if decide (2 ^ 15 ≤ b) then 2 ^ 15 else 0) + (if m < 2 ^ 10 then m else (e + 25).toNat * 2 ^ 10 + (m - 2 ^ 10)) →
        (y.isFinite = true ∧ y.sign = decide (2 ^ 15 ≤ b) ∧
          y.toRat = (if decide (2 ^ 15 ≤ b) then -((m : Rat) * pw e) else (m : Rat) * pw e)) →
        PyFloat_Pack2 y le = .ok (layout 2 b le) := by
      intro m e hm he hc hmax hbe ⟨hyf, hys, hyv⟩
      by_cases hm0 : m = 0
      · subst hm0
        have hyz : y.isZero = true := (isZero_iff_toRat hyf).2 (by rw [hyv]; simp)
        rw [hP.1 hyz, hys]
        congr 2
        rw [hbe]; by_cases hc2 : 2 ^ 15 ≤ b <;> simp [hc2]
      · have hv0 : 0 < (m : Rat) * pw e := Rat.mul_pos (natCast_pos' (by omega)) (pw_pos _)
        have hyz : y.isZero = false := by
          cases hz : y.isZero
          · rfl
          · have := toRat_of_isZero hz; rw [hyv] at this; split at this <;> grind
        have hq0 : y.toRat ≠ 0 := fun h0 => by rw [(isZero_iff_toRat hyf).2 h0] at hyz; cases hyz
        obtain ⟨hn0, hd0, hnd⟩ := natAbs_div_den hq0
        have hnd' : (y.toRat.num.natAbs : Rat) / y.toRat.den = (m : Rat) * pw e := by
          rw [hnd, hyv]; split <;> split <;> grind
        rw [hP.2.2.2 hyf hyz, roundPos_exact binary16 (by decide) hn0 hd0 hm
          (by simpa [Fmt.etiny, binary16] using he) (by simpa [Fmt.etiny, binary16] using hc)
          (by simpa [binary16] using hmax) hnd']
        dsimp only
        rw [encode16, hys]
        congr 2
        first
          | exact hbe.symm
          | (by_cases hc2 : 2 ^ 15 ≤ b <;> simp only [hc2, decide_true, decide_false, ↓reduceIte,
              Bool.false_eq_true] at hbe ⊢ <;> omega)
    by_cases h0 : (b / 2 ^ 10) % 32 = 0
    · simp only [h0, ↓reduceIte] at hu
      exact hfin _ _ (by omega) (by omega) (Or.inr rfl) (by omega)
        (by
          have : b % 2 ^ 10 < 2 ^ 10 := hf
          simp only [this, ↓reduceIte]
          by_cases hc : 2 ^ 15 ≤ b <;> simp [hc] <;> omega) hu
    · simp only [h0, ↓reduceIte] at hu
      exact hfin _ _ (by omega) (by omega) (Or.inl (by omega)) (by omega)
        (by
          have : ¬ (2 ^ 10 + b % 2 ^ 10 < 2 ^ 10) := by omega
          simp only [this, ↓reduceIte]
          by_cases hc : 2 ^ 15 ≤ b <;> simp [hc] <;> omega) hu

end PyLean.Binary64
