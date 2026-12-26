import PyLean.Binary64.FloatDecimal
import PyLean.Binary64.DtoaUnique
import PyLean.Binary64.EFormatString

/-!
`repr(x)` and `round(x, n)` for floats: `float_repr` (floatobject.c:338-354) with the `'r'` case of
`format_float_short` (pystrtod.c:984-1234), and `double_round` (floatobject.c:905-956). Both turn
the double into digits with `_Py_dg_dtoa`; `_Py_dg_strtod` reads them back.
-/

namespace PyLean.Binary64
open F64

/-- The text `repr` makes of the digits `D` with the point after the first `k` of them
(pystrtod.c:1109-1128 chooses the form). For `-4 < k <= 16` it is positional, with `0.` and zeros
before the digits when `k <= 0`, and with zeros up to the point and `.0` when all digits are before
it. Otherwise it has an exponent: the first digit, the point and the others unless there is only
one, `e`, and `k - 1` with its sign and at least two digits. -/
def reprText (sign : Bool) (D : List Nat) (k : Int) : List Nat :=
  (if sign then [45] else []) ++
  (if -4 < k ∧ k ≤ 16 then
    if k ≤ 0 then 48 :: 46 :: (List.replicate (-k).toNat 48 ++ D)
    else if k < D.length then D.take k.toNat ++ 46 :: D.drop k.toNat
    else D ++ (List.replicate (k - D.length).toNat 48 ++ [46, 48])
  else D.take 1 ++ ((if D.length = 1 then [] else 46 :: D.drop 1) ++ 101 :: fmtExp (k - 1)))

namespace DStr
open Dt Bigint Efs

/-! ## The layout -/

theorem last_ne46 {c : List Nat} (hc : c ≠ []) (hd : ∀ ch ∈ c, isDigit ch = true) : c.getLast? ≠ some 46 := by
  rw [List.getLast?_eq_getLast hc]
  intro h
  have := hd _ (List.getLast_mem hc)
  simp only [Option.some.injEq] at h
  rw [h] at this; exact absurd this (by decide)

/-- `format_float_short` with `'r'` and `Py_DTSF_ADD_DOT_0`. -/
theorem ffs_r {x : F64} {out : DtoaOut} (h : _Py_dg_dtoa x 0 0 = some out)
    (hd : ∀ c ∈ out.digits, isDigit c = true) (hne : out.digits ≠ []) :
    float_repr x = some (reprText out.sign out.digits out.decpt) := by
  replace h : _Py_dg_dtoa x ((0 : Nat) : Int) 0 = some out := h
  have hdef : float_repr x = (format_float_short x 114 0 0 { add_dot_0 := true } false).map
      fun r => render r.1 := rfl
  rw [hdef]
  unfold format_float_short
  rw [h]
  simp only
  generalize out.digits = D at hd hne
  generalize out.decpt = k
  generalize out.sign = sg
  have hl := List.length_pos_iff.2 hne
  have h0 : isDigit (D.headD 0) = true := by
    cases D with
    | nil => exact absurd rfl hne
    | cons a r => exact hd a (by simp)
  have c1 : ((114 : Nat) == 101) = false := by decide
  have c2 : ((114 : Nat) == 102) = false := by decide
  have c3 : ((114 : Nat) == 103) = false := by decide
  simp only [h0, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, c1, c2, c3, Option.map_some,
    Bool.false_and, Bool.and_true, Option.some.injEq]
  unfold reprText
  by_cases hk : -4 < k ∧ k ≤ 16
  · have hu : (decide (k ≤ -4) || decide (16 < k)) = false := by simp; omega
    simp only [hu, hk, Bool.false_eq_true, ↓reduceIte, Bool.not_false, and_self, List.append_nil]
    by_cases k0 : k ≤ 0
    · have a1 : k < (D.length : Int) := by omega
      have a2 : (decide (0 < k) && decide (k ≤ (D.length : Int))) = false := by simp; omega
      have a3 : ¬ ((D.length : Int) < k) := by omega
      have a4 : (k - (k - 1)).toNat = 1 := by omega
      have a5 : ((D.length : Int) - (D.length : Int)).toNat = 0 := by omega
      simp only [k0, a1, a2, a3, a4, a5, Bool.false_eq_true, ↓reduceIte, Int.zero_sub]
      unfold format_float_short.dropDot
      cases sg <;> simp [format_float_short.dropDot.go, go_chars D hne (last_ne46 hne hd), render, Piece.render]
    · have b0 : ((0 : Int) - 0).toNat = 0 := rfl
      by_cases k1 : k < (D.length : Int)
      · have a2 : (decide (0 < k) && decide (k ≤ (D.length : Int))) = true := by simp; omega
        have a3 : ¬ ((D.length : Int) < k) := by omega
        have a5 : ((D.length : Int) - (D.length : Int)).toNat = 0 := by omega
        have hdn : D.drop k.toNat ≠ [] := by
          intro hc; have := List.drop_eq_nil_iff.1 hc; omega
        have hdd : ∀ ch ∈ D.drop k.toNat, isDigit ch = true := fun ch hc => hd ch (List.mem_of_mem_drop hc)
        simp only [k0, k1, a2, a3, a5, b0, ↓reduceIte]
        unfold format_float_short.dropDot
        cases sg <;> simp [format_float_short.dropDot.go, go_chars _ hdn (last_ne46 hdn hdd), render, Piece.render]
      · simp only [k0, k1, b0, ↓reduceIte]
        by_cases k2 : k = (D.length : Int)
        · have a2 : (decide (0 < k) && decide (k ≤ (D.length : Int))) = true := by simp; omega
          have a3 : ¬ ((D.length : Int) < k) := by omega
          have a5 : (k + 1 - (D.length : Int)).toNat = 1 := by omega
          have a6 : (k - (D.length : Int)).toNat = 0 := by omega
          have a7 : k.toNat = D.length := by omega
          simp only [a2, a3, a5, a6, a7, ↓reduceIte, List.take_length, List.drop_length]
          unfold format_float_short.dropDot
          cases sg <;> simp [format_float_short.dropDot.go, render, Piece.render]
        · have a2 : (decide (0 < k) && decide (k ≤ (D.length : Int))) = false := by simp; omega
          have a3 : (D.length : Int) < k := by omega
          have a5 : (k + 1 - k).toNat = 1 := by omega
          simp only [a2, a3, a5, Bool.false_eq_true, ↓reduceIte]
          unfold format_float_short.dropDot
          cases sg <;> simp [format_float_short.dropDot.go, render, Piece.render]
  · have hu : (decide (k ≤ -4) || decide (16 < k)) = true := by simp; omega
    have b0 : ((0 : Int) - 0).toNat = 0 := rfl
    have b1 : ¬ ((1 : Int) ≤ 0) := by decide
    have b2 : (decide ((0 : Int) < 1) && decide ((1 : Int) ≤ (D.length : Int))) = true := by simp; omega
    have b3 : ¬ ((D.length : Int) < 1) := by omega
    have b4 : ((if (1 : Int) < (D.length : Int) then (D.length : Int) else 1) - (D.length : Int)).toNat = 0 := by split <;> omega
    simp only [hu, hk, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, b0, b1, b2, b3, b4,
      show Int.toNat 1 = 1 from rfl]
    unfold format_float_short.dropDot
    by_cases l1 : D.length = 1
    · have : D.drop 1 = [] := List.drop_eq_nil_iff.2 (by omega)
      simp only [l1, ↓reduceIte, this]
      cases sg <;> simp [format_float_short.dropDot.go, render, Piece.render]
    · have hdn : D.drop 1 ≠ [] := by
        intro hc; have := List.drop_eq_nil_iff.1 hc; omega
      have hdd : ∀ ch ∈ D.drop 1, isDigit ch = true := fun ch hc => hd ch (List.mem_of_mem_drop hc)
      simp only [l1, ↓reduceIte]
      generalize D.drop 1 = T at *
      cases sg <;> simp [format_float_short.dropDot.go, go_chars _ hdn (last_ne46 hdn hdd), render, Piece.render]

/-! ## Values of digit lists -/

theorem decVal_append (a b : List Nat) : decVal (a ++ b) = decVal a * 10 ^ b.length + decVal b := by
  have gen : ∀ (b : List Nat) (v : Nat), b.foldl (fun a c => 10 * a + (c - 48)) v = v * 10 ^ b.length + decVal b := by
    intro b
    induction b with
    | nil => intro v; simp [decVal]
    | cons c cs ih =>
      intro v
      unfold decVal
      rw [List.foldl_cons, List.foldl_cons, ih, ih (10 * 0 + (c - 48)), List.length_cons, Nat.pow_succ]
      grind
  have := gen b (decVal a)
  unfold decVal at this ⊢
  rw [List.foldl_append]; exact this

theorem decVal_rev (r : List Nat) : decVal r.reverse = DF.revVal r := by
  induction r with
  | nil => rfl
  | cons d s ih =>
    rw [List.reverse_cons, decVal_append, ih]
    show _ = 10 * DF.revVal s + (d - 48)
    simp [decVal]; omega

theorem decVal_zeros (n : Nat) : decVal (List.replicate n 48) = 0 := by
  unfold decVal
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih

/-- The value of the digits `_Py_dg_dtoa` returns. -/
theorem dv_dec (o : DtoaOut) :
    digitsValue o = (decVal o.digits : Rat) * (10 : Rat) ^ (o.decpt - (o.digits.length : Int)) := by
  rw [DU.dv_eq, ← decVal_rev, List.reverse_reverse]

/-- Moving the point: trailing zeros. -/
theorem shift_val (N z : Nat) (e : Int) : ((N * 10 ^ z : Nat) : Rat) * (10 : Rat) ^ e = (N : Rat) * (10 : Rat) ^ (e + z) := by
  rw [Rat.natCast_mul, ← ten_nat, Rat.mul_assoc, ← ten_add]
  congr 2; omega

/-! ## The text as a numeral -/

/-- The text of `repr` is a numeral, with the value of the digits. -/
theorem repr_numeral {D : List Nat} {k : Int} (sg : Bool) (hd : ∀ c ∈ D, isDigit c = true) (hne : D ≠ []) :
    ∃ n : Numeral, n.Valid ∧ reprText sg D k = n.text ∧ n.sign = (if sg then some true else none) ∧
      n.digits.length ≤ D.length + 17 ∧ n.absVal = (decVal D : Rat) * (10 : Rat) ^ (k - (D.length : Int)) := by
  have hl := List.length_pos_iff.2 hne
  have hsg : Numeral.signText (if sg then some true else none) = (if sg then [45] else []) := by cases sg <;> rfl
  have h48 : ∀ n, ∀ c ∈ List.replicate n 48, isDigit c = true := fun n c hc => by
    rw [List.eq_of_mem_replicate hc]; decide
  unfold reprText
  by_cases hk : -4 < k ∧ k ≤ 16
  · simp only [hk, and_self, ↓reduceIte]
    by_cases k0 : k ≤ 0
    · simp only [k0, ↓reduceIte]
      refine ⟨⟨if sg then some true else none, [48], some (List.replicate (-k).toNat 48 ++ D), none⟩,
        ⟨fun c hc => ?_, by simp [Numeral.digits], fun _ _ _ h => (by cases h)⟩, ?_, rfl, ?_, ?_⟩
      · simp only [Numeral.digits, Option.getD_some, List.mem_append, List.mem_singleton] at hc
        rcases hc with rfl | hc | hc
        · decide
        · exact h48 _ c hc
        · exact hd c hc
      · simp [Numeral.text, Numeral.fracText, Numeral.expText, hsg]
      · simp [Numeral.digits]; omega
      · unfold Numeral.absVal Numeral.digits Numeral.expVal
        simp only [Option.getD_some]
        rw [decVal_append, decVal_append, decVal_zeros, show decVal [48] = 0 from rfl]
        simp only [Nat.zero_mul, Nat.zero_add, List.length_append, List.length_replicate]
        congr 2; omega
    · simp only [k0, ↓reduceIte]
      by_cases k1 : k < (D.length : Int)
      · simp only [k1, ↓reduceIte]
        refine ⟨⟨if sg then some true else none, D.take k.toNat, some (D.drop k.toNat), none⟩,
          ⟨fun c hc => ?_, ?_, fun _ _ _ h => (by cases h)⟩, ?_, rfl, ?_, ?_⟩
        · simp only [Numeral.digits, Option.getD_some, List.take_append_drop] at hc; exact hd c hc
        · simpa only [Numeral.digits, Option.getD_some, List.take_append_drop] using hne
        · simp [Numeral.text, Numeral.fracText, Numeral.expText, hsg]
        · simp only [Numeral.digits, Option.getD_some, List.take_append_drop]; omega
        · unfold Numeral.absVal Numeral.digits Numeral.expVal
          simp only [Option.getD_some, List.take_append_drop, List.length_drop]
          congr 2; omega
      · simp only [k1, ↓reduceIte]
        refine ⟨⟨if sg then some true else none, D ++ List.replicate (k - D.length).toNat 48, some [48], none⟩,
          ⟨fun c hc => ?_, by simp [Numeral.digits], fun _ _ _ h => (by cases h)⟩, ?_, rfl, ?_, ?_⟩
        · simp only [Numeral.digits, Option.getD_some, List.mem_append, List.mem_singleton] at hc
          rcases hc with (hc | hc) | rfl
          · exact hd c hc
          · exact h48 _ c hc
          · decide
        · simp [Numeral.text, Numeral.fracText, Numeral.expText, hsg]
        · simp [Numeral.digits]; omega
        · unfold Numeral.absVal Numeral.digits Numeral.expVal
          simp only [Option.getD_some]
          rw [decVal_append, decVal_append, decVal_zeros, show decVal [48] = 0 from rfl]
          simp only [Nat.add_zero, List.length_replicate, List.length_singleton]
          rw [Nat.mul_assoc, ← Nat.pow_add, shift_val]
          congr 2; omega
  · simp only [hk, ↓reduceIte]
    obtain ⟨ds, e1, e2, e3, e4⟩ := fmtExp_spec (k - 1)
    have hds : ds ≠ [] := by intro h; rw [h] at e2; simp at e2
    have hdv : decVal ds = (k - 1).natAbs := by rw [← e4, ← decVal_rev, List.reverse_reverse]
    have hdig : (D.take 1 ++ (if D.length = 1 then none else some (D.drop 1)).getD []) = D := by
      by_cases l1 : D.length = 1
      · simp only [l1, ↓reduceIte, Option.getD_none, List.append_nil]; exact List.take_of_length_le (by omega)
      · simp only [l1, ↓reduceIte, Option.getD_some]; exact List.take_append_drop 1 D
    refine ⟨⟨if sg then some true else none, D.take 1, if D.length = 1 then none else some (D.drop 1),
      some (101, some (decide (k - 1 < 0)), ds)⟩, ⟨fun c hc => ?_, ?_, fun m s x h => ?_⟩, ?_, rfl, ?_, ?_⟩
    · unfold Numeral.digits at hc; simp only [hdig] at hc; exact hd c hc
    · unfold Numeral.digits; simp only [hdig]; exact hne
    · cases h; exact ⟨Or.inl rfl, hds, e3⟩
    · have hs2 : Numeral.signText (some (decide (k - 1 < 0))) = [if k - 1 < 0 then 45 else 43] := by
        by_cases h : k - 1 < 0 <;> simp [h, Numeral.signText]
      rw [e1]
      simp only [Numeral.text, Numeral.expText, hsg, hs2]
      by_cases l1 : D.length = 1 <;> simp [l1, Numeral.fracText]
    · unfold Numeral.digits; simp only [hdig]; omega
    · unfold Numeral.absVal Numeral.expVal
      have hfl : ((if D.length = 1 then none else some (D.drop 1)).getD []).length = D.length - 1 := by
        by_cases l1 : D.length = 1 <;> simp [l1]
      unfold Numeral.digits
      simp only [hdig, hfl, hdv]
      congr 2
      by_cases h : k - 1 < 0 <;> simp [h] <;> omega

/-- The shortest digits are fewer than 801. -/
theorem short_len {x : F64} {out : DtoaOut} (hx : x.isFinite = true) (hz : x.isZero = false)
    (h : ShortestResult x out) : out.digits.length ≤ 800 := by
  obtain ⟨-, -, -, h4, -⟩ := h
  obtain ⟨hs, hxa, -⟩ := Dk.abs_facts hx
  obtain ⟨M, e, hM, hv⟩ := DLR.dec_exact hxa hs
  apply Nat.not_lt.1; intro hc
  refine h4 M e (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega))) ?_
  rw [← hv]
  exact ofRat_toRat hxa (by rw [DSig.abs_isZero]; exact hz)

/-- A double from its magnitude and its sign. -/
theorem abs_sign (x : F64) : (if x.sign = true then x.abs.neg else x.abs) = x := by
  obtain ⟨a1, a2, a3⟩ := PyLean.Binary64.abs_fields x
  obtain ⟨b1, b2, b3⟩ := neg_fields x.abs
  cases h : x.sign
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact eq_of_fields (by rw [a1, h]) a2 a3
  · simp only [↓reduceIte]; exact eq_of_fields (by rw [b1, a1, h]; rfl) (by rw [b2, a2]) (by rw [b3, a3])

theorem repr_reads {x : F64} {out : DtoaOut} (hx : x.isFinite = true) (hz : x.isZero = false)
    (h : ShortestResult x out) (hne : out.digits ≠ []) : PyFloat_FromString (.bytes (reprText out.sign out.digits out.decpt)) = .ok x := by
  have hlen := short_len hx hz h
  obtain ⟨h1, h2, h3, -, -⟩ := h
  obtain ⟨n, n1, n2, n3, n4, n5⟩ := repr_numeral (k := out.decpt) out.sign h2 hne
  have := ((fromStringNumeral_proven.1 n [] [] n1 (fun _ h => (by cases h)) (fun _ h => (by cases h))).1
    (by unfold MAX_DIGITS; omega)
    (by have : (n.frac.getD []).length ≤ n.digits.length := by unfold Numeral.digits; simp
        unfold MAX_DIGITS; omega))
  rw [(read_exact n1 (Or.inr (by
    have : (n.frac.getD []).length ≤ n.digits.length := by unfold Numeral.digits; simp
    unfold MAX_DIGITS; omega))).1] at this
  rw [List.nil_append, List.append_nil, ← n2] at this
  rw [this, n3, n5, ← dv_dec, h3, h1]
  have key := abs_sign x
  cases hs : x.sign <;> rw [hs] at key <;> simpa using key

end DStr

open DStr

/-- `repr(x)` for every finite nonzero `x`: the layout `reprText` of the digits `out` that fix the
number, with `out` the shortest string that reads back as `x`, the closest to `x` of those
(`ShortestResult`, which leaves one choice only: `DtoaDetermined`), not starting with `0`. With
`ReprSpecial` (NaN, infinities, zeros) this is every double. -/
def ReprFinite : Prop :=
  ∀ x : F64, x.isFinite = true → x.isZero = false →
    ∃ out, ShortestResult x out ∧ out.digits ≠ [] ∧ out.digits.head? ≠ some 48 ∧
      float_repr x = some (reprText x.sign out.digits out.decpt)

theorem reprFinite_proven : ReprFinite := by
  intro x hx hz
  obtain ⟨out, h, hr⟩ := DS.dtoaShortestRoundTrip_proven x 0 0 hx hz (by decide)
  obtain ⟨out', h', hh⟩ := DLead.dtoaMode0_lead x hx hz
  rw [h] at h'; cases h'
  have hne : out.digits ≠ [] := by
    intro hc
    have h3 := hr.2.2.1
    rw [dv_dec, hc, show decVal [] = 0 from rfl, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul] at h3
    have : x.abs.isZero = true := by rw [← h3]; decide +kernel
    rw [DSig.abs_isZero, hz] at this; cases this
  refine ⟨out, hr, hne, hh, ?_⟩
  rw [ffs_r h hr.2.1 hne, hr.1]

theorem reprRoundTrip_proven : ReprRoundTrip := by
  intro x hx
  by_cases hz : x.isZero = true
  · have h := (reprSpecial_proven x).2.2 hz
    refine ⟨_, h, ?_⟩
    have hx0 : x = zero x.sign := eq_zero_of_isZero hz
    generalize x.sign = s at hx0
    subst hx0
    cases s <;> decide +kernel
  · obtain ⟨out, h1, h2, -, h4⟩ := reprFinite_proven x hx (by simpa using hz)
    refine ⟨_, h4, ?_⟩
    rw [← h1.1]; exact repr_reads hx (by simpa using hz) h1 h2

/-! ## `round(x, n)` -/

namespace DStr
open Dt Bigint Efs

/-- `"%d"`. -/
theorem asciiOfInt_eq (e : Int) : ∃ ds, asciiOfInt e = Numeral.signText (if e < 0 then some true else none) ++ ds ∧
    ds ≠ [] ∧ (∀ c ∈ ds, isDigit c = true) ∧ decVal ds = e.natAbs := by
  obtain ⟨a1, a2⟩ := toDigits_val e.natAbs
  refine ⟨(Nat.toDigits 10 e.natAbs).map Char.toNat, ?_, by simpa using Nat.toDigits_ne_nil, a1, ?_⟩
  · unfold asciiOfInt
    by_cases h : e < 0
    · obtain ⟨n, rfl⟩ : ∃ n : Nat, e = -((n + 1 : Nat) : Int) := ⟨(-e).toNat - 1, by omega⟩
      have : toString (-((n + 1 : Nat) : Int)) = "-" ++ toString (n + 1) := rfl
      simp only [h, ↓reduceIte, this, String.toList_append, List.map_append, Nat.toString_eq_repr, Nat.toList_repr,
        Int.natAbs_neg, Int.natAbs_natCast]
      rfl
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.1 h)
      have : toString (n : Int) = toString n := rfl
      simp only [h, ↓reduceIte, this, Nat.toString_eq_repr, Nat.toList_repr, Int.natAbs_natCast]
      rfl
  · rw [← decVal_rev, List.reverse_reverse] at a2; exact a2

/-- A multiple of `10 ** j`, `j >= 1`, is not `2 ** 1024 - 2 ** 970`. -/
theorem limit_ne {M : Int} {j : Nat} (hj : 1 ≤ j) : (M : Rat) * (10 : Rat) ^ (j : Int) ≠ overflowLimit := by
  intro h
  have h1 : overflowLimit = ((2 ^ 1024 - 2 ^ 970 : Int) : Rat) := by decide +kernel
  rw [h1, ten_nat] at h
  have h2 : M * (10 ^ j : Nat) = 2 ^ 1024 - 2 ^ 970 := by exact_mod_cast h
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h3 : (M * (10 ^ (i + 1) : Nat)) % 5 = 0 := by
    rw [Nat.pow_succ]; push_cast
    rw [show M * (10 ^ i * 10) = 5 * (M * 10 ^ i * 2) by grind]; exact Int.mul_emod_right 5 _
  rw [h2] at h3
  exact absurd h3 (by decide +kernel)

/-- A finite double is at least half a unit below the threshold. -/
theorem abs_le_max {x : F64} (hx : x.isFinite = true) : x.abs.toRat ≤ overflowLimit - pw 970 := by
  obtain ⟨hs, hxa, -⟩ := Dk.abs_facts hx
  have h1 := DS.upper_lim hxa hs
  have h2 := DS.hiH_eq x.abs
  rw [DS.toRat_pos_eq hxa hs]
  have hm := mant_lt x.abs
  have hl := lsbExp_le x.abs hxa
  have h3 : (x.abs.mant : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by exact_mod_cast (by omega : x.abs.mant ≤ 2 ^ 53 - 1)
  have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (pw_pos x.abs.lsbExp))
  have h5 : pw x.abs.lsbExp ≤ pw 971 := pw_le hl
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.natCast_nonneg (a := 2 ^ 53 - 1))
  have h7 : ((2 ^ 53 - 1 : Nat) : Rat) * pw 971 = overflowLimit - pw 970 := by decide +kernel
  rw [h7] at h6
  exact Rat.le_trans h4 h6

end DStr

/-- `double_round(x, ndigits)` (floatobject.c:905-956) for every finite `x` and every `ndigits` that
`float___round___impl` passes, -308 to 323: with `M` the integer nearest `|x| * 10 ** ndigits`, ties
to even, the result is the double nearest `M * 10 ** -ndigits`, ties to even, with the sign of `x`
(a zero keeps it too: `round(-0.4, 0)` is `-0.0`). When that number is past the largest double by half
a unit or more (`2 ** 1024 - 2 ** 970`), it raises `OverflowError`: `round(1.7e308, -308)`. -/
def DoubleRoundCorrect : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → -308 ≤ ndigits → ndigits ≤ 323 →
    ∃ M : Int, IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M ∧
      double_round x ndigits =
        if overflowLimit ≤ (M : Rat) * (10 : Rat) ^ (-ndigits) then
          .error (.overflowError "rounded value too large to represent")
        else .ok (if x.sign then (ofRat ((M : Rat) * (10 : Rat) ^ (-ndigits))).neg
          else ofRat ((M : Rat) * (10 : Rat) ^ (-ndigits)))

/-- `round(x, n)` for every double and every int `n`: NaN and infinities unchanged; for `n > 323`,
`x`; for `n < -308`, a zero with the sign of `x`; between, `DoubleRoundCorrect`. -/
def FloatRoundDigits : Prop :=
  ∀ (x : F64) (n : Int),
    (x.isFinite = false ∨ 323 < n → float_round_ndigits x n = .ok x) ∧
    (x.isFinite = true → n < -308 → float_round_ndigits x n = .ok (zero x.sign)) ∧
    (x.isFinite = true → -308 ≤ n → n ≤ 323 →
      ∃ M : Int, IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ n) M ∧
        float_round_ndigits x n =
          if overflowLimit ≤ (M : Rat) * (10 : Rat) ^ (-n) then
            .error (.overflowError "rounded value too large to represent")
          else .ok (if x.sign then (ofRat ((M : Rat) * (10 : Rat) ^ (-n))).neg
            else ofRat ((M : Rat) * (10 : Rat) ^ (-n))))

open Dt Bigint Efs in
theorem doubleRoundCorrect_proven : DoubleRoundCorrect := by
  intro x nd hx h0 h1
  by_cases hz : x.isZero = true
  · refine ⟨0, ?_, ?_⟩
    · have : x.toRat = 0 := toRat_of_isZero hz
      rw [this]
      have e : Rat.abs 0 * (10 : Rat) ^ nd = 0 := by rw [show Rat.abs 0 = 0 from rfl, Rat.zero_mul]
      rw [e]; exact ⟨by decide +kernel, fun _ => rfl⟩
    · rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul]
      have hl : ¬ overflowLimit ≤ 0 := by decide +kernel
      rw [ite_eq_right hl]
      have hx0 : x = zero x.sign := eq_zero_of_isZero hz
      generalize x.sign = s at hx0
      subst hx0
      rw [double_round_zero]
      cases s <;> decide +kernel
  · have hz : x.isZero = false := by simpa using hz
    obtain ⟨out, M, hd, a1, a2, a3, a4, a5⟩ := dtoaFixedCorrect_proven x nd hx h0 h1
    obtain ⟨b1, b2, b3⟩ := a5 hz
    refine ⟨M, a4, ?_⟩
    rw [← a3]
    -- the text
    obtain ⟨ds, c1, c2, c3, c4⟩ := asciiOfInt_eq (out.decpt - (out.digits.length : Int))
    let n : Numeral := ⟨if out.sign then some true else none, 48 :: out.digits, none,
      some (101, if out.decpt - (out.digits.length : Int) < 0 then some true else none, ds)⟩
    have nd1 : n.digits = 48 :: out.digits := by simp [n, Numeral.digits]
    have ntext : (if out.sign then [45] else []) ++ 48 :: out.digits ++ 101 :: asciiOfInt (out.decpt - (out.digits.length : Int)) = n.text := by
      have hsg : Numeral.signText (if out.sign then some true else none) = (if out.sign then [45] else []) := by
        cases out.sign <;> rfl
      simp [n, Numeral.text, Numeral.fracText, Numeral.expText, hsg, c1]
    have nv : n.Valid := by
      refine ⟨fun c hc => ?_, by rw [nd1]; simp, fun m s y h => ?_⟩
      · rw [nd1] at hc
        rcases List.mem_cons.1 hc with rfl | hc
        · decide
        · exact a2 c hc
      · cases h; exact ⟨Or.inl rfl, c2, c3⟩
    have nval : n.absVal = digitsValue out := by
      have hev : n.expVal = out.decpt - (out.digits.length : Int) := by
        show (if (if out.decpt - (out.digits.length : Int) < 0 then some true else none) = some true then -(decVal ds : Int) else (decVal ds : Int)) = _
        rw [c4]
        by_cases h : out.decpt - (out.digits.length : Int) < 0 <;> simp [h] <;> omega
      unfold Numeral.absVal
      rw [nd1, hev, dv_dec, show (48 :: out.digits) = [48] ++ out.digits from rfl, decVal_append, show decVal [48] = 0 from rfl]
      simp [n]
    have hsgn : (n.sign = some true) = (out.sign = true) := by
      show ((if out.sign then some true else none) = some true) = _
      cases out.sign <;> simp
    -- the value is close to `|x|`
    have hpos10 := ten_pos nd
    have hax : Rat.abs x.toRat = x.abs.toRat := (Dk.abs_facts hx).2.2.symm
    have hmax := abs_le_max hx
    have hclose : digitsValue out ≤ x.abs.toRat + 1 / 2 * (10 : Rat) ^ (-nd) := by
      have h2 := a4.1
      have h3 : (M : Rat) ≤ Rat.abs x.toRat * (10 : Rat) ^ nd + 1 / 2 := by
        have := DS.abs_sub_ge' (a := Rat.abs x.toRat * (10 : Rat) ^ nd) (b := (M : Rat))
        grind
      have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (ten_pos (-nd)))
      rw [Rat.add_mul, Rat.mul_assoc, ← ten_add, show nd + -nd = 0 by omega, Rat.zpow_zero, Rat.mul_one, hax] at h4
      rw [a3]; exact h4
    -- how many digits there are
    have hlen : (out.digits.length : Int) ≤ max 0 (out.decpt + nd) := by
      by_cases he : out.digits = []
      · rw [he]; simp; omega
      · have hN := DU.last_ne a2 he b1
        have h5 : (decVal out.digits : Rat) * (10 : Rat) ^ (out.decpt - (out.digits.length : Int)) = (M : Rat) * (10 : Rat) ^ (-nd) := by
          rw [← dv_dec, a3]
        have hM0 : 0 ≤ M := by
          have h6 : (0 : Rat) ≤ (M : Rat) * (10 : Rat) ^ (-nd) := by
            rw [← h5]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (ten_pos _))
          apply Int.not_lt.1; intro hc
          have h7 : (M : Rat) < 0 := by exact_mod_cast hc
          have h8 := Rat.mul_lt_mul_of_pos_right h7 (ten_pos (-nd))
          rw [Rat.zero_mul] at h8
          exact Rat.not_lt.2 h6 h8
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hM0
        rw [← decVal_rev, List.reverse_reverse] at hN
        have h9 : ¬ (out.decpt - (out.digits.length : Int) < -nd) := by
          intro hc
          have := DU.sci_le hN (Int.le_of_lt hc) h5
          omega
        omega
    have hdec : out.digits ≠ [] → out.decpt ≤ 310 := by
      intro he
      apply Int.not_lt.1; intro hc
      have h2 := (b3 he).2.1
      have h3 := Dk.ten_le (show (310 : Int) ≤ out.decpt - 1 by omega)
      have h4 := Dk.ten_le (show -nd ≤ (308 : Int) by omega)
      have h5 : overflowLimit - pw 970 + 1 / 2 * (10 : Rat) ^ (308 : Int) < (10 : Rat) ^ (310 : Int) := by decide +kernel
      grind
    have hlen2 : out.digits.length ≤ 633 := by
      by_cases he : out.digits = []
      · rw [he]; simp
      · have := hdec he; omega
    obtain ⟨er, k1, k2, k3⟩ := strtod_numeral_short (rest := []) [] nv (space_stops fun _ h => (by cases h))
      (by rw [nd1]; unfold MAX_DIGITS; simp; omega)
    rw [List.nil_append, List.append_nil, nval, List.length_nil] at k1
    rw [nval] at k2 k3
    unfold double_round
    rw [show _Py_dg_dtoa x 3 nd = some out from hd]
    simp only [← a1, ntext, k1, hsgn]
    have hnn : 0 ≤ digitsValue out := by
      rw [dv_dec]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (ten_pos _))
    by_cases hov : overflowLimit ≤ digitsValue out
    · rw [ite_eq_left hov]
      -- `ndigits <= -293`, so at most 17 digits, and the value is not the threshold itself
      have hnd : nd ≤ -293 := by
        apply Int.not_lt.1; intro hc
        have h3 := Dk.ten_le (show -nd ≤ (292 : Int) by omega)
        have h4 : 1 / 2 * (10 : Rat) ^ (292 : Int) < pw 970 := by decide +kernel
        grind
      have hne : digitsValue out ≠ overflowLimit := by
        rw [a3]
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -nd by omega)
        rw [hj]; exact limit_ne (by omega)
      have hgt : overflowLimit < digitsValue out := Rat.lt_of_le_of_ne hov (Ne.symm hne)
      have her : er = true := k3 hgt (by
        rw [nd1, List.length_cons]
        by_cases he : out.digits = []
        · rw [he]; simp
        · have := hdec he; omega)
      rw [her, ofRat_inf hov]
      cases out.sign <;> rfl
    · rw [ite_eq_right hov]
      have her : er = false := by
        cases er
        · rfl
        · exact absurd (Rat.le_of_lt (k2 rfl)) hov
      rw [her]
      cases out.sign <;> rfl

theorem floatRoundDigits_proven : FloatRoundDigits := by
  intro x n
  obtain ⟨h1, h2, h3, -⟩ := floatRoundExtremes_proven x n
  refine ⟨fun h => ?_, h3, fun hx hn0 hn1 => ?_⟩
  · cases hx : x.isFinite with
    | false => exact h1 hx
    | true =>
      rcases h with h | h
      · rw [hx] at h; cases h
      · exact h2 hx h
  · obtain ⟨M, m1, m2⟩ := doubleRoundCorrect_proven x n hx hn0 hn1
    refine ⟨M, m1, ?_⟩
    have hc : clipSsize n = n := by unfold clipSsize ssizeMax ssizeMin; omega
    unfold float_round_ndigits
    have e1 : ¬ (323 : Int) < n := by omega
    have e2 : ¬ n < (-308 : Int) := by omega
    simp only [hc, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, e1, e2]
    exact m2

end PyLean.Binary64
