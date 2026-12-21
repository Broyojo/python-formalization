import PyLean.LongObj.NativeBytes

/-!
Proofs about the mirrors in `NativeBytes.lean`: the buffer `PyLong_AsNativeBytes` leaves,
its return value, and the fixed-width conversions built on it.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt PyLean.Registry

/-! ## Byte lists -/

theorem lowBytes_take (x : Nat) {k m : Nat} (h : k ≤ m) : (lowBytes x m).take k = lowBytes x k := by
  have e := lowBytes_add x k (m - k)
  rw [show k + (m - k) = m by omega] at e
  rw [e, List.take_left' (lowBytes_length _ _)]

theorem getElem_lowBytes : ∀ (n x j : Nat) (h : j < (lowBytes x n).length),
    (lowBytes x n)[j] = x / 256 ^ j % 256
  | 0, _, _, h => by simp [lowBytes] at h
  | _ + 1, _, 0, _ => by simp [lowBytes]
  | n + 1, x, j + 1, h => by
    simp only [lowBytes, List.getElem_cons_succ]
    rw [getElem_lowBytes n (x / 256) j, Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm (256 ^ j) 256]

theorem lowBytes_zero (k : Nat) : lowBytes 0 k = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lowBytes, ih, List.replicate_succ]

theorem lowBytes_ones (k : Nat) : lowBytes (256 ^ k - 1) k = List.replicate k 255 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lowBytes, List.replicate_succ]
    have h1 : 1 ≤ 256 ^ k := Nat.one_le_pow _ _ (by decide)
    have e1 : (256 ^ (k + 1) - 1) % 256 = 255 := by rw [Nat.pow_succ]; omega
    have e2 : (256 ^ (k + 1) - 1) / 256 = 256 ^ k - 1 := by rw [Nat.pow_succ]; omega
    rw [e1, e2, ih]

theorem lowBytes_inj {x y n : Nat} (hx : x < 256 ^ n) (hy : y < 256 ^ n) :
    lowBytes x n = lowBytes y n ↔ x = y := by
  constructor
  · intro h
    have := congrArg bytesVal h
    rwa [bytesVal_lowBytes, bytesVal_lowBytes, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · intro h; rw [h]

theorem two_pow_int_dvd {k K : Nat} (h : k ≤ K) : (2 : Int) ^ k ∣ 2 ^ K :=
  ⟨2 ^ (K - k), by rw [← Int.pow_add]; congr 1; omega⟩

theorem toNat_emod_lt (a : Int) (k : Nat) : (a % 2 ^ k).toNat < 2 ^ k := by
  have hP : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have h1 := Int.emod_lt_of_pos a hP
  have h2 := Int.emod_nonneg a (show (2 : Int) ^ k ≠ 0 by omega)
  have : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
  omega

theorem cast_toNat_emod (a : Int) (k : Nat) : (((a % 2 ^ k).toNat : Nat) : Int) = a % 2 ^ k :=
  Int.toNat_of_nonneg (Int.emod_nonneg a (Int.ne_of_gt (Int.pow_pos (by decide))))

theorem toNat_emod_mod (a : Int) {k K : Nat} (h : k ≤ K) :
    (a % 2 ^ K).toNat % 2 ^ k = (a % 2 ^ k).toNat := by
  have e : (((a % 2 ^ K).toNat % 2 ^ k : Nat) : Int) = (((a % 2 ^ k).toNat : Nat) : Int) := by
    rw [Int.natCast_emod, cast_toNat_emod, cast_toNat_emod]
    push_cast
    exact Int.emod_emod_of_dvd a (two_pow_int_dvd h)
  exact_mod_cast e

/-! ## The compact path's buffer -/

theorem compact_take (a : Int) {n : Nat} (hn : n ≤ 8) :
    (lowBytes (a % 2 ^ 64).toNat 8).take n = lowBytes (a % 2 ^ (8 * n)).toNat n := by
  rw [lowBytes_take _ hn]
  apply lowBytes_mod
  rw [pow256, toNat_emod_mod a (show 8 * n ≤ 64 by omega),
    Nat.mod_eq_of_lt (toNat_emod_lt _ _)]

theorem compact_extend (a : Int) {n : Nat} (hn : 8 < n) (ha : a.natAbs < 2 ^ 30) :
    lowBytes (a % 2 ^ 64).toNat 8 ++ List.replicate (n - 8) (if a < 0 then 0xFF else 0x00) =
      lowBytes (a % 2 ^ (8 * n)).toNat n := by
  have e := lowBytes_add (a % 2 ^ (8 * n)).toNat 8 (n - 8)
  rw [show 8 + (n - 8) = n by omega] at e
  rw [e]
  have hm : (a % 2 ^ 64).toNat % 256 ^ 8 = (a % 2 ^ (8 * n)).toNat % 256 ^ 8 := by
    rw [show (256 : Nat) ^ 8 = 2 ^ 64 by decide, toNat_emod_mod a (show 64 ≤ 64 by omega),
      toNat_emod_mod a (show 64 ≤ 8 * n by omega)]
  rw [lowBytes_mod _ _ 8 hm]
  congr 1
  have hc := cast_toNat_emod a (8 * n)
  have hpn : (2 : Nat) ^ (8 * n) = 2 ^ 64 * 2 ^ (8 * n - 64) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hp1 : 1 ≤ 2 ^ (8 * n - 64) := Nat.one_le_two_pow
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  generalize hy : (a % 2 ^ (8 * n)).toNat = y at hc
  by_cases hneg : a < 0
  · rw [if_pos hneg]
    have hy' : (y : Int) = a + 2 ^ (8 * n) := by
      rw [hc]
      have e3 : (a + 2 ^ (8 * n)) % 2 ^ (8 * n) = a % 2 ^ (8 * n) := by
        have := Int.add_mul_emod_self_left a (2 ^ (8 * n)) 1; rwa [Int.mul_one] at this
      have hP : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by push_cast; rfl
      rw [← e3]
      have : (2 : Int) ^ 30 ≤ 2 ^ (8 * n) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 30 ≤ 8 * n by omega)
        rw [hP]; exact_mod_cast this
      apply Int.emod_eq_of_lt <;> omega
    have hyN : y = 2 ^ (8 * n) - a.natAbs := by
      have : ((2 ^ (8 * n) : Nat) : Int) = 2 ^ (8 * n) := by push_cast; rfl
      have : (2 : Nat) ^ 30 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdiv : y / 256 ^ 8 = 256 ^ (n - 8) - 1 := by
      rw [h256, show (256 : Nat) ^ (n - 8) = 2 ^ (8 * n - 64) by
        rw [pow256]; congr 1; omega]
      apply Nat.div_eq_of_lt_le
      · rw [hyN, hpn]
        have : (2 : Nat) ^ 30 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
        omega
      · rw [hyN, hpn]
        rw [Nat.sub_add_cancel hp1, Nat.mul_comm]
        omega
    rw [hdiv, lowBytes_ones]
  · rw [if_neg hneg]
    have hyN : y = a.natAbs := by
      have : (2 : Int) ^ 30 ≤ 2 ^ (8 * n) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 30 ≤ 8 * n by omega)
        have hP : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by push_cast; rfl
        rw [hP]; exact_mod_cast this
      have : a % 2 ^ (8 * n) = a := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have : y / 256 ^ 8 = 0 := by
      rw [h256, hyN]
      apply Nat.div_eq_of_lt
      have : (2 : Nat) ^ 30 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [this, lowBytes_zero]

/-! ## The edge-case tests of the non-compact path -/

theorem edgeLoop_iff (little : Bool) (n : Nat) : ∀ (i : Nat) (L : List Nat),
    edgeLoop little n i L = true ↔ L = (List.range' i L.length).map (edgeByte little n)
  | _, [] => by simp [edgeLoop]
  | i, b :: bs => by
    rw [List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq,
      ← edgeLoop_iff little n (i + 1) bs]
    by_cases h : b = edgeByte little n i
    · simp [edgeLoop, h]
    · simp [edgeLoop, h]

theorem pow_8k7_div {k j : Nat} (h : j ≤ k) : 2 ^ (8 * k + 7) / 256 ^ j = 2 ^ (8 * (k - j) + 7) := by
  rw [pow256, Nat.pow_div (by omega) (by decide)]
  congr 1; omega

theorem pow_mod_256 {e : Nat} (h : 8 ≤ e) : 2 ^ e % 256 = 0 := by
  rw [show e = 8 + (e - 8) by omega, Nat.pow_add]
  exact Nat.mul_mod_right _ _

theorem edge_target (little : Bool) (k : Nat) (hk : 1 ≤ k) :
    (List.range' 0 (k + 1)).map (edgeByte little (k + 1)) =
      (if little then id else List.reverse) (lowBytes (2 ^ (8 * k + 7)) (k + 1)) := by
  apply List.ext_getElem
  · cases little <;> simp [lowBytes_length]
  · intro j h1 h2
    have hj : j < k + 1 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
    cases little with
    | true =>
      simp only [ite_true, id]
      rw [getElem_lowBytes, pow_8k7_div (by omega)]
      unfold edgeByte
      by_cases hj0 : j = 0
      · subst hj0; simp only [ite_true]; rw [pow_mod_256 (by omega)]
      · by_cases hjk : j < k + 1 - 1
        · simp only [hj0, hjk, ite_false, ite_true]; rw [pow_mod_256 (by omega)]
        · have : j = k := by omega
          subst this; simp [hj0]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [List.getElem_reverse, getElem_lowBytes]
      simp only [lowBytes_length]
      rw [pow_8k7_div (by omega)]
      unfold edgeByte
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hjk : j < k + 1 - 1
        · simp only [hj0, hjk, ite_false, ite_true]; rw [pow_mod_256 (by omega)]
        · have : j = k := by omega
          subst this
          simp only [hj0, hjk, ite_false, Bool.false_eq_true]
          rw [pow_mod_256 (by omega)]

theorem edge_iff (little : Bool) (m k : Nat) (hk : 1 ≤ k) (hm : m < 256 ^ (k + 1)) :
    edgeLoop little (k + 1) 0 (if little then lowBytes m (k + 1) else (lowBytes m (k + 1)).reverse)
      = true ↔ m = 2 ^ (8 * k + 7) := by
  have hP : 2 ^ (8 * k + 7) < 256 ^ (k + 1) := by
    rw [pow256]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [edgeLoop_iff]
  have hlen : (if little then lowBytes m (k + 1) else (lowBytes m (k + 1)).reverse).length = k + 1 := by
    cases little <;> simp [lowBytes_length]
  rw [hlen, edge_target little k hk]
  cases little with
  | true => exact lowBytes_inj hm hP
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.reverse_inj]
    exact lowBytes_inj hm hP

theorem and128_iff : ∀ t : Nat, t < 256 → (t &&& 0x80 ≠ 0 ↔ 128 ≤ t) := by
  have key : (List.range 256).all (fun t => (t &&& 0x80 != 0) == decide (128 ≤ t)) = true := by
    decide +kernel
  intro t ht
  have := List.all_eq_true.mp key t (List.mem_range.mpr ht)
  simp only [beq_iff_eq, bne_iff_ne, ne_eq] at this
  by_cases h : 128 ≤ t
  · simp only [h, decide_true] at this
    simp only [ne_eq, h, iff_true]
    intro h0; rw [h0] at this; simp at this
  · simp only [h, decide_false] at this
    simp only [ne_eq, h, iff_false, Decidable.not_not]
    simpa using this

theorem msb_iff (little : Bool) (m k : Nat) (hm : m < 256 ^ (k + 1)) :
    ((if little then lowBytes m (k + 1) else (lowBytes m (k + 1)).reverse).getD
      (if little then k + 1 - 1 else 0) 0 &&& 0x80 ≠ 0) ↔ 2 ^ (8 * k + 7) ≤ m := by
  have ht : (if little then lowBytes m (k + 1) else (lowBytes m (k + 1)).reverse).getD
      (if little then k + 1 - 1 else 0) 0 = m / 256 ^ k % 256 := by
    cases little with
    | true =>
      simp only [ite_true, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [lowBytes_length]),
        Option.getD_some, getElem_lowBytes]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [lowBytes_length]),
        Option.getD_some, List.getElem_reverse, getElem_lowBytes]
      simp [lowBytes_length]
  rw [ht]
  have hlt : m / 256 ^ k < 256 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hm)
  rw [Nat.mod_eq_of_lt hlt, and128_iff _ hlt, Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
  rw [show 2 ^ (8 * k + 7) = 128 * 256 ^ k by rw [pow256, Nat.pow_add, Nat.mul_comm]]

theorem edge_eq (little : Bool) (m k : Nat) (hk : 1 ≤ k) (hm : m < 256 ^ (k + 1)) :
    edgeLoop little (k + 1) 0 ((if little then id else List.reverse) (lowBytes m (k + 1))) =
      decide (m = 2 ^ (8 * k + 7)) := by
  have := edge_iff little m k hk hm
  have e : ((if little then id else List.reverse) (lowBytes m (k + 1))) =
      (if little then lowBytes m (k + 1) else (lowBytes m (k + 1)).reverse) := by
    cases little <;> rfl
  rw [e]
  cases h : edgeLoop little (k + 1) 0 (if little then lowBytes m (k + 1) else (lowBytes m (k + 1)).reverse)
  · rw [h] at this; simp only [Bool.false_eq_true, false_iff] at this; simp [this]
  · rw [h] at this; simp only [true_iff] at this; simp [this]

theorem msb_eq (little : Bool) (m k : Nat) (hm : m < 256 ^ (k + 1)) :
    (((if little then id else List.reverse) (lowBytes m (k + 1))).getD
      (if little then k + 1 - 1 else 0) 0 &&& 0x80 ≠ 0) = (2 ^ (8 * k + 7) ≤ m) := by
  have := msb_iff little m k hm
  have e : ((if little then id else List.reverse) (lowBytes m (k + 1))) =
      (if little then lowBytes m (k + 1) else (lowBytes m (k + 1)).reverse) := by
    cases little <;> rfl
  rw [e]
  exact propext this

/-! ## `PyLong_AsNativeBytes` on a value -/

/-- The buffer of `n` bytes holding the low bytes of `a`, in the resolved order. -/
def nativeBuf (little : Bool) (a : Int) (n : Nat) : List Nat :=
  (if little then id else List.reverse) (lowBytes (a % 2 ^ (8 * n)).toNat n)

/-- Once the argument has a value `a` that is not refused, `PyLong_AsNativeBytes` returns
the value-level result `asNativeRes` and leaves the low bytes of `a` in the buffer
(untouched when `n` is 0). -/
theorem asNativeBytes_value (w : Bool) (vv : CArg) (buffer : List Nat) (n flags a : Int)
    (hn : 0 ≤ n) (hlen : buffer.length = n.toNat) (hc : convArg w vv flags = .ok a)
    (hr : ¬ (rejectNegOf flags = true ∧ a < 0)) :
    asNativeBytes w (some vv) buffer n flags =
      (.ok (asNativeRes (.ofInt a) n.toNat (ubufOf flags)),
        if n.toNat = 0 then buffer else nativeBuf (resolveEndian flags) a n.toNat) := by
  unfold asNativeBytes
  dsimp only
  rw [if_neg (by omega), hc]
  simp only
  have hneg : (Long.ofInt a).neg = decide (a < 0) := rfl
  rw [if_neg (by rw [hneg]; intro ⟨h1, h2⟩; exact hr ⟨h1, by simpa using h2⟩)]
  generalize n.toNat = nn at hlen ⊢
  generalize resolveEndian flags = little
  generalize ubufOf flags = ub
  unfold asNativeRes nativeBuf
  by_cases hcomp : (Long.ofInt a).isCompact = true
  · have ha := (compact_iff a).1 hcomp
    simp only [hcomp, ↓reduceIte, Long.medium_ofInt ha]
    by_cases h0 : nn = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h8 : nn ≤ 8
      · simp only [h8, ↓reduceIte]
        rw [compact_take a h8]
        cases little <;> rfl
      · simp only [h8, ↓reduceIte]
        have hx := compact_extend a (show 8 < nn by omega) ha
        cases little with
        | true => simp only [ite_true, id]; rw [hx]; rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [← hx, List.reverse_append, List.reverse_replicate]; rfl
  · have ha : ¬ a.natAbs < 2 ^ 30 := fun h => hcomp ((compact_iff a).2 h)
    simp only [hcomp, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : nn = 0
    · simp [h0]
    · have hpos : nn > 0 := by omega
      have hbuf : (asByteArrayBuf (Long.ofInt a) buffer little true false).2 =
          (if little then id else List.reverse) (lowBytes (a % 2 ^ (8 * nn)).toNat nn) := by
        have := (asByteArrayStores_proven a nn buffer little true false hlen).1 (Or.inr rfl)
        exact this.1
      simp only [hpos, h0, ↓reduceIte, hbuf, Long.toInt_ofInt, true_and]
      have hnb := numBits_spec a
      have hb31 : 31 ≤ bitLength a.natAbs := by
        have := (two_pow_le_iff_lt_bitLength a.natAbs 30 (by omega)).1 (by omega)
        omega
      by_cases hedge : numBits (Long.ofInt a) / 8 + 1 = nn + 1 ∧ numBits (Long.ofInt a) % 8 = 0
      · simp only [hedge, and_self, ↓reduceIte]
        obtain ⟨k, rfl⟩ : ∃ k, nn = k + 1 := ⟨nn - 1, by omega⟩
        have hk : 1 ≤ k := by omega
        have hm : (a % 2 ^ (8 * (k + 1))).toNat < 256 ^ (k + 1) := by
          rw [pow256]; exact toNat_emod_lt _ _
        simp only [edge_eq little _ k hk hm, msb_eq little _ k hm,
          show 8 * (k + 1) - 1 = 8 * k + 7 by omega]
        by_cases hn : (Long.ofInt a).neg = true
        · by_cases he : (a % 2 ^ (8 * (k + 1))).toNat = 2 ^ (8 * k + 7)
          · simp [hn, he]
          · simp [hn, he]
        · by_cases hb : 2 ^ (8 * k + 7) ≤ (a % 2 ^ (8 * (k + 1))).toNat
          · cases ub <;> simp [hn, hb]
          · simp [hn, hb]
      · have hedge' : ¬ (numBits (Long.ofInt a) / 8 + 1 = nn + 1 ∧ numBits (Long.ofInt a) % 8 = 0) := hedge
        simp only [hedge', ↓reduceIte]

theorem asNativeRes_pos (v : Long) (n : Nat) (ub : Bool) : 1 ≤ asNativeRes v n ub := by
  unfold asNativeRes
  by_cases hc : v.isCompact = true
  · simp only [hc, ↓reduceIte]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h8 : n ≤ 8
      · simp only [h8, ↓reduceIte]
        by_cases h1 : fitsNBits v.medium (n * 8) = true
        · simp only [h1, ↓reduceIte]; omega
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : v.medium > 0 ∧ fitsNBits v.medium (n * 8 + 1) = true
          · simp only [h2, and_self, ↓reduceIte]; cases ub <;> simp <;> omega
          · simp only [h2, ↓reduceIte]; omega
      · simp [h8]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : n > 0 ∧ numBits v / 8 + 1 = n + 1 ∧ numBits v % 8 = 0
    · simp only [h1, and_self, ↓reduceIte]
      by_cases h2 : v.neg = true
      · simp only [h2, ↓reduceIte]; split <;> omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; split <;> (try split) <;> omega
    · simp only [h1, ↓reduceIte]; omega

theorem asNativeRes_zero_fits (a : Int) (ub : Bool) :
    NativeFit a (asNativeRes (.ofInt a) 0 ub) ub := by
  have hpos := asNativeRes_pos (.ofInt a) 0 ub
  apply (asNativeRes_spec a hpos ub).1
  by_cases hc : (Long.ofInt a).isCompact = true
  · have h0 : asNativeRes (.ofInt a) 0 ub = 8 := by unfold asNativeRes; simp [hc]
    rw [h0]; unfold asNativeRes; simp [hc, fitsNBits]
  · have h0 : asNativeRes (.ofInt a) 0 ub = numBits (.ofInt a) / 8 + 1 := by
      unfold asNativeRes; simp [hc]
    rw [h0]; unfold asNativeRes; simp [hc]

/-- The low bytes of a value that fits are read back as that value. -/
theorem bytesSigned_low_signed {a : Int} {n : Nat} (hn : 1 ≤ n)
    (h1 : -(2 ^ (8 * n - 1) : Int) ≤ a) (h2 : a < 2 ^ (8 * n - 1)) :
    bytesSigned (lowBytes (a % 2 ^ (8 * n)).toNat n) true = a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm := toNat_emod_lt a (8 * (k + 1))
  have hc := cast_toNat_emod a (8 * (k + 1))
  generalize hmdef : (a % 2 ^ (8 * (k + 1))).toNat = m at hm hc
  have hM : (2 : Nat) ^ (8 * (k + 1)) = 2 * 2 ^ (8 * k + 7) := by
    rw [show 8 * (k + 1) = (8 * k + 7) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hP : 2 ^ (8 * k + 7) = 128 * 256 ^ k := by rw [pow256, Nat.pow_add, Nat.mul_comm]
  have h256 : 256 ^ (k + 1) = 2 * 2 ^ (8 * k + 7) := by rw [pow256, hM]
  have hPi : ((2 ^ (8 * k + 7) : Nat) : Int) = 2 ^ (8 * (k + 1) - 1) := by
    rw [show 8 * (k + 1) - 1 = 8 * k + 7 by omega]; push_cast; rfl
  have hMi : ((2 ^ (8 * (k + 1)) : Nat) : Int) = 2 ^ (8 * (k + 1)) := by push_cast; rfl
  unfold bytesSigned
  rw [bytesVal_lowBytes, lowBytes_length, getLastD_lowBytes,
    Nat.mod_eq_of_lt (a := m) (b := 256 ^ (k + 1)) (by rw [h256, ← hM]; exact hm)]
  have hlt : m / 256 ^ k < 256 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    (by rw [Nat.mul_comm, ← Nat.pow_succ, h256, ← hM]; exact hm)
  rw [Nat.mod_eq_of_lt hlt]
  have htop : 128 ≤ m / 256 ^ k ↔ 2 ^ (8 * k + 7) ≤ m := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), hP]
  generalize 2 ^ (8 * k + 7) = P at *
  generalize 256 ^ (k + 1) = Q at *
  rw [hM] at hMi
  by_cases ha : 0 ≤ a
  · have e : a % 2 ^ (8 * (k + 1)) = a := Int.emod_eq_of_lt ha (by push_cast at hMi hPi; omega)
    have hma : (m : Int) = a := by rw [hc, e]
    have : ¬ (128 ≤ m / 256 ^ k) := by rw [htop]; omega
    simp only [true_and, ge_iff_le, this, ↓reduceIte]
    exact hma
  · have e : a % 2 ^ (8 * (k + 1)) = a + 2 ^ (8 * (k + 1)) := by
      have e3 : (a + 2 ^ (8 * (k + 1))) % 2 ^ (8 * (k + 1)) = a % 2 ^ (8 * (k + 1)) := by
        have := Int.add_mul_emod_self_left a (2 ^ (8 * (k + 1))) 1; rwa [Int.mul_one] at this
      rw [← e3]
      apply Int.emod_eq_of_lt <;> push_cast at hMi hPi <;> omega
    have hma : (m : Int) = a + 2 ^ (8 * (k + 1)) := by rw [hc, e]
    have : 128 ≤ m / 256 ^ k := by rw [htop]; push_cast at hMi hPi; omega
    simp only [true_and, ge_iff_le, this, ↓reduceIte]
    push_cast at hMi
    rw [hma]
    have h2i : (256 : Int) ^ (k + 1) = 2 ^ (8 * (k + 1)) := by
      rw [show (256 : Int) = 2 ^ 8 by decide, ← Int.pow_mul]
    push_cast
    rw [h2i]
    omega

theorem bytesSigned_low_unsigned {a : Int} {n : Nat} (h1 : 0 ≤ a) (h2 : a < 2 ^ (8 * n)) :
    bytesSigned (lowBytes (a % 2 ^ (8 * n)).toNat n) false = a := by
  unfold bytesSigned
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  rw [bytesVal_lowBytes, Nat.mod_eq_of_lt (by rw [pow256]; exact toNat_emod_lt _ _),
    cast_toNat_emod, Int.emod_eq_of_lt h1 h2]

/-! ## Statements -/

/-- `PyLong_AsNativeBytes` for every argument, buffer, size and flag word: a NULL argument is a
bad internal call whatever `n`, `flags` and the buffer (`vv == NULL || n < 0`, :1292-1295),
as is a negative size; a non-int without `ALLOW_INDEX` (or with `flags == -1`) is TypeError;
`__index__`'s failure passes through; a negative value with `REJECT_NEGATIVE` is ValueError;
otherwise the return value is the size needed (never 0), at most `n` exactly when the value
fits (signed, or unsigned with `UNSIGNED_BUFFER` or -1), and all `n` bytes of the buffer hold
the low bytes of the value in the resolved order, as a C cast would; with `n == 0` the buffer
is untouched and the size returned is large enough. Every error leaves the buffer untouched.
The C API docs, `PyLong_AsNativeBytes`. -/
def NativeBytesExact : Prop :=
  ∀ (w : Bool) (buffer : List Nat) (n flags : Int),
  asNativeBytes w none buffer n flags = (.error (badInternalCall 1293), buffer) ∧
  ∀ vv : CArg, buffer.length = n.toNat →
    (n < 0 → asNativeBytes w (some vv) buffer n flags = (.error (badInternalCall 1293), buffer)) ∧
    (0 ≤ n →
      (∀ o, vv = .other o → allowIndexOf flags = false →
        asNativeBytes w (some vv) buffer n flags = (.error (.typeError s!"expect int, got {o.fq}"), buffer)) ∧
      (∀ o e, vv = .other o → allowIndexOf flags = true → numberIndex w o = .error e →
        asNativeBytes w (some vv) buffer n flags = (.error e, buffer)) ∧
      (∀ a, (vv = .int a ∨ ∃ o, vv = .other o ∧ allowIndexOf flags = true ∧ numberIndex w o = .ok a) →
        (rejectNegOf flags = true → a < 0 →
          asNativeBytes w (some vv) buffer n flags = (.error (.valueError "Cannot convert negative int"), buffer)) ∧
        (¬ (rejectNegOf flags = true ∧ a < 0) →
          (asNativeBytes w (some vv) buffer n flags).1 = .ok (asNativeRes (.ofInt a) n.toNat (ubufOf flags)) ∧
          1 ≤ asNativeRes (.ofInt a) n.toNat (ubufOf flags) ∧
          (n = 0 → (asNativeBytes w (some vv) buffer n flags).2 = buffer ∧
            NativeFit a (asNativeRes (.ofInt a) 0 (ubufOf flags)) (ubufOf flags)) ∧
          (1 ≤ n → (asNativeBytes w (some vv) buffer n flags).2 = nativeBuf (resolveEndian flags) a n.toNat ∧
            (asNativeRes (.ofInt a) n.toNat (ubufOf flags) ≤ n.toNat ↔
              NativeFit a n.toNat (ubufOf flags))))))

theorem nativeBytesExact_proven : NativeBytesExact := by
  intro w buffer n flags
  refine ⟨rfl, fun vv hlen => ?_⟩
  refine ⟨fun hn => ?_, fun hn => ⟨fun o hv hi => ?_, fun o e hv hi he => ?_, fun a ha => ?_⟩⟩
  · unfold asNativeBytes; dsimp only; rw [if_pos hn]
  · subst hv; unfold asNativeBytes convArg; dsimp only; rw [if_neg (by omega)]; simp [hi]
  · subst hv; unfold asNativeBytes convArg; dsimp only; rw [if_neg (by omega)]; simp [hi, he]
  · have hc : convArg w vv flags = .ok a := by
      rcases ha with h | ⟨o, h1, h2, h3⟩
      · subst h; rfl
      · subst h1; simp [convArg, h2, h3]
    refine ⟨fun hr hneg => ?_, fun hr => ?_⟩
    · unfold asNativeBytes
      dsimp only
      rw [if_neg (by omega), hc]
      have hneg' : (Long.ofInt a).neg = decide (a < 0) := rfl
      simp [hr, hneg', hneg]
    · have hv := asNativeBytes_value w vv buffer n flags a hn hlen hc hr
      rw [hv]
      refine ⟨rfl, asNativeRes_pos _ _ _, fun h0 => ?_, fun h1 => ?_⟩
      · subst h0; exact ⟨rfl, asNativeRes_zero_fits a _⟩
      · refine ⟨by simp only [show ¬ n.toNat = 0 by omega, ↓reduceIte], ?_⟩
        exact asNativeRes_spec a (by omega) _

def indexOf (w : Bool) : CArg → Py Int
  | .int a => .ok a
  | .other o => numberIndex w o

theorem asFixedC_spec (w : Bool) (vv : CArg) (size : Nat) (unsigned : Bool) (ty : String)
    (junk : List Nat) (result : Int) (hs : 1 ≤ size) (hj : junk.length = size) :
    asFixedC w vv size unsigned ty junk result =
      match indexOf w vv with
      | .error e => (.error e, result)
      | .ok a =>
        if unsigned = true ∧ a < 0 then (.error (.valueError "Cannot convert negative int"), result)
        else if (if unsigned then a < 2 ^ (8 * size)
            else -(2 ^ (8 * size - 1) : Int) ≤ a ∧ a < 2 ^ (8 * size - 1)) then (.ok (), a)
        else (.error (.overflowError s!"Python int too large to convert to C {ty}"), result) := by
  have hflags : ∀ u : Bool, let f : Int := if u then ((3 ||| 4 ||| 8 ||| 16 : Nat) : Int) else ((3 ||| 16 : Nat) : Int)
      allowIndexOf f = true ∧ rejectNegOf f = u ∧ ubufOf f = u ∧ resolveEndian f = true := by
    intro u; cases u <;> decide
  obtain ⟨hai, hrej, hub, hle⟩ := hflags unsigned
  generalize hf : (if unsigned then ((3 ||| 4 ||| 8 ||| 16 : Nat) : Int) else ((3 ||| 16 : Nat) : Int)) = f at hai hrej hub hle
  have hconv : convArg w vv f = indexOf w vv := by
    cases vv <;> simp [convArg, indexOf, hai]
  have hlen : junk.length = (size : Int).toNat := by simp [hj]
  unfold asFixedC
  rw [hf]
  dsimp only
  cases hidx : indexOf w vv with
  | error e =>
    have h2 : asNativeBytes w (some vv) junk size f = (.error e, junk) := by
      unfold asNativeBytes; dsimp only; rw [if_neg (by omega), hconv, hidx]
    rw [h2]
  | ok a =>
    have hc : convArg w vv f = .ok a := by rw [hconv, hidx]
    simp only
    by_cases hneg : unsigned = true ∧ a < 0
    · have h2 : asNativeBytes w (some vv) junk size f = (.error (.valueError "Cannot convert negative int"), junk) := by
        unfold asNativeBytes
        dsimp only
        rw [if_neg (by omega), hc]
        have hneg' : (Long.ofInt a).neg = decide (a < 0) := rfl
        simp [hrej, hneg', hneg.1, hneg.2]
      rw [h2, if_pos hneg]
    · rw [if_neg hneg]
      have hr : ¬ (rejectNegOf f = true ∧ a < 0) := by rw [hrej]; exact hneg
      rw [asNativeBytes_value w vv junk size f a (by omega) hlen hc hr]
      simp only [Int.toNat_natCast, show ¬ size = 0 by omega, ↓reduceIte, hle, hub]
      have hspec := asNativeRes_spec a hs unsigned
      have hP : (2 : Int) ^ (8 * size) = 2 * 2 ^ (8 * size - 1) := two_pow_sub_one_mul hs _ rfl
      cases unsigned with
      | false =>
        simp only [NativeFit, Bool.false_eq_true, false_and, or_false] at hspec
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        by_cases hfit : -(2 ^ (8 * size - 1) : Int) ≤ a ∧ a < 2 ^ (8 * size - 1)
        · have := hspec.2 hfit
          rw [if_neg (by omega), if_pos hfit, nativeBuf, if_pos rfl]
          simp only [id]
          rw [bytesSigned_low_signed hs hfit.1 hfit.2]
        · have : ¬ asNativeRes (Long.ofInt a) size false ≤ size := fun h => hfit (hspec.1 h)
          rw [if_pos (by omega), if_neg hfit]
      | true =>
        have ha0 : 0 ≤ a := by simp at hneg; omega
        simp only [NativeFit, true_and] at hspec
        simp only [↓reduceIte, Bool.not_true]
        by_cases hfit : a < 2 ^ (8 * size)
        · have := hspec.2 (Or.inr ⟨ha0, hfit⟩)
          rw [if_neg (by omega), if_pos hfit, nativeBuf, if_pos rfl]
          simp only [id]
          rw [bytesSigned_low_unsigned ha0 hfit]
        · have : ¬ asNativeRes (Long.ofInt a) size true ≤ size := fun h => by
            rcases hspec.1 h with h1 | h1 <;> omega
          rw [if_pos (by omega), if_neg hfit]

/-- `PyLong_AsInt32`, `PyLong_AsInt64`, `PyLong_AsUInt32`, `PyLong_AsUInt64` for every
argument, uninitialized local and prior `*result`: `__index__`'s failure (TypeError for no
`__index__` or a non-int result, its own exception, a DeprecationWarning raised as an error)
passes through; the signed pair succeed exactly on their C range with the value, the unsigned
pair raise ValueError for a negative value and succeed exactly below `2**32`/`2**64`;
OverflowError names the C type; and `*result` is written only on success. The C API docs. -/
def FixedWidthC : Prop :=
  ∀ (w : Bool) (vv : CArg) (j4 j8 : List Nat) (result : Int), j4.length = 4 → j8.length = 8 →
    (∀ e, indexOf w vv = .error e →
      asInt32C w vv j4 result = (.error e, result) ∧ asInt64C w vv j8 result = (.error e, result) ∧
      asUInt32C w vv j4 result = (.error e, result) ∧ asUInt64C w vv j8 result = (.error e, result)) ∧
    (∀ a, indexOf w vv = .ok a →
      asInt32C w vv j4 result = (if -(2 ^ 31 : Int) ≤ a ∧ a < 2 ^ 31 then (.ok (), a)
        else (.error (.overflowError "Python int too large to convert to C int32_t"), result)) ∧
      asInt64C w vv j8 result = (if -(2 ^ 63 : Int) ≤ a ∧ a < 2 ^ 63 then (.ok (), a)
        else (.error (.overflowError "Python int too large to convert to C int64_t"), result)) ∧
      asUInt32C w vv j4 result = (if a < 0 then (.error (.valueError "Cannot convert negative int"), result)
        else if a < 2 ^ 32 then (.ok (), a)
        else (.error (.overflowError "Python int too large to convert to C uint32_t"), result)) ∧
      asUInt64C w vv j8 result = (if a < 0 then (.error (.valueError "Cannot convert negative int"), result)
        else if a < 2 ^ 64 then (.ok (), a)
        else (.error (.overflowError "Python int too large to convert to C uint64_t"), result)))

theorem fixedWidthC_proven : FixedWidthC := by
  intro w vv j4 j8 result h4 h8
  have s1 := asFixedC_spec w vv 4 false "int32_t" j4 result (by decide) h4
  have s2 := asFixedC_spec w vv 8 false "int64_t" j8 result (by decide) h8
  have s3 := asFixedC_spec w vv 4 true "uint32_t" j4 result (by decide) h4
  have s4 := asFixedC_spec w vv 8 true "uint64_t" j8 result (by decide) h8
  unfold asInt32C asInt64C asUInt32C asUInt64C
  rw [s1, s2, s3, s4]
  refine ⟨fun e he => ?_, fun a ha => ?_⟩
  · simp [he]
  · simp only [ha, Bool.false_eq_true, false_and, ↓reduceIte, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h : -(2 ^ 31 : Int) ≤ a ∧ a < 2 ^ 31
      · rw [if_pos (by simpa using h), if_pos h]
      · rw [if_neg (by simpa using h), if_neg h]; rfl
    · by_cases h : -(2 ^ 63 : Int) ≤ a ∧ a < 2 ^ 63
      · rw [if_pos (by simpa using h), if_pos h]
      · rw [if_neg (by simpa using h), if_neg h]; rfl
    · by_cases h : a < 0
      · simp [h]
      · rw [if_neg h, if_neg h]
        by_cases h2 : a < 2 ^ 32
        · rw [if_pos (by simpa using h2), if_pos h2]
        · rw [if_neg (by simpa using h2), if_neg h2]; rfl
    · by_cases h : a < 0
      · simp [h]
      · rw [if_neg h, if_neg h]
        by_cases h2 : a < 2 ^ 64
        · rw [if_pos (by simpa using h2), if_pos h2]
        · rw [if_neg (by simpa using h2), if_neg h2]; rfl

theorem resolveEndian_false (flags : Int) :
    resolveEndian flags = false ↔ (flags ≠ -1 ∧ flags % 4 = 0) := by
  have hx := cast_toNat_emod flags 32
  have h4 : flags % 2 ^ 32 % 4 = flags % 4 := Int.emod_emod_of_dvd _ (by decide)
  unfold resolveEndian flagBit
  generalize (flags % 2 ^ 32).toNat = x at hx
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hm : flags = -1
  · simp [hm]
  · simp only [hm, false_or, ne_eq, not_false_eq_true, true_and]
    by_cases h1 : x / 2 ^ 1 % 2 = 1
    · simp only [h1, decide_true, ↓reduceIte, Bool.true_eq_false, false_iff]
      omega
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      omega

/-- `PyLong_FromNativeBytes` and `PyLong_FromUnsignedNativeBytes` for every buffer and flag
word: NULL is a bad internal call; the bytes are read in the order `_resolve_endianness`
picks, which is big endian exactly when `flags` is not -1 and has neither endian bit (the
documented BIG_ENDIAN = 0, LITTLE_ENDIAN = 1, NATIVE_ENDIAN = 3, "2 is reserved");
`PyLong_FromNativeBytes` reads two's complement unless `flags` has UNSIGNED_BUFFER (-1 is
signed), `PyLong_FromUnsignedNativeBytes` always unsigned. And the twin property: what
`PyLong_AsNativeBytes` writes for a value that fits is read back as that value, with the
same flags, signed when the value fits signed and the flags do not ask for an unsigned
buffer, unsigned when it fits unsigned. -/
def FromNativeBytesExact2 : Prop :=
  (∀ flags : Int, fromNativeBytesC none flags = .error (badInternalCall 1470) ∧
     fromUnsignedNativeBytesC none flags = .error (badInternalCall 1492)) ∧
  (∀ flags : Int, resolveEndian flags = false ↔ (flags ≠ -1 ∧ flags % 4 = 0)) ∧
  (∀ (bs : List Nat) (flags : Int), AllBytes bs →
    fromNativeBytesC (some bs) flags =
      .ok (bytesSigned (if resolveEndian flags then bs else bs.reverse)
        (decide (flags = -1) || !flagBit flags 2)) ∧
    fromUnsignedNativeBytesC (some bs) flags =
      .ok (bytesSigned (if resolveEndian flags then bs else bs.reverse) false)) ∧
  (∀ (w : Bool) (a : Int) (buffer : List Nat) (n flags : Int), 1 ≤ n → buffer.length = n.toNat →
    ¬ (rejectNegOf flags = true ∧ a < 0) →
    ((-(2 ^ (8 * n.toNat - 1) : Int) ≤ a ∧ a < 2 ^ (8 * n.toNat - 1) →
        (flags = -1 ∨ flagBit flags 2 = false) →
        fromNativeBytesC (some (asNativeBytes w (some (.int a)) buffer n flags).2) flags = .ok a) ∧
      (0 ≤ a ∧ a < 2 ^ (8 * n.toNat) →
        fromUnsignedNativeBytesC (some (asNativeBytes w (some (.int a)) buffer n flags).2) flags = .ok a)))

theorem fromNativeBytesExact2_proven : FromNativeBytesExact2 := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, resolveEndian_false, fun bs flags hall => ?_,
    fun w a buffer n flags hn hlen hr => ?_⟩
  · have h' : AllBytes (if resolveEndian flags then bs else bs.reverse) := by
      split
      · exact hall
      · exact allBytes_reverse hall
    unfold fromNativeBytesC fromUnsignedNativeBytesC
    simp only
    rw [fromByteArray_spec _ _ h', fromByteArray_spec _ _ h']
    exact ⟨rfl, rfl⟩
  · have hv := asNativeBytes_value w (.int a) buffer n flags a (by omega) hlen rfl hr
    rw [hv]
    simp only [show ¬ n.toNat = 0 by omega, ↓reduceIte, nativeBuf]
    have hback : (if resolveEndian flags then
        (if resolveEndian flags then id else List.reverse) (lowBytes (a % 2 ^ (8 * n.toNat)).toNat n.toNat)
        else ((if resolveEndian flags then id else List.reverse)
          (lowBytes (a % 2 ^ (8 * n.toNat)).toNat n.toNat)).reverse) =
        lowBytes (a % 2 ^ (8 * n.toNat)).toNat n.toNat := by
      cases resolveEndian flags <;> simp
    refine ⟨fun hfit hsg => ?_, fun hfit => ?_⟩
    · unfold fromNativeBytesC
      simp only
      rw [hback, fromByteArray_spec _ _ (lowBytes_all _ _)]
      have hs : (decide (flags = -1) || !flagBit flags 2) = true := by
        rcases hsg with h | h <;> simp [h]
      rw [hs, bytesSigned_low_signed (by omega) hfit.1 hfit.2]
    · unfold fromUnsignedNativeBytesC
      simp only
      rw [hback, fromByteArray_spec _ _ (lowBytes_all _ _), bytesSigned_low_unsigned hfit.1 hfit.2]

end PyLean.LongObj
