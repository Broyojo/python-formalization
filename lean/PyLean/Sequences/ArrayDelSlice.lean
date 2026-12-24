import PyLean.Sequences.ArrayText

/-!
`del a[s]` (`array_ass_subscr` with `value == NULL`, `Modules/arraymodule.c:2795-2951`, CPython
3.15.2) against `del l[s]` (`list_ass_subscript_lock_held`, Objects/listobject.c:3766-3909).

The array runs the step-1 `memmove`/`array_resize` (:2881-2900) and, for any other step, the
compaction loop `for (cur = start, i = 0; i < slicelength; cur += step, i++)` (:2912-2921) with
the tail `memmove` (:2922-2927) and `array_resize` (:2928). The list's loop is
`for (cur = start, i = 0; cur < stop; cur += step, i++)`, with `stop` and `start` recomputed for a
negative step. The two loop conditions select the same iterations: `cur_i < stop` holds exactly
for `i < slicelength`.
-/

namespace PyLean.Sequences

open PyLean
open PyLean.RangeSlice (Slice sliceUnpack adjustIndices adjustOne toU wrap two64)

set_option linter.unusedSectionVars false

theorem memmove_length_del {α : Type} (mem m : List α) (dst src cnt : Int)
    (h : memmove mem dst src cnt = .ok m) : m.length = mem.length := by
  unfold memmove at h
  split at h
  · rename_i hb
    simp only [Except.ok.injEq] at h
    subst h
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · simp at h

theorem arrDelLoop_length (size step len : Int) :
    ∀ (fuel : Nat) (mem m : List Int) (cur i : Int),
      arrDelLoop size step len fuel mem cur i = .ok m → m.length = mem.length
  | 0, mem, m, _, _, h => by simp only [arrDelLoop, Except.ok.injEq] at h; rw [h]
  | fuel + 1, mem, m, cur, i, h => by
    simp only [arrDelLoop] at h
    split at h
    · split at h
      · rename_i m1 hm
        rw [arrDelLoop_length size step len fuel m1 m _ _ h, memmove_length_del _ _ _ _ _ hm]
      · simp at h
    · simp only [Except.ok.injEq] at h; rw [h]

theorem arrDelLoop_zero (size step : Int) :
    ∀ (fuel : Nat) (mem : List Int) (cur : Int), arrDelLoop size step 0 fuel mem cur 0 = .ok mem
  | 0, _, _ => rfl
  | _ + 1, _, _ => by simp only [arrDelLoop]; rw [iteF (by omega)]

/-- The two loop conditions agree along the cursor `start + i*step`, so the loops run the same
iterations, each the same `memmove`. -/
theorem loops_agree (size step len stop start : Int)
    (hcond : ∀ j : Int, 0 ≤ j → (j < len ↔ start + j * step < stop)) :
    ∀ (k : Nat) (mem : List Int) (i : Int), 0 ≤ i → len ≤ i + k →
      arrDelLoop size step len (k + 1) mem (start + i * step) i =
        delLoop size step stop (k + 1) mem (start + i * step) i
  | 0, mem, i, hi, hk => by
    have h1 : ¬ i < len := by omega
    have h2 : ¬ start + i * step < stop := fun h => h1 ((hcond i hi).mpr h)
    simp only [arrDelLoop, delLoop, iteF h1, iteF h2]
  | k + 1, mem, i, hi, hk => by
    by_cases h1 : i < len
    · have h2 : start + i * step < stop := (hcond i hi).mp h1
      simp only [arrDelLoop, delLoop]
      rw [iteT h1, iteT h2]
      split
      · rename_i m hm
        rw [hm]
        try simp only
        have e : start + i * step + step = start + (i + 1) * step := by
          rw [Int.add_mul, Int.one_mul, Int.add_assoc]
        rw [e]
        exact loops_agree size step len stop start hcond k m (i + 1) (by omega) (by omega)
      · rename_i e he
        rw [he]
    · have h2 : ¬ start + i * step < stop := fun h => h1 ((hcond i hi).mpr h)
      simp only [arrDelLoop, delLoop, iteF h1, iteF h2]

theorem sliceUnpack_step (s : Slice) (st sp c : Int) (h : sliceUnpack s = .ok (st, sp, c)) :
    c ≠ 0 ∧ -ssizeMax ≤ c ∧ c ≤ ssizeMax := by
  obtain ⟨a, b, k⟩ := s
  cases k with
  | none =>
    simp only [sliceUnpack, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, h⟩ := h
    subst h
    unfold ssizeMax; omega
  | some v =>
    simp only [sliceUnpack, bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i h0
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, h⟩ := h
      subst h
      unfold RangeSlice.clampSsize ssizeMin ssizeMax at *
      split <;> (try split) <;> (try split) <;> omega

theorem adjustOne_pos (x n c : Int) (hn : 0 ≤ n) (hc : 0 < c) :
    0 ≤ adjustOne x n c ∧ adjustOne x n c ≤ n := by
  unfold adjustOne
  dsimp only
  split <;> (try split) <;> (try split) <;> omega

theorem adjustOne_neg (x n c : Int) (hn : 0 ≤ n) (hc : c < 0) :
    -1 ≤ adjustOne x n c ∧ adjustOne x n c ≤ n - 1 := by
  unfold adjustOne
  dsimp only
  split <;> (try split) <;> (try split) <;> omega

theorem tdiv_ediv (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : Int.tdiv a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

/-- `j < q + 1 ↔ j * c ≤ m` for `q = m / c`, `c > 0`, `m >= 0`. -/
theorem lt_len_iff (m c j : Int) (hc : 0 < c) : j < m / c + 1 ↔ j * c ≤ m := by
  rw [show (j < m / c + 1) ↔ (j ≤ m / c) by omega]
  exact Int.le_ediv_iff_mul_le hc

theorem wrap_id (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ RangeSlice.longMax) : wrap x = x := by
  unfold wrap
  have : x % two64 = x := Int.emod_eq_of_lt h0 (by unfold two64; unfold RangeSlice.longMax at h1; omega)
  rw [this, iteF (by omega)]

theorem toU_id (x : Int) (h0 : 0 ≤ x) (h1 : x < two64) : toU x = x := by
  unfold toU
  exact Int.emod_eq_of_lt h0 h1

theorem memmove_self {α : Type} (mem : List α) (c : Int) (h0 : 0 ≤ c) (h1 : c < mem.length) :
    memmove mem (c - 0) c (mem.length - c) = .ok mem := by
  rw [Int.sub_zero, memmove_ok _ _ _ _ h0 h0 (by omega) (by omega) (by omega)]
  congr 1
  rw [show (c + ((mem.length : Int) - c)).toNat = mem.length by omega, List.drop_length, List.append_nil,
    List.take_of_length_le (l := List.drop c.toNat mem) (by simp; omega), List.take_append_drop]

/-- `array_resize` to the length the list keeps: the first `n` items, for `n` at most the length. -/
theorem resize_take (a : Arr) (mem : List Int) (n : Int) (hx : a.exports = 0) (h0 : 0 ≤ n)
    (hn : n ≤ mem.length) (hf : a.Fits n) :
    (arrResize { a with items := mem } n).map (·.items) = .ok (mem.take n.toNat) := by
  obtain ⟨a', hr, hi, _⟩ := arrResize_ok { a with items := mem } n hx h0 hf
  rw [hr]
  simp only [Except.map, hi, resized_le mem n h0 hn]

/-- The deletion core of `array_ass_subscr` (:2869-2929, with `needed == 0`) for a step other
than 1, against the list's (`slicelength <= 0` keeps the list; else `delExtended`). -/
theorem core_ext (a : Arr) (st sp c : Int) (hx : a.exports = 0) (hf : a.Fits a.items.length)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hclo : -ssizeMax ≤ c) (hchi : c ≤ ssizeMax) :
    let r := adjustIndices a.items.length st sp c
    (arrAssCore a r.1 r.2.1 c r.2.2 none).map (·.items) =
      (if r.2.2 ≤ 0 then pure a.items
       else delExtended a.items r.1
         (if (c < 0 ∧ r.1 < r.2.1) ∨ (c > 0 ∧ r.1 > r.2.1) then r.1 else r.2.1) c r.2.2) := by
  intro r
  have hn : 0 ≤ (a.items.length : Int) := by omega
  have hmax : (a.items.length : Int) ≤ ssizeMax := by
    unfold Arr.Fits at hf
    have : ssizeMax / a.tc.itemsize ≤ ssizeMax := Int.ediv_le_self _ (by unfold ssizeMax; omega)
    omega
  have hL0 : 0 ≤ r.2.2 := adjust_len_nonneg _ _ _ _
  generalize hA : r.1 = A
  generalize hB : r.2.1 = B
  generalize hL : r.2.2 = L
  have hA' : A = adjustOne st a.items.length c := by rw [← hA]; rfl
  have hB' : B = adjustOne sp a.items.length c := by rw [← hB]; rfl
  have hLdef : L = (if c < 0 then (if B < A then Int.tdiv (A - B - 1) (-c) + 1 else 0)
      else (if A < B then Int.tdiv (B - A - 1) c + 1 else 0)) := by
    rw [← hL, hA', hB']; rfl
  rw [hL] at hL0
  unfold arrAssCore
  simp only [Option.getD_none, bind, Except.bind, pure, Except.pure, throwE]
  rw [iteF (show ¬ ((True ∨ L ≠ 0) ∧ a.exports > 0) by simp [hx]), iteF hc1, iteT trivial]
  generalize hn' : (a.items.length : Int) = n at hn hmax
  by_cases hLz : L ≤ 0
  · -- nothing deleted: the loop does not run, the tail `memmove` moves the tail onto itself
    have hL00 : L = 0 := by omega
    subst hL00
    rw [iteT hLz]
    generalize hs : (if c < 0 then (wrap (A + 1 + c * (0 - 1) - 1), -c) else (A, c)) = p
    obtain ⟨s1, c1⟩ := p
    simp only [arrDelLoop_zero, Int.zero_mul, Int.add_zero]
    have hu0 : 0 ≤ toU s1 := by unfold toU two64; omega
    by_cases hlt : toU s1 < n
    · rw [iteT hlt, ← hn']
      rw [memmove_self a.items (toU s1) hu0 (by omega)]
      try simp only
      rw [show (a.items.length : Int) - 0 = a.items.length by omega]
      rw [resize_take a a.items _ hx (by omega) (by omega) hf]
      simp
    · rw [iteF hlt]
      try simp only
      rw [show n - 0 = (a.items.length : Int) by omega]
      rw [resize_take a a.items _ hx (by omega) (by omega) hf]
      simp
  · rw [iteF hLz]
    unfold delExtended
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hn']
    by_cases hneg : c < 0
    · -- negative step: the loop runs from the lowest deleted index upwards
      have hb := adjustOne_neg st a.items.length c (by omega) hneg
      have hb2 := adjustOne_neg sp a.items.length c (by omega) hneg
      rw [← hA'] at hb
      rw [← hB'] at hb2
      rw [iteT hneg] at hLdef
      have hBA : B < A := by
        by_cases h : B < A
        · exact h
        · rw [iteF h] at hLdef; omega
      rw [iteT hBA] at hLdef
      have hs : 0 < -c := by omega
      rw [tdiv_ediv _ _ (by omega) hs] at hLdef
      have hq := Int.mul_ediv_self_le (x := A - B - 1) (k := -c) (by omega)
      have hq2 := Int.lt_mul_ediv_self_add (x := A - B - 1) (k := -c) hs
      generalize hQ : (A - B - 1) / (-c) = Q at hLdef hq hq2
      have hQ0 : 0 ≤ Q := by rw [← hQ]; exact Int.ediv_nonneg (by omega) (by omega)
      have hQle : Q ≤ (-c) * Q := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ -c by omega) hQ0
        rw [Int.one_mul] at this; exact this
      have hcq : c * (L - 1) = -((-c) * Q) := by
        rw [hLdef, show Q + 1 - 1 = Q by omega, Int.neg_mul, Int.neg_neg]
      have hstart : A + 1 + c * (L - 1) - 1 = A - (-c) * Q := by rw [hcq]; omega
      have hw : wrap (A + 1 + c * (L - 1) - 1) = A + 1 + c * (L - 1) - 1 := by
        rw [hstart]
        apply wrap_id
        · omega
        · unfold RangeSlice.longMax; unfold ssizeMax at hmax
          have : 0 ≤ (-c) * Q := Int.mul_nonneg (by omega) hQ0
          omega
      simp only [hneg, ↓reduceIte]
      rw [hw]
      have hcond : ∀ j : Int, 0 ≤ j →
          (j < L ↔ A + 1 + c * (L - 1) - 1 + j * (-c) < A + 1) := by
        intro j hj
        rw [hstart]
        have e : A - (-c) * Q + j * (-c) = A + (-c) * (j - Q) := by
          rw [Int.mul_sub, Int.mul_comm j (-c)]; omega
        rw [e]
        constructor
        · intro h
          have : (-c) * (j - Q) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
        · intro h
          by_cases hj' : j - Q ≤ 0
          · omega
          · have : (-c) * 1 ≤ (-c) * (j - Q) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
      have hl := loops_agree n (-c) L (A + 1) (A + 1 + c * (L - 1) - 1) hcond L.toNat a.items 0
        (by omega) (by omega)
      simp only [Int.zero_mul, Int.add_zero] at hl
      rw [hl]
      cases hdl : delLoop n (-c) (A + 1) (L.toNat + 1) a.items (A + 1 + c * (L - 1) - 1) 0 with
      | error e => rfl
      | ok mem =>
        try simp only
        have hml : mem.length = a.items.length := by
          rw [← hl] at hdl
          exact arrDelLoop_length _ _ _ _ _ _ _ _ hdl
        have hend : A + 1 + c * (L - 1) - 1 + L * (-c) = A + (-c) := by
          rw [hstart, hLdef, Int.add_mul, Int.one_mul, Int.mul_comm Q (-c)]; omega
        rw [hend, toU_id _ (by omega) (by unfold two64; unfold ssizeMax at hmax hclo; omega)]
        by_cases hlt : A + -c < n
        · rw [iteT hlt, iteT hlt]
          cases hmm : memmove mem (A + -c - L) (A + -c) (n - (A + -c)) with
          | error e => rfl
          | ok m2 =>
            try simp only
            have h2 := memmove_length_del _ _ _ _ _ hmm
            have hm2 : (m2.length : Int) = n := by rw [h2, hml, hn']
            exact resize_take a m2 (n - L) hx (by omega) (by omega) (by unfold Arr.Fits at *; omega)
        · rw [iteF hlt, iteF hlt]
          try simp only
          have hm2 : (mem.length : Int) = n := by rw [hml, hn']
          exact resize_take a mem (n - L) hx (by omega) (by omega) (by unfold Arr.Fits at *; omega)
    · -- positive step
      have hpos : 0 < c := by omega
      have hb := adjustOne_pos st a.items.length c (by omega) hpos
      have hb2 := adjustOne_pos sp a.items.length c (by omega) hpos
      rw [← hA'] at hb
      rw [← hB'] at hb2
      rw [iteF hneg] at hLdef
      have hAB : A < B := by
        by_cases h : A < B
        · exact h
        · rw [iteF h] at hLdef; omega
      rw [iteT hAB] at hLdef
      rw [tdiv_ediv _ _ (by omega) hpos] at hLdef
      have hq := Int.mul_ediv_self_le (x := B - A - 1) (k := c) (by omega)
      have hq2 := Int.lt_mul_ediv_self_add (x := B - A - 1) (k := c) hpos
      generalize hQ : (B - A - 1) / c = Q at hLdef hq hq2
      have hQ0 : 0 ≤ Q := by rw [← hQ]; exact Int.ediv_nonneg (by omega) (by omega)
      have hQle : Q ≤ c * Q := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ c by omega) hQ0
        rw [Int.one_mul] at this; exact this
      simp only [hneg, ↓reduceIte]
      have hstop : (if (False ∧ A < B) ∨ (c > 0 ∧ A > B) then A else B) = B := by
        rw [iteF (by simp only [false_and, false_or]; omega)]
      rw [hstop]
      have hcond : ∀ j : Int, 0 ≤ j → (j < L ↔ A + j * c < B) := by
        intro j hj
        rw [hLdef]
        have := lt_len_iff (B - A - 1) c j hpos
        rw [hQ] at this
        rw [this]
        omega
      have hl := loops_agree n c L B A hcond L.toNat a.items 0 (by omega) (by omega)
      simp only [Int.zero_mul, Int.add_zero] at hl
      rw [hl]
      cases hdl : delLoop n c B (L.toNat + 1) a.items A 0 with
      | error e => rfl
      | ok mem =>
        try simp only
        have hml : mem.length = a.items.length := by
          rw [← hl] at hdl
          exact arrDelLoop_length _ _ _ _ _ _ _ _ hdl
        have hend : L * c = c * Q + c := by
          rw [hLdef, Int.add_mul, Int.one_mul, Int.mul_comm Q c]
        rw [toU_id _ (by have : 0 ≤ c * Q := Int.mul_nonneg (by omega) hQ0; omega)
          (by unfold two64; unfold ssizeMax at hmax hchi; omega)]
        by_cases hlt : A + L * c < n
        · rw [iteT hlt, iteT hlt]
          cases hmm : memmove mem (A + L * c - L) (A + L * c) (n - (A + L * c)) with
          | error e => rfl
          | ok m2 =>
            try simp only
            have h2 := memmove_length_del _ _ _ _ _ hmm
            have hm2 : (m2.length : Int) = n := by rw [h2, hml, hn']
            exact resize_take a m2 (n - L) hx (by omega) (by omega) (by unfold Arr.Fits at *; omega)
        · rw [iteF hlt, iteF hlt]
          try simp only
          have hm2 : (mem.length : Int) = n := by rw [hml, hn']
          exact resize_take a mem (n - L) hx (by omega) (by omega) (by unfold Arr.Fits at *; omega)

/-- `del a[s]` agrees with `del l[s]` on the items, for every array without exported buffers
(type invariant: `len(a) * itemsize <= sys.maxsize`) and every slice with int/None parts, steps
and bounds far outside `Py_ssize_t` included: the same items, or the same exception. -/
theorem arrayDelSliceAgree_proven : ArrayDelSliceAgree := by
  intro a s hx hf
  have hn : 0 ≤ (a.items.length : Int) := by omega
  have hmax : (a.items.length : Int) ≤ ssizeMax := by
    unfold Arr.Fits at hf
    have : ssizeMax / a.tc.itemsize ≤ ssizeMax := Int.ediv_le_self _ (by unfold ssizeMax; omega)
    omega
  unfold arrAssSlice listAssSubscript adjustSlice
  cases hsu : sliceUnpack s with
  | error e => rfl
  | ok v =>
    obtain ⟨st, sp, c⟩ := v
    obtain ⟨hc0, hclo, hchi⟩ := sliceUnpack_step s st sp c hsu
    simp only [bind, Except.bind, pure, Except.pure]
    by_cases hc1 : c = 1
    · subst hc1
      rw [iteT rfl]
      have hb := adjustOne_pos st a.items.length 1 hn (by decide)
      have hb2 := adjustOne_pos sp a.items.length 1 hn (by decide)
      have hLdef : (adjustIndices a.items.length st sp 1).2.2 =
          max (adjustOne st a.items.length 1) (adjustOne sp a.items.length 1) - adjustOne st a.items.length 1 := by
        unfold adjustIndices
        try simp only
        rw [iteF (by decide)]
        split
        · rw [show Int.tdiv _ 1 = _ from Int.tdiv_one _]; omega
        · omega
      generalize hA : adjustOne st a.items.length 1 = A at hb hLdef
      generalize hB : adjustOne sp a.items.length 1 = B at hb2 hLdef
      have hr : adjustIndices a.items.length st sp 1 = (A, B, max A B - A) := by
        rw [← hLdef, ← hA, ← hB]; rfl
      rw [hr]
      try simp only
      rw [arrAssCore_none]
      obtain ⟨a', hr', hi, _⟩ := arrAssCore_step1 a A B (max A B - A) [] hx (by omega) (by omega)
        rfl (by simp only [List.length_nil]; unfold Arr.Fits at *; omega)
      rw [hr']
      simp only [Except.map, hi, List.append_nil]
      have hMf : A ≤ max A B ∧ B ≤ max A B ∧ (max A B = A ∨ max A B = B) := by omega
      generalize max A B = M at hMf ⊢
      unfold listAssSlice
      dsimp only
      rw [List.append_nil]
      congr 2
      · congr 1
        split <;> (try split) <;> omega
      · congr 1
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    · rw [iteF hc1]
      have hk := core_ext a st sp c hx hf hc0 hc1 hclo hchi
      simp only at hk
      rw [hk]
      split <;> rfl

end PyLean.Sequences
