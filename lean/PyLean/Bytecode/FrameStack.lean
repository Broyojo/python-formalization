import PyLean.Bytecode.FrameProps

/-!
The helpers of `mark_stacks` (`Objects/frameobject.c`, 3.15.2) on every stack an `int64_t` can
hold. A specification is a predicate on candidate functions, the registered statement is the
predicate at the mirror, and it fixes the function on its domain (`..._unique`), which is how the
wrong functions at the end are refuted. A stack is a number in base 8, its top the lowest digit.
-/

namespace PyLean.Bytecode.FrameObj

/-- The values of an `int64_t`. -/
def I64 (s : Int) : Prop := -(2 : Int) ^ 63 ≤ s ∧ s < (2 : Int) ^ 63

/-! ## `compatible_kind` -/

/-- `compatible_kind(from, to)` for every pair: nothing fits kind 0 (no entry), everything but
`Null` fits `Object`, everything fits `Null`, and any other kind only itself. -/
def CompatibleKindSpec (F : Nat → Nat → Bool) : Prop :=
  ∀ k, F k 0 = false ∧ (F k Object = true ↔ k ≠ Null) ∧ F k Null = true ∧
    ∀ to, to ≠ 0 → to ≠ Object → to ≠ Null → (F k to = true ↔ k = to)

def CompatibleKind : Prop := CompatibleKindSpec compatibleKind

theorem compatibleKind_proven : CompatibleKind := by
  intro k
  refine ⟨by simp [compatibleKind], by simp [compatibleKind, Object, Null], by simp [compatibleKind, Object, Null], ?_⟩
  intro to h0 h1 h2
  simp [compatibleKind, h0, h1, h2]

theorem compatibleKind_unique {F : Nat → Nat → Bool} (h : CompatibleKindSpec F) (k to : Nat) :
    F k to = compatibleKind k to := by
  have a := h k
  have b := compatibleKind_proven k
  by_cases h0 : to = 0
  · subst h0; rw [a.1, b.1]
  by_cases h1 : to = Object
  · subst h1; exact Bool.eq_iff_iff.mpr (a.2.1.trans b.2.1.symm)
  by_cases h2 : to = Null
  · subst h2; rw [a.2.2.1, b.2.2.1]
  exact Bool.eq_iff_iff.mpr ((a.2.2.2 to h0 h1 h2).trans (b.2.2.2 to h0 h1 h2).symm)

/-! ## `push_value`, `pop_value` -/

/-- `push_value(stack, kind)` for every `int64_t` and three-bit kind: the kind becomes the lowest
digit when the stack has at most 20 entries, and the result is `OVERFLOWED` for every deeper
stack and every negative value (`OVERFLOWED` and `UNINITIALIZED` included). -/
def PushValueSpec (F : Int → Nat → Int) : Prop :=
  ∀ (s : Int) (k : Nat), I64 s → k < 8 →
    (0 ≤ s → s < 2 ^ 60 → F s k = 8 * s + k) ∧ (2 ^ 60 ≤ s ∨ s < 0 → F s k = OVERFLOWED)

def PushValueAll : Prop := PushValueSpec pushValue

theorem pushValueAll_proven : PushValueAll := by
  intro s k ⟨h1, h2⟩ hk
  refine ⟨fun h3 h4 => ?_, fun h => ?_⟩
  · unfold pushValue asU64 WILL_OVERFLOW
    rw [ite_eq_right (by omega)]; omega
  · unfold pushValue asU64 WILL_OVERFLOW
    rw [ite_eq_left (by omega)]

theorem pushValue_unique {F : Int → Nat → Int} (h : PushValueSpec F) (s : Int) (k : Nat) (hs : I64 s)
    (hk : k < 8) : F s k = pushValue s k := by
  have a := h s k hs hk
  have b := pushValueAll_proven s k hs hk
  by_cases hh : 0 ≤ s ∧ s < 2 ^ 60
  · rw [a.1 hh.1 hh.2, b.1 hh.1 hh.2]
  · rw [a.2 (by omega), b.2 (by omega)]

theorem popValue_eq (s : Int) : popValue s = s / 8 := by
  unfold popValue; rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]

theorem topOfStack_eq (s : Int) : topOfStack s = (s % 8).toNat := by
  unfold topOfStack; rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]

/-- `pop_value(stack)` for every value: exactly the lowest digit goes (an arithmetic shift). So it
undoes every push that did not overflow, `top_of_stack` is the digit that goes, the empty stack
stays empty and `OVERFLOWED` stays `OVERFLOWED`. -/
def PopValueSpec (F : Int → Int) : Prop :=
  (∀ s, s = 8 * F s + topOfStack s) ∧
  (∀ (s : Int) (k : Nat), 0 ≤ s → s < 2 ^ 60 → k < 8 → F (pushValue s k) = s ∧ topOfStack (pushValue s k) = k) ∧
  F EMPTY_STACK = EMPTY_STACK ∧ F OVERFLOWED = OVERFLOWED

def PopValueAll : Prop := PopValueSpec popValue

theorem popValueAll_proven : PopValueAll := by
  refine ⟨fun s => ?_, fun s k h0 h1 hk => ?_, by decide, by decide⟩
  · rw [popValue_eq, topOfStack_eq]; omega
  · rw [(pushValueAll_proven s k ⟨by omega, by omega⟩ hk).1 h0 h1, popValue_eq, topOfStack_eq]; omega

theorem popValue_unique {F : Int → Int} (h : PopValueSpec F) (s : Int) : F s = popValue s := by
  have a := h.1 s
  have b := popValueAll_proven.1 s
  omega

/-! ## `stack_swap` -/

/-- `stack_swap(stack, n)` for every `int64_t` and `1 ≤ n ≤ 11` (from 12 on the shift of the `int`
`MASK` is undefined in C). The result has only the low 32 bits of the swapped stack, zero
extended: at depths 1 to 10 the entries are those of the swap, of the entry at depth 11 only the
two low bits are left, and nothing is below. For `OVERFLOWED` that is `2^32 - 1`. -/
def StackSwapSpec (F : Int → Nat → Int) : Prop :=
  ∀ (s : Int) (n : Nat), I64 s → 1 ≤ n → n ≤ 11 →
    (0 ≤ F s n ∧ F s n < 2 ^ 32) ∧
    (∀ m, 1 ≤ m → m ≤ 10 →
      peek (F s n) m = if m = 1 then peek s n else if m = n then peek s 1 else peek s m) ∧
    peek (F s n) 11 = (if n = 11 then peek s 1 else peek s 11) % 4

def StackSwapAll : Prop := StackSwapSpec stackSwap

theorem stackSwap_eq (s : Int) (n : Nat) :
    stackSwap s n = (s + (s % 8 - s / (2 : Int) ^ (3 * (n - 1)) % 8) * ((2 : Int) ^ (3 * (n - 1)) - 1)) % 2 ^ 32 := by
  have key : stackSwap s n = Int.fmod (stackSwap64 s n) ((2 : Int) ^ 32) := rfl
  rw [key, Int.fmod_eq_emod_of_nonneg _ (by decide), stackSwap64_eq]

/-- The narrowing to 32 bits does not reach the first ten entries. -/
theorem peek_mod (x : Int) (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 10) : peek (x % 2 ^ 32) m = peek x m := by
  have hM : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  simp only [peek_eq]
  refine congrArg Int.toNat ?_
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow, Int.pow_zero, Int.ediv_one] <;> omega

/-- Of entry eleven it leaves two bits. -/
theorem peek_mod11 (x : Int) : peek (x % 2 ^ 32) 11 = peek x 11 % 4 := by
  simp only [peek_eq, Nat.reduceSub, Nat.reduceMul, Int.reducePow]
  omega

/-- The 64-bit swap on the first eleven entries. -/
theorem peek_swap64 (s : Int) (n m : Nat) (hn : 1 ≤ n) (hn' : n ≤ 11) (hm : 1 ≤ m) (hm' : m ≤ 11) :
    peek (stackSwap64 s n) m = if m = 1 then peek s n else if m = n then peek s 1 else peek s m := by
  rw [stackSwap64_eq]
  simp only [peek_eq]
  -- with `w = 8^(n-1)` and `v = 8^(m-1)`
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, Int.pow_zero, Int.ediv_one, Int.pow_mul,
    show (2 : Int) ^ 3 = 8 from rfl, Nat.add_eq_right, Nat.add_right_cancel_iff]
  have hw : ∀ k : Nat, (0 : Int) < 8 ^ k := fun k => Int.pow_pos (by decide)
  by_cases ha : a = 0
  · subst ha
    simp only [Int.pow_zero, Int.sub_self, Int.mul_zero, Int.add_zero, Int.ediv_one]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb]
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  generalize hd : s / 8 ^ (c + 1) % 8 = d
  generalize ht : s % 8 = t
  by_cases hb : b = 0
  · -- the top
    subst hb
    simp only [Int.pow_zero, Int.ediv_one, ite_true]
    have e : s + (t - d) * (8 ^ (c + 1) - 1) = s - (t - d) + 8 * ((t - d) * 8 ^ c) := by
      rw [Int.pow_succ, Int.mul_sub, ← Int.mul_assoc]; omega
    rw [e, Int.add_mul_emod_self_left]
    congr 1; omega
  rw [ite_eq_right hb]
  obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
  -- below the top the lowest digit does not matter: divide by 8 first
  have h8 : (s + (t - d) * (8 ^ (c + 1) - 1)) / 8 = s / 8 + (t - d) * 8 ^ c := by
    have e : s + (t - d) * (8 ^ (c + 1) - 1) = s - (t - d) + 8 * ((t - d) * 8 ^ c) := by
      rw [Int.pow_succ, Int.mul_sub, ← Int.mul_assoc]; omega
    rw [e, Int.add_mul_ediv_left _ _ (by decide)]
    congr 1; omega
  have hdiv : ∀ x : Int, x / 8 ^ (e + 1) = x / 8 / 8 ^ e := fun x => by
    rw [Nat.add_comm e 1, Int.pow_add, ← Int.ediv_ediv_of_nonneg (by decide)]; rfl
  have hd' : s / 8 / 8 ^ c % 8 = d := by
    rw [← hd, Nat.add_comm c 1, Int.pow_add, ← Int.ediv_ediv_of_nonneg (by decide)]; rfl
  rw [hdiv, hdiv, h8]
  generalize s / 8 = r at hd'
  refine congrArg Int.toNat ?_ |>.trans (apply_ite Int.toNat _ _ _)
  rcases Nat.lt_trichotomy e c with h | h | h
  · -- above the entry that changes
    obtain ⟨k, rfl⟩ : ∃ k, c = e + (k + 1) := ⟨c - e - 1, by omega⟩
    rw [ite_eq_right (by omega)]
    have e1 : (t - d) * 8 ^ (e + (k + 1)) = 8 ^ e * (8 * ((t - d) * 8 ^ k)) := by
      rw [Int.pow_add, Int.pow_succ]; ac_rfl
    rw [e1, Int.add_mul_ediv_left _ _ (Int.ne_of_gt (hw e)), Int.add_mul_emod_self_left]
  · subst h
    rw [ite_eq_left rfl, Int.add_mul_ediv_right _ _ (Int.ne_of_gt (hw e))]
    omega
  · -- below it: `r + (t - d) * 8^c` has the same quotient by `8^(c+1)`
    obtain ⟨k, rfl⟩ : ∃ k, e = c + 1 + k := ⟨e - c - 1, by omega⟩
    rw [ite_eq_right (by omega)]
    have hq : ∀ x : Int, x / 8 ^ (c + 1 + k) = x / 8 ^ c / 8 / 8 ^ k := fun x => by
      rw [Int.pow_add, Int.pow_succ, ← Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.mul_pos (hw c) (by decide))),
        ← Int.ediv_ediv_of_nonneg (Int.le_of_lt (hw c))]
    rw [hq, hq, Int.add_mul_ediv_right _ _ (Int.ne_of_gt (hw c))]
    congr 2; omega

theorem stackSwapAll_proven : StackSwapAll := by
  intro s n _ hn hn'
  have key : stackSwap s n = stackSwap64 s n % 2 ^ 32 := by
    rw [← Int.fmod_eq_emod_of_nonneg _ (by decide)]; rfl
  rw [key]
  refine ⟨⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩, fun m h1 h2 => ?_, ?_⟩
  · rw [peek_mod _ _ h1 h2, peek_swap64 s n m hn hn' h1 (by omega)]
  · rw [peek_mod11, peek_swap64 s n 11 hn hn' (by decide) (by decide), ite_eq_right (by decide)]
    by_cases h : n = 11
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun e => h e.symm), ite_eq_right h]

/-- A number below 2^32 is given by its first eleven entries. -/
theorem peek_ext {x y : Int} (hx : 0 ≤ x ∧ x < 2 ^ 32) (hy : 0 ≤ y ∧ y < 2 ^ 32)
    (h : ∀ m, 1 ≤ m → m ≤ 11 → peek x m = peek y m) : x = y := by
  -- from the bottom entry up: the parts above each entry agree
  have e : ∀ m, 1 ≤ m → m ≤ 11 → x / (2 : Int) ^ (3 * (m - 1)) % 8 = y / (2 : Int) ^ (3 * (m - 1)) % 8 := by
    intro m h1 h2
    have := h m h1 h2
    rw [peek_eq, peek_eq] at this
    omega
  have k11 := e 11 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k11
  have q10 : x / 1073741824 = y / 1073741824 := by omega
  clear k11
  have k10 := e 10 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k10
  have q9 : x / 134217728 = y / 134217728 := by clear e hx hy h; omega
  clear k10 q10
  have k9 := e 9 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k9
  have q8 : x / 16777216 = y / 16777216 := by clear e hx hy h; omega
  clear k9 q9
  have k8 := e 8 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k8
  have q7 : x / 2097152 = y / 2097152 := by clear e hx hy h; omega
  clear k8 q8
  have k7 := e 7 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k7
  have q6 : x / 262144 = y / 262144 := by clear e hx hy h; omega
  clear k7 q7
  have k6 := e 6 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k6
  have q5 : x / 32768 = y / 32768 := by clear e hx hy h; omega
  clear k6 q6
  have k5 := e 5 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k5
  have q4 : x / 4096 = y / 4096 := by clear e hx hy h; omega
  clear k5 q5
  have k4 := e 4 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k4
  have q3 : x / 512 = y / 512 := by clear e hx hy h; omega
  clear k4 q4
  have k3 := e 3 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k3
  have q2 : x / 64 = y / 64 := by clear e hx hy h; omega
  clear k3 q3
  have k2 := e 2 (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceMul, Int.reducePow] at k2
  have q1 : x / 8 = y / 8 := by clear e hx hy h; omega
  clear k2 q2
  have k1 := e 1 (by decide) (by decide)
  simp only [Nat.sub_self, Nat.mul_zero, Int.pow_zero, Int.ediv_one] at k1
  clear e hx hy h; omega

theorem stackSwap_unique {F : Int → Nat → Int} (h : StackSwapSpec F) (s : Int) (n : Nat) (hs : I64 s)
    (h1 : 1 ≤ n) (h2 : n ≤ 11) : F s n = stackSwap s n := by
  have a := h s n hs h1 h2
  have b := stackSwapAll_proven s n hs h1 h2
  refine peek_ext a.1 b.1 fun m hm hm' => ?_
  by_cases h11 : m = 11
  · subst h11; rw [a.2.2, b.2.2]
  · rw [a.2.1 m hm (by omega), b.2.1 m hm (by omega)]

/-! ## `pop_to_level` -/

/-- A stack from its kinds, the top first. -/
def ofKinds : List Nat → Int
  | [] => EMPTY_STACK
  | k :: ks => 8 * ofKinds ks + k

/-- `pop_to_level(stack, level)` for every `int64_t` and `level ≤ 21` (the shift of `max_item`
overflows beyond). Level 0 is the empty stack, whatever `stack` is; a negative stack is returned
as it is; else entries are popped until the number is at most `7 * 8^(level-1)`, and no further.
For a stack of real entries (kinds 1 to 6) this leaves its `level` bottom entries, all of them
when there are no more. -/
def PopToLevelSpec (F : Int → Nat → Int) : Prop :=
  ∀ (s : Int) (level : Nat), I64 s → level ≤ 21 →
    (level = 0 → F s level = EMPTY_STACK) ∧
    (1 ≤ level → s < 0 → F s level = s) ∧
    (1 ≤ level → 0 ≤ s → ∃ k : Nat, F s level = s / 8 ^ k ∧ s / 8 ^ k ≤ 7 * 8 ^ (level - 1) ∧
      ∀ j < k, 7 * 8 ^ (level - 1) < s / (8 : Int) ^ j) ∧
    (∀ ks : List Nat, s = ofKinds ks → (∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) →
      F s level = ofKinds (ks.drop (ks.length - level)))

def PopToLevelAll : Prop := PopToLevelSpec popToLevel

theorem pow8_le {a b : Nat} (h : a ≤ b) : (8 : Int) ^ a ≤ 8 ^ b := by
  have := Nat.pow_le_pow_right (show 8 > 0 by decide) h
  exact_mod_cast this

theorem ofKinds_bounds (ks : List Nat) (h : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) :
    0 ≤ ofKinds ks ∧ 7 * ofKinds ks ≤ 6 * (8 ^ ks.length - 1) ∧ 8 ^ ks.length ≤ 7 * ofKinds ks + 1 := by
  induction ks with
  | nil => simp [ofKinds, EMPTY_STACK]
  | cons k ks ih =>
    have := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have := h k (List.mem_cons_self ..)
    simp only [ofKinds, List.length_cons, Int.pow_succ]
    omega

theorem pow3 (k : Nat) : (2 : Int) ^ (3 * k) = 8 ^ k := by rw [Int.pow_mul]; rfl

theorem popValue_pow (s : Int) (k : Nat) : popValue (s / 8 ^ k) = s / 8 ^ (k + 1) := by
  rw [popValue_eq, Int.pow_succ, Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide))]

/-- What the loop of `pop_to_level` does from `s`, with a bound `M ≥ 0` and enough fuel. -/
theorem popGo (M : Int) (hM : 0 ≤ M) (s : Int) : ∀ (fuel j : Nat), 0 ≤ s → s < 8 ^ (fuel + j) →
    (∀ i < j, M < s / (8 : Int) ^ i) →
    ∃ k : Nat, popToLevel.go M fuel (s / 8 ^ j) = s / 8 ^ k ∧ s / 8 ^ k ≤ M ∧ ∀ i < k, M < s / (8 : Int) ^ i := by
  intro fuel
  induction fuel with
  | zero =>
    intro j h0 h1 h2
    refine ⟨j, by simp [popToLevel.go], ?_, h2⟩
    rw [Nat.zero_add] at h1
    rw [Int.ediv_eq_zero_of_lt h0 h1]; exact hM
  | succ n ih =>
    intro j h0 h1 h2
    unfold popToLevel.go
    by_cases h : s / 8 ^ j > M
    · rw [ite_eq_left h, popValue_pow]
      refine ih (j + 1) h0 (by rw [show n + (j + 1) = n + 1 + j by omega]; exact h1) ?_
      intro i hi
      by_cases hij : i = j
      · subst hij; exact h
      · exact h2 i (by omega)
    · rw [ite_eq_right h]; exact ⟨j, rfl, by omega, h2⟩

theorem ofKinds_div (ks : List Nat) (h : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ 6) (j : Nat) :
    ofKinds ks / 8 ^ j = ofKinds (ks.drop j) := by
  induction j generalizing ks with
  | zero => simp
  | succ j ih =>
    cases ks with
    | nil => simp [ofKinds, EMPTY_STACK]
    | cons k ks =>
      have hk := h k (List.mem_cons_self ..)
      rw [List.drop_succ_cons, ← ih ks (fun k hk => h k (List.mem_cons_of_mem _ hk)),
        Nat.add_comm, Int.pow_add, ← Int.ediv_ediv_of_nonneg (by decide)]
      congr 1
      simp only [ofKinds, Int.reducePow]; omega

theorem popToLevelAll_proven : PopToLevelAll := by
  intro s level hs hl
  have main : 1 ≤ level → 0 ≤ s → ∃ k : Nat, popToLevel s level = s / 8 ^ k ∧
      s / 8 ^ k ≤ 7 * 8 ^ (level - 1) ∧ ∀ j < k, 7 * 8 ^ (level - 1) < s / (8 : Int) ^ j := by
    intro h1 h0
    have hp : (0 : Int) < 8 ^ (level - 1) := Int.pow_pos (by decide)
    have hlt : s < (8 : Int) ^ (64 + 0) := Int.lt_trans hs.2 (by decide)
    obtain ⟨k, hk⟩ := popGo (7 * 8 ^ (level - 1)) (by omega) s 64 0 h0 hlt (by omega)
    refine ⟨k, ?_, hk.2⟩
    rw [← hk.1]
    simp only [popToLevel, pow3, Int.pow_zero, Int.ediv_one]
    rw [ite_eq_right (by simp; omega)]
  refine ⟨fun h => by subst h; rfl, fun h1 h0 => ?_, main, fun ks hks hk => ?_⟩
  · have hp : (0 : Int) < 8 ^ (level - 1) := Int.pow_pos (by decide)
    simp only [popToLevel, pow3]
    rw [ite_eq_right (by simp; omega)]
    unfold popToLevel.go
    rw [ite_eq_right (by omega)]
  · by_cases h0 : level = 0
    · subst h0; simp [popToLevel, ofKinds]
    obtain ⟨k, e, hle, hlt⟩ := main (by omega) (by rw [hks]; exact (ofKinds_bounds ks hk).1)
    rw [e, hks, ofKinds_div ks hk]
    have hkd : ∀ j, ∀ x ∈ ks.drop j, 1 ≤ x ∧ x ≤ 6 := fun j x hx => hk x (List.mem_of_mem_drop hx)
    -- `ks.drop j` is above the bound exactly when it has more than `level` entries
    have key : ∀ j, 7 * 8 ^ (level - 1) < ofKinds (ks.drop j) ↔ level < (ks.drop j).length := by
      intro j
      have hb := ofKinds_bounds _ (hkd j)
      have e1 : (8 : Int) ^ level = 8 * 8 ^ (level - 1) := by
        rw [Int.mul_comm, ← Int.pow_succ]; congr 1; omega
      have hp : (0 : Int) < 8 ^ (level - 1) := Int.pow_pos (by decide)
      constructor
      · intro h
        refine Nat.lt_of_not_le fun hle => ?_
        have : (8 : Int) ^ (ks.drop j).length ≤ 8 ^ level := pow8_le hle
        omega
      · intro h
        have : (8 : Int) ^ (level + 1) ≤ 8 ^ (ks.drop j).length := pow8_le h
        rw [Int.pow_succ] at this
        omega
    rw [hks, ofKinds_div ks hk] at hle
    have a1 : ¬ level < (ks.drop k).length := fun h => by have := (key k).2 h; omega
    rw [List.length_drop] at a1
    by_cases hk0 : k = 0
    · subst hk0; congr 2; omega
    · have a2 := hlt (k - 1) (by omega)
      rw [hks, ofKinds_div ks hk, key, List.length_drop] at a2
      congr 2; omega

theorem least_unique {P : Nat → Prop} {a b : Nat} (ha : P a) (hb : P b) (ha' : ∀ j < a, ¬ P j)
    (hb' : ∀ j < b, ¬ P j) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd ha (hb' a h)
  · exact h
  · exact absurd hb (ha' b h)

theorem popToLevel_unique {F : Int → Nat → Int} (h : PopToLevelSpec F) (s : Int) (level : Nat) (hs : I64 s)
    (hl : level ≤ 21) : F s level = popToLevel s level := by
  have a := h s level hs hl
  have b := popToLevelAll_proven s level hs hl
  by_cases h0 : level = 0
  · rw [a.1 h0, b.1 h0]
  by_cases h1 : s < 0
  · rw [a.2.1 (by omega) h1, b.2.1 (by omega) h1]
  obtain ⟨k, e, h2, h3⟩ := a.2.2.1 (by omega) (by omega)
  obtain ⟨k', e', h2', h3'⟩ := b.2.2.1 (by omega) (by omega)
  rw [e, e', least_unique (P := fun j => s / (8 : Int) ^ j ≤ 7 * 8 ^ (level - 1)) h2 h2'
    (fun j hj => by have := h3 j hj; omega) (fun j hj => by have := h3' j hj; omega)]

/-! ## `compatible_stack` -/

/-- `compatible_stack(from, to)` for every pair of `int64_t`: false when either is negative; else
`from` loses entries until, as a number, it is at most `to`, and no more; then the answer is true
exactly when at every depth where one of the two still has entries both have one and the kinds are
compatible. -/
def CompatibleStackSpec (F : Int → Int → Bool) : Prop :=
  ∀ a b : Int, I64 a → I64 b →
    (a < 0 ∨ b < 0 → F a b = false) ∧
    (0 ≤ a → 0 ≤ b → ∃ k : Nat, a / 8 ^ k ≤ b ∧ (∀ j < k, b < a / (8 : Int) ^ j) ∧
      (F a b = true ↔ ∀ m : Nat, (a / 8 ^ k / 8 ^ m ≠ 0 →
          compatibleKind (peek (a / 8 ^ k) (m + 1)) (peek b (m + 1)) = true) ∧
        (a / 8 ^ k / 8 ^ m = 0 → b / (8 : Int) ^ m = 0)))

def CompatibleStackAll : Prop := CompatibleStackSpec compatibleStack

theorem downGo (b : Int) (hb : 0 ≤ b) (s : Int) : ∀ (fuel j : Nat), 0 ≤ s → s < 8 ^ (fuel + j) →
    (∀ i < j, b < s / (8 : Int) ^ i) →
    ∃ k : Nat, compatibleStack.down b fuel (s / 8 ^ j) = s / 8 ^ k ∧ s / 8 ^ k ≤ b ∧ ∀ i < k, b < s / (8 : Int) ^ i := by
  intro fuel
  induction fuel with
  | zero =>
    intro j h0 h1 h2
    refine ⟨j, by simp [compatibleStack.down], ?_, h2⟩
    rw [Nat.zero_add] at h1
    rw [Int.ediv_eq_zero_of_lt h0 h1]; exact hb
  | succ n ih =>
    intro j h0 h1 h2
    unfold compatibleStack.down
    by_cases h : s / 8 ^ j > b
    · rw [ite_eq_left h, popValue_pow]
      refine ih (j + 1) h0 (by rw [show n + (j + 1) = n + 1 + j by omega]; exact h1) ?_
      intro i hi
      by_cases hij : i = j
      · subst hij; exact h
      · exact h2 i (by omega)
    · rw [ite_eq_right h]; exact ⟨j, rfl, by omega, h2⟩

theorem peek_succ (s : Int) (m : Nat) : peek s (m + 2) = peek (s / 8) (m + 1) := by
  rw [peek_eq, peek_eq]
  have e1 : m + 2 - 1 = m + 1 := rfl
  have e2 : m + 1 - 1 = m := rfl
  rw [e1, e2, pow3, pow3, Nat.add_comm m 1, Int.pow_add, ← Int.ediv_ediv_of_nonneg (by decide)]; rfl

theorem peek_one (s : Int) : peek s 1 = topOfStack s := by
  rw [peek_eq, topOfStack_eq]; simp

theorem div_succ (s : Int) (m : Nat) : s / (8 : Int) ^ (m + 1) = s / 8 / 8 ^ m := by
  rw [Nat.add_comm m 1, Int.pow_add, ← Int.ediv_ediv_of_nonneg (by decide)]; rfl

theorem walk_iff : ∀ (fuel : Nat) (a b : Int), 0 ≤ a → a < 8 ^ fuel →
    (compatibleStack.walk fuel a b = true ↔ ∀ m : Nat,
      (a / 8 ^ m ≠ 0 → compatibleKind (peek a (m + 1)) (peek b (m + 1)) = true) ∧
      (a / 8 ^ m = 0 → b / (8 : Int) ^ m = 0)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b h0 h1
    have ha : a = 0 := by simp at h1; omega
    subst ha
    simp only [compatibleStack.walk, beq_iff_eq, Int.zero_ediv, ne_eq, not_true_eq_false, false_implies, true_and,
      forall_const]
    exact ⟨fun h m => by rw [h, Int.zero_ediv], fun h => by have := h 0; simpa using this⟩
  | succ n ih =>
    intro a b h0 h1
    unfold compatibleStack.walk
    by_cases ha : a = 0
    · subst ha
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, beq_iff_eq, Int.zero_ediv, ne_eq,
        not_true_eq_false, false_implies, true_and, forall_const]
      exact ⟨fun h m => by rw [h, Int.zero_ediv], fun h => by have := h 0; simpa using this⟩
    · have hne : (a != 0) = true := by simp [ha]
      rw [ite_eq_left hne]
      cases hc : compatibleKind (topOfStack a) (topOfStack b) with
      | false =>
        simp only [Bool.not_false, ite_true, Bool.false_eq_true, false_iff]
        intro h
        have := (h 0).1 (by simpa using ha)
        rw [Nat.zero_add, peek_one, peek_one, hc] at this
        exact absurd this (by decide)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rw [popValue_eq, popValue_eq, ih (a / 8) (b / 8) (by omega) (by rw [Int.pow_succ] at h1; omega)]
        constructor
        · intro h m
          cases m with
          | zero => exact ⟨fun _ => by rw [Nat.zero_add, peek_one, peek_one, hc], fun h' => absurd (by simpa using h') ha⟩
          | succ m => rw [div_succ, div_succ, peek_succ, peek_succ]; exact h m
        · intro h m
          have := h (m + 1)
          rw [div_succ, div_succ, peek_succ, peek_succ] at this
          exact this

theorem compatibleStackAll_proven : CompatibleStackAll := by
  intro a b ha hb
  refine ⟨fun h => ?_, fun h0 h1 => ?_⟩
  · unfold compatibleStack
    rw [ite_eq_left (by simpa using h)]
  · have hlt : a < (8 : Int) ^ (64 + 0) := Int.lt_trans ha.2 (by decide)
    obtain ⟨k, e, h2, h3⟩ := downGo b h1 a 64 0 h0 hlt (by omega)
    refine ⟨k, h2, h3, ?_⟩
    have hn : 0 ≤ a / (8 : Int) ^ k := Int.ediv_nonneg h0 (Int.pow_nonneg (by decide))
    rw [← walk_iff 40 (a / 8 ^ k) b hn (Int.lt_of_le_of_lt h2 (Int.lt_trans hb.2 (by decide))), ← e]
    unfold compatibleStack
    rw [ite_eq_right (by simp; omega)]
    simp

theorem compatibleStack_unique {F : Int → Int → Bool} (h : CompatibleStackSpec F) (a b : Int) (ha : I64 a)
    (hb : I64 b) : F a b = compatibleStack a b := by
  have x := h a b ha hb
  have y := compatibleStackAll_proven a b ha hb
  by_cases h0 : a < 0 ∨ b < 0
  · rw [x.1 h0, y.1 h0]
  obtain ⟨k, h2, h3, e⟩ := x.2 (by omega) (by omega)
  obtain ⟨k', h2', h3', e'⟩ := y.2 (by omega) (by omega)
  have hk : k = k' := least_unique (P := fun j => a / (8 : Int) ^ j ≤ b) h2 h2'
    (fun j hj => by have := h3 j hj; omega) (fun j hj => by have := h3' j hj; omega)
  subst hk
  exact Bool.eq_iff_iff.mpr (e.trans e'.symm)

/-! ## `first_line_not_before` -/

/-- `first_line_not_before(lines, len, line)` for every table and line: the smallest line of the
table that is not before `line` and below `INT_MAX`, or -1 when there is none (a line `INT_MAX`
counts as absent, as the search starts from there). -/
def FirstLineSpec (F : Array Int → Int → Int) : Prop :=
  ∀ (lines : Array Int) (line : Int),
    (F lines line = -1 ∧ ∀ l ∈ lines.toList, line ≤ l → INT_MAX ≤ l) ∨
    (F lines line ∈ lines.toList ∧ line ≤ F lines line ∧ F lines line < INT_MAX ∧
      ∀ l ∈ lines.toList, line ≤ l → F lines line ≤ l)

def FirstLineAll : Prop := FirstLineSpec firstLineNotBefore

theorem firstLineAll_proven : FirstLineAll := by
  intro lines line
  have inv : ∀ (l : List Int) (acc : Int), acc ≤ INT_MAX →
      let r := l.foldl (fun result l => if l < result ∧ l ≥ line then l else result) acc
      r ≤ acc ∧ (∀ x ∈ l, line ≤ x → r ≤ x) ∧ (r = acc ∨ (r ∈ l ∧ line ≤ r ∧ r < INT_MAX)) := by
    intro l
    induction l with
    | nil => intro acc h; simp
    | cons v t ih =>
      intro acc h
      simp only [List.foldl_cons]
      by_cases hv : v < acc ∧ v ≥ line
      · rw [ite_eq_left hv]
        obtain ⟨a, b, c⟩ := ih v (by omega)
        refine ⟨by omega, ?_, ?_⟩
        · intro x hx hlx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact a
          · exact b x hx hlx
        · rcases c with c | ⟨c1, c2, c3⟩
          · exact .inr ⟨by rw [c]; exact List.mem_cons_self .., by rw [c]; exact hv.2, by omega⟩
          · exact .inr ⟨List.mem_cons_of_mem _ c1, c2, c3⟩
      · rw [ite_eq_right hv]
        obtain ⟨a, b, c⟩ := ih acc h
        refine ⟨a, ?_, ?_⟩
        · intro x hx hlx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact b x hx hlx
        · rcases c with c | ⟨c1, c2, c3⟩
          · exact .inl c
          · exact .inr ⟨List.mem_cons_of_mem _ c1, c2, c3⟩
  have h := inv lines.toList INT_MAX (Int.le_refl _)
  simp only [firstLineNotBefore, ← Array.foldl_toList]
  simp only at h
  generalize lines.toList.foldl (fun result l => if l < result ∧ l ≥ line then l else result) INT_MAX = r at h
  by_cases hr : r = INT_MAX
  · rw [ite_eq_left hr]; exact .inl ⟨rfl, fun l hl hh => by have := h.2.1 l hl hh; omega⟩
  · rw [ite_eq_right hr]
    rcases h.2.2 with c | ⟨c1, c2, c3⟩
    · exact absurd c hr
    · exact .inr ⟨c1, c2, c3, h.2.1⟩

theorem firstLine_unique {F : Array Int → Int → Int} (h : FirstLineSpec F) (lines : Array Int) (line : Int) :
    F lines line = firstLineNotBefore lines line := by
  rcases h lines line with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases firstLineAll_proven lines line with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
  · rw [a1, b1]
  · have := a2 _ b1 b2; omega
  · have := b2 _ a1 a2; omega
  · have := a4 _ b1 b2; have := b4 _ a1 a2; omega

/-! ## Wrong functions -/

section Wrong

private theorem no {α : Type} [DecidableEq α] {a b c : α} (h : a = b) (h1 : b = c) (h2 : a ≠ c) : False :=
  h2 (h.trans h1)

/-- Never true for the kinds with no rule of their own. -/
def kindNoSelf (a b : Nat) : Bool := (b == Object && a != Null) || b == Null
/-- Equality only. -/
def kindEq (a b : Nat) : Bool := b != 0 && a == b
/-- `Null` fits `Object`. -/
def kindNull (a b : Nat) : Bool := b == Object || b == Null || (b != 0 && a == b)

theorem not_kindNoSelf : ¬ CompatibleKindSpec kindNoSelf := fun h => absurd (compatibleKind_unique h 1 1) (by decide)
theorem not_kindEq : ¬ CompatibleKindSpec kindEq := fun h => absurd (compatibleKind_unique h 1 3) (by decide)
theorem not_kindNull : ¬ CompatibleKindSpec kindNull := fun h => absurd (compatibleKind_unique h 4 3) (by decide)

/-- Drops the push that does not fit. -/
def pushDrop (s : Int) (k : Nat) : Int := if WILL_OVERFLOW ≤ asU64 s then s else s * 8 + k
/-- Never overflows. -/
def pushWide (s : Int) (k : Nat) : Int := s * 8 + k
/-- The wrong mark for a stack that is too deep. -/
def pushUninit (s : Int) (k : Nat) : Int := if WILL_OVERFLOW ≤ asU64 s then UNINITIALIZED else s * 8 + k
/-- A signed comparison, which misses the negative values. -/
def pushSigned (s : Int) (k : Nat) : Int := if 2 ^ 60 ≤ s then OVERFLOWED else s * 8 + k

theorem not_pushDrop : ¬ PushValueSpec pushDrop := fun h =>
  absurd (pushValue_unique h (2 ^ 60) 3 (by unfold I64; decide) (by decide)) (by decide)
theorem not_pushWide : ¬ PushValueSpec pushWide := fun h =>
  absurd (pushValue_unique h (2 ^ 60) 3 (by unfold I64; decide) (by decide)) (by decide)
theorem not_pushUninit : ¬ PushValueSpec pushUninit := fun h =>
  absurd (pushValue_unique h (2 ^ 60) 3 (by unfold I64; decide) (by decide)) (by decide)
theorem not_pushSigned : ¬ PushValueSpec pushSigned := fun h =>
  absurd (pushValue_unique h (-1) 3 (by unfold I64; decide) (by decide)) (by decide)

/-- Pops two entries. -/
def popTwo (s : Int) : Int := s / 64
/-- A logical shift. -/
def popLogical (s : Int) : Int := (asU64 s : Int) / 8

theorem not_popTwo : ¬ PopValueSpec popTwo := fun h => absurd (popValue_unique h 8) (by decide)
theorem not_popSame : ¬ PopValueSpec id := fun h => absurd (popValue_unique h 8) (by decide)
theorem not_popLogical : ¬ PopValueSpec popLogical := fun h => absurd (popValue_unique h (-1)) (by decide)

/-- Moves the entry to the top and loses the old top. -/
def swapCopy (s : Int) (n : Nat) : Int := Int.fmod (s - topOfStack s + peek s n) (2 ^ 32)
/-- Keeps `OVERFLOWED`. -/
def swapGuard (s : Int) (n : Nat) : Int := if s < 0 then s else stackSwap s n

theorem not_swap64 : ¬ StackSwapSpec stackSwap64 := fun h =>
  absurd (stackSwap_unique h deepIters 2 (by unfold I64; decide) (by decide) (by decide)) (by decide)
theorem not_swapSame : ¬ StackSwapSpec (fun s _ => s) := fun h =>
  absurd (stackSwap_unique h 11 2 (by unfold I64; decide) (by decide) (by decide)) (by decide)
theorem not_swapCopy : ¬ StackSwapSpec swapCopy := fun h =>
  absurd (stackSwap_unique h 11 2 (by unfold I64; decide) (by decide) (by decide)) (by decide)
theorem not_swapGuard : ¬ StackSwapSpec swapGuard := fun h =>
  absurd (stackSwap_unique h (-1) 2 (by unfold I64; decide) (by decide) (by decide)) (by decide)

theorem not_levelSame : ¬ PopToLevelSpec (fun s _ => s) := fun h =>
  absurd (popToLevel_unique h 27 1 (by unfold I64; decide) (by decide)) (by decide)
theorem not_levelEmpty : ¬ PopToLevelSpec (fun _ _ => 0) := fun h =>
  absurd (popToLevel_unique h 27 1 (by unfold I64; decide) (by decide)) (by decide)
theorem not_levelOneMore : ¬ PopToLevelSpec (fun s l => popToLevel s (l - 1)) := fun h =>
  absurd (popToLevel_unique h 27 2 (by unfold I64; decide) (by decide)) (by decide)
/-- Keeps the top `level` entries. -/
def levelTop (s : Int) (l : Nat) : Int := if s < 0 then s else s % 8 ^ l
theorem not_levelTop : ¬ PopToLevelSpec levelTop := fun h =>
  absurd (popToLevel_unique h 11 1 (by unfold I64; decide) (by decide)) (by decide)

/-- Accepts a negative target. -/
def compatNeg (a b : Int) : Bool := b < 0 || compatibleStack a b
/-- Compares the tops only. -/
def compatTop (a b : Int) : Bool := 0 ≤ a && 0 ≤ b && compatibleKind (topOfStack a) (topOfStack b)
/-- Does not cut the deeper stack first. -/
def compatNoCut (a b : Int) : Bool := 0 ≤ a && 0 ≤ b && compatibleStack.walk 40 a b
/-- Accepts a target with entries left. -/
def compatRest (a b : Int) : Bool :=
  0 ≤ a && 0 ≤ b && (a == 0 || compatibleStack a b)

theorem not_compatNeg : ¬ CompatibleStackSpec compatNeg := fun h =>
  absurd (compatibleStack_unique h 3 (-1) (by unfold I64; decide) (by unfold I64; decide)) (by decide)
theorem not_compatTop : ¬ CompatibleStackSpec compatTop := fun h =>
  absurd (compatibleStack_unique h 3 27 (by unfold I64; decide) (by unfold I64; decide)) (by decide)
theorem not_compatNoCut : ¬ CompatibleStackSpec compatNoCut := fun h =>
  absurd (compatibleStack_unique h 3 0 (by unfold I64; decide) (by unfold I64; decide)) (by decide)
theorem not_compatRest : ¬ CompatibleStackSpec compatRest := fun h =>
  absurd (compatibleStack_unique h 0 3 (by unfold I64; decide) (by unfold I64; decide)) (by decide)

/-- The greatest line not before the request. -/
def lineLast (lines : Array Int) (line : Int) : Int :=
  lines.foldl (fun r l => if l ≥ line ∧ l > r then l else r) (-1)
/-- The first in the order of the table. -/
def lineFound (lines : Array Int) (line : Int) : Int := (lines.toList.find? (· ≥ line)).getD (-1)
/-- The smallest line after the request. -/
def lineAfter (lines : Array Int) (line : Int) : Int := firstLineNotBefore lines (line + 1)

theorem not_lineNone : ¬ FirstLineSpec (fun _ _ => -1) := fun h => absurd (firstLine_unique h #[3] 3) (by decide)
theorem not_lineLast : ¬ FirstLineSpec lineLast := fun h => absurd (firstLine_unique h #[3, 4] 3) (by decide)
theorem not_lineFound : ¬ FirstLineSpec lineFound := fun h => absurd (firstLine_unique h #[4, 3] 3) (by decide)
theorem not_lineAfter : ¬ FirstLineSpec lineAfter := fun h => absurd (firstLine_unique h #[3, 4] 3) (by decide)

end Wrong

end PyLean.Bytecode.FrameObj
