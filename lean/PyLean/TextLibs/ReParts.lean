import PyLean.TextLibs.ReCharset3
import PyLean.TextLibs.ReMisc

/-!
The helpers of `Lib/re/_compiler.py` with every outcome, and their exact results: `_combine_flags` on any ints,
`_mk_bitmap` and `_bytes_to_codes` on bytes of any length, `_compile_charset` on any item list and existing code.
`ReCompile.lean` has the versions that the other models use; each is shown here to be this one on what its callers pass.
-/

namespace PyLean.TextLibs.Re

open PyLean

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### `_combine_flags` -/

/-- `x & y` on Python ints, in infinite two's complement: `Int.negSucc n` is `~n`. -/
def pyAnd : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (Nat.bitwise (fun a b => a && !b) m n)
  | .negSucc m, .ofNat n => .ofNat (Nat.bitwise (fun a b => a && !b) n m)
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

/-- `x | y`. -/
def pyOr (x y : Int) : Int := ~~~ (pyAnd (~~~ x) (~~~ y))

/-- `_combine_flags`, `Lib/re/_compiler.py:33-37`, with its default argument `TYPE_FLAGS`. -/
def combineFlagsE (flags add del typeFlags : Int) : Int :=
  let flags := if pyAnd add typeFlags ≠ 0 then pyAnd flags (~~~ typeFlags) else flags
  pyAnd (pyOr flags add) (~~~ del)

/-- Bit `i` of an int, counted in two's complement: a negative int has ones without end. -/
def bitOf (x : Int) (i : Nat) : Bool := decide (x / 2 ^ i % 2 = 1)

theorem bitOf_ofNat (m i : Nat) : bitOf (Int.ofNat m) i = m.testBit i := by
  have h : ((m : Int) / 2 ^ i % 2) = ((m / 2 ^ i % 2 : Nat) : Int) := by simp
  simp only [bitOf, Int.ofNat_eq_natCast, h, Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.2
  omega

theorem bitOf_negSucc (m i : Nat) : bitOf (Int.negSucc m) i = !m.testBit i := by
  have hp : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
  have h : (Int.negSucc m) / 2 ^ i = -(((m / 2 ^ i : Nat) : Int) + 1) := by
    rw [Int.negSucc_ediv m hp]
    rfl
  simp only [bitOf, h, Nat.testBit_eq_decide_div_mod_eq]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem bitOf_not (x : Int) (i : Nat) : bitOf (~~~ x) i = !bitOf x i := by
  cases x with
  | ofNat m => exact (bitOf_negSucc m i).trans (by rw [bitOf_ofNat])
  | negSucc m => exact (bitOf_ofNat m i).trans (by rw [bitOf_negSucc, Bool.not_not])

theorem bitOf_and (x y : Int) (i : Nat) : bitOf (pyAnd x y) i = (bitOf x i && bitOf y i) := by
  cases x <;> cases y <;>
    simp only [pyAnd, bitOf_ofNat, bitOf_negSucc, Nat.testBit_and, Nat.testBit_or, Nat.testBit_bitwise, Bool.and_false, Bool.false_and,
      Bool.not_or, Bool.not_false]
  · rw [Bool.and_comm]

theorem bitOf_or (x y : Int) (i : Nat) : bitOf (pyOr x y) i = (bitOf x i || bitOf y i) := by
  simp only [pyOr, bitOf_not, bitOf_and, Bool.not_and, Bool.not_not]

/-- An int is its bits. -/
theorem bitOf_ext {x y : Int} (h : ∀ i, bitOf x i = bitOf y i) : x = y := by
  have big : ∀ m n : Nat, m.testBit (m + n) = false ∧ n.testBit (m + n) = false := fun m n =>
    ⟨Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_add_right m n) Nat.lt_two_pow_self),
      Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_add_left n m) Nat.lt_two_pow_self)⟩
  cases x with
  | ofNat m => cases y with
    | ofNat n => exact congrArg _ (Nat.eq_of_testBit_eq fun i => by simpa only [bitOf_ofNat] using h i)
    | negSucc n => exact absurd (h (m + n)) (by rw [bitOf_ofNat, bitOf_negSucc, (big m n).1, (big m n).2]; decide)
  | negSucc m => cases y with
    | ofNat n => exact absurd (h (m + n)) (by rw [bitOf_ofNat, bitOf_negSucc, (big m n).1, (big m n).2]; decide)
    | negSucc n => exact congrArg _ (Nat.eq_of_testBit_eq fun i => by
        have := h i
        simp only [bitOf_negSucc] at this
        exact Bool.not_inj this)

abbrev FnCombine := Int → Int → Int → Int → Int

/-- `g` is `_combine_flags`, for ints of any size and sign: its result is the int `r` whose bits are these, and no other. Bit
`i` is set when `del_flags` does not have it, and either `add_flags` has it, or `flags` has it and it is not a type flag that is
dropped because `add_flags` has some type flag. -/
def CombineFlagsIs (g : FnCombine) : Prop :=
  ∀ f a d t r : Int, g f a d t = r ↔ ∀ i, bitOf r i = true ↔
    ¬ bitOf d i = true ∧ (bitOf a i = true ∨ (bitOf f i = true ∧ ¬ (bitOf t i = true ∧ ∃ j, bitOf a j = true ∧ bitOf t j = true)))

theorem and_zero_iff (a t : Int) : pyAnd a t ≠ 0 ↔ ∃ j, bitOf a j = true ∧ bitOf t j = true := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => h (bitOf_ext fun i => ?_)
    rw [bitOf_and]
    have e0 : bitOf 0 i = false := by simp [bitOf]
    rw [e0]
    cases h1 : bitOf a i <;> cases h2 : bitOf t i <;> simp
    exact hn ⟨i, h1, h2⟩
  · rintro ⟨j, h1, h2⟩ h
    have := bitOf_and a t j
    rw [h, h1, h2] at this
    simp [bitOf] at this

/-- `_combine_flags` is as `CombineFlagsIs` says, and `combineFlags`, which the other models of `re` use, is the same function
on flag words below `2^16`, which are all that the parser builds. -/
def CombineFlagsExact : Prop :=
  CombineFlagsIs combineFlagsE ∧
  ∀ f a d : Nat, f < 2 ^ 16 → a < 2 ^ 16 → d < 2 ^ 16 → combineFlagsE f a d TYPE_FLAGS = (combineFlags f a d : Int)

theorem combineFlagsE_bit (f a d t : Int) (i : Nat) : bitOf (combineFlagsE f a d t) i = true ↔
    ¬ bitOf d i = true ∧ (bitOf a i = true ∨ (bitOf f i = true ∧ ¬ (bitOf t i = true ∧ ∃ j, bitOf a j = true ∧ bitOf t j = true))) := by
  unfold combineFlagsE
  by_cases h : pyAnd a t ≠ 0
  · have h2 := (and_zero_iff a t).1 h
    simp only [if_pos h, bitOf_and, bitOf_or, bitOf_not, h2, and_true]
    cases bitOf d i <;> cases bitOf a i <;> cases bitOf f i <;> cases bitOf t i <;> simp
  · have h2 : ¬ ∃ j, bitOf a j = true ∧ bitOf t j = true := fun x => h ((and_zero_iff a t).2 x)
    simp only [if_neg h, bitOf_and, bitOf_or, bitOf_not, h2, and_false, not_false_eq_true, and_true]
    cases bitOf d i <;> cases bitOf a i <;> cases bitOf f i <;> simp

theorem combineFlagsExact_proven : CombineFlagsExact := by
  have key : CombineFlagsIs combineFlagsE := fun f a d t r =>
    ⟨fun h i => by rw [← h, combineFlagsE_bit], fun h => bitOf_ext fun i => by
      rw [Bool.eq_iff_iff, h i, combineFlagsE_bit]⟩
  refine ⟨key, fun f a d hf ha hd => ?_⟩
  have ht : TYPE_FLAGS < 2 ^ 16 := by decide
  have ea : pyAnd (a : Int) (TYPE_FLAGS : Int) = ((a &&& TYPE_FLAGS : Nat) : Int) := rfl
  apply bitOf_ext
  intro i
  have nb : ∀ (m i : Nat), bitOf (m : Int) i = m.testBit i := bitOf_ofNat
  unfold combineFlagsE combineFlags
  rw [ea]
  by_cases hi : i < 16
  · by_cases h : (a &&& TYPE_FLAGS) = 0
    · simp only [h, Int.natCast_zero, ne_eq, not_true, if_false, bitOf_and, bitOf_or, bitOf_not, nb, Nat.testBit_and, Nat.testBit_or,
        complement_bit _ i hd, decide_eq_true hi, Bool.true_and]
    · have h' : ¬ ((a &&& TYPE_FLAGS : Nat) : Int) = 0 := by omega
      simp only [h, h', ne_eq, not_false_eq_true, if_true, bitOf_and, bitOf_or, bitOf_not, nb, Nat.testBit_and, Nat.testBit_or,
        complement_bit _ i hd, complement_bit _ i ht, decide_eq_true hi, Bool.true_and]
  · have hz : ∀ m : Nat, m < 2 ^ 16 → m.testBit i = false := fun m hm =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
    by_cases h : (a &&& TYPE_FLAGS) = 0
    · simp only [h, Int.natCast_zero, ne_eq, not_true, if_false, bitOf_and, bitOf_or, bitOf_not, nb, Nat.testBit_and, Nat.testBit_or,
        complement_bit _ i hd, decide_eq_false hi, hz f hf, hz a ha, Bool.false_and, Bool.or_false, Bool.and_false]
    · have h' : ¬ ((a &&& TYPE_FLAGS : Nat) : Int) = 0 := by omega
      simp only [h, h', ne_eq, not_false_eq_true, if_true, bitOf_and, bitOf_or, bitOf_not, nb, Nat.testBit_and, Nat.testBit_or,
        complement_bit _ i hd, complement_bit _ i ht, decide_eq_false hi, hz f hf, hz a ha, Bool.false_and, Bool.or_false, Bool.and_false]

/-! ### `_mk_bitmap` -/

/-- A slice end: a negative one counts from the end of the list. -/
def sliceEnd (n : Nat) (i : Int) : Nat := if i < 0 then (i + n).toNat else min i.toNat n
/-- `s[i:j]`. -/
def cut (s : List Nat) (i j : Int) : List Nat := (s.take (sliceEnd s.length j)).drop (sliceEnd s.length i)

/-- `int(s, 2)` for a `bytes` of the digits `0` and `1`. -/
def int2 (s : List Nat) : Py Nat :=
  if s = [] then .error (.valueError "invalid literal for int() with base 2: b''")
  else .ok (s.foldl (fun n c => n * 2 + (c - 48)) 0)

/-- `_mk_bitmap`, `Lib/re/_compiler.py:399-403`, for a `bytes` or `bytearray` and any `_CODEBITS`. `range(n, 0, -cb)` has
`ceil(n / cb)` items when `cb > 0` and none when `cb < 0`. -/
def mkBitmapE (bits : List Nat) (cb : Int) : Py (List Nat) := do
  let s := (bits.map fun b => if b = 0 then 48 else 49).reverse
  if cb = 0 then .error (.valueError "range() arg 3 must not be zero")
  else
    let steps := if cb < 0 then 0 else (bits.length + cb.toNat - 1) / cb.toNat
    ((List.range steps).map fun k : Nat => (bits.length : Int) - k * cb).mapM fun i => int2 (cut s (i - cb) i)

/-- The number whose bit `j` says whether `l[j]` is not zero. -/
def bitWord : List Nat → Nat
  | [] => 0
  | b :: l => (if b = 0 then 0 else 1) + 2 * bitWord l

abbrev FnBitmap := List Nat → Int → Py (List Nat)

/-- `g` is `_mk_bitmap`. For a length `n` that is a multiple of `c > 0`: `n / c` words, word `k` having for its bit `j` whether
`bits[k*c + j]` is not zero. For another `n > c` a `ValueError`: the last slice starts at a negative index and is empty. For
`0 < n < c` one word, but only of the first `c - n` bytes, for the same reason. For `c = 0` a `ValueError`, and for `c < 0` no
words. -/
def BitmapIs (g : FnBitmap) : Prop :=
  (∀ l : List Nat, bitWord l < 2 ^ l.length ∧ ∀ j, (bitWord l).testBit j = (l[j]?.any (· ≠ 0))) ∧
  (∀ (bits : List Nat) (c : Nat), 0 < c →
    g bits c = if bits.length % c = 0 then .ok ((List.range (bits.length / c)).map fun k => bitWord ((bits.drop (k * c)).take c))
      else if bits.length < c then .ok [bitWord (bits.take (c - bits.length))]
      else .error (.valueError "invalid literal for int() with base 2: b''")) ∧
  (∀ (bits : List Nat) (c : Int), c < 0 → g bits c = .ok []) ∧
  (∀ bits, g bits 0 = .error (.valueError "range() arg 3 must not be zero"))

/-- `_mk_bitmap` is as `BitmapIs` says, and `mkBitmap`, which the other models use, is the same function for 32 bits a word on
the lengths of its callers, the multiples of 32. -/
def BitmapExact : Prop :=
  BitmapIs mkBitmapE ∧
  ∀ bits : List Bool, bits.length % 32 = 0 → mkBitmapE (bits.map fun b => if b then 1 else 0) 32 = .ok (mkBitmap bits)

theorem mapM_ok {α β : Type} (f : α → Py β) (g : α → β) : ∀ l : List α, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_ok f g l fun y hy => h y (by simp [hy])]
    rfl

theorem mapM_last {α β : Type} (f : α → Py β) (g : α → β) (l : List α) (x : α) (e : PyExc) (h : ∀ y ∈ l, f y = .ok (g y))
    (hx : f x = .error e) : (l ++ [x]).mapM f = .error e := by
  rw [List.mapM_append, mapM_ok f g l h]
  simp only [List.mapM_cons, hx]
  rfl

theorem int2_rev (l : List Nat) (h : l ≠ []) :
    int2 (l.map fun b => if b = 0 then 48 else 49).reverse = .ok (bitWord l) := by
  have e : ∀ l : List Nat, ((l.map fun b => if b = 0 then 48 else 49).reverse).foldl (fun n c => n * 2 + (c - 48)) 0 = bitWord l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.reverse_cons, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, bitWord]
      split <;> omega
  unfold int2
  rw [if_neg (by simpa using h), e]

theorem cut_rev (l : List Nat) (a b : Nat) (hab : a ≤ b) (hb : b ≤ l.length) :
    cut l.reverse (((l.length - b : Nat)) : Int) ((l.length - a : Nat) : Int) = ((l.drop a).take (b - a)).reverse := by
  unfold cut sliceEnd
  simp only [List.length_reverse]
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [Int.toNat_natCast]
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1 h2
    simp only [List.getElem_drop, List.getElem_take, List.getElem_reverse]
    congr 1
    simp; omega

theorem bitWord_spec : ∀ l : List Nat, bitWord l < 2 ^ l.length ∧ ∀ j, (bitWord l).testBit j = (l[j]?.any (· ≠ 0))
  | [] => ⟨by simp [bitWord], fun j => by simp [bitWord]⟩
  | b :: l => by
    obtain ⟨h1, h2⟩ := bitWord_spec l
    refine ⟨?_, fun j => ?_⟩
    · simp only [bitWord, List.length_cons, Nat.pow_succ]
      split <;> omega
    · cases j with
      | zero =>
        simp only [bitWord, Nat.testBit_zero, List.getElem?_cons_zero, Option.any_some]
        by_cases hb : b = 0
        · simp [hb]
        · simp only [hb, if_false]
          simp [hb]
      | succ j =>
        have e : ((if b = 0 then 0 else 1) + 2 * bitWord l) / 2 = bitWord l := by split <;> omega
        rw [List.getElem?_cons_succ, ← h2 j, Nat.testBit_succ, bitWord, e]

theorem mkBitmapE_pos (bits : List Nat) (c : Nat) (hc : 0 < c) :
    mkBitmapE bits c = if bits.length % c = 0 then .ok ((List.range (bits.length / c)).map fun k => bitWord ((bits.drop (k * c)).take c))
      else if bits.length < c then .ok [bitWord (bits.take (c - bits.length))]
      else .error (.valueError "invalid literal for int() with base 2: b''") := by
  have h0 : ¬ (c : Int) = 0 := by omega
  have h1 : ¬ (c : Int) < 0 := by omega
  have hdm := Nat.div_add_mod bits.length c
  have hr := Nat.mod_lt bits.length hc
  generalize hq : bits.length / c = q at *
  generalize hm : bits.length % c = r at *
  /- The words before the last. -/
  have word : ∀ k, k < q → int2 (cut (bits.map fun b => if b = 0 then 48 else 49).reverse ((bits.length : Int) - k * c - c) ((bits.length : Int) - k * c)) =
      .ok (bitWord ((bits.drop (k * c)).take c)) := by
    intro k hk
    have hle : (k + 1) * c ≤ q * c := Nat.mul_le_mul_right c hk
    have hcm : q * c = c * q := Nat.mul_comm q c
    rw [Nat.add_mul, Nat.one_mul] at hle
    have hkc : ((k * c : Nat) : Int) = (k : Int) * c := by simp
    have := cut_rev (bits.map fun b => if b = 0 then 48 else 49) (k * c) (k * c + c) (by omega) (by rw [List.length_map]; omega)
    rw [List.length_map] at this
    rw [show (bits.length : Int) - k * c - c = ((bits.length - (k * c + c) : Nat) : Int) by omega,
      show (bits.length : Int) - k * c = ((bits.length - k * c : Nat) : Int) by omega, this, Nat.add_sub_cancel_left, ← List.map_drop,
      ← List.map_take, int2_rev]
    intro h
    have := congrArg List.length h
    simp at this
    omega
  unfold mkBitmapE
  simp only [h0, h1, if_false, Int.toNat_natCast]
  by_cases hr0 : r = 0
  · have hs : (bits.length + c - 1) / c = q := by
      rw [show bits.length + c - 1 = c * q + (c - 1) by omega, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hs, if_pos hr0, List.mapM_map]
    exact mapM_ok _ _ _ fun k hk => word k (List.mem_range.1 hk)
  · have hs : (bits.length + c - 1) / c = q + 1 := by
      rw [show bits.length + c - 1 = c * (q + 1) + (r - 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_add_div hc,
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hqc : ((q * c : Nat) : Int) = (q : Int) * c := by simp
    have hcm : q * c = c * q := Nat.mul_comm q c
    rw [hs, if_neg hr0, List.mapM_map]
    by_cases hlt : bits.length < c
    · have hq0 : q = 0 := by rw [← hq]; exact Nat.div_eq_of_lt hlt
      subst hq0
      have hpos : 0 < bits.length := by omega
      have z : (bits.length : Int) - ((0 : Nat) : Int) * c = (bits.length : Int) := by simp
      have e : cut (bits.map fun b => if b = 0 then 48 else 49).reverse ((bits.length : Int) - c) (bits.length : Int) =
          ((bits.take (c - bits.length)).map fun b => if b = 0 then 48 else 49).reverse := by
        unfold cut sliceEnd
        simp only [List.length_reverse, List.length_map]
        rw [if_pos (by omega), if_neg (by omega), Int.toNat_natCast, Nat.min_self,
          List.take_of_length_le (by simp), ← List.map_reverse, ← List.map_reverse, ← List.map_drop, List.drop_reverse]
        congr 2
        rw [List.take_eq_take_iff]
        omega
      rw [if_pos hlt, show List.range (0 + 1) = [0] from rfl, List.mapM_cons]
      simp only [Function.comp, z]
      rw [e, int2_rev _ (by
        intro h
        have := congrArg List.length h
        rw [List.length_take, List.length_nil] at this
        omega)]
      rfl
    · rw [if_neg hlt, List.range_succ]
      refine mapM_last _ (fun k => bitWord ((bits.drop (k * c)).take c)) _ _ _ (fun k hk => word k (List.mem_range.1 hk)) ?_
      have e : cut (bits.map fun b => if b = 0 then 48 else 49).reverse ((bits.length : Int) - q * c - c) ((bits.length : Int) - q * c) = [] := by
        unfold cut sliceEnd
        simp only [List.length_reverse, List.length_map]
        rw [if_pos (by omega), if_neg (by omega), List.drop_eq_nil_iff]
        simp only [List.length_take, List.length_reverse, List.length_map]
        omega
      show int2 (cut _ ((bits.length : Int) - q * c - c) ((bits.length : Int) - q * c)) = _
      rw [e]
      rfl

/-- The words of 32 bits of a list of bits, the lowest first. -/
def bitWords (bits : List Bool) : List Nat :=
  (List.range (bits.length / 32)).map fun k => bitWord (((bits.drop (k * 32)).take 32).map fun b => if b then 1 else 0)

theorem chunkWords_map (n : Nat) (hn : 0 < n) (w : List Nat → Nat) (s : List Nat) (h : s.length % n = 0) :
    chunkWords n w s.length s = (List.range (s.length / n)).map fun k => w ((s.drop (k * n)).take n) := by
  have hdm := Nat.div_add_mod s.length n
  have hc : s.length = s.length / n * n := by rw [Nat.mul_comm]; omega
  have hl := chunkWords_length n hn w (s.length / n) s.length s hc (Nat.div_le_self _ _)
  apply List.ext_getElem
  · simpa using hl
  · intro k h1 h2
    have hk : k < s.length / n := by omega
    have hle : (k + 1) * n ≤ s.length / n * n := Nat.mul_le_mul_right n hk
    rw [Nat.add_mul, Nat.one_mul] at hle
    have := chunkWords_getD n hn w s.length s k (Nat.le_refl _) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
    simpa using this

theorem mkBitmap_words (bits : List Bool) (h : bits.length % 32 = 0) : mkBitmap bits = bitWords bits := by
  have e : ∀ l : List Bool, (l.map fun b => if b then 1 else 0).foldr (fun x acc => acc * 2 + x) 0 = bitWord (l.map fun b => if b then 1 else 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, ih, bitWord]
      cases b <;> simp <;> omega
  rw [mkBitmap_eq, chunkWords_map 32 (by decide) _ _ (by simpa using h)]
  simp only [bitWords, List.length_map, ← List.map_drop, ← List.map_take, e]

theorem bitmapExact_proven : BitmapExact := by
  refine ⟨⟨bitWord_spec, mkBitmapE_pos, fun bits c hc => ?_, fun bits => rfl⟩, fun bits h => ?_⟩
  · have h0 : ¬ c = 0 := by omega
    simp only [mkBitmapE, h0, if_false, hc, if_true]
    rfl
  · have := mkBitmapE_pos (bits.map fun b => if b then 1 else 0) 32 (by decide)
    simp only [List.length_map, h, if_true] at this
    rw [mkBitmap_words bits h]
    simp only [bitWords, List.map_drop, List.map_take]
    exact this

/-! ### `_bytes_to_codes` -/

/-- `_bytes_to_codes`, `Lib/re/_compiler.py:405-410`, on a little-endian build, where `CODESIZE` and `sizeof(unsigned int)` are
4: `cast` refuses a length that is no multiple of the item size (`Objects/memoryobject.c`). -/
def bytesToCodesE (b : List Nat) : Py (List Nat) := do
  let itemsize := 4
  let codesize := 4
  if b.length % itemsize ≠ 0 then .error (.typeError "memoryview: length is not a multiple of itemsize")
  else
    let a := chunkWords itemsize (fun l => l.foldr (fun x acc => acc * 256 + x) 0) b.length b
    if itemsize ≠ codesize then .error (.assertionError "")
    else if a.length * itemsize ≠ b.length then .error (.assertionError "")
    else .ok a

abbrev FnCodes := List Nat → Py (List Nat)

/-- `g` is `_bytes_to_codes`: one word for each four bytes, the first of them the lowest, and nothing else; a `TypeError` when
some bytes are left over. -/
def BytesToCodesIs (g : FnCodes) : Prop :=
  ∀ b : List Nat, g b = if b.length % 4 = 0 then
      .ok ((List.range (b.length / 4)).map fun k =>
        b.getD (4 * k) 0 + 256 * b.getD (4 * k + 1) 0 + 65536 * b.getD (4 * k + 2) 0 + 16777216 * b.getD (4 * k + 3) 0)
    else .error (.typeError "memoryview: length is not a multiple of itemsize")

/-- `_bytes_to_codes` is as `BytesToCodesIs` says, and `bytesToCodes`, which the other models use, is the same function on the
lengths of its caller, the multiples of 4. -/
def BytesToCodesExact : Prop :=
  BytesToCodesIs bytesToCodesE ∧ ∀ b : List Nat, b.length % 4 = 0 → bytesToCodesE b = .ok (bytesToCodes b)

theorem bytesToCodesE_ok (b : List Nat) (h : b.length % 4 = 0) : bytesToCodesE b = .ok (bytesToCodes b) := by
  have hl : (bytesToCodes b).length = b.length / 4 := by
    rw [bytesToCodes_eq, chunkWords_map 4 (by decide) _ _ h]
    simp
  unfold bytesToCodesE
  simp only [← bytesToCodes_eq, h, ne_eq, not_true, if_false, hl]
  rw [if_neg (by omega)]

theorem bytesToCodesExact_proven : BytesToCodesExact := by
  refine ⟨fun b => ?_, bytesToCodesE_ok⟩
  by_cases h : b.length % 4 = 0
  · rw [if_pos h, bytesToCodesE_ok b h, bytesToCodes_eq, chunkWords_map 4 (by decide) _ _ h]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.1 hk
    have e : (b.drop (k * 4)).take 4 = [b.getD (4 * k) 0, b.getD (4 * k + 1) 0, b.getD (4 * k + 2) 0, b.getD (4 * k + 3) 0] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp at h2
        have hc : k * 4 = 4 * k := Nat.mul_comm _ _
        have g0 : 4 * k < b.length := by omega
        have g1 : 4 * k + 1 < b.length := by omega
        have g2 : 4 * k + 2 < b.length := by omega
        have g3 : 4 * k + 3 < b.length := by omega
        match i, h2 with
        | 0, _ => simp [hc, g0]
        | 1, _ => simp [hc, g1]
        | 2, _ => simp [hc, g2]
        | 3, _ => simp [hc, g3]
    rw [e]
    simp only [List.foldr_cons, List.foldr_nil]
    omega
  · rw [if_neg h]
    unfold bytesToCodesE
    rw [if_pos h]

/-! ### `_compile_charset` -/

/-- An item `(op, av)` with an `av` of the shape that its `op` has: a category is any constant, here its value and name, and
`other` is an item with any other operator, by its value and name. -/
inductive XItem where
  | neg
  | lit (c : Nat)
  | rng (lo hi : Nat)
  | rngUni (lo hi : Nat)
  | charset (data : List Nat)
  | big (data : List Nat)
  | cat (code : Nat) (name : String)
  | other (code : Nat) (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- `CH_LOCALE` and `CH_UNICODE`, `Lib/re/_constants.py:187-207`: the constants are ints, so a key is found by its value. -/
def CH_LOCALE : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 8), (5, 9), (6, 6), (7, 7)]
def CH_UNICODE : List (Nat × Nat) := [(0, 10), (1, 11), (2, 12), (3, 13), (4, 14), (5, 15), (6, 16), (7, 17)]

/-- `d[k]`; the text of a `KeyError` is the name of the constant. -/
def chLookup (d : List (Nat × Nat)) (k : Nat) (name : String) : Py Nat :=
  match d.lookup k with
  | some v => .ok v
  | none => .error (.keyError name)

/-- `emit(op)`. -/
def opWord : XItem → Nat
  | .neg => OP_NEGATE
  | .lit _ => OP_LITERAL
  | .rng _ _ => OP_RANGE
  | .rngUni _ _ => OP_RANGE_UNI_IGNORE
  | .charset _ => OP_CHARSET
  | .big _ => OP_BIGCHARSET
  | .cat _ _ => OP_CATEGORY
  | .other c _ => c

/-- `_compile_charset`, `Lib/re/_compiler.py:221-246`: the outcome, and the list `code` as it is left, which after an exception
has the words of the items before and the operator of the bad one. -/
def compileCharsetE : List XItem → Nat → List Nat → Py Unit × List Nat
  | [], _, code => (.ok (), code ++ [OP_FAILURE])
  | it :: rest, flags, code =>
    let code := code ++ [opWord it]
    match it with
    | .neg => compileCharsetE rest flags code
    | .lit c => compileCharsetE rest flags (code ++ [c])
    | .rng a b => compileCharsetE rest flags (code ++ [a] ++ [b])
    | .rngUni a b => compileCharsetE rest flags (code ++ [a] ++ [b])
    | .charset d => compileCharsetE rest flags (code ++ d)
    | .big d => compileCharsetE rest flags (code ++ d)
    | .cat c name =>
      if hasFlag flags FLAG_LOCALE then
        match chLookup CH_LOCALE c name with
        | .ok v => compileCharsetE rest flags (code ++ [v])
        | .error e => (.error e, code)
      else if hasFlag flags FLAG_UNICODE then
        match chLookup CH_UNICODE c name with
        | .ok v => compileCharsetE rest flags (code ++ [v])
        | .error e => (.error e, code)
      else compileCharsetE rest flags (code ++ [c])
    | .other _ name => (.error (.named "PatternError" ("internal: unsupported set operator " ++ name)), code)

/-- The words of one item, written out as numbers; `none` for an item that is refused. With `LOCALE` the categories `\w` and
`\W` (4 and 5) are 8 and 9 and the others below 8 themselves; with `UNICODE` alone each is 10 more; without the two any
category is itself. -/
def itemCode (loc uni : Bool) : XItem → Option (List Nat)
  | .neg => some [21]
  | .lit c => some [16, c]
  | .rng a b => some [22, a, b]
  | .rngUni a b => some [42, a, b]
  | .charset d => some (9 :: d)
  | .big d => some (10 :: d)
  | .cat c _ =>
    if loc then if c = 4 ∨ c = 5 then some [8, c + 4] else if c < 8 then some [8, c] else none
    else if uni then if c < 8 then some [8, c + 10] else none
    else some [8, c]
  | .other _ _ => none

/-- What a refused item raises. -/
def itemError : XItem → PyExc
  | .other _ name => .named "PatternError" ("internal: unsupported set operator " ++ name)
  | .cat _ name => .keyError name
  | _ => .modelFuel

abbrev FnCompileCharset := List XItem → Nat → List Nat → Py Unit × List Nat

/-- `g` is `_compile_charset`, for every item list, flags and list `code`. When no item is refused, the words of the items and
then one 0 (`FAILURE`) are added to `code`; otherwise the first refused item gives the exception, and the words of the items
before it and its operator have been added. -/
def CompileCharsetIs (g : FnCompileCharset) : Prop :=
  ∀ (flags : Nat) (code : List Nat),
    let words := itemCode (flags.testBit 2) (flags.testBit 5)
    (∀ (items : List XItem) (w : List (List Nat)), items.map words = w.map some → g items flags code = (.ok (), code ++ w.flatten ++ [0])) ∧
    (∀ (items : List XItem) (w : List (List Nat)) (bad : XItem) (rest : List XItem), items.map words = w.map some → words bad = none →
      g (items ++ bad :: rest) flags code = (.error (itemError bad), code ++ w.flatten ++ [opWord bad]))

/-- An item of the optimizer as an item of `_compile_charset`: its categories are the six of the parser. -/
def ofCItem : CItem → XItem
  | .lit c => .lit c
  | .rng a b => .rng a b
  | .rngUni a b => .rngUni a b
  | .neg => .neg
  | .charset d => .charset d
  | .big d => .big d
  | .cat .digit => .cat 0 "CATEGORY_DIGIT"
  | .cat .notDigit => .cat 1 "CATEGORY_NOT_DIGIT"
  | .cat .space => .cat 2 "CATEGORY_SPACE"
  | .cat .notSpace => .cat 3 "CATEGORY_NOT_SPACE"
  | .cat .word => .cat 4 "CATEGORY_WORD"
  | .cat .notWord => .cat 5 "CATEGORY_NOT_WORD"

/-- `_compile_charset` is as `CompileCharsetIs` says, and `compileCharset`, which the other models use, is what it adds for the
items that the optimizer gives; it never raises on those. -/
def CompileCharsetExact : Prop :=
  CompileCharsetIs compileCharsetE ∧ ∀ (cs : List CItem) (flags : Nat) (code : List Nat),
    compileCharsetE (cs.map ofCItem) flags code = (.ok (), code ++ compileCharset cs flags)

theorem and_pow_ne (x n : Nat) : ((x &&& 2 ^ n) != 0) = x.testBit n := by
  have e : x &&& 2 ^ n = if x.testBit n then 2 ^ n else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : n = i
    · subst h
      cases x.testBit n <;> simp [Nat.testBit_two_pow]
    · cases x.testBit n <;> simp [h, Nat.testBit_two_pow]
  have : 2 ^ n ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by decide))
  rw [e]
  cases x.testBit n <;> simp [this]

theorem hasLocale (flags : Nat) : hasFlag flags FLAG_LOCALE = flags.testBit 2 := and_pow_ne flags 2
theorem hasUnicode (flags : Nat) : hasFlag flags FLAG_UNICODE = flags.testBit 5 := and_pow_ne flags 5

theorem lookup_locale (c : Nat) (n : String) : chLookup CH_LOCALE c n =
    if c = 4 ∨ c = 5 then .ok (c + 4) else if c < 8 then .ok c else .error (.keyError n) := by
  by_cases h : c < 8
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [if_neg (by omega), if_neg h]
    have hl : CH_LOCALE.lookup c = none := by
      simp only [List.lookup_eq_none_iff, CH_LOCALE, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp <;> omega
    rw [chLookup, hl]

theorem lookup_unicode (c : Nat) (n : String) : chLookup CH_UNICODE c n =
    if c < 8 then .ok (c + 10) else .error (.keyError n) := by
  by_cases h : c < 8
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [if_neg h]
    have hl : CH_UNICODE.lookup c = none := by
      simp only [List.lookup_eq_none_iff, CH_UNICODE, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp <;> omega
    rw [chLookup, hl]

theorem compileCharsetE_cons (flags : Nat) (it : XItem) (rest : List XItem) (code : List Nat) :
    compileCharsetE (it :: rest) flags code = match itemCode (flags.testBit 2) (flags.testBit 5) it with
      | some w => compileCharsetE rest flags (code ++ w)
      | none => (.error (itemError it), code ++ [opWord it]) := by
  cases it with
  | cat c n =>
    simp only [compileCharsetE, hasLocale, hasUnicode, lookup_locale, lookup_unicode, itemCode, opWord, OP_CATEGORY, itemError]
    cases flags.testBit 2 <;> cases flags.testBit 5 <;> simp only [Bool.false_eq_true, if_false, if_true, List.append_assoc, List.singleton_append]
    · by_cases h : c < 8 <;> simp [h]
    · by_cases h1 : c = 4 ∨ c = 5 <;> by_cases h : c < 8 <;> simp [h1, h]
    · by_cases h1 : c = 4 ∨ c = 5 <;> by_cases h : c < 8 <;> simp [h1, h]
  | _ => simp [compileCharsetE, itemCode, opWord, itemError, OP_NEGATE, OP_LITERAL, OP_RANGE, OP_RANGE_UNI_IGNORE, OP_CHARSET, OP_BIGCHARSET]

theorem compileCharsetE_go (flags : Nat) (rest : List XItem) : ∀ (items : List XItem) (w : List (List Nat)) (code : List Nat),
    items.map (itemCode (flags.testBit 2) (flags.testBit 5)) = w.map some →
    compileCharsetE (items ++ rest) flags code = compileCharsetE rest flags (code ++ w.flatten)
  | [], [], code, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | it :: items, x :: w, code, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.cons_append, compileCharsetE_cons, h.1]
    show compileCharsetE (items ++ rest) flags (code ++ x) = _
    rw [compileCharsetE_go flags rest items w _ h.2]
    simp

theorem compileCharsetExact_proven : CompileCharsetExact := by
  refine ⟨fun flags code => ⟨fun items w h => ?_, fun items w bad rest h hb => ?_⟩, fun cs flags code => ?_⟩
  · have := compileCharsetE_go flags [] items w code h
    rw [List.append_nil] at this
    rw [this]
    rfl
  · rw [compileCharsetE_go flags (bad :: rest) items w code h, compileCharsetE_cons, hb]
  · have key : ∀ it : CItem, itemCode (flags.testBit 2) (flags.testBit 5) (ofCItem it) = some (itemWords flags it) := by
      intro it
      cases it with
      | cat c =>
        simp only [itemWords, catCode, hasLocale, hasUnicode, OP_CATEGORY]
        cases flags.testBit 2 <;> cases flags.testBit 5 <;> cases c <;> rfl
      | _ => rfl
    have := compileCharsetE_go flags [] (cs.map ofCItem) (cs.map (itemWords flags)) code (by
      simp only [List.map_map]
      exact List.map_congr_left fun it _ => key it)
    rw [List.append_nil] at this
    rw [this, compileCharset_eq, List.flatMap_def]
    simp [compileCharsetE]

end PyLean.TextLibs.Re
