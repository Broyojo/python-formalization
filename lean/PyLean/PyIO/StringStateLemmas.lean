import PyLean.PyIO.StringState

/-!
Lemmas for `PyIO/StringStateProps.lean`: the `double` rounding of `resize_buffer`'s
test, `resize_buffer` under the allocator that never fails, `writeAt`, and the line
search of `_PyIO_find_line_ending` against `SL.lineLen`.
-/

namespace PyLean.PyIO

open PyLean

namespace SX

/-! ## `rne53` -/

theorem dropBits_go_inv (n : Nat) : ∀ f s, (s = 0 ∨ 2 ^ (52 + s) ≤ n) →
    (dropBits.go n s f = 0 ∨ 2 ^ (52 + dropBits.go n s f) ≤ n) := by
  intro f
  induction f with
  | zero => intro s h; simpa [dropBits.go] using h
  | succ f ih =>
    intro s h
    unfold dropBits.go
    by_cases hn : n < 2 ^ (53 + s)
    · simp only [hn, ↓reduceIte]; exact h
    · simp only [hn, ↓reduceIte]
      apply ih
      right
      have : 52 + (s + 1) = 53 + s := by omega
      rw [this]; omega

theorem dropBits_inv (n : Nat) : dropBits n = 0 ∨ 2 ^ (52 + dropBits n) ≤ n :=
  dropBits_go_inv n 70 0 (Or.inl rfl)

/-- `rne53 n` is between `n / 2` and `2 n`. -/
theorem rne53_bounds (n : Nat) : rne53 n ≤ 2 * n ∧ n ≤ 2 * rne53 n := by
  unfold rne53
  by_cases hs : dropBits n = 0
  · simp only [hs, ↓reduceIte]; omega
  · simp only [hs, ↓reduceIte]
    have hinv := dropBits_inv n
    have hge : 2 ^ (52 + dropBits n) ≤ n := by rcases hinv with h | h; exact absurd h hs; exact h
    generalize dropBits n = s at hge hs ⊢
    have hP : 0 < 2 ^ s := Nat.two_pow_pos s
    have hq1 : 1 ≤ n / 2 ^ s := by
      rw [Nat.le_div_iff_mul_le hP]
      have : 2 ^ (52 + s) = 2 ^ 52 * 2 ^ s := Nat.pow_add 2 52 s
      have h52 : 1 ≤ 2 ^ 52 := Nat.one_le_two_pow
      calc 1 * 2 ^ s ≤ 2 ^ 52 * 2 ^ s := Nat.mul_le_mul_right _ h52
        _ = 2 ^ (52 + s) := this.symm
        _ ≤ n := hge
    have hdm := Nat.div_add_mod n (2 ^ s)
    have hml := Nat.mod_lt n hP
    have hPq : 2 ^ s ≤ n / 2 ^ s * 2 ^ s := Nat.le_mul_of_pos_left _ (by omega)
    have hcomm : 2 ^ s * (n / 2 ^ s) = n / 2 ^ s * 2 ^ s := Nat.mul_comm _ _
    generalize n / 2 ^ s = q at hq1 hdm hPq hcomm ⊢
    generalize n % 2 ^ s = r at hdm hml ⊢
    generalize 2 ^ s = P at hP hdm hml hPq hcomm ⊢
    have hsucc : (q + 1) * P = q * P + P := Nat.succ_mul q P
    split
    · rw [hsucc]
      generalize q * P = QP at hdm hPq hcomm hsucc ⊢
      omega
    · generalize q * P = QP at hdm hPq hcomm hsucc ⊢
      omega

theorem rne53_le (n : Nat) : rne53 n ≤ 2 * n := (rne53_bounds n).1
theorem le_rne53 (n : Nat) : n ≤ 2 * rne53 n := (rne53_bounds n).2

/-! ## `resize_buffer` with an allocator that never fails -/

theorem sizeMaxDiv4_eq : sizeMaxDiv4 = 4611686018427387903 := by decide

/-- `resize_buffer(n)` on a buffer below `2 ^ 55` characters: it overflows exactly when
`n` is huge, and otherwise ends with a capacity above `n` and at most `2 n + 8`, keeping
the cells up to `n`. -/
theorem resize_noFail (x : St) (n : Nat) (hc : x.cap < 2 ^ 55) :
    (SL.bigOverflow n → resizeBuffer noFail x n = (x, .error bufTooLarge)) ∧
    (¬ SL.bigOverflow n → ∃ c b, resizeBuffer noFail x n = ({ x with cap := c, buf := b }, .ok ()) ∧
      n < c ∧ c ≤ 2 * n + 8 ∧ ∀ i, i ≤ n → b i = x.buf i) := by
  have hmax : ssizeMax = 9223372036854775807 := by decide
  have hq := sizeMaxDiv4_eq
  unfold SL.bigOverflow
  rw [hmax, hq]
  constructor
  · intro hbig
    unfold resizeBuffer
    by_cases h1 : ((n + 1 : Nat) : Int) > 9223372036854775807
    · simp only [hmax, h1, ↓reduceIte]
    · have h1' : n + 2 > 4611686018427387903 := by omega
      simp only [hmax, h1, ↓reduceIte]
      have h2 : ¬ n + 1 < x.cap / 2 := by omega
      have h3 : ¬ n + 1 < x.cap := by omega
      have h4 : moderate (n + 1) x.cap = false := by
        unfold moderate
        have a1 := le_rne53 (n + 1)
        have a2 := rne53_le (9 * rne53 x.cap)
        have a3 := rne53_le x.cap
        simp only [decide_eq_false_iff_not]
        omega
      simp only [h2, h3, h4, ↓reduceIte, Bool.false_eq_true, realloc, hq]
      have : n + 1 + 1 > 4611686018427387903 := by omega
      simp [this]
  · intro hsmall
    have h1 : ¬ ((n + 1 : Nat) : Int) > 9223372036854775807 := by omega
    have h2' : n + 2 ≤ 4611686018427387903 := by omega
    unfold resizeBuffer
    simp only [hmax, h1, ↓reduceIte]
    by_cases h2 : n + 1 < x.cap / 2
    · simp only [h2, ↓reduceIte, realloc, hq, noFail, Bool.false_eq_true]
      have : ¬ n + 1 + 1 > 4611686018427387903 := by omega
      simp only [this, ↓reduceIte]
      refine ⟨_, _, rfl, by omega, by omega, ?_⟩
      intro i hi; simp; omega
    · by_cases h3 : n + 1 < x.cap
      · simp only [h2, h3, ↓reduceIte]
        exact ⟨x.cap, x.buf, rfl, by omega, by omega, fun _ _ => rfl⟩
      · simp only [h2, h3, ↓reduceIte]
        by_cases h4 : moderate (n + 1) x.cap = true
        · have hb : n + 1 ≤ 9 * x.cap := by
            unfold moderate at h4
            have a1 := le_rne53 (n + 1)
            have a2 := rne53_le (9 * rne53 x.cap)
            have a3 := rne53_le x.cap
            simp only [decide_eq_true_eq] at h4
            omega
          simp only [h4, ↓reduceIte, realloc, hq, noFail, Bool.false_eq_true]
          have hs : (n + 1) >>> 3 = (n + 1) / 8 := by simp [Nat.shiftRight_eq_div_pow]
          rw [hs]
          have : ¬ n + 1 + (n + 1) / 8 + (if n + 1 < 9 then 3 else 6) > 4611686018427387903 := by
            split <;> omega
          simp only [this, ↓reduceIte]
          refine ⟨_, _, rfl, by split <;> omega, by split <;> omega, ?_⟩
          intro i hi; simp; split <;> omega
        · simp only [Bool.not_eq_true] at h4
          simp only [h4, Bool.false_eq_true, ↓reduceIte, realloc, hq, noFail]
          have : ¬ n + 1 + 1 > 4611686018427387903 := by omega
          simp only [this, ↓reduceIte]
          refine ⟨_, _, rfl, by omega, by omega, ?_⟩
          intro i hi; simp; omega

/-- `resize_buffer(0)`, whatever the capacity: never fails, and leaves at most 4. -/
theorem resize0_noFail (x : St) :
    ∃ c b, resizeBuffer noFail x 0 = ({ x with cap := c, buf := b }, .ok ()) ∧ 1 < c ∧ c ≤ 4 := by
  unfold resizeBuffer
  have hmax : ssizeMax = 9223372036854775807 := by decide
  simp only [hmax]
  by_cases h2 : 0 + 1 < x.cap / 2
  · simp only [h2, ↓reduceIte, realloc, noFail, Bool.false_eq_true]
    have : ¬ 0 + 1 + 1 > sizeMaxDiv4 := by rw [sizeMaxDiv4_eq]; omega
    simp only [this, ↓reduceIte]
    exact ⟨_, _, rfl, by omega, by omega⟩
  · by_cases h3 : 0 + 1 < x.cap
    · simp only [h2, h3, ↓reduceIte]
      exact ⟨x.cap, x.buf, rfl, by omega, by omega⟩
    · have hc : x.cap = 0 ∨ x.cap = 1 := by omega
      rcases hc with hc | hc
      · have hm : moderate (0 + 1) x.cap = false := by rw [hc]; decide
        simp only [h2, h3, hm, ↓reduceIte, Bool.false_eq_true, realloc, noFail]
        have : ¬ 0 + 1 + 1 > sizeMaxDiv4 := by rw [sizeMaxDiv4_eq]; omega
        simp only [this, ↓reduceIte]
        exact ⟨_, _, rfl, by omega, by omega⟩
      · have hm : moderate (0 + 1) x.cap = true := by rw [hc]; decide
        simp only [h2, h3, hm, ↓reduceIte, realloc, noFail, Bool.false_eq_true]
        have : ¬ 0 + 1 + (0 + 1) >>> 3 + (if 0 + 1 < 9 then 3 else 6) > sizeMaxDiv4 := by
          rw [sizeMaxDiv4_eq]; decide
        simp only [this, ↓reduceIte]
        exact ⟨_, _, rfl, by decide, by decide⟩

/-- What `resize_buffer(0)` leaves when no allocation fails. -/
def r0 (x : St) : St :=
  if 0 + 1 < x.cap / 2 then { x with cap := 2, buf := fun i => if i < 2 then x.buf i else none }
  else if 0 + 1 < x.cap then x
  else if x.cap = 1 then { x with cap := 4, buf := fun i => if i < 4 then x.buf i else none }
  else { x with cap := 2, buf := fun i => if i < 2 then x.buf i else none }

theorem resize0_eq (x : St) : resizeBuffer noFail x 0 = (r0 x, .ok ()) := by
  unfold resizeBuffer r0
  have hmax : ssizeMax = 9223372036854775807 := by decide
  have hq := sizeMaxDiv4_eq
  simp only [hmax]
  by_cases h2 : 0 + 1 < x.cap / 2
  · simp only [h2, ↓reduceIte, realloc, noFail, Bool.false_eq_true, hq]
    simp
  · by_cases h3 : 0 + 1 < x.cap
    · simp only [h2, h3, ↓reduceIte]
      rfl
    · have hc : x.cap = 0 ∨ x.cap = 1 := by omega
      rcases hc with hc | hc
      · have hm : moderate 1 0 = false := by decide
        simp only [h2, h3, hc, ↓reduceIte, Bool.false_eq_true, realloc, noFail, hq]
        simp [hm]
      · have hm : moderate 1 1 = true := by decide
        simp only [h2, h3, hc, ↓reduceIte, realloc, noFail, Bool.false_eq_true, hq]
        simp [hm]

theorem r0_cap (x : St) : 1 < (r0 x).cap ∧ (r0 x).cap ≤ 4 := by
  unfold r0
  split
  · simp
  · split
    · omega
    · split <;> simp

theorem r0_fields (x : St) : (r0 x).exact = x.exact ∧ (r0 x).ok = x.ok ∧ (r0 x).closed = x.closed ∧
    (r0 x).mode = x.mode ∧ (r0 x).writer = x.writer ∧ (r0 x).size = x.size ∧ (r0 x).pos = x.pos ∧
    (r0 x).cfg = x.cfg := by
  unfold r0
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem r0_exact (x : St) : (r0 x).exact = x.exact := (r0_fields x).1
theorem r0_ok (x : St) : (r0 x).ok = x.ok := (r0_fields x).2.1
theorem r0_closed (x : St) : (r0 x).closed = x.closed := (r0_fields x).2.2.1
theorem r0_mode (x : St) : (r0 x).mode = x.mode := (r0_fields x).2.2.2.1
theorem r0_writer (x : St) : (r0 x).writer = x.writer := (r0_fields x).2.2.2.2.1
theorem r0_size (x : St) : (r0 x).size = x.size := (r0_fields x).2.2.2.2.2.1
theorem r0_pos (x : St) : (r0 x).pos = x.pos := (r0_fields x).2.2.2.2.2.2.1
theorem r0_cfg (x : St) : (r0 x).cfg = x.cfg := (r0_fields x).2.2.2.2.2.2.2

/-! ## `writeAt` -/

theorem length_writeAt (t d : List Nat) (p : Nat) :
    (writeAt t p d).length = max t.length (p + d.length) := by
  unfold writeAt
  simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop]
  omega

theorem getElem?_writeAt (t d : List Nat) (p i : Nat) :
    (writeAt t p d)[i]? =
      if i < p then (if i < t.length then t[i]? else some 0)
      else if i < p + d.length then d[i - p]? else t[i]? := by
  unfold writeAt
  have hl : ((t ++ List.replicate (p - t.length) 0).take p).length = p := by
    simp only [List.length_take, List.length_append, List.length_replicate]; omega
  by_cases h1 : i < p
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take]
    simp only [h1, ↓reduceIte]
    by_cases h2 : i < t.length
    · rw [List.getElem?_append_left h2]; simp [h2]
    · rw [List.getElem?_append_right (by omega)]
      simp only [h2, ↓reduceIte, List.getElem?_replicate]
      have : i - t.length < p - t.length := by omega
      simp [this]
  · simp only [h1, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_right (by omega), hl]
    by_cases h3 : i < p + d.length
    · rw [List.getElem?_append_left (by omega)]; simp [h3]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
      simp only [h3, ↓reduceIte]
      congr 1; omega

theorem writeAt_end (t d : List Nat) : writeAt t t.length d = t ++ d := by
  unfold writeAt
  simp

/-! ## The line search -/

theorem findIdx_lineLen (c : Cfg) (ht : c.readtranslate = true) (l : List Nat) :
    ((findIdx? l 10).map (· + 1)).getD l.length = SL.lineLen c l := by
  induction l with
  | nil => simp [findIdx?, SL.lineLen]
  | cons x r ih =>
    unfold SL.lineLen SL.termLen
    by_cases hx : x = 10
    · simp [findIdx?, hx, ht]
    · simp only [findIdx?, hx, ↓reduceIte, ht, List.head?_cons, Option.some.injEq, List.length_cons]
      rw [← ih]
      cases findIdx? r 10 <;> simp

theorem uni_shift : ∀ (l : List Nat) (i : Nat),
    SC.findLineEnding.uni i l = (SC.findLineEnding.uni 0 l).map (· + i) := by
  intro l
  induction l with
  | nil => intro i; simp [SC.findLineEnding.uni]
  | cons x r ih =>
    intro i
    by_cases h10 : x = 10
    · subst h10; simp [SC.findLineEnding.uni]; omega
    by_cases h13 : x = 13
    · subst h13
      cases r with
      | nil => simp [SC.findLineEnding.uni]; omega
      | cons y r' =>
        by_cases hy : y = 10
        · subst hy; simp [SC.findLineEnding.uni]; omega
        · simp [SC.findLineEnding.uni, hy]; omega
    rw [SC.findLineEnding.uni.eq_5 _ _ _ h10 (fun _ h _ => h13 h) h13,
      SC.findLineEnding.uni.eq_5 _ _ _ h10 (fun _ h _ => h13 h) h13, ih (i + 1), ih 1]
    simp only [Option.map_map]
    congr 1; funext k; simp; omega

theorem uni_lineLen (c : Cfg) (ht : c.readtranslate = false) (hu : c.readuniversal = true)
    (l : List Nat) : (SC.findLineEnding.uni 0 l).getD l.length = SL.lineLen c l := by
  induction l with
  | nil => simp [SC.findLineEnding.uni, SL.lineLen]
  | cons x r ih =>
    unfold SL.lineLen SL.termLen
    simp only [ht, hu, Bool.false_eq_true, ↓reduceIte]
    by_cases h10 : x = 10
    · subst h10; simp [SC.findLineEnding.uni]
    by_cases h13 : x = 13
    · subst h13
      cases r with
      | nil => simp [SC.findLineEnding.uni]
      | cons y r' =>
        by_cases hy : y = 10
        · subst hy; simp [SC.findLineEnding.uni]
        · simp [SC.findLineEnding.uni, hy]
    have hm : SL.termLen c (x :: r) = none := by
      unfold SL.termLen
      simp only [ht, hu, Bool.false_eq_true, ↓reduceIte]
      split <;> simp_all
    unfold SL.termLen at hm
    simp only [ht, hu, Bool.false_eq_true, ↓reduceIte] at hm
    rw [hm]
    simp only
    rw [SC.findLineEnding.uni.eq_5 _ _ _ h10 (fun _ h _ => h13 h) h13, uni_shift, ← ih]
    cases SC.findLineEnding.uni 0 r <;> simp

theorem findFrom_go_lineLen (c : Cfg) (ht : c.readtranslate = false) (hu : c.readuniversal = false) :
    ∀ (l : List Nat) (i fuel : Nat), l.length < fuel →
    (let p := findFrom.go (c.readnl.getD []) i l fuel
     if p ≥ 0 then some (p.toNat + (c.readnl.getD []).length) else none).getD (i + l.length) =
      i + SL.lineLen c l := by
  intro l
  induction l with
  | nil =>
    intro i fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [findFrom.go, SL.lineLen]
    by_cases hp : (c.readnl.getD []).isPrefixOf [] = true
    · simp only [hp, ↓reduceIte]
      have : c.readnl.getD [] = [] := by
        cases h : c.readnl.getD [] with
        | nil => rfl
        | cons _ _ => rw [h] at hp; simp [List.isPrefixOf] at hp
      simp [this]
    · simp [hp]
  | cons x r ih =>
    intro i fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [findFrom.go]
    unfold SL.lineLen SL.termLen
    simp only [ht, hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : (c.readnl.getD []).isPrefixOf (x :: r) = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have := ih (i + 1) f (by simp at hf; omega)
      simp only at this
      simp only [List.length_cons]
      rw [show i + (r.length + 1) = i + 1 + r.length by omega, this]
      omega

/-- `_PyIO_find_line_ending` as `_stringio_readline` uses it (no ending: the whole
segment) is `SL.lineLen`. -/
theorem findLineEnding_lineLen (c : Cfg) (l : List Nat) :
    (SC.findLineEnding c.sc l).getD l.length = SL.lineLen c l := by
  unfold SC.findLineEnding
  cases ht : c.readtranslate
  · cases hu : c.readuniversal
    · simp only [Cfg.sc, ht, hu, Bool.false_eq_true, ↓reduceIte]
      have := findFrom_go_lineLen c ht hu l 0 (l.length + 1) (by omega)
      simp only [Nat.zero_add] at this
      unfold findFrom
      simpa using this
    · simp only [Cfg.sc, ht, hu, Bool.false_eq_true, ↓reduceIte]
      exact uni_lineLen c ht hu l
  · simp only [Cfg.sc, ht, ↓reduceIte]
    exact findIdx_lineLen c ht l

end SX

end PyLean.PyIO
