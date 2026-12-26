import PyLean.PyIO.NlLine

/-!
What `find_control_char` and `_PyIO_find_line_ending` give, for every buffer and newline mode, and that they stay in it.
-/

namespace PyLean.PyIO.NlC

open PyLean

/-! ## Statements -/

/-- `r` is the first index from `i` on where `s` has the character `ch`; `none` when there is none. -/
def IsFirst (s : List Nat) (ch i : Nat) : Option Nat → Prop
  | some p => i ≤ p ∧ s[p]? = some ch ∧ ∀ j, i ≤ j → j < p → s[j]? ≠ some ch
  | none => ∀ j, i ≤ j → s[j]? ≠ some ch

/-- `find_control_char` for a start in the buffer or at its end: no read is out of bounds, and the result is the first `ch`
before the end, or `NULL`. For `ch = 0` in a string of two or four bytes a character, which no caller asks for, the result is
the end, where the NUL is, instead of `NULL`. `ch < 256` is what the C code asserts for one byte a character. -/
def FindControlCharIs (f : Nat → List Nat → Nat → Nat → Option (Option Nat)) : Prop :=
  ∀ (kind : Nat) (s : List Nat) (i ch : Nat), i ≤ s.length → (kind = 1 → ch < 256) →
    ∃ r, IsFirst s ch i r ∧
      f kind s i ch = if kind ≠ 1 ∧ ch = 0 then some (some (r.getD s.length)) else some r

/-- The length of the line ending that starts at `i`, if one does: `\n` when the newlines are translated; `\n`, `\r\n` or a `\r`
alone in universal mode; otherwise `nl`. -/
def endAt (translated universal : Bool) (nl s : List Nat) (i : Nat) : Option Nat :=
  if translated then if s[i]? = some 10 then some 1 else none
  else if universal then
    if s[i]? = some 10 then some 1
    else if s[i]? = some 13 then if s[i + 1]? = some 10 then some 2 else some 1
    else none
  else if nl <+: s.drop i then some nl.length else none

/-- What a `readnl` can be: `validate_newline` (textio.c:912-923) lets only `\n`, `\r` and `\r\n` through besides the empty
one, which is universal mode. Here any text without a NUL. -/
def NlOk (nl : List Nat) : Prop := nl ≠ [] ∧ ∀ c ∈ nl, 0 < c ∧ c < 256

/-- `_PyIO_find_line_ending`: when a line ending starts somewhere, the result is the end of the first one, and `*consumed` is
not written. When none does, the result is -1 and `*consumed` is the length of the buffer, but for a `readnl` of `n` characters
the first place among the last `n - 1` that has the first character of `readnl`, if there is one: the line ending could go on in
the next chunk. -/
def FindLineEndingIs (f : Bool → Bool → List Nat → Nat → List Nat → Int → Option Found) : Prop :=
  ∀ (translated universal : Bool) (nl : List Nat) (kind : Nat) (s : List Nat) (c : Int),
    (translated = false → universal = false → NlOk nl) →
    (∀ i n, endAt translated universal nl s i = some n → (∀ j < i, endAt translated universal nl s j = none) →
      f translated universal nl kind s c = some ⟨i + n, c⟩) ∧
    ((∀ i, endAt translated universal nl s i = none) →
      (translated = true ∨ universal = true → f translated universal nl kind s c = some ⟨-1, s.length⟩) ∧
      (translated = false → universal = false →
        ∀ r, IsFirst s (nl.headD 0) (s.length - (nl.length - 1)) r →
          f translated universal nl kind s c = some ⟨-1, r.getD s.length⟩))

/-- So a line ending is never missed: when none was found in `s`, then whatever text `t` comes next, none starts before
`*consumed` in `s` followed by `t`. -/
def ConsumedSafe : Prop :=
  ∀ (translated universal : Bool) (nl : List Nat) (kind : Nat) (s t : List Nat) (c : Int) (r : Found),
    (translated = false → universal = false → NlOk nl) →
    findLineEnding translated universal nl kind s c = some r → r.ret = -1 →
    0 ≤ r.consumed ∧ r.consumed ≤ s.length ∧
    ∀ i : Nat, (i : Int) < r.consumed → endAt translated universal nl (s ++ t) i = none

/-! ## Reads -/

theorem rd_lt {s : List Nat} {i : Nat} (h : i < s.length) : rd s i = s[i]? := by simp [rd, h]
theorem rd_len (s : List Nat) : rd s s.length = some 0 := by simp [rd]
theorem get_some {s : List Nat} {i : Nat} (h : i < s.length) : ∃ x, s[i]? = some x := ⟨s[i], by simp [h]⟩
theorem get_lt {s : List Nat} {i x : Nat} (h : s[i]? = some x) : i < s.length := (List.getElem?_eq_some_iff.1 h).1

/-- The loop stops at the first character that is not above `ch`, at the NUL at the latest. -/
theorem skipGt_spec (s : List Nat) (ch : Nat) : ∀ (n i : Nat), i ≤ s.length → s.length - i < n →
    ∃ k, skipGt s ch n i = some k ∧ i ≤ k ∧ k ≤ s.length ∧ (∀ x, s[k]? = some x → x ≤ ch) ∧
      ∀ j, i ≤ j → j < k → ∃ x, s[j]? = some x ∧ ch < x
  | 0, i, _, h => by omega
  | n + 1, i, hi, h => by
    unfold skipGt
    by_cases hl : i < s.length
    · obtain ⟨x, hx⟩ := get_some hl
      rw [rd_lt hl, hx]
      simp only
      by_cases hc : x > ch
      · obtain ⟨k, h1, h2, h3, h4, h5⟩ := skipGt_spec s ch n (i + 1) hl (by omega)
        refine ⟨k, by simp [hc, h1], by omega, h3, h4, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = i
        · subst hj; exact ⟨x, hx, hc⟩
        · exact h5 j (by omega) hj2
      · exact ⟨i, by simp [hc], Nat.le_refl _, hi, fun y hy => by rw [hx] at hy; cases hy; omega, fun j h1 h2 => by omega⟩
    · have : i = s.length := by omega
      subst this
      rw [rd_len]
      refine ⟨s.length, by simp, Nat.le_refl _, Nat.le_refl _, fun x hx => absurd (get_lt hx) (by omega), fun j h1 h2 => by omega⟩

theorem memchr_spec (s : List Nat) (ch : Nat) : ∀ (n i : Nat), s.length - i ≤ n → IsFirst s ch i (memchr s ch n i)
  | 0, i, h => fun j hj hs => by have := get_lt hs; omega
  | n + 1, i, h => by
    unfold memchr
    by_cases hc : s[i]? = some ch
    · rw [ite_eq_left hc]; exact ⟨Nat.le_refl _, hc, fun j h1 h2 => by omega⟩
    · rw [ite_eq_right hc]
      have ih := memchr_spec s ch n (i + 1) (by omega)
      have ext : ∀ j, i ≤ j → (i + 1 ≤ j → s[j]? ≠ some ch) → s[j]? ≠ some ch := fun j hj hk => by
        by_cases he : j = i
        · subst he; exact hc
        · exact hk (by omega)
      rcases hm : memchr s ch n (i + 1) with _ | p <;> rw [hm] at ih
      · exact fun j hj => ext j hj (ih j)
      · exact ⟨by have := ih.1; omega, ih.2.1, fun j h1 h2 => ext j h1 fun h => ih.2.2 j h h2⟩

theorem first_unique {s : List Nat} {ch i : Nat} {a b : Option Nat} (ha : IsFirst s ch i a) (hb : IsFirst s ch i b) :
    a = b := by
  rcases a with _ | p <;> rcases b with _ | q
  · rfl
  · exact absurd hb.2.1 (ha q hb.1)
  · exact absurd ha.2.1 (hb p ha.1)
  · by_cases h1 : p < q
    · exact absurd ha.2.1 (hb.2.2 p ha.1 h1)
    · by_cases h2 : q < p
      · exact absurd hb.2.1 (ha.2.2 q hb.1 h2)
      · rw [show p = q by omega]

theorem findLoop_spec (s : List Nat) (ch : Nat) : ∀ (n i : Nat), i ≤ s.length → s.length - i < n →
    ∃ r, IsFirst s ch i r ∧ findLoop s ch n i = if ch = 0 then some (some (r.getD s.length)) else some r
  | 0, i, _, h => by omega
  | n + 1, i, hi, h => by
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := skipGt_spec s ch (s.length + 1) i hi (by omega)
    have before : ∀ j, i ≤ j → j < k → s[j]? ≠ some ch := fun j a b hs => by
      obtain ⟨x, hx, hx'⟩ := h5 j a b
      rw [hs] at hx; cases hx; omega
    unfold findLoop
    simp only [h1]
    by_cases hk : k = s.length
    · subst hk
      have none_ : IsFirst s ch i none := fun j hj hs => before j hj (get_lt hs) hs
      refine ⟨none, none_, ?_⟩
      rw [rd_len]
      by_cases hc : ch = 0
      · subst hc; simp
      · have : ¬ (some 0 = some ch) := by intro h; cases h; exact hc rfl
        simp [this, hc]
    · have hl : k < s.length := by omega
      rw [rd_lt hl]
      by_cases hc : s[k]? = some ch
      · refine ⟨some k, ⟨h2, hc, before⟩, ?_⟩
        simp [hc]
      · obtain ⟨r, hr, he⟩ := findLoop_spec s ch n (k + 1) hl (by omega)
        have before' : ∀ j, i ≤ j → j < k + 1 → s[j]? ≠ some ch := fun j a b => by
          by_cases he : j = k
          · subst he; exact hc
          · exact before j a (by omega)
        refine ⟨r, ?_, by simp only [hc, hk, ite_false]; exact he⟩
        rcases r with _ | p
        · exact fun j hj => if hjk : j < k + 1 then before' j hj hjk else hr j (by omega)
        · exact ⟨by have := hr.1; omega, hr.2.1, fun j a b => if hjk : j < k + 1 then before' j a hjk else hr.2.2 j (by omega) b⟩

theorem findControlChar_is : FindControlCharIs findControlChar := by
  intro kind s i ch hi hch
  unfold findControlChar
  by_cases hk : kind = 1
  · rw [ite_eq_left hk, Nat.mod_eq_of_lt (hch hk)]
    exact ⟨_, memchr_spec s ch _ i (Nat.le_refl _), by simp [hk]⟩
  · rw [ite_eq_right hk]
    obtain ⟨r, h1, h2⟩ := findLoop_spec s ch (s.length + 1) i hi (by omega)
    exact ⟨r, h1, by rw [h2]; simp [hk]⟩

/-- For a character that is asked for. -/
theorem find_pos {kind : Nat} {s : List Nat} {i ch : Nat} (hi : i ≤ s.length) (h0 : 0 < ch) (h1 : ch < 256) :
    ∃ r, IsFirst s ch i r ∧ findControlChar kind s i ch = some r := by
  obtain ⟨r, h, e⟩ := findControlChar_is kind s i ch hi fun _ => h1
  exact ⟨r, h, by rw [e, ite_eq_right (by omega)]⟩

/-! ## The line ending -/

theorem uniLoop_spec (s : List Nat) (c : Int) : ∀ (n i : Nat), i ≤ s.length → s.length - i < n →
    (∃ k m, i ≤ k ∧ endAt false true [] s k = some m ∧ (∀ j, i ≤ j → j < k → endAt false true [] s j = none) ∧
      uniLoop s c n i = some ⟨k + m, c⟩) ∨
    ((∀ j, i ≤ j → endAt false true [] s j = none) ∧ uniLoop s c n i = some ⟨-1, s.length⟩)
  | 0, i, _, h => by omega
  | n + 1, i, hi, h => by
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := skipGt_spec s 13 (s.length + 1) i hi (by omega)
    have before : ∀ j, i ≤ j → j < k → endAt false true [] s j = none := fun j a b => by
      obtain ⟨x, hx, hx'⟩ := h5 j a b
      have e1 : ¬ (x = 10) := by omega
      have e2 : ¬ (x = 13) := by omega
      simp [endAt, hx, e1, e2]
    unfold uniLoop
    simp only [h1]
    by_cases hk : k = s.length
    · subst hk
      refine .inr ⟨fun j hj => ?_, by simp⟩
      by_cases hl : j < s.length
      · exact before j hj hl
      · have : s[j]? = none := List.getElem?_eq_none (by omega)
        simp [endAt, this]
    · have hl : k < s.length := by omega
      obtain ⟨x, hx⟩ := get_some hl
      have hge : ¬ (k ≥ s.length) := by omega
      simp only [hge, ite_false, rd_lt hl, hx]
      by_cases h10 : x = 10
      · subst h10
        exact .inl ⟨k, 1, h2, by simp [endAt, hx], before, by simp⟩
      by_cases h13 : x = 13
      · subst h13
        refine .inl ?_
        have next : ∃ y, rd s (k + 1) = some y ∧ (y = 10 ↔ s[k + 1]? = some 10) := by
          by_cases hl' : k + 1 < s.length
          · obtain ⟨y, hy⟩ := get_some hl'
            exact ⟨y, by rw [rd_lt hl', hy], by rw [hy]; simp⟩
          · have : k + 1 = s.length := by omega
            refine ⟨0, by rw [this, rd_len], ?_⟩
            have : s[k + 1]? = none := List.getElem?_eq_none (by omega)
            simp [this]
        obtain ⟨y, hy, hyi⟩ := next
        by_cases hy10 : y = 10
        · refine ⟨k, 2, h2, by simp [endAt, hx, hyi.1 hy10], before, ?_⟩
          simp only [hy, hy10, ite_true]
          simp; omega
        · refine ⟨k, 1, h2, by simp [endAt, hx, mt hyi.2 hy10], before, ?_⟩
          simp [hy, hy10]
      · have here : endAt false true [] s k = none := by simp [endAt, hx, h10, h13]
        have before' : ∀ j, i ≤ j → j < k + 1 → endAt false true [] s j = none := fun j a b => by
          by_cases he : j = k
          · subst he; exact here
          · exact before j a (by omega)
        simp only [h10, h13, ite_false]
        rcases uniLoop_spec s c n (k + 1) hl (by omega) with ⟨p, m, q1, q2, q3, q4⟩ | ⟨q1, q2⟩
        · exact .inl ⟨p, m, by omega, q2, fun j a b => if hj : j < k + 1 then before' j a hj else q3 j (by omega) b, q4⟩
        · exact .inr ⟨fun j a => if hj : j < k + 1 then before' j a hj else q1 j (by omega), q2⟩

/-- The compare loop: no read is out of bounds while the rest fits. -/
theorem sameRest_spec (s : List Nat) : ∀ (nl : List Nat) (i : Nat), i + nl.length ≤ s.length →
    ∃ b, sameRest s nl i = some b ∧ (b = true ↔ nl <+: s.drop i)
  | [], i, _ => ⟨true, rfl, by simp⟩
  | c :: nl, i, h => by
    simp only [List.length_cons] at h
    have hl : i < s.length := by omega
    obtain ⟨x, hx⟩ := get_some hl
    have hd : s.drop i = x :: s.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hl]
      have : s[i] = x := by simpa [hl] using hx
      rw [this]
    unfold sameRest
    rw [rd_lt hl, hx, hd]
    simp only [List.cons_prefix_cons]
    by_cases hc : x = c
    · subst hc
      obtain ⟨b, h1, h2⟩ := sameRest_spec s nl (i + 1) (by omega)
      exact ⟨b, by simp [h1], by rw [h2]; simp⟩
    · exact ⟨false, by simp [hc], by simp [Ne.symm hc]⟩

/-- A `c :: nl` at `i` is `c` there and `nl` after it. -/
theorem prefix_at (s nl : List Nat) (c i : Nat) :
    c :: nl <+: s.drop i ↔ s[i]? = some c ∧ nl <+: s.drop (i + 1) := by
  by_cases hl : i < s.length
  · rw [List.drop_eq_getElem_cons hl, List.cons_prefix_cons]
    simp [hl, eq_comm]
  · rw [List.drop_eq_nil_of_le (by omega)]
    simp [List.getElem?_eq_none (show s.length ≤ i by omega)]

theorem prefix_fits {s nl : List Nat} {c i : Nat} (h : c :: nl <+: s.drop i) : i + nl.length < s.length := by
  have h1 := h.length_le
  have h2 := get_lt ((prefix_at s nl c i).1 h).1
  simp only [List.length_cons, List.length_drop] at h1
  omega

theorem nlLoop_spec (kind : Nat) (s nl : List Nat) (c : Nat) (hc : 0 < c) (hc' : c < 256) (e : Nat)
    (he : e = s.length - nl.length) : ∀ (n i : Nat), i ≤ s.length → s.length - i < n →
    ∃ r, nlLoop kind s (c :: nl) e n i = some r ∧
      match r with
      | some p => i ≤ p ∧ c :: nl <+: s.drop p ∧ ∀ j, i ≤ j → j < p → ¬ c :: nl <+: s.drop j
      | none => ∀ j, i ≤ j → ¬ c :: nl <+: s.drop j
  | 0, i, _, h => by omega
  | n + 1, i, hi, h => by
    have late : ∀ j, e ≤ j → ¬ c :: nl <+: s.drop j := fun j hj hp => by have := prefix_fits hp; omega
    unfold nlLoop
    by_cases hie : i < e
    · simp only [hie, ite_true, List.headD_cons, List.tail_cons]
      obtain ⟨r, hr, hf⟩ := find_pos (kind := kind) hi hc hc'
      rw [hf]
      rcases r with _ | pos
      · exact ⟨none, rfl, fun j hj hp => hr j hj ((prefix_at s nl c j).1 hp).1⟩
      · have before : ∀ j, i ≤ j → j < pos → ¬ c :: nl <+: s.drop j := fun j a b hp =>
          hr.2.2 j a b ((prefix_at s nl c j).1 hp).1
        simp only
        by_cases hpe : pos ≥ e
        · exact ⟨none, by simp [hpe], fun j hj => if hjp : j < pos then before j hj hjp else late j (by omega)⟩
        · simp only [hpe, ite_false]
          obtain ⟨b, hb1, hb2⟩ := sameRest_spec s nl (pos + 1) (by omega)
          rw [hb1]
          cases b
          · have here : ¬ c :: nl <+: s.drop pos := fun hp => by
              have := hb2.2 ((prefix_at s nl c pos).1 hp).2; exact nomatch this
            have before' : ∀ j, i ≤ j → j < pos + 1 → ¬ c :: nl <+: s.drop j := fun j a b =>
              if hj : j = pos then hj ▸ here else before j a (by omega)
            have := hr.1
            obtain ⟨r, h1, h2⟩ := nlLoop_spec kind s nl c hc hc' e he n (pos + 1) (by omega) (by omega)
            refine ⟨r, h1, ?_⟩
            rcases r with _ | p
            · exact fun j hj => if hjp : j < pos + 1 then before' j hj hjp else h2 j (by omega)
            · exact ⟨by have := h2.1; omega, h2.2.1, fun j a b => if hjp : j < pos + 1 then before' j a hjp else h2.2.2 j (by omega) b⟩
          · exact ⟨some pos, rfl, hr.1, (prefix_at s nl c pos).2 ⟨hr.2.1, hb2.1 rfl⟩, before⟩
    · refine ⟨none, by simp [hie], fun j hj => late j (by omega)⟩

/-- The first place where a line ending starts, or that there is none. -/
theorem first_or (f : Nat → Option Nat) (bound : Nat) (hb : ∀ i, bound ≤ i → f i = none) :
    (∃ i n, f i = some n ∧ ∀ j < i, f j = none) ∨ ∀ i, f i = none := by
  have : ∀ k, (∃ i n, f i = some n ∧ ∀ j < i, f j = none) ∨ ∀ i < k, f i = none := by
    intro k
    induction k with
    | zero => exact .inr fun i h => by omega
    | succ k ih =>
      rcases ih with h | h
      · exact .inl h
      · rcases hk : f k with _ | n
        · exact .inr fun i hi => if he : i = k then he ▸ hk else h i (by omega)
        · exact .inl ⟨k, n, hk, h⟩
  rcases this bound with h | h
  · exact .inl h
  · exact .inr fun i => if hi : i < bound then h i hi else hb i (by omega)

/-- Two searches for one character. -/
theorem single_spec {kind : Nat} {s : List Nat} {ch : Nat} (h0 : 0 < ch) (h1 : ch < 256) (g : Nat → Option Nat)
    (hg : ∀ i, g i = if s[i]? = some ch then some 1 else none) (c : Int) (r : Option Found)
    (hr : r = match findControlChar kind s 0 ch with
      | none => none
      | some (some pos) => some ⟨pos + 1, c⟩
      | some none => some ⟨-1, s.length⟩) :
    (∀ i n, g i = some n → (∀ j < i, g j = none) → r = some ⟨i + n, c⟩) ∧
    ((∀ i, g i = none) → r = some ⟨-1, s.length⟩) := by
  obtain ⟨p, hp, hf⟩ := find_pos (kind := kind) (Nat.zero_le s.length) h0 h1
  rw [hf] at hr
  refine ⟨fun i n hi hj => ?_, fun hn => ?_⟩
  · have hi' : s[i]? = some ch ∧ n = 1 := by
      rw [hg] at hi; split at hi
      · rename_i h; cases hi; exact ⟨h, rfl⟩
      · exact nomatch hi
    have : IsFirst s ch 0 (some i) := ⟨Nat.zero_le _, hi'.1, fun j _ hj' hs => by
      have := hj j hj'; rw [hg, ite_eq_left hs] at this; exact nomatch this⟩
    rw [first_unique hp this] at hr
    rw [hr, hi'.2]; rfl
  · have : IsFirst s ch 0 none := fun j _ hs => by
      have := hn j; rw [hg, ite_eq_left hs] at this; exact nomatch this
    rw [first_unique hp this] at hr
    exact hr

theorem findLineEnding_is : FindLineEndingIs findLineEnding := by
  intro translated universal nl kind s c hnl
  unfold findLineEnding
  cases translated
  case true =>
    obtain ⟨h1, h2⟩ := single_spec (kind := kind) (s := s) (ch := 10) (by omega) (by omega) (endAt true universal nl s)
      (fun i => by simp [endAt]) c _ rfl
    exact ⟨h1, fun hn => ⟨fun _ => h2 hn, fun h => nomatch h⟩⟩
  simp only [Bool.false_eq_true, ite_false]
  cases universal
  case true =>
    simp only [ite_true]
    have e : ∀ i, endAt false true nl s i = endAt false true [] s i := fun i => by simp [endAt]
    simp only [e]
    refine ⟨fun i n hi hj => ?_, fun hn => ⟨fun _ => ?_, fun _ h => nomatch h⟩⟩
    · rcases uniLoop_spec s c (s.length + 1) 0 (Nat.zero_le _) (by omega) with ⟨k, m, _, h2, h3, h4⟩ | ⟨h1, _⟩
      · have : k = i := by
          by_cases hki : k < i
          · rw [hj k hki] at h2; exact nomatch h2
          · by_cases hik : i < k
            · rw [h3 i (Nat.zero_le _) hik] at hi; exact nomatch hi
            · omega
        subst this
        rw [h2] at hi; cases hi; exact h4
      · rw [h1 i (Nat.zero_le _)] at hi; exact nomatch hi
    · rcases uniLoop_spec s c (s.length + 1) 0 (Nat.zero_le _) (by omega) with ⟨k, m, _, h2, _, _⟩ | ⟨_, h⟩
      · rw [hn k] at h2; exact nomatch h2
      · exact h
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨hne, hch⟩ := hnl rfl rfl
  obtain ⟨x, rest, rfl⟩ : ∃ x rest, nl = x :: rest := by
    rcases nl with _ | ⟨x, rest⟩
    · exact absurd rfl hne
    · exact ⟨x, rest, rfl⟩
  obtain ⟨hx0, hx1⟩ := hch x (by simp)
  have g : ∀ i, endAt false false (x :: rest) s i = if x :: rest <+: s.drop i then some (rest.length + 1) else none :=
    fun i => by simp [endAt]
  by_cases h1 : rest = []
  · subst h1
    simp only [List.length_cons, List.length_nil, Nat.zero_add, ite_true, List.headD_cons, Nat.sub_self, Nat.sub_zero]
    obtain ⟨h1, h2⟩ := single_spec (kind := kind) (s := s) (ch := x) hx0 hx1 (endAt false false [x] s)
      (fun i => by
        rw [g]
        have := prefix_at s [] x i
        simp only [List.nil_prefix, and_true] at this
        simp only [this, List.length_nil, Nat.zero_add]) c _ rfl
    refine ⟨h1, fun hn => ⟨fun h => ?_, fun _ _ r hr => ?_⟩⟩
    · rcases h with h | h <;> exact nomatch h
    · have : IsFirst s x s.length none := fun j hj hs => by have := get_lt hs; omega
      rw [first_unique hr this]
      exact h2 hn
  · have hlen : ¬ (rest.length + 1 = 1) := by
      intro h; exact h1 (List.length_eq_zero_iff.1 (by omega))
    simp only [List.length_cons, hlen, ite_false, List.headD_cons, Nat.add_sub_cancel]
    have he : (if ((s.length : Int) - (((rest.length + 1 : Nat) : Int) - 1)) < 0 then 0
        else ((s.length : Int) - (((rest.length + 1 : Nat) : Int) - 1)).toNat) = s.length - rest.length := by
      split <;> omega
    rw [he]
    obtain ⟨r, hr1, hr2⟩ := nlLoop_spec kind s rest x hx0 hx1 _ rfl (s.length + 1) 0 (Nat.zero_le _) (by omega)
    rw [hr1]
    refine ⟨fun i n hi hj => ?_, fun hn => ⟨fun h => ?_, fun _ _ q hq => ?_⟩⟩
    · have hi' : x :: rest <+: s.drop i ∧ n = rest.length + 1 := by
        rw [g] at hi; split at hi
        · rename_i h; cases hi; exact ⟨h, rfl⟩
        · exact nomatch hi
      have hj' : ∀ j < i, ¬ x :: rest <+: s.drop j := fun j hji hp => by
        have := hj j hji; rw [g, ite_eq_left hp] at this; exact nomatch this
      rcases r with _ | p
      · exact absurd hi'.1 (hr2 i (Nat.zero_le _))
      · have : p = i := by
          by_cases hpi : p < i
          · exact absurd hr2.2.1 (hj' p hpi)
          · by_cases hip : i < p
            · exact absurd hi'.1 (hr2.2.2 i (Nat.zero_le _) hip)
            · omega
        subst this
        simp only [hi'.2]
    · rcases h with h | h <;> exact nomatch h
    · have hn' : ∀ i, ¬ x :: rest <+: s.drop i := fun i hp => by
        have := hn i; rw [g, ite_eq_left hp] at this; exact nomatch this
      rcases r with _ | p
      · obtain ⟨q', h1, h2⟩ := find_pos (kind := kind) (show s.length - rest.length ≤ s.length by omega) hx0 hx1
        simp only [h2]
        rw [first_unique hq h1]
        cases q' <;> rfl
      · exact absurd hr2.2.1 (hn' p)

theorem endAt_out (translated universal : Bool) (nl s : List Nat) (h : translated = false → universal = false → NlOk nl)
    (i : Nat) (hi : s.length ≤ i) : endAt translated universal nl s i = none := by
  have e : s[i]? = none := List.getElem?_eq_none hi
  unfold endAt
  cases translated
  · cases universal
    · obtain ⟨hne, _⟩ := h rfl rfl
      simp [List.drop_eq_nil_of_le hi, hne]
    · simp [e]
  · simp [e]

/-- `FindLineEndingIs` leaves nothing open. -/
theorem findLineEnding_unique {f : Bool → Bool → List Nat → Nat → List Nat → Int → Option Found} (hf : FindLineEndingIs f)
    (translated universal : Bool) (nl : List Nat) (kind : Nat) (s : List Nat) (c : Int)
    (h : translated = false → universal = false → NlOk nl) :
    f translated universal nl kind s c = findLineEnding translated universal nl kind s c := by
  have h1 := hf translated universal nl kind s c h
  have h2 := findLineEnding_is translated universal nl kind s c h
  rcases first_or (endAt translated universal nl s) s.length (fun i => endAt_out _ _ nl s h i) with ⟨i, n, hi, hj⟩ | hn
  · rw [h1.1 i n hi hj, h2.1 i n hi hj]
  · by_cases hm : translated = true ∨ universal = true
    · rw [(h1.2 hn).1 hm, (h2.2 hn).1 hm]
    · simp only [not_or, Bool.not_eq_true] at hm
      have hr := memchr_spec s (nl.headD 0) _ (s.length - (nl.length - 1)) (Nat.le_refl _)
      rw [(h1.2 hn).2 hm.1 hm.2 _ hr, (h2.2 hn).2 hm.1 hm.2 _ hr]

theorem findControlChar_unique {f : Nat → List Nat → Nat → Nat → Option (Option Nat)} (hf : FindControlCharIs f)
    (kind : Nat) (s : List Nat) (i ch : Nat) (hi : i ≤ s.length) (hc : kind = 1 → ch < 256) :
    f kind s i ch = findControlChar kind s i ch := by
  obtain ⟨r, h1, h2⟩ := hf kind s i ch hi hc
  obtain ⟨r', h1', h2'⟩ := findControlChar_is kind s i ch hi hc
  rw [h2, h2', first_unique h1 h1']

theorem consumedSafe_proven : ConsumedSafe := by
  intro translated universal nl kind s t c r h hf hret
  have h2 := findLineEnding_is translated universal nl kind s c h
  rcases first_or (endAt translated universal nl s) s.length (fun i => endAt_out _ _ nl s h i) with ⟨i, n, hi, hj⟩ | hn
  · rw [h2.1 i n hi hj] at hf
    cases hf
    simp only at hret
    omega
  · have left : ∀ i, i < s.length → (s ++ t)[i]? = s[i]? := fun i hi => List.getElem?_append_left hi
    cases translated
    case true =>
      rw [(h2.2 hn).1 (.inl rfl)] at hf
      cases hf
      refine ⟨Int.natCast_nonneg _, Int.le_refl _, fun i hi => ?_⟩
      have hi : (i : Int) < s.length := hi
      have := hn i
      simp only [endAt, ite_true] at this ⊢
      rw [left i (by omega)]; exact this
    cases universal
    case true =>
      rw [(h2.2 hn).1 (.inr rfl)] at hf
      cases hf
      refine ⟨Int.natCast_nonneg _, Int.le_refl _, fun i hi => ?_⟩
      have hi : (i : Int) < s.length := hi
      have := hn i
      simp only [endAt, Bool.false_eq_true, ite_false, ite_true] at this ⊢
      rw [left i (by omega)]
      by_cases a : s[i]? = some 10
      · simp [a] at this
      · by_cases b : s[i]? = some 13
        · simp only [b] at this
          split at this
          · simp at this
          · split at this
            · split at this <;> exact nomatch this
            · rename_i h; exact absurd trivial h
        · simp [a, b]
    obtain ⟨hne, hch⟩ := h rfl rfl
    obtain ⟨x, rest, rfl⟩ : ∃ x rest, nl = x :: rest := by
      rcases nl with _ | ⟨x, rest⟩
      · exact absurd rfl hne
      · exact ⟨x, rest, rfl⟩
    have hr := memchr_spec s x _ (s.length - rest.length) (Nat.le_refl _)
    have hf' := (h2.2 hn).2 rfl rfl _ hr
    rw [hf'] at hf
    cases hf
    have key : ∀ i : Nat, i < s.length → (∀ p, memchr s x (s.length - (s.length - rest.length)) (s.length - rest.length) = some p → i < p) →
        endAt false false (x :: rest) (s ++ t) i = none := by
      intro i hi hp
      have hnot := hn i
      simp only [endAt, Bool.false_eq_true, ite_false] at hnot ⊢
      rw [ite_eq_right]
      intro hpre
      have hxi := ((prefix_at (s ++ t) rest x i).1 hpre).1
      rw [left i hi] at hxi
      by_cases hin : i < s.length - rest.length
      · -- it fits in `s`
        have : x :: rest <+: s.drop i := by
          rw [List.drop_append_of_le_length (by omega)] at hpre
          exact List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) (by simp only [List.length_cons, List.length_drop]; omega)
        rw [ite_eq_left this] at hnot; exact nomatch hnot
      · rcases hm : memchr s x (s.length - (s.length - rest.length)) (s.length - rest.length) with _ | p <;> rw [hm] at hr
        · exact hr i (by omega) hxi
        · exact hr.2.2 i (by omega) (hp p hm) hxi
    rcases hm : memchr s x (s.length - (s.length - rest.length)) (s.length - rest.length) with _ | p
    · exact ⟨by simp, by simp, fun i hi => key i (by simpa using hi) (by rw [hm]; intro p h; exact nomatch h)⟩
    · rw [hm] at hr
      have := get_lt hr.2.1
      refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
      simp only [Option.getD_some] at hi
      exact key i (by omega) (by rw [hm]; intro q h; cases h; omega)

def FindControlCharHolds : Prop := FindControlCharIs findControlChar
theorem findControlCharHolds_proven : FindControlCharHolds := findControlChar_is

def FindLineEndingHolds : Prop := FindLineEndingIs findLineEnding ∧ ConsumedSafe
theorem findLineEndingHolds_proven : FindLineEndingHolds := ⟨findLineEnding_is, consumedSafe_proven⟩

end PyLean.PyIO.NlC
