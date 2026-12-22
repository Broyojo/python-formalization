import PyLean.UnicodeObj.CompareApiProps

/-!
`PyUnicode_CompareWithASCIIString` and `_PyUnicode_EqualToASCIIString` against a C string, for
every string of every kind and every byte string (a `char *` is its bytes; `strlen` stops at the
first NUL): what they compute, and where the two branches of `PyUnicode_CompareWithASCIIString`
disagree.
-/

namespace PyLean.UnicodeObj.CmpApi

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.SrchApi

/-- The C string as `strlen` sees it: the bytes before the first NUL. -/
def cz (cs : List Nat) : List Nat := cs.takeWhile (· ≠ 0)

theorem strlen_eq (cs : List Nat) : strlen cs = (cz cs).length := rfl

theorem take_strlen (cs : List Nat) : cs.take (strlen cs) = cz cs := by
  unfold strlen cz
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      rw [List.takeWhile_cons_of_neg (by simp)]
      rfl
    · rw [List.takeWhile_cons_of_pos (by simpa using hx)]
      simp only [List.length_cons, List.take_succ_cons]
      rw [ih]

theorem take_le_strlen (cs : List Nat) (k : Nat) (hk : k ≤ strlen cs) :
    cs.take k = (cz cs).take k := by
  rw [← take_strlen cs, List.take_take]
  congr 1
  omega

theorem memcmp_take (a b : List Nat) (n : Nat) : memcmp a b n = memcmp a (b.take n) n := by
  unfold memcmp
  rw [List.take_take, Nat.min_self]

theorem mem_of_mem_cz {cs : List Nat} {x : Nat} (hx : x ∈ cz cs) : x ∈ cs := by
  unfold cz at hx
  induction cs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : y = 0
    · subst hy
      rw [List.takeWhile_cons_of_neg (by simp)] at hx
      simp at hx
    · rw [List.takeWhile_cons_of_pos (by simpa using hy)] at hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem cz_lt {cs : List Nat} (h : ∀ b ∈ cs, b < 128) : ∀ x ∈ cz cs, x < 128 :=
  fun x hx => h x (mem_of_mem_cz hx)

theorem isAscii_iff (s : Str) : isAsciiS s = true ↔ ∀ x ∈ s, x < 128 := by
  rw [← maxCharOf_lt_iff s 128 (by decide)]
  unfold isAsciiS canonicalKind kindOfMax
  by_cases h1 : maxCharOf s < 128
  · simp [h1]
  · simp only [h1, ↓reduceIte, false_iff]
    split
    · decide
    · split <;> decide

theorem kindWidth_ascii {s : Str} (h : isAsciiS s = true) : kindWidth s = 1 := by
  unfold isAsciiS at h
  unfold kindWidth
  have : canonicalKind s = .ascii := by simpa using h
  rw [this]; rfl

/-! ## `_PyUnicode_EqualToASCIIString` -/

/-- `_PyUnicode_EqualToASCIIString(unicode, str)`, its whole body, for every string of every kind
and every ASCII C string (the documented precondition, asserted in debug builds): 1 exactly when
the string's code points are the bytes of `str` before its first NUL. A string that is not ASCII
is refused before any byte is read. Type invariants: `Str.Valid`; precondition: every byte of
`str` below 128.

Wrong functions this rejects on 3.15.2 (through ctypes): dropping the `PyUnicode_IS_ASCII` check
(the first byte of `'\u0141'`'s 2-byte buffer is 0x41: `('\u0141', b'A')` would compare equal;
CPython answers 0), comparing `len` bytes without the `strlen` check (`('a', b'ab')` would be 1;
it is 0), comparing past an embedded NUL (`('a', b'a\0b')` is 1). -/
def EqualToAsciiExact : Prop :=
  ∀ (s : Str) (cs : List Nat), Str.Valid s → (∀ b ∈ cs, b < 128) →
    equalToAsciiString s cs = decide (s = cz cs)

theorem equalToAsciiExact_proven : EqualToAsciiExact := by
  intro s cs hs hcs
  unfold equalToAsciiString
  by_cases ha : isAsciiS s = true
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [dataBytes_one hs (kindWidth_ascii ha)]
    by_cases hl : strlen cs = s.length
    · have hz : cs.take s.length = cz cs := by rw [← hl]; exact take_strlen cs
      rw [memcmp_take, hz]
      have := memcmp_zero_iff (a := s) (b := cz cs) (n := s.length) rfl (by rw [← strlen_eq, hl])
      simp [hl, this]
    · have : s ≠ cz cs := fun e => hl (by rw [strlen_eq, ← e])
      simp [hl, this]
  · simp only [ha, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    have : s ≠ cz cs := fun e => ha ((isAscii_iff s).2 (by rw [e]; exact cz_lt hcs))
    simp [this]

/-! ## `PyUnicode_CompareWithASCIIString` -/

/-- The loop of `cwaLoop` on the characters and bytes left, `n` steps in. -/
def cwaG : List Nat → List Nat → Nat → Int ⊕ (Nat × Nat)
  | [], _, n => .inr (n, 0)
  | x :: xs, ys, n =>
    if x ≠ 0 ∧ ys.getD 0 0 ≠ 0 then
      if x ≠ ys.getD 0 0 then .inl (if x < ys.getD 0 0 then -1 else 1)
      else cwaG xs ys.tail (n + 1)
    else .inr (n, x)

theorem getD_drop (s : List Nat) (i : Nat) : s.getD i 0 = (s.drop i).getD 0 0 := by
  induction s generalizing i with
  | nil => simp
  | cons x xs ih => cases i <;> simp [ih]

theorem cwaLoop_eq (s cs : List Nat) : ∀ k i, s.length - i = k →
    cwaLoop s cs i = cwaG (s.drop i) (cs.drop i) i := by
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [cwaLoop]
    have hd : s.drop i = [] := List.drop_eq_nil_of_le (by omega)
    have h0 : s.getD i 0 = 0 := by rw [getD_drop, hd]; rfl
    have h0' : s[i]?.getD 0 = 0 := by simpa using h0
    rw [hd]
    simp [h0', cwaG]
  | succ k ih =>
    intro i hk
    rw [cwaLoop]
    obtain ⟨x, xs, hd⟩ : ∃ x xs, s.drop i = x :: xs := by
      cases h : s.drop i with
      | nil => have := List.drop_eq_nil_iff.1 h; omega
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hx : s.getD i 0 = x := by rw [getD_drop, hd]; rfl
    have hc : cAt cs i = (cs.drop i).getD 0 0 := getD_drop cs i
    have hxs : s.drop (i + 1) = xs := by
      rw [← List.drop_drop, hd]; rfl
    have hcs : cs.drop (i + 1) = (cs.drop i).tail := by
      rw [← List.drop_drop]; cases cs.drop i <;> rfl
    rw [hd, cwaG]
    simp only [hx, hc]
    split
    · split
      · rfl
      · rw [ih (i + 1) (by omega), hxs, hcs]
    · rfl

/-- The end of `PyUnicode_CompareWithASCIIString`'s general branch, after the loop, with the
loop started `n` characters into the string. -/
def cwaFin (xs ys : List Nat) (n : Nat) : Int ⊕ (Nat × Nat) → Int
  | .inl r => r
  | .inr (i, chr) =>
    if xs.length + n ≠ i ∨ chr ≠ 0 then 1 else if ys.getD (i - n) 0 ≠ 0 then -1 else 0

/-- What the general branch computes: the order by code point when the string has no NUL;
with a NUL, the order of the part before it against the C string, except that a part that is a
prefix of the C string, or has it as a prefix, gives 1. -/
def cwaSpec (s cs : List Nat) : Int :=
  if 0 ∉ s then unicodeCompare s (cz cs)
  else
    let u := s.takeWhile (· ≠ 0)
    if u.isPrefixOf (cz cs) ∨ (cz cs).isPrefixOf u then 1 else unicodeCompare u (cz cs)

theorem cwaG_ge (xs ys : List Nat) (n : Nat) (i chr : Nat) (h : cwaG xs ys n = .inr (i, chr)) :
    n ≤ i := by
  induction xs generalizing ys n with
  | nil => simp [cwaG] at h; omega
  | cons x xs ih =>
    simp only [cwaG] at h
    split at h
    · split at h
      · cases h
      · have := ih _ _ h; omega
    · simp at h; omega

theorem cz_cons (c : Nat) (ys : List Nat) (hc : c ≠ 0) : cz (c :: ys) = c :: cz ys := by
  unfold cz
  rw [List.takeWhile_cons_of_pos (by simpa using hc)]

theorem cz_zero (ys : List Nat) (h : ys.getD 0 0 = 0) : cz ys = [] := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    simp at h
    subst h
    unfold cz
    rw [List.takeWhile_cons_of_neg (by simp)]

theorem cwaG_spec (xs ys : List Nat) (n : Nat) :
    cwaFin xs ys n (cwaG xs ys n) = cwaSpec xs ys := by
  induction xs generalizing ys n with
  | nil =>
    simp only [cwaG, cwaFin, cwaSpec, List.length_nil, Nat.zero_add, ne_eq, not_true_eq_false,
      false_or, Nat.sub_self, List.not_mem_nil, not_false_eq_true, ↓reduceIte]
    by_cases h : ys.getD 0 0 = 0
    · have h' : ys[0]?.getD 0 = 0 := by simpa using h
      rw [cz_zero ys h]; simp [h', unicodeCompare]
    · obtain ⟨c, r, rfl⟩ : ∃ c r, ys = c :: r := by
        cases ys with
        | nil => simp at h
        | cons c r => exact ⟨c, r, rfl⟩
      simp at h
      rw [cz_cons c r h]
      simp [h, unicodeCompare]
  | cons x xs ih =>
    simp only [cwaG]
    by_cases hxc : x ≠ 0 ∧ ys.getD 0 0 ≠ 0
    · rw [if_pos hxc]
      obtain ⟨c, r, rfl⟩ : ∃ c r, ys = c :: r := by
        cases ys with
        | nil => simp at hxc
        | cons c r => exact ⟨c, r, rfl⟩
      simp only [List.getD_cons_zero] at hxc ⊢
      have hcz := cz_cons c r hxc.2
      have hx0 : (0 ∈ x :: xs) ↔ (0 ∈ xs) := by
        simp only [List.mem_cons]; constructor
        · rintro (h | h); · exact absurd h.symm hxc.1
          · exact h
        · exact Or.inr
      have htw : (x :: xs).takeWhile (· ≠ 0) = x :: xs.takeWhile (· ≠ 0) :=
        List.takeWhile_cons_of_pos (by simpa using hxc.1)
      by_cases hne : x ≠ c
      · rw [if_pos hne]
        simp only [cwaFin, cwaSpec, hcz, hx0, htw]
        have hlt : (x < c) ∨ ¬ x < c := Classical.em _
        by_cases h0 : 0 ∈ xs
        · simp only [h0, not_true_eq_false, ↓reduceIte]
          simp [List.isPrefixOf, hne, Ne.symm hne, unicodeCompare]
        · simp [h0, unicodeCompare, hne]
      · have hxe : x = c := by omega
        subst hxe
        rw [if_neg hne]
        have := ih r (n + 1)
        have hs : cwaSpec (x :: xs) (x :: r) = cwaSpec xs r := by
          simp only [cwaSpec, hcz, hx0, htw]
          by_cases h0 : 0 ∈ xs
          · simp [h0, List.isPrefixOf, unicodeCompare]
          · simp [h0, unicodeCompare]
        rw [hs, ← this]
        simp only [List.tail_cons]
        cases hg : cwaG xs r (n + 1) with
        | inl v => rfl
        | inr p =>
          obtain ⟨i, chr⟩ := p
          have hge := cwaG_ge xs r (n + 1) i chr hg
          have e2 : (x :: r).getD (i - n) 0 = r.getD (i - (n + 1)) 0 := by
            rw [show i - n = (i - (n + 1)) + 1 by omega]; rfl
          simp only [cwaFin, List.length_cons, e2]
          by_cases hc1 : xs.length + 1 + n = i
          · have hc2 : xs.length + (n + 1) = i := by omega
            simp [hc1, hc2]
          · have hc2 : ¬ xs.length + (n + 1) = i := by omega
            simp [hc1, hc2]
    · rw [if_neg hxc]
      simp only [cwaFin, List.length_cons]
      rw [if_pos (Or.inl (by omega))]
      simp only [cwaSpec]
      by_cases hx : x = 0
      · subst hx
        simp [List.isPrefixOf]
      · have hy : ys.getD 0 0 = 0 := by omega
        rw [cz_zero ys hy]
        by_cases h0 : 0 ∈ x :: xs
        · simp [h0, List.isPrefixOf]
        · simp [h0, unicodeCompare]

theorem cmpZ_lex_fin (a b : List Nat) :
    (let cmp := (match cmpZ (a.map Int.ofNat) (b.map Int.ofNat) with | some c => c | none => 0)
     if cmp ≠ 0 then (if cmp < 0 then -1 else 1)
     else if a.length > b.length then 1 else if a.length < b.length then -1 else 0) =
    unicodeCompare a b := by
  rw [← cmpZ_lex]
  cases hc : cmpZ (a.map Int.ofNat) (b.map Int.ofNat) with
  | some c => rcases cmpZ_val hc with rfl | rfl <;> simp
  | none =>
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h1 : a.length = b.length
    · simp [h1]
    · by_cases h2 : a.length < b.length
      · simp [h1, h2] <;> omega
      · have : a.length > b.length := by omega
        simp [h1, h2, this]

/-- `PyUnicode_CompareWithASCIIString(uni, str)`, its whole body, for every string of every kind
and every C string: the 1-byte branch (`memcmp`, then the lengths) is the order by code point of
the string against the bytes before the C string's first NUL (`cz`); the general branch is
`cwaSpec`: the same order unless the string holds a NUL, in which case it compares only the
characters before that NUL and answers 1 whenever one of the two is a prefix of the other.
Type invariant: `Str.Valid` (a byte of `str` is 0..255 by its C type, read as `unsigned char`).

Wrong functions this rejects on 3.15.2: the general branch for every kind (`('x\0', b'xa')` is
-1, the 1-byte `memcmp` sees the NUL), the 1-byte branch for every kind (`('x\0\u0100', b'xa')`
is 1), comparing signed `char`s (`('\xe9', b'A')` is 1), the general branch without the
`len != i` check (`('a\0\u0100', b'a')` would be 0; it is 1). -/
def CompareWithAsciiExact : Prop :=
  ∀ (s : Str) (cs : List Nat), Str.Valid s →
    compareWithAscii s cs =
      if kindWidth s = 1 then unicodeCompare s (cz cs) else cwaSpec s cs

theorem compareWithAsciiExact_proven : CompareWithAsciiExact := by
  intro s cs hs
  unfold compareWithAscii
  by_cases hk : kindWidth s = 1
  · rw [if_pos hk, if_pos hk]
    dsimp only
    rw [dataBytes_one hs hk, memcmp_take, take_le_strlen cs _ (by omega), ← memcmp_take]
    unfold memcmp
    rw [List.map_take, List.map_take, cmpZ_take _ _ _ (by simp [strlen_eq]; omega), strlen_eq]
    exact cmpZ_lex_fin s (cz cs)
  · rw [if_neg hk, if_neg hk]
    rw [cwaLoop_eq s cs s.length 0 (by omega)]
    simp only [List.drop_zero]
    have := cwaG_spec s cs 0
    rw [← this]
    cases cwaG s cs 0 with
    | inl r => rfl
    | inr p =>
      obtain ⟨i, chr⟩ := p
      simp only [cwaFin, Nat.add_zero, Nat.sub_zero, cAt]
      congr

/-- The C API documentation of `PyUnicode_CompareWithASCIIString`: "Compare a Unicode object,
unicode, with string and return -1, 0, 1 for less than, equal, and greater than,
respectively"; the order of strings is the order by code point, and `string` holds the bytes
before its NUL. Refuted: a string of two or four bytes per character holding a NUL compares only
the part before the NUL and then claims to be greater, while a 1-byte string with the same NUL
is compared in full: `'x\0\u0100'` against `b"xa"` gives 1 where `'x\0'` gives -1. -/
def CompareWithAsciiOrder : Prop :=
  ∀ (s : Str) (cs : List Nat), Str.Valid s → (∀ b ∈ cs, b < 128) →
    compareWithAscii s cs = unicodeCompare s (cz cs)

theorem compareWithAsciiOrder_refuted : ¬ CompareWithAsciiOrder := by
  intro h
  have hv : Str.Valid [0x78, 0, 0x100] := by
    intro c hc; simp at hc; unfold maxUnicode; omega
  have e := h [0x78, 0, 0x100] [0x78, 0x61] hv (by intro b hb; simp at hb; omega)
  rw [compareWithAsciiExact_proven _ _ hv] at e
  have hk : kindWidth [0x78, 0, 0x100] = 2 := by decide
  rw [if_neg (by rw [hk]; decide)] at e
  revert e
  decide

/-! ## `PyUnicode_EqualToUTF8AndSize` (open) -/

/-- `PyUnicode_EqualToUTF8AndSize(unicode, str, size)` and `PyUnicode_EqualToUTF8`, for every
string of every kind and every byte buffer: 1 exactly when `size` is not negative, the string has
no surrogate, and its UTF-8 form is the first `size` bytes of `str`, whichever of the ASCII
`memcmp`, the cached-UTF-8 `memcmp` or the bit-by-bit loop (with its two length shortcuts)
answers. Type invariants: `Str.Valid`; the cache is NULL or the strict UTF-8 form, which exists
only without surrogates; a string is shorter than 2^61 characters (its 4-byte buffer fits in
`PY_SSIZE_T_MAX` bytes). Documented precondition: `str` holds at least `size` bytes.

Wrong functions this would reject on 3.15.2: encoding surrogates with `surrogatepass`
(`('\ud800', b'\xed\xa0\x80', 3)` is 0), ignoring `size` (`('a', b'ab', 1)` is 1), trusting a
negative `size` as `(size_t)` (`('a', b'a', -1)` is 0), comparing code points with the bytes
(`('\xe9', b'\xe9', 1)` is 0). -/
def EqualToUtf8Exact : Prop :=
  ∀ (s : Str) (cache : Option (List Nat)) (str : List Nat) (size : Int),
    Str.Valid s → s.length < 2 ^ 61 →
    (cache = none ∨ (s.all (fun c => !isSurrogate c) = true ∧
      cache = some (s.flatMap PyLean.UnicodeObj.utf8EncodeChar))) →
    (0 ≤ size → size ≤ str.length) →
    equalToUtf8AndSize s cache str size =
      (decide (0 ≤ size) && s.all (fun c => !isSurrogate c) &&
        decide (s.flatMap PyLean.UnicodeObj.utf8EncodeChar = str.take size.toNat))

end PyLean.UnicodeObj.CmpApi
