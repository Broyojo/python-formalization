import PyLean.UnicodeObj.CompareCStr

/-!
`PyUnicode_EqualToUTF8AndSize` (Objects/unicodeobject.c:11175-11242) and `PyUnicode_EqualToUTF8`
(:11169-11172), for every string of every kind and every byte buffer: the bit operations of the
comparison loop are UTF-8 encoding, the two length shortcuts only cut off answers that are 0
anyway, and the ASCII and cached-UTF-8 `memcmp` branches give the same answer as the loop.
-/

namespace PyLean.UnicodeObj.CmpApi

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.SrchApi

/-- The strict UTF-8 form of a string, as bytes (each code point by `utf8EncodeChar`). -/
def utf8Bytes (s : Str) : List Nat := s.flatMap PyLean.UnicodeObj.utf8EncodeChar

/-- No lone surrogate in the string. -/
def noSurr (s : Str) : Bool := s.all (fun c => !CmpApi.isSurrogate c)

/-! ## The bit operations -/

theorem or_lo (k a b : Nat) (hb : b < 2 ^ k) : (2 ^ k * a) ||| b = 2 ^ k * a + b :=
  (Nat.two_pow_add_eq_or_of_lt hb a).symm

theorem and3f (x : Nat) : x &&& 0x3f = x % 64 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 6
  simpa using this

theorem b80 (x : Nat) : (0x80 ||| (x &&& 0x3f)) = 0x80 + x % 64 := by
  rw [and3f]
  have := or_lo 6 2 (x % 64) (by simp only [Nat.reducePow]; exact Nat.mod_lt _ (by decide))
  simpa using this

theorem b80s (x k : Nat) : (0x80 ||| ((x >>> k) &&& 0x3f)) = 0x80 + x / 2 ^ k % 64 := by
  rw [Nat.shiftRight_eq_div_pow, b80]

theorem bc0 (ch : Nat) (h : ch < 0x800) : (0xc0 ||| (ch >>> 6)) = 0xc0 + ch / 64 := by
  rw [Nat.shiftRight_eq_div_pow]
  have := or_lo 6 3 (ch / 2 ^ 6) (by simp only [Nat.reducePow]; omega)
  simpa using this

theorem be0 (ch : Nat) (h : ch < 0x10000) : (0xe0 ||| (ch >>> 12)) = 0xe0 + ch / 4096 := by
  rw [Nat.shiftRight_eq_div_pow]
  have := or_lo 4 14 (ch / 2 ^ 12) (by simp only [Nat.reducePow]; omega)
  simpa using this

theorem bf0 (ch : Nat) (h : ch ≤ 0x10FFFF) : (0xf0 ||| (ch >>> 18)) = 0xf0 + ch / 262144 := by
  rw [Nat.shiftRight_eq_div_pow]
  have := or_lo 3 30 (ch / 2 ^ 18) (by simp only [Nat.reducePow]; omega)
  simpa using this

/-! ## The loop is "no surrogate and the bytes are the UTF-8 form" -/

theorem utf8Bytes_cons (c : Nat) (cs : Str) :
    utf8Bytes (c :: cs) = PyLean.UnicodeObj.utf8EncodeChar c ++ utf8Bytes cs := by
  simp [utf8Bytes, List.flatMap_cons]

theorem noSurr_cons (c : Nat) (cs : Str) :
    noSurr (c :: cs) = (!CmpApi.isSurrogate c && noSurr cs) := by
  simp [noSurr]

/-- The loop of :11200-11241 on the characters left and the bytes before `ends`: true exactly
when no character is a surrogate and the bytes are the UTF-8 form of the characters. -/
theorem eqUtf8Loop_spec (s : Str) (hs : ∀ c ∈ s, c ≤ 0x10FFFF) (rest : List Nat) :
    eqUtf8Loop s rest = (noSurr s && decide (utf8Bytes s = rest)) := by
  induction s generalizing rest with
  | nil => cases rest <;> simp [eqUtf8Loop, noSurr, utf8Bytes]
  | cons ch cs ih =>
    have hch : ch ≤ 0x10FFFF := hs ch (by simp)
    have ihs := fun r => ih (fun c hc => hs c (List.mem_cons_of_mem _ hc)) r
    rw [utf8Bytes_cons, noSurr_cons]
    unfold eqUtf8Loop
    by_cases h1 : ch < 0x80
    · have hsur : CmpApi.isSurrogate ch = false := by simp [CmpApi.isSurrogate]; omega
      have he : PyLean.UnicodeObj.utf8EncodeChar ch = [ch] := by
        simp [PyLean.UnicodeObj.utf8EncodeChar, h1]
      rw [if_pos h1, he, hsur]
      cases rest with
      | nil => simp
      | cons b r =>
        by_cases hb : b = ch
        · subst hb; simp [ihs]
        · simp [hb, Ne.symm hb]
    rw [if_neg h1]
    by_cases h2 : ch < 0x800
    · have hsur : CmpApi.isSurrogate ch = false := by simp [CmpApi.isSurrogate]; omega
      have he : PyLean.UnicodeObj.utf8EncodeChar ch = [0xc0 + ch / 64, 0x80 + ch % 64] := by
        simp [PyLean.UnicodeObj.utf8EncodeChar, h1, h2]
      rw [if_pos h2, he, hsur, bc0 ch h2, b80]
      match rest with
      | [] => simp
      | [a] => simp
      | a :: b :: r =>
        simp only [List.length_cons, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
          List.drop_zero, ihs]
        by_cases ha : a = 0xc0 + ch / 64
        · by_cases hb : b = 0x80 + ch % 64
          · subst ha hb; simp
          · simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
    rw [if_neg h2]
    by_cases h3 : ch < 0x10000
    · have he : PyLean.UnicodeObj.utf8EncodeChar ch =
          [0xe0 + ch / 4096, 0x80 + ch / 64 % 64, 0x80 + ch % 64] := by
        simp [PyLean.UnicodeObj.utf8EncodeChar, h1, h2, h3]
      have hm : (0x80 ||| ((ch >>> 6) &&& 0x3f)) = 0x80 + ch / 64 % 64 := by
        rw [b80s]
      rw [if_pos h3, he, be0 ch h3, hm, b80]
      by_cases hsur : CmpApi.isSurrogate ch = true
      · simp [hsur]
      · simp only [hsur, Bool.false_eq_true, false_or, Bool.not_false, Bool.true_and]
        match rest with
        | [] => simp
        | [a] => simp
        | [a, b] => simp
        | a :: b :: c :: r =>
          simp only [List.length_cons, List.getD_cons_zero, List.getD_cons_succ,
            List.drop_succ_cons, List.drop_zero, ihs]
          by_cases ha : a = 0xe0 + ch / 4096
          · by_cases hb : b = 0x80 + ch / 64 % 64
            · by_cases hc : c = 0x80 + ch % 64
              · subst ha hb hc; simp
              · simp [hc, Ne.symm hc]
            · simp [hb, Ne.symm hb]
          · simp [ha, Ne.symm ha]
    rw [if_neg h3]
    · have hsur : CmpApi.isSurrogate ch = false := by simp [CmpApi.isSurrogate]; omega
      have he : PyLean.UnicodeObj.utf8EncodeChar ch =
          [0xf0 + ch / 262144, 0x80 + ch / 4096 % 64, 0x80 + ch / 64 % 64, 0x80 + ch % 64] := by
        simp [PyLean.UnicodeObj.utf8EncodeChar, h1, h2, h3]
      have hm1 : (0x80 ||| ((ch >>> 12) &&& 0x3f)) = 0x80 + ch / 4096 % 64 := by
        rw [b80s]
      have hm2 : (0x80 ||| ((ch >>> 6) &&& 0x3f)) = 0x80 + ch / 64 % 64 := by
        rw [b80s]
      rw [he, bf0 ch hch, hm1, hm2, b80, hsur]
      simp only [Bool.not_false, Bool.true_and]
      match rest with
      | [] => simp
      | [a] => simp
      | [a, b] => simp
      | [a, b, c] => simp
      | a :: b :: c :: d :: r =>
        simp only [List.length_cons, List.getD_cons_zero, List.getD_cons_succ,
          List.drop_succ_cons, List.drop_zero, ihs]
        by_cases ha : a = 0xf0 + ch / 262144
        · by_cases hb : b = 0x80 + ch / 4096 % 64
          · by_cases hc : c = 0x80 + ch / 64 % 64
            · by_cases hd : d = 0x80 + ch % 64
              · subst ha hb hc hd; simp
              · simp [hd, Ne.symm hd]
            · simp [hc, Ne.symm hc]
          · simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]

/-! ## Length bounds behind the two shortcuts -/

theorem enc_len (c : Nat) : 1 ≤ (PyLean.UnicodeObj.utf8EncodeChar c).length ∧
    (PyLean.UnicodeObj.utf8EncodeChar c).length ≤ 4 ∧
    (0x80 ≤ c → 2 ≤ (PyLean.UnicodeObj.utf8EncodeChar c).length) := by
  unfold PyLean.UnicodeObj.utf8EncodeChar
  split
  · simp; omega
  · split
    · simp
    · split <;> simp

theorem utf8Bytes_len (s : Str) : s.length ≤ (utf8Bytes s).length ∧
    (utf8Bytes s).length ≤ 4 * s.length ∧
    ((∃ c ∈ s, 0x80 ≤ c) → s.length < (utf8Bytes s).length) := by
  induction s with
  | nil => simp [utf8Bytes]
  | cons c cs ih =>
    rw [utf8Bytes_cons, List.length_append, List.length_cons]
    obtain ⟨e1, e2, e3⟩ := enc_len c
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨x, hx, hx8⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · have := e3 hx8; omega
    · have := i3 ⟨x, hx, hx8⟩; omega

theorem utf8Bytes_ascii (s : Str) (h : ∀ c ∈ s, c < 0x80) : utf8Bytes s = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    rw [utf8Bytes_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have : c < 0x80 := h c (by simp)
    simp [PyLean.UnicodeObj.utf8EncodeChar, this]

theorem noSurr_ascii (s : Str) (h : ∀ c ∈ s, c < 0x80) : noSurr s = true := by
  simp only [noSurr, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  intro c hc
  have := h c hc
  simp [CmpApi.isSurrogate]; omega

/-- The `memcmp` branches: `size == len && memcmp(u, str, len) == 0`, for a buffer `str` that
holds at least `size` bytes when `size ≥ 0`. -/
theorem memeq (u str : List Nat) (size : Int) (hsz : 0 ≤ size → size ≤ str.length) :
    (decide (size = (u.length : Int)) && decide (memcmp u str u.length = 0)) =
      (decide (0 ≤ size) && decide (u = str.take size.toNat)) := by
  by_cases he : size = (u.length : Int)
  · have h0 : 0 ≤ size := by omega
    have hl := hsz h0
    have ht : size.toNat = u.length := by omega
    rw [memcmp_take, ht]
    have hlt : (str.take u.length).length = u.length := by simp; omega
    have := memcmp_zero_iff (a := u) (b := str.take u.length) (n := u.length) rfl hlt
    simp [he, this]
  · simp only [he, decide_false, Bool.false_and]
    by_cases h0 : 0 ≤ size
    · have hl := hsz h0
      have : u ≠ str.take size.toNat := by
        intro e
        have := congrArg List.length e
        simp at this
        omega
      simp [this]
    · simp [h0]

/-- `PyUnicode_EqualToUTF8AndSize(unicode, str, size)` (:11175-11242), its whole body, and
`PyUnicode_EqualToUTF8(unicode, str)` (:11169-11172), for every string of every kind and every
byte buffer: 1 exactly when `size` is not negative, the string has no surrogate, and its UTF-8
form is the first `size` bytes of `str` (for `PyUnicode_EqualToUTF8`: the bytes before the first
NUL, so a string holding a NUL never compares equal), whichever of the ASCII `memcmp`, the
cached-UTF-8 `memcmp` or the bit-by-bit loop (after its two length shortcuts) answers. Invalid or
truncated UTF-8 in `str` (lone continuation bytes, overlong forms, encoded surrogates, a sequence
cut by `size`) never equals.

Type invariants: `Str.Valid`; the UTF-8 cache is NULL or the strict UTF-8 form, which exists only
without surrogates; `size` is a `Py_ssize_t` (`-2^63 ≤ size < 2^63`); a string or C string is
shorter than 2^61 characters (x86-64 addresses at most 2^57 bytes). Documented precondition:
`str` holds at least `size` bytes (and is NUL-terminated for `PyUnicode_EqualToUTF8`).

Wrong functions this rejects on 3.15.2 (through `_testlimitedcapi`): encoding surrogates with
`surrogatepass` (`('\ud800', b'\xed\xa0\x80', 3)` is 0), ignoring `size` (`('a', b'ab', 1)` is
1), trusting a negative `size` as `(size_t)` (`('a', b'a', -1)` is 0), comparing code points with
the bytes (`('\xe9', b'\xe9', 1)` is 0, `('\xe9', b'\xc3\xa9', 2)` is 1), `fun _ => 0`, and for
`PyUnicode_EqualToUTF8`, reading past the first NUL (`('a', b'a\0b')` is 1, `('a\0b', b'a\0b')`
is 0). -/
def EqualToUtf8Exact : Prop :=
  (∀ (s : Str) (cache : Option (List Nat)) (str : List Nat) (size : Int),
    Str.Valid s → s.length < 2 ^ 61 →
    (cache = none ∨ (noSurr s = true ∧ cache = some (utf8Bytes s))) →
    -(2 ^ 63) ≤ size → size < 2 ^ 63 →
    (0 ≤ size → size ≤ str.length) →
    equalToUtf8AndSize s cache str size =
      (decide (0 ≤ size) && noSurr s && decide (utf8Bytes s = str.take size.toNat))) ∧
  (∀ (s : Str) (cache : Option (List Nat)) (cs : List Nat),
    Str.Valid s → s.length < 2 ^ 61 → cs.length < 2 ^ 61 →
    (cache = none ∨ (noSurr s = true ∧ cache = some (utf8Bytes s))) →
    equalToUtf8 s cache cs = (noSurr s && decide (utf8Bytes s = cz cs)))

theorem equalToUtf8AndSize_spec (s : Str) (cache : Option (List Nat)) (str : List Nat)
    (size : Int) (hs : Str.Valid s) (hlen : s.length < 2 ^ 61)
    (hc : cache = none ∨ (noSurr s = true ∧ cache = some (utf8Bytes s)))
    (hlo : -(2 ^ 63) ≤ size) (hhi : size < 2 ^ 63) (hsz : 0 ≤ size → size ≤ str.length) :
    equalToUtf8AndSize s cache str size =
      (decide (0 ≤ size) && noSurr s && decide (utf8Bytes s = str.take size.toNat)) := by
  have hs' : ∀ c ∈ s, c ≤ 0x10FFFF := hs
  unfold equalToUtf8AndSize
  by_cases ha : isAsciiS s = true
  · have hall := (isAscii_iff s).1 ha
    rw [if_pos ha, dataBytes_one hs (kindWidth_ascii ha), noSurr_ascii s hall,
      utf8Bytes_ascii s hall]
    simp only [Bool.and_true]
    exact memeq s str size hsz
  · rw [if_neg ha]
    have hwide : ∃ c ∈ s, 0x80 ≤ c := by
      have : ¬ ∀ x ∈ s, x < 128 := fun h => ha ((isAscii_iff s).2 h)
      simp only [Classical.not_forall] at this
      obtain ⟨x, hx, hlt⟩ := this
      exact ⟨x, hx, by omega⟩
    obtain ⟨l1, l2, l3⟩ := utf8Bytes_len s
    have l3 := l3 hwide
    rcases hc with rfl | ⟨hns, rfl⟩
    · simp only
      by_cases h0 : 0 ≤ size
      · have hT : toSizeT size = size.toNat := by
          unfold toSizeT; rw [Int.emod_eq_of_lt h0 (by omega)]
        rw [hT]
        have hl := hsz h0
        split
        · rename_i hcut
          have hne : utf8Bytes s ≠ str.take size.toNat := by
            intro e
            have := congrArg List.length e
            simp at this
            omega
          simp [hne]
        · rw [eqUtf8Loop_spec s hs']
          simp [h0]
      · have hT : toSizeT size = (size + 2 ^ 64).toNat := by
          unfold toSizeT
          rw [show size = (size + 2 ^ 64) + (-1) * 2 ^ 64 by omega, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        rw [hT, if_pos (Or.inr (by omega))]
        simp [h0]
    · simp only
      rw [hns, Bool.and_true]
      exact memeq (utf8Bytes s) str size hsz

theorem equalToUtf8Exact_proven : EqualToUtf8Exact := by
  refine ⟨fun s cache str size hs hlen hc hlo hhi hsz =>
    equalToUtf8AndSize_spec s cache str size hs hlen hc hlo hhi hsz, ?_⟩
  intro s cache cs hs hlen hcl hc
  unfold equalToUtf8
  have hle : strlen cs ≤ cs.length := by
    rw [strlen_eq]; unfold cz; exact (List.takeWhile_sublist _).length_le
  rw [equalToUtf8AndSize_spec s cache cs (strlen cs) hs hlen hc (by omega) (by omega)
    (fun _ => by omega)]
  simp only [Int.toNat_natCast, take_strlen]
  simp

end PyLean.UnicodeObj.CmpApi
