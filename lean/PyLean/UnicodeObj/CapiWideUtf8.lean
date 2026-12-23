import PyLean.UnicodeObj.CapiWideProps

/-!
Whole-body properties of the UTF-8 export of `CapiWide` (`unicode_ensure_utf8`,
`PyUnicode_AsUTF8AndSize`, `PyUnicode_AsUTF8`, `_PyUnicode_AsUTF8NoNUL`, Objects/unicodeobject.c
:4149-4203) of `PyUnicodeWriter_WriteUCS4` (:2270-2330) and of `encode_wstr_utf8` (:14806-14820), CPython
3.15.2.
-/

namespace PyLean.UnicodeObj.CapiWide

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew

/-! ## Lemmas -/

/-- What `PyUnicode_AsUTF8AndSize` gives for a `str`, whatever the cache state: the characters of an
ASCII string, else what `unicode_fill_utf8` computes (which the cache, when filled, holds). -/
theorem asU8_r (s : Str) (filled psize : Bool) :
    (asUtf8AndSize (.str s filled) psize).r =
        (if canonicalKind s = .ascii then .ok s else unicodeFillUtf8 s) ∧
    (asUtf8AndSize (.str s filled) psize).psize =
        (if psize then some (match (if canonicalKind s = .ascii then .ok s else unicodeFillUtf8 s :
          Py Bytes) with
          | .ok b => (b.length : Int)
          | .error _ => -1) else none) := by
  unfold asUtf8AndSize ensureUtf8 utf8CacheOf
  by_cases ha : canonicalKind s = .ascii
  · simp [ha]
  · cases hf : unicodeFillUtf8 s with
    | ok b => cases filled <;> cases psize <;> simp [ha, hf]
    | error e => cases filled <;> cases psize <;> simp [ha, hf]

theorem flat_ascii (s : Str) (h : ∀ c ∈ s, c < 128) : s.flatMap specUtf8 = s := by
  induction s with
  | nil => rfl
  | cons c t ih =>
    rw [List.flatMap_cons, ih (fun x hx => h x (by simp [hx]))]
    have hc := h c (by simp)
    unfold specUtf8
    rw [if_pos (by omega)]
    rfl

theorem sur_not_ascii (pre : Str) (c : Nat) (r : Str) (hc : isSurrogate c = true) :
    canonicalKind (pre ++ c :: r) ≠ .ascii := by
  intro h
  have h1 := canon_ascii _ h
  have h2 := le_mco (show c ∈ pre ++ c :: r by simp)
  unfold isSurrogate at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  omega

theorem sur_split (s : Str) :
    (∀ c ∈ s, isSurrogate c = false) ∨
      ∃ pre c r, s = pre ++ c :: r ∧ (∀ x ∈ pre, isSurrogate x = false) ∧ isSurrogate c = true := by
  induction s with
  | nil => left; simp
  | cons x xs ih =>
    by_cases hx : isSurrogate x = true
    · right; exact ⟨[], x, xs, rfl, by simp, hx⟩
    · rcases ih with h | ⟨pre, c, r, he, hp, hc⟩
      · left
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · simpa using hx
        · exact h c hc
      · right
        refine ⟨x :: pre, c, r, by simp [he], ?_, hc⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · simpa using hx
        · exact hp y hy

theorem spec_zero (c : Nat) : 0 ∈ specUtf8 c ↔ c = 0 := by
  unfold specUtf8
  by_cases h1 : c < 2 ^ 7
  · rw [if_pos h1]; simp [eq_comm]
  · rw [if_neg h1]
    constructor
    · intro h
      exfalso
      split at h <;> (try split at h) <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h <;> omega
    · intro h; omega

theorem zero_flat (s : Str) : 0 ∈ s.flatMap specUtf8 ↔ 0 ∈ s := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [spec_zero] at h
    exact h ▸ hc
  · intro h
    exact ⟨0, h, (spec_zero 0).2 rfl⟩

theorem tw_all (b : List Nat) : (b.takeWhile (· ≠ 0)).length = b.length ↔ 0 ∉ b := by
  induction b with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · rw [List.takeWhile_cons_of_pos (by simpa using hx), List.length_cons, List.length_cons,
        Nat.add_right_cancel_iff, ih]
      have hx' : (0 : Nat) ≠ x := fun h => hx h.symm
      simp [hx']

/-! ## `PyUnicode_AsUTF8AndSize` -/

/-- `PyUnicode_AsUTF8AndSize(unicode, psize)`, with `unicode_ensure_utf8`, for every object, every
state of the UTF-8 cache and both `psize` pointer states: a non-`str` is `TypeError('bad argument
type for built-in operation')` with `*psize = -1`; a `str` with no surrogate gives Table 3-6 of
each character (an ASCII string its own characters, without encoding) and `*psize` its length, or
`MemoryError` above `PY_SSIZE_T_MAX / max_char_size` characters for one that is not ASCII; a `str`
with a surrogate gives the strict `UnicodeEncodeError('utf-8', s, p, e, 'surrogates not allowed')`,
`p` the first surrogate and `e` the end of its run, and `*psize = -1`, every time (a failed fill
leaves no cache); and the result is always what `PyUnicode_AsUTF8String(unicode)` returns, bytes or
exception. No hypothesis. -/
def AsUtf8AndSizeExact : Prop :=
  (∀ psize : Bool, (asUtf8AndSize .nonStr psize).r = .error badArgument ∧
      (asUtf8AndSize .nonStr psize).psize = if psize then some (-1) else none) ∧
  (∀ (s : Str) (filled psize : Bool), (∀ c ∈ s, isSurrogate c = false) →
    (asUtf8AndSize (.str s filled) psize).r =
        (if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError
         else .ok (s.flatMap specUtf8)) ∧
    (asUtf8AndSize (.str s filled) psize).psize =
        (if psize then some (if canonicalKind s ≠ .ascii ∧ u8TooBig s then -1
          else ((s.flatMap specUtf8).length : Int)) else none)) ∧
  (∀ (pre : Str) (c : Nat) (r : Str) (filled psize : Bool), (∀ x ∈ pre, isSurrogate x = false) →
    isSurrogate c = true →
    (asUtf8AndSize (.str (pre ++ c :: r) filled) psize).r =
        (if u8TooBig (pre ++ c :: r) then .error wideMemoryError
         else .error (encodeError "utf-8" (pre ++ c :: r) pre.length
          (pre.length + 1 + surRunLen r) "surrogates not allowed")) ∧
    (asUtf8AndSize (.str (pre ++ c :: r) filled) psize).psize =
        if psize then some (-1) else none) ∧
  (∀ (s : Str) (filled psize : Bool),
    (asUtf8AndSize (.str s filled) psize).r = asUtf8String (.str s filled) (s.length + 1))

theorem asU8_clean (s : Str) (filled psize : Bool) (hs : ∀ c ∈ s, isSurrogate c = false) :
    (asUtf8AndSize (.str s filled) psize).r =
        (if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError
         else .ok (s.flatMap specUtf8)) ∧
    (asUtf8AndSize (.str s filled) psize).psize =
        (if psize then some (if canonicalKind s ≠ .ascii ∧ u8TooBig s then -1
          else ((s.flatMap specUtf8).length : Int)) else none) := by
  obtain ⟨h1, h2⟩ := asU8_r s filled psize
  rw [h1, h2]
  by_cases ha : canonicalKind s = .ascii
  · have hf := flat_ascii s (fun c hc => Nat.lt_of_le_of_lt (le_mco hc) (canon_ascii s ha))
    simp [ha, hf]
  · rw [utf8FillUtf8_proven.1 s hs]
    by_cases ht : u8TooBig s = true
    · simp [ha, ht]
    · simp [ha, ht]

theorem asU8_sur (pre : Str) (c : Nat) (r : Str) (filled psize : Bool)
    (hpre : ∀ x ∈ pre, isSurrogate x = false) (hc : isSurrogate c = true) :
    (asUtf8AndSize (.str (pre ++ c :: r) filled) psize).r =
        (if u8TooBig (pre ++ c :: r) then .error wideMemoryError
         else .error (encodeError "utf-8" (pre ++ c :: r) pre.length
          (pre.length + 1 + surRunLen r) "surrogates not allowed")) ∧
    (asUtf8AndSize (.str (pre ++ c :: r) filled) psize).psize =
        if psize then some (-1) else none := by
  obtain ⟨h1, h2⟩ := asU8_r (pre ++ c :: r) filled psize
  have ha := sur_not_ascii pre c r hc
  by_cases ht : u8TooBig (pre ++ c :: r) = true
  · cases psize <;> simp [h1, h2, ha, fill_sur pre c r hpre hc, ht]
  · cases psize <;> simp [h1, h2, ha, fill_sur pre c r hpre hc, ht]

theorem asUtf8AndSizeExact_proven : AsUtf8AndSizeExact := by
  refine ⟨fun psize => ⟨rfl, rfl⟩, asU8_clean, asU8_sur, ?_⟩
  intro s filled psize
  rcases sur_split s with hs | ⟨pre, c, r, rfl, hpre, hc⟩
  · rw [(asU8_clean s filled psize hs).1,
      utf8EncodeStrict_proven.2.1 s filled (s.length + 1) (by omega) hs]
  · rw [(asU8_sur pre c r filled psize hpre hc).1,
      utf8EncodeStrict_proven.1 pre c r filled _ hpre hc (by simp; omega)]

/-! ## `PyUnicode_AsUTF8` -/

/-- `PyUnicode_AsUTF8(unicode)` passes `psize` NULL, so nothing is written there, and returns, for
every object and cache state, exactly what `PyUnicode_AsUTF8String(unicode)` returns: Table 3-6
for a `str` with no surrogate (or `MemoryError`), the strict `UnicodeEncodeError` at the first
surrogate, `TypeError` for a non-`str`. No hypothesis. -/
def AsUtf8Exact : Prop :=
  ∀ a : U8Arg, (asUtf8 a).psize = none ∧
    (asUtf8 a).r = match a with
      | .nonStr => asUtf8String .nonStr 0
      | .str s filled => asUtf8String (.str s filled) (s.length + 1)

theorem asUtf8Exact_proven : AsUtf8Exact := by
  intro a
  cases a with
  | nonStr => exact ⟨rfl, rfl⟩
  | str s filled =>
    refine ⟨?_, asUtf8AndSizeExact_proven.2.2.2 s filled false⟩
    simp [asUtf8, (asU8_r s filled false).2]

/-! ## `_PyUnicode_AsUTF8NoNUL` -/

/-- `_PyUnicode_AsUTF8NoNUL(unicode)`, for every object and cache state: the result of
`PyUnicode_AsUTF8String(unicode)` (bytes or exception, so `TypeError`, `MemoryError` or the strict
`UnicodeEncodeError` pass through), except that bytes holding a NUL are refused with
`ValueError('embedded null character')`; for a `str` with no surrogate that is not refused for its
size, that is exactly when the string holds U+0000 (no other character's UTF-8 has a zero byte). No
hypothesis. -/
def AsUtf8NoNULExact : Prop :=
  (∀ a : U8Arg, (asUtf8NoNUL a).1 =
    match (match a with
      | .nonStr => asUtf8String .nonStr 0
      | .str s filled => asUtf8String (.str s filled) (s.length + 1)) with
    | .error e => .error e
    | .ok b => if 0 ∈ b then .error (.valueError "embedded null character") else .ok b) ∧
  (∀ (s : Str) (filled : Bool), (∀ c ∈ s, isSurrogate c = false) →
    ¬ (canonicalKind s ≠ .ascii ∧ u8TooBig s) →
    (asUtf8NoNUL (.str s filled)).1 =
      if 0 ∈ s then .error (.valueError "embedded null character") else .ok (s.flatMap specUtf8))

theorem noNUL_eq (a : U8Arg) : (asUtf8NoNUL a).1 =
    match (asUtf8AndSize a true).r with
    | .error e => .error e
    | .ok b => if 0 ∈ b then .error (.valueError "embedded null character") else .ok b := by
  unfold asUtf8NoNUL
  cases a with
  | nonStr => rfl
  | str s filled =>
    obtain ⟨h1, h2⟩ := asU8_r s filled true
    simp only
    rw [h2]
    generalize hR : (if canonicalKind s = .ascii then .ok s else unicodeFillUtf8 s : Py Bytes) = R
      at h1 ⊢
    cases R with
    | error e => rw [h1]
    | ok b =>
      rw [h1]
      simp only [↓reduceIte, Option.getD_some]
      by_cases h0 : (0 : Nat) ∈ b
      · have : ¬ (b.takeWhile (· ≠ 0)).length = b.length := fun h => (tw_all b).1 h h0
        have : ¬ ((b.takeWhile (· ≠ 0)).length : Int) = (b.length : Int) := by omega
        simp only [ne_eq, decide_not] at this
        simp [this, h0]
      · have : (b.takeWhile (· ≠ 0)).length = b.length := (tw_all b).2 h0
        simp only [ne_eq, decide_not] at this
        simp [this, h0]

theorem asUtf8NoNULExact_proven : AsUtf8NoNULExact := by
  refine ⟨?_, ?_⟩
  · intro a
    rw [noNUL_eq]
    cases a with
    | nonStr => rfl
    | str s filled => rw [asUtf8AndSizeExact_proven.2.2.2 s filled true]
  · intro s filled hs hm
    rw [noNUL_eq, (asU8_clean s filled true hs).1, if_neg hm]
    simp only [zero_flat]

/-! ## `PyUnicodeWriter_WriteUCS4` -/

/-- `PyUnicodeWriter_WriteUCS4(writer, str, size)` in a release build, for every writer (with the
capacity invariant `CapValue`, kept by every operation, `WriterCapValue`), every array and every
`Py_ssize_t` size: a negative size raises `ValueError('size must be positive')` and leaves the
writer as it was; otherwise it returns 0 and appends exactly the first `size` units, widening the
buffer to the kind of their largest (nothing for size 0), which for units in range is what writing
them one by one with `PyUnicodeWriter_WriteChar` does; units above U+10FFFF are appended too, not
refused (gh-158445: only a `Py_DEBUG` build checks). No hypothesis beyond the invariant. -/
def WriteUCS4Exact : Prop :=
  ∀ (w : UWriter) (s : Str) (size : Int), CapValue w.cap →
    (size < 0 → applyOp w (.ucs4 s size) = (w, .error (.valueError "size must be positive"))) ∧
    (0 ≤ size → (applyOp w (.ucs4 s size)).2 = .ok 0 ∧
      (applyOp w (.ucs4 s size)).1 = wExpect w (s.take size.toNat) ∧
      ((∀ c ∈ s.take size.toNat, c ≤ maxUnicode) →
        (applyOp w (.ucs4 s size)).1 = (runOps w ((s.take size.toNat).map .char)).1))

theorem writeUCS4Exact_proven : WriteUCS4Exact := by
  intro w s size hc
  have hpart : 0 ≤ size → (applyOp w (.ucs4 s size)).2 = .ok 0 ∧
      (applyOp w (.ucs4 s size)).1 = wExpect w (s.take size.toNat) := by
    intro h0
    simp only [applyOp, writeUCS4, if_neg (by omega : ¬ size < 0)]
    split
    · next he => exact ⟨rfl, by simp [wExpect, he]⟩
    · next he => exact ⟨rfl, write_part_eq hc he⟩
  refine ⟨fun hn => by simp [applyOp, writeUCS4, hn], fun h0 => ⟨(hpart h0).1, (hpart h0).2, ?_⟩⟩
  intro hv
  rw [(hpart h0).2, chars_run hc hv]

/-! ## `encode_wstr_utf8` -/

/-- `encode_wstr_utf8(wstr, str, name)`, for every `wchar_t` string of code points (the
`assert(ch <= MAX_UNICODE)` of `_Py_EncodeUTF8Ex`, :5696; its callers pass configuration strings
decoded from bytes), every name and both outcomes of the allocator: `MemoryError` above
`PY_SSIZE_T_MAX / 4 - 1` characters or when the allocation fails; otherwise, of the characters before
the first NUL, `RuntimeError('cannot encode <name>')` if one is a surrogate, else Table 3-6 of each
and a NUL. -/
def EncodeWstrUtf8Exact : Prop :=
  ∀ (wstr : List Nat) (name : String) (mallocOk : Bool), (∀ c ∈ wstr, c ≤ maxUnicode) →
    let t := wstr.takeWhile (· != 0)
    encodeWstrUtf8 wstr name mallocOk =
      if ssizeMax / 4 - 1 < (t.length : Int) ∨ mallocOk = false then .error memoryError
      else if t.any isSurrogate then .error (.named "RuntimeError" s!"cannot encode {name}")
      else .ok (t.flatMap specUtf8 ++ [0])

theorem encodeWstrUtf8Exact_proven : EncodeWstrUtf8Exact := by
  intro wstr name ok hv
  dsimp only
  have E := utf8ExEncode_proven wstr .strict hv
  have hse : (ErrHandler.strict == ErrHandler.surrogateescape) = false := by decide
  have hsp : (ErrHandler.strict == ErrHandler.surrogatepass) = false := by decide
  simp only [hse, hsp] at E
  have E1 := (E.1 (Or.inl trivial))
  unfold encodeWstrUtf8
  by_cases hb : ssizeMax / 4 - 1 < ((wstr.takeWhile (· != 0)).length : Int)
  · rw [E1.1 hb]; simp [hb]
  have E2 := E1.2 (by omega)
  rcases sur_split (wstr.takeWhile (· != 0)) with hs | ⟨pre, c, r, ht, hpre, hc⟩
  · have hn : ∀ c ∈ wstr.takeWhile (· != 0), exChar false false c ≠ none := by
      intro c hc'; simp [exChar, hs c hc']
    rw [E2.1 hn]
    have hany : (wstr.takeWhile (· != 0)).any isSurrogate = false := by
      rw [List.any_eq_false]; intro c hc'; simp [hs c hc']
    have hflat : (wstr.takeWhile (· != 0)).flatMap (fun c => (exChar false false c).getD []) =
        (wstr.takeWhile (· != 0)).flatMap specUtf8 := by
      exact flatMap_congr' (fun c hc' => by simp [exChar, hs c hc'])
    rw [hflat]
    cases ok <;> simp [hb, hany]
  · have hp : ∀ x ∈ pre, exChar false false x ≠ none := by
      intro x hx; simp [exChar, hpre x hx]
    have hcn : exChar false false c = none := by simp [exChar, hc]
    rw [E2.2 pre c r ht hp hcn]
    have hany : (wstr.takeWhile (· != 0)).any isSurrogate = true := by
      rw [ht, List.any_eq_true]; exact ⟨c, by simp, hc⟩
    cases ok <;> simp [hb, hany]

end PyLean.UnicodeObj.CapiWide
