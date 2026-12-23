import PyLean.UnicodeObj.CapiNew

/-!
Whole-body properties of the constructors and copies of `CapiNew` (Objects/unicodeobject.c,
CPython 3.15.2). Each theorem states, for every input, exactly what the function returns: the
refusals in the source's order, the kind of the result, and the characters it holds.
-/

namespace PyLean.UnicodeObj.CapiNew

open PyLean PyLean.UnicodeObj

/-! ## Lemmas -/

theorem fmax_ge (s : Str) : ∀ a, a ≤ s.foldl max a := by
  induction s with
  | nil => intro a; exact Nat.le_refl a
  | cons x xs ih => intro a; simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left a x) (ih _)

theorem fmax_mem (s : Str) : ∀ a c, c ∈ s → c ≤ s.foldl max a := by
  induction s with
  | nil => intro a c h; cases h
  | cons x xs ih =>
    intro a c h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a c) (fmax_ge xs _)
    · exact ih _ _ h

theorem fmax_le (s : Str) : ∀ a m, a ≤ m → (∀ c ∈ s, c ≤ m) → s.foldl max a ≤ m := by
  induction s with
  | nil => intro a m ha _; exact ha
  | cons x xs ih =>
    intro a m ha h
    simp only [List.foldl_cons]
    exact ih _ _ (Nat.max_le.mpr ⟨ha, h x (by simp)⟩) (fun c hc => h c (by simp [hc]))

theorem le_mco {s : Str} {c : Nat} (h : c ∈ s) : c ≤ maxCharOf s := fmax_mem s 0 c h

theorem mco_le {s : Str} {m : Nat} (h : ∀ c ∈ s, c ≤ m) : maxCharOf s ≤ m :=
  fmax_le s 0 m (Nat.zero_le _) h

theorem kindOfMax_capOf (k : Kind) : kindOfMax (capOf k) = k := by cases k <;> decide

theorem kindOfMax_kmax (k : Kind) : kindOfMax k.maxChar = k := by cases k <;> decide

theorem kmax_le (k : Kind) : k.maxChar ≤ maxUnicode := by cases k <;> decide

theorem findMaxLimit_kind (u : Str) : kindOfMax (findMaxLimit u) = canonicalKind u :=
  kindOfMax_capOf _

theorem findMaxLimit_cases (u : Str) :
    (maxCharOf u < 128 ∧ findMaxLimit u = 127) ∨
    (128 ≤ maxCharOf u ∧ maxCharOf u < 256 ∧ findMaxLimit u = 255) ∨
    (256 ≤ maxCharOf u ∧ maxCharOf u < 65536 ∧ findMaxLimit u = 65535) ∨
    (65536 ≤ maxCharOf u ∧ findMaxLimit u = 0x10ffff) := by
  have e : findMaxLimit u = capOf (kindOfMax (maxCharOf u)) := rfl
  rw [e]
  unfold kindOfMax
  by_cases h1 : maxCharOf u < 128
  · left; rw [if_pos h1]; exact ⟨h1, rfl⟩
  rw [if_neg h1]
  by_cases h2 : maxCharOf u < 256
  · right; left; rw [if_pos h2]; exact ⟨by omega, h2, rfl⟩
  rw [if_neg h2]
  by_cases h3 : maxCharOf u < 65536
  · right; right; left; rw [if_pos h3]; exact ⟨by omega, h3, rfl⟩
  · right; right; right; rw [if_neg h3]; exact ⟨by omega, rfl⟩

theorem findMaxLimit_lt256 (u : Str) : findMaxLimit u < 256 ↔ maxCharOf u < 256 := by
  have := findMaxLimit_cases u; omega

theorem findMaxLimit_lt65536 (u : Str) : findMaxLimit u < 65536 ↔ maxCharOf u < 65536 := by
  have := findMaxLimit_cases u; omega

theorem findMaxLimit_le (u : Str) : findMaxLimit u ≤ maxUnicode := by
  have := findMaxLimit_cases u; unfold maxUnicode; omega

theorem map_mod_id (l : Str) (m : Nat) (h : ∀ c ∈ l, c < m) : l.map (· % m) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [Nat.mod_eq_of_lt (h x (by simp)), ih (fun c hc => h c (by simp [hc]))]

/-- `fits` is the negation of `PyUnicode_New`'s size check (:1325). -/
theorem fits_iff (k : Kind) (size : Int) :
    fits k size = true ↔ ¬ (size > (ssizeMax - structSizeOf k) / (k.width : Int) - 1) := by
  unfold fits
  rw [decide_eq_true_iff]
  cases k <;> simp only [structSizeOf, Kind.width, compactStructSize, asciiStructSize, ssizeMax] <;> omega

theorem not_fits (k : Kind) (size : Int) (h : ¬ fits k size = true) :
    size > (ssizeMax - structSizeOf k) / (k.width : Int) - 1 :=
  Decidable.of_not_not (mt (fits_iff k size).mpr h)

theorem newKindSizes_eq (m : Nat) : newKindSizes m =
    if m > maxUnicode then .error invalidMaxErr
    else .ok (kindOfMax m, ((kindOfMax m).width : Int), structSizeOf (kindOfMax m)) := by
  unfold newKindSizes kindOfMax
  by_cases h1 : m < 128
  · have : ¬ m > maxUnicode := by unfold maxUnicode; omega
    simp only [h1, this, ↓reduceIte]; rfl
  by_cases h2 : m < 256
  · have : ¬ m > maxUnicode := by unfold maxUnicode; omega
    simp only [h1, h2, this, ↓reduceIte]; rfl
  by_cases h3 : m < 65536
  · have : ¬ m > maxUnicode := by unfold maxUnicode; omega
    simp only [h1, h2, h3, this, ↓reduceIte]; rfl
  by_cases h4 : m > maxUnicode
  · simp only [h1, h2, h3, h4, ↓reduceIte]
  · simp only [h1, h2, h3, h4, ↓reduceIte]; rfl

theorem newSizes_eq (m : Nat) : newSizes m = (((kindOfMax m).width : Int), structSizeOf (kindOfMax m)) := by
  unfold newSizes kindOfMax
  by_cases h1 : m < 128
  · simp only [h1, ↓reduceIte]; rfl
  by_cases h2 : m < 256
  · simp only [h1, h2, ↓reduceIte]; rfl
  by_cases h3 : m < 65536
  · simp only [h1, h2, h3, ↓reduceIte]; rfl
  · simp only [h1, h2, h3, ↓reduceIte]; rfl

/-- The size check of `PyUnicode_New` (`pyUnicodeNew`, the shared model of :1278-1329) for a
non-empty string and a valid `maxchar`. -/
theorem pyUnicodeNew_eq (size : Int) (m : Nat) (hs : 0 < size) (hm : m ≤ maxUnicode) :
    pyUnicodeNew size m = if fits (kindOfMax m) size then .ok () else .error memoryError := by
  have h0 : ¬ size = 0 := by omega
  have hn : ¬ size < 0 := by omega
  have hm' : ¬ (m ≥ 65536 ∧ m > maxUnicode) := by omega
  unfold pyUnicodeNew
  rw [newSizes_eq]
  simp only [h0, hn, hm', ↓reduceIte]
  by_cases hf : fits (kindOfMax m) size = true
  · have hc := (fits_iff _ _).mp hf
    simp only [hc, hf, ↓reduceIte]
  · have hc := not_fits _ _ hf
    simp only [Bool.not_eq_true] at hf
    simp only [hc, hf, ↓reduceIte, Bool.false_eq_true]

/-! ## `PyUnicode_New` -/

/-- `PyUnicode_New(size, maxchar)`, for every `Py_ssize_t` size, every `Py_UCS4` maxchar and both
outcomes of `PyObject_Malloc`: size 0 gives the empty singleton whatever `maxchar` is; then a
`maxchar` above U+10FFFF is refused before the size is looked at; then a negative size; then a new
string of the kind chosen at the boundaries 128, 256 and 65536 (`kindOfMax`), exactly when its
`struct_size + (size + 1) * char_size` bytes fit in `Py_ssize_t` and the allocation succeeds, and
`MemoryError` otherwise. No hypothesis. -/
def NewExact : Prop :=
  ∀ (size : Int) (maxchar : Nat) (mallocOk : Bool),
    pyNew size maxchar mallocOk =
      if size = 0 then .ok .empty
      else if maxchar > maxUnicode then .error invalidMaxErr
      else if size < 0 then .error negSizeErr
      else if fits (kindOfMax maxchar) size ∧ mallocOk = true then
        .ok (.alloc (kindOfMax maxchar) size.toNat)
      else .error memoryError

theorem newExact_proven : NewExact := by
  intro size m ok
  unfold pyNew
  by_cases h0 : size = 0
  · simp only [h0, ↓reduceIte]
  rw [newKindSizes_eq]
  by_cases hm : m > maxUnicode
  · simp only [h0, hm, ↓reduceIte]
  simp only [h0, hm, ↓reduceIte]
  by_cases hn : size < 0
  · simp only [hn, ↓reduceIte]
  simp only [hn, ↓reduceIte]
  by_cases hf : fits (kindOfMax m) size = true
  · have hc := (fits_iff _ _).mp hf
    simp only [hc, hf, ↓reduceIte, true_and]
    cases ok <;> rfl
  · have hc := not_fits _ _ hf
    simp only [hc, hf, ↓reduceIte, false_and, Bool.false_eq_true]

/-- `pyNew` for a non-empty size and a valid `maxchar`. -/
theorem pyNew_pos (size : Int) (m : Nat) (ok : Bool) (hs : 0 < size) (hm : m ≤ maxUnicode) :
    pyNew size m ok = if fits (kindOfMax m) size ∧ ok = true then
      .ok (.alloc (kindOfMax m) size.toNat) else .error memoryError := by
  rw [newExact_proven]
  have h0 : ¬ size = 0 := by omega
  have h1 : ¬ m > maxUnicode := by omega
  have h2 : ¬ size < 0 := by omega
  simp only [h0, h1, h2, ↓reduceIte]

/-! ## Decoding constructors -/

/-- The strict UTF-8 decoder as a plain loop (`utf8DecodeX`, the decoder model the codec entries
are proven against), with the result in the canonical kind of its text. -/
def decSpec (b : Bytes) (fuel : Nat) : Py (Str × Kind) :=
  match utf8DecodeX b (.std .strict) false fuel with
  | .ok (s, _) => .ok (s, canonicalKind s)
  | .error e => .error e

theorem strictDecode_spec (b : Bytes) (fuel : Nat) (h : b.length < fuel) :
    strictDecode b fuel = decSpec b fuel := by
  have h2 := decodeUtf8Spec_proven b (.std .strict) true false fuel h (fun _ => rfl)
  unfold strictDecode decSpec
  rcases hd : utf8DecodeX b (.std .strict) false fuel with e | ⟨s, n⟩
  · simp only [hd] at h2; rw [h2]
  · simp only [hd] at h2; rw [h2]

/-- `decodeUtf8Sized` when it reads: for `0 <= size <= PY_SSIZE_T_MAX - 56` and a buffer holding
`size` bytes, the strict decoder over exactly those bytes (the size-0 and one-ASCII-byte exits give
what the decoder gives). -/
theorem decodeUtf8Sized_read (s : Bytes) (size : Int) (fuel : Nat) (h0 : 0 ≤ size)
    (hm : ¬ ssizeMax - compactStructSize < size) (hb : size ≤ s.length) :
    decodeUtf8Sized s size fuel = strictDecode (s.take size.toNat) fuel := by
  unfold decodeUtf8Sized
  by_cases e0 : size = 0
  · subst e0; simp [strictDecode, unicodeDecodeUtf8]
  rw [if_neg e0]
  by_cases e1 : size = 1 ∧ s.getD 0 0 < 128
  · rw [if_pos e1]
    obtain ⟨e1, hc⟩ := e1
    subst e1
    match s, hb with
    | c :: _, _ =>
      simp only [List.getD_cons_zero] at hc
      simp [strictDecode, unicodeDecodeUtf8, hc]
  · rw [if_neg e1, if_neg hm]

/-- `PyUnicode_FromStringAndSize(u, size)`, for every buffer (or `NULL`) and every `Py_ssize_t`
size: a negative size is refused first (`SystemError`, even with `NULL`); with a buffer, a size
above `PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject)` (56) is `MemoryError` before any byte is
read (:5331-5334; Lib/test/test_capi/test_unicode.py:306 checks `(b'abc', PY_SSIZE_T_MAX)`), and
any other size gives the strict UTF-8 decoding of the first `size` bytes, in the canonical kind, or
that decoder's `UnicodeDecodeError`; `NULL` gives `''` for size 0 and `SystemError` for a positive
size.

Hypotheses: `size < fuel` is the model's loop budget. For a size the decoder reads (at most
`PY_SSIZE_T_MAX - 56`): the buffer holds `size` bytes (documented precondition: C reads them, and a
shorter buffer is read past its end), and `size` is within `PyUnicode_New`'s UCS-4 limit (`fits
.ucs4 size`, about 2^61; no readable buffer is larger in a 64-bit address space, and past it the
decoder's `PyUnicode_New` would refuse). No hypothesis for the `MemoryError` sizes: C reads nothing
there. -/
def FromStringAndSizeExact : Prop :=
  ∀ (u : Option Bytes) (size : Int) (fuel : Nat), size < fuel →
    (∀ b, u = some b → size ≤ ssizeMax - compactStructSize → size ≤ b.length ∧ fits .ucs4 size) →
    fromStringAndSize u size fuel =
      if size < 0 then
        .error (.named "SystemError" "Negative size passed to PyUnicode_FromStringAndSize")
      else match u with
        | some b =>
          if ssizeMax - compactStructSize < size then .error memoryError
          else decSpec (b.take size.toNat) fuel
        | none =>
          if size = 0 then .ok ([], .ascii)
          else .error (.named "SystemError"
            "NULL string with positive size with NULL passed to PyUnicode_FromStringAndSize")

theorem fromStringAndSizeExact_proven : FromStringAndSizeExact := by
  intro u size fuel hf hb
  unfold fromStringAndSize
  by_cases hn : size < 0
  · simp only [hn, if_true]
  simp only [hn, if_false]
  cases u with
  | some b =>
    simp only
    by_cases hm : ssizeMax - compactStructSize < size
    · rw [if_pos hm]
      unfold decodeUtf8Sized
      have e0 : ¬ size = 0 := by unfold ssizeMax compactStructSize at hm; omega
      have e1 : ¬ (size = 1 ∧ b.getD 0 0 < 128) := by
        unfold ssizeMax compactStructSize at hm; omega
      rw [if_neg e0, if_neg e1, if_pos hm]
    · rw [if_neg hm]
      have hb' := (hb b rfl (by omega)).1
      rw [decodeUtf8Sized_read b size fuel (by omega) hm hb']
      apply strictDecode_spec
      have := List.length_take_le size.toNat b
      omega
  | none =>
    simp only
    by_cases h0 : size = 0
    · simp only [h0, if_true]; rfl
    · rw [if_pos (by omega), if_neg h0]

/-- What `FromStringAndSizeExact` said before review 94ed265c: every buffer decodes its first `size`
bytes, with no `MemoryError` branch. False on 3.15.2: `PyUnicode_FromStringAndSize(b'abc',
PY_SSIZE_T_MAX)` raises `MemoryError` (:5331-5334). Not registered. -/
def FromStringAndSizeFirstReading : Prop :=
  ∀ (u : Option Bytes) (size : Int) (fuel : Nat), size < fuel →
    fromStringAndSize u size fuel =
      if size < 0 then
        .error (.named "SystemError" "Negative size passed to PyUnicode_FromStringAndSize")
      else match u with
        | some b => decSpec (b.take size.toNat) fuel
        | none =>
          if size = 0 then .ok ([], .ascii)
          else .error (.named "SystemError"
            "NULL string with positive size with NULL passed to PyUnicode_FromStringAndSize")

theorem fromStringAndSize_firstReading_false : ¬ FromStringAndSizeFirstReading := by
  intro h
  have e := h (some [97, 98, 99]) ssizeMax (ssizeMax.toNat + 1) (by unfold ssizeMax; omega)
  have hn : ¬ ssizeMax < 0 := by unfold ssizeMax; omega
  rw [if_neg hn] at e
  simp only at e
  have hm : ssizeMax - compactStructSize < ssizeMax := by unfold compactStructSize; omega
  have lhs : fromStringAndSize (some [97, 98, 99]) ssizeMax (ssizeMax.toNat + 1) = .error memoryError := by
    unfold fromStringAndSize decodeUtf8Sized
    have e0 : ¬ ssizeMax = 0 := by unfold ssizeMax; omega
    have e1 : ¬ (ssizeMax = 1 ∧ [97, 98, 99].getD 0 0 < 128) := by unfold ssizeMax; omega
    simp only [hn, e0, e1, hm, ↓reduceIte]
  rw [lhs] at e
  have ht : ([97, 98, 99] : Bytes).take ssizeMax.toNat = [97, 98, 99] := by
    apply List.take_of_length_le; unfold ssizeMax; simp
  rw [ht] at e
  have hs := strictDecode_spec [97, 98, 99] (ssizeMax.toNat + 1) (by unfold ssizeMax; simp)
  rw [← hs] at e
  unfold strictDecode unicodeDecodeUtf8 at e
  simp [asciiPrefix] at e

/-- `PyUnicode_FromString(u)`, for every buffer of at most `PY_SSIZE_T_MAX` bytes (no object is
larger, so the `OverflowError` of :2046-2049 is unreachable): `MemoryError` when the bytes before
the first NUL number more than `PY_SSIZE_T_MAX - 56` (the decoder's check, :5331-5334); otherwise
the strict UTF-8 decoding of the bytes before the first NUL, in the canonical kind, or that
decoder's `UnicodeDecodeError`. Bytes after the NUL are not read. `buf.length < fuel` is the model's
loop budget. -/
def FromStringExact : Prop :=
  ∀ (buf : Bytes) (fuel : Nat), (buf.length : Int) ≤ ssizeMax → buf.length < fuel →
    fromString buf fuel =
      if ssizeMax - compactStructSize < ((buf.takeWhile (· ≠ 0)).length : Int) then
        .error memoryError
      else decSpec (buf.takeWhile (· ≠ 0)) fuel

theorem fromStringExact_proven : FromStringExact := by
  intro buf fuel hb hf
  unfold fromString
  have hle : (buf.takeWhile (· ≠ 0)).length ≤ buf.length :=
    (List.takeWhile_prefix _).length_le
  rw [if_neg (by omega)]
  have ht : buf.take (buf.takeWhile (· ≠ 0)).length = buf.takeWhile (· ≠ 0) :=
    (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
  by_cases hm : ssizeMax - compactStructSize < ((buf.takeWhile (· ≠ 0)).length : Int)
  · rw [if_pos hm]
    unfold decodeUtf8Sized
    have e0 : ¬ ((buf.takeWhile (· ≠ 0)).length : Int) = 0 := by
      unfold ssizeMax compactStructSize at hm; omega
    have e1 : ¬ (((buf.takeWhile (· ≠ 0)).length : Int) = 1 ∧ buf.getD 0 0 < 128) := by
      unfold ssizeMax compactStructSize at hm; omega
    rw [if_neg e0, if_neg e1, if_pos hm]
  · rw [if_neg hm, decodeUtf8Sized_read _ _ _ (by omega) hm (by omega)]
    simp only [Int.toNat_natCast]
    rw [ht]
    exact strictDecode_spec _ _ (by omega)

/-! ## From an array of units -/

/-- The result every `_PyUnicode_FromUCS*` gives for valid units: the units themselves in their
canonical kind, with `PyUnicode_New`'s `MemoryError` for two units or more that do not fit. -/
def unitsSpec (u : Str) : Py (Str × Kind) :=
  if 2 ≤ u.length ∧ fits (canonicalKind u) u.length = false then .error memoryError
  else .ok (u, canonicalKind u)

theorem unicodeCharChecked_valid (c : Nat) (h : c ≤ maxUnicode) :
    unicodeCharChecked c = .ok ([c], canonicalKind [c]) := by
  unfold unicodeCharChecked unicodeChar canonicalKind
  have hm : maxCharOf [c] = c := by simp [maxCharOf]
  rw [hm]
  unfold kindOfMax
  by_cases h1 : c < 256
  · simp [h1]
  · have : ¬ c > maxUnicode := by omega
    simp [h1, this]

theorem single_eq (u : Str) (h : u.length = 1) : u = [u.getD 0 0] := by
  match u, h with
  | [c], _ => rfl

/-- The common tail of `_PyUnicode_FromUCS2/4` after the size-1 case: `PyUnicode_New(size, m)` with
`m` the class of the units, then the units copied. -/
theorem many_spec (u : Str) (hl : 2 ≤ u.length) (hv : maxCharOf u ≤ maxUnicode) :
    (match pyUnicodeNew u.length (findMaxLimit u) with
      | .error e => .error e
      | .ok () => (.ok (u, kindOfMax (findMaxLimit u)) : Py (Str × Kind))) = unitsSpec u := by
  rw [pyUnicodeNew_eq _ _ (by omega) (findMaxLimit_le u), findMaxLimit_kind]
  unfold unitsSpec
  by_cases hf : fits (canonicalKind u) u.length = true
  · simp [hf]
  · simp [hf, hl]

/-- `_PyUnicode_FromUCS2(u, size)`, for every array of `Py_UCS2` units: the units in their
canonical kind (one unit through `unicode_char`), or `MemoryError` from `PyUnicode_New` for two or
more that do not fit. The `_PyUnicode_CONVERT_BYTES` narrowing loses nothing. Hypothesis: the type
invariant of `Py_UCS2`. -/
def FromUCS2Exact : Prop :=
  ∀ u : Str, (∀ c ∈ u, c < 65536) → fromUCS2 u = unitsSpec u

theorem fromUCS2Exact_proven : FromUCS2Exact := by
  intro u hu
  have hv : maxCharOf u ≤ maxUnicode := mco_le (fun c hc => by have := hu c hc; unfold maxUnicode; omega)
  unfold fromUCS2
  by_cases h0 : u.length = 0
  · rw [if_pos h0]; rw [List.length_eq_zero_iff.mp h0]; decide
  rw [if_neg h0]
  by_cases h1 : u.length = 1
  · rw [if_pos h1]
    obtain ⟨c, rfl⟩ : ∃ c, u = [c] := ⟨u.getD 0 0, single_eq u h1⟩
    have hc := hu c (by simp)
    simp only [List.getD_cons_zero]
    rw [unicodeCharChecked_valid _ (by unfold maxUnicode; omega)]
    unfold unitsSpec; simp
  rw [if_neg h1]
  simp only
  rw [← many_spec u (by omega) hv]
  cases hn : pyUnicodeNew u.length (findMaxLimit u) with
  | error e => rfl
  | ok _ =>
    simp only
    by_cases hm : findMaxLimit u ≥ 256
    · rw [if_pos hm]
    · rw [if_neg hm]
      have h256 : maxCharOf u < 256 := (findMaxLimit_lt256 u).mp (by omega)
      rw [map_mod_id u 256 (fun c hc => Nat.lt_of_le_of_lt (le_mco hc) h256)]

/-- `_PyUnicode_FromUCS4(u, size)` in a release build, for every array of `Py_UCS4` units: one
unit through `unicode_char`, which refuses one above U+10FFFF (`SystemError`); two or more are kept
as they are, invalid ones included (gh-158445; the documentation makes them undefined behaviour), in
the canonical kind of the units (UCS-4 when one is 0x10000 or more), or `MemoryError`. Hypothesis:
the type invariant of `Py_UCS4`. -/
def FromUCS4Exact : Prop :=
  ∀ u : Str, (∀ c ∈ u, c < 2 ^ 32) →
    fromUCS4 u =
      if u.length = 1 ∧ u.getD 0 0 > maxUnicode then .error invalidMaxErr else unitsSpec u

theorem fromUCS4Exact_proven : FromUCS4Exact := by
  intro u _hu
  unfold fromUCS4
  by_cases h0 : u.length = 0
  · rw [if_pos h0]; rw [List.length_eq_zero_iff.mp h0]; decide
  rw [if_neg h0]
  by_cases h1 : u.length = 1
  · rw [if_pos h1]
    obtain ⟨c, rfl⟩ : ∃ c, u = [c] := ⟨u.getD 0 0, single_eq u h1⟩
    simp only [List.getD_cons_zero]
    by_cases hc : c > maxUnicode
    · rw [if_pos ⟨h1, hc⟩]
      unfold unicodeCharChecked
      rw [if_neg (by unfold maxUnicode at hc; omega), if_pos hc]; rfl
    · rw [if_neg (by omega)]
      rw [unicodeCharChecked_valid _ (by omega)]
      unfold unitsSpec; simp
  rw [if_neg h1, if_neg (by omega)]
  simp only
  unfold unitsSpec
  rw [pyUnicodeNew_eq _ _ (by omega) (findMaxLimit_le u), findMaxLimit_kind]
  by_cases hf : fits (canonicalKind u) u.length = true
  · have hcond : ¬ (2 ≤ u.length ∧ fits (canonicalKind u) u.length = false) := by simp [hf]
    rw [if_neg hcond]
    simp only [hf, ↓reduceIte]
    by_cases hm : findMaxLimit u < 256
    · rw [if_pos hm]
      have h256 : maxCharOf u < 256 := (findMaxLimit_lt256 u).mp hm
      rw [map_mod_id u 256 (fun c hc => Nat.lt_of_le_of_lt (le_mco hc) h256)]
    · rw [if_neg hm]
      by_cases hm2 : findMaxLimit u < 0x10000
      · rw [if_pos hm2]
        have h2 : maxCharOf u < 65536 := (findMaxLimit_lt65536 u).mp hm2
        rw [map_mod_id u 65536 (fun c hc => Nat.lt_of_le_of_lt (le_mco hc) h2)]
      · rw [if_neg hm2]
  · simp only [Bool.not_eq_true] at hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte, and_true]
    rw [if_pos (by omega)]

theorem fromUCS1_spec (u : Str) (hu : ∀ c ∈ u, c < 256) : fromUCS1 u = unitsSpec u := by
  have hv : maxCharOf u ≤ maxUnicode := mco_le (fun c hc => by have := hu c hc; unfold maxUnicode; omega)
  unfold fromUCS1
  by_cases h0 : u.length = 0
  · rw [if_pos h0]; rw [List.length_eq_zero_iff.mp h0]; decide
  rw [if_neg h0]
  by_cases h1 : u.length = 1
  · rw [if_pos h1]
    obtain ⟨c, rfl⟩ : ∃ c, u = [c] := ⟨u.getD 0 0, single_eq u h1⟩
    unfold unitsSpec canonicalKind
    simp [maxCharOf]
  rw [if_neg h1]
  simp only
  rw [pyUnicodeNew_eq _ _ (by omega) hv]
  unfold unitsSpec canonicalKind
  by_cases hf : fits (kindOfMax (maxCharOf u)) u.length = true
  · simp [hf]
  · simp only [Bool.not_eq_true] at hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte, and_true]
    rw [if_pos (by omega)]

/-- The units a `PyUnicode_FromKindAndData` buffer of that kind can hold. -/
def KindUnits (kind : Int) (buf : Str) : Prop :=
  (kind = 1 → ∀ c ∈ buf, c < 256) ∧ (kind = 2 → ∀ c ∈ buf, c < 65536) ∧
    (kind = 4 → ∀ c ∈ buf, c < 2 ^ 32)

/-- `PyUnicode_FromKindAndData(kind, buffer, size)`, for every `int` kind, buffer and `Py_ssize_t`
size: a negative size is refused first (`ValueError('size must be positive')`, whatever the kind);
then a kind other than 1, 2, 4 (`SystemError('invalid kind')`); then the first `size` units, stored
in their canonical kind (the documented "transformed into the canonical representation"), except
that a single UCS-4 unit above U+10FFFF raises `SystemError` while two or more are stored as they
are, and `MemoryError` for two or more that do not fit. Hypothesis: the units are those of the
kind's C type. -/
def FromKindAndDataExact : Prop :=
  ∀ (kind : Int) (buf : Str) (size : Int), KindUnits kind buf →
    fromKindAndData kind buf size =
      if size < 0 then .error (.valueError "size must be positive")
      else if kind ≠ 1 ∧ kind ≠ 2 ∧ kind ≠ 4 then .error (.named "SystemError" "invalid kind")
      else
        let u := buf.take size.toNat
        if u.length = 1 ∧ u.getD 0 0 > maxUnicode then .error invalidMaxErr else unitsSpec u

theorem getD_mem1 (u : Str) (h : u.length = 1) : u.getD 0 0 ∈ u := by
  rw [single_eq u h]; simp

theorem fromKindAndDataExact_proven : FromKindAndDataExact := by
  intro kind buf size ⟨h1, h2, h4⟩
  unfold fromKindAndData
  by_cases hn : size < 0
  · simp only [hn, if_true]
  simp only [hn, if_false]
  have sub : ∀ c ∈ buf.take size.toNat, c ∈ buf := fun c hc => List.mem_of_mem_take hc
  by_cases k1 : kind = 1
  · subst k1
    have hu := fun c hc => h1 rfl c (sub c hc)
    have hcond : ¬ ((buf.take size.toNat).length = 1 ∧ (buf.take size.toNat).getD 0 0 > maxUnicode) := by
      intro ⟨hl, hc⟩
      have := hu _ (getD_mem1 _ hl)
      unfold maxUnicode at hc; omega
    rw [if_pos rfl, if_neg (show ¬((1:Int) ≠ 1 ∧ (1:Int) ≠ 2 ∧ (1:Int) ≠ 4) by decide)]
    rw [fromUCS1_spec _ hu, if_neg hcond]
  by_cases k2 : kind = 2
  · subst k2
    have hu := fun c hc => h2 rfl c (sub c hc)
    have hcond : ¬ ((buf.take size.toNat).length = 1 ∧ (buf.take size.toNat).getD 0 0 > maxUnicode) := by
      intro ⟨hl, hc⟩
      have := hu _ (getD_mem1 _ hl)
      unfold maxUnicode at hc; omega
    rw [if_neg k1, if_pos rfl, if_neg (show ¬((2:Int) ≠ 1 ∧ (2:Int) ≠ 2 ∧ (2:Int) ≠ 4) by decide)]
    rw [fromUCS2Exact_proven _ hu, if_neg hcond]
  by_cases k4 : kind = 4
  · subst k4
    rw [if_neg k1, if_neg k2, if_pos rfl, if_neg (show ¬((4:Int) ≠ 1 ∧ (4:Int) ≠ 2 ∧ (4:Int) ≠ 4) by decide)]
    exact fromUCS4Exact_proven _ (fun c hc => h4 rfl c (sub c hc))
  rw [if_neg k1, if_neg k2, if_neg k4, if_pos ⟨k1, k2, k4⟩]

end PyLean.UnicodeObj.CapiNew
