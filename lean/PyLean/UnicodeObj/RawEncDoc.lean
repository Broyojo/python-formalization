import PyLean.UnicodeObj.ObjectEscapeErrors

/-!
`PyUnicode_AsRawUnicodeEscapeString` (Objects/unicodeobject.c:7069-7131, CPython 3.15.2), the whole
body: the `PyUnicode_Check` refusal (:7071-7074), the empty string (:7078-7080), the one-byte-kind
copy (:7081-7083), the `len > PY_SSIZE_T_MAX / expandsize` MemoryError (:7087-7090) and the loop
(:7098-7128), each character through `rawEscapeChar` (CodecEscape.lean).

`RawChar` states what Doc/library/codecs.rst says of `raw_unicode_escape` ("Latin-1 encoding with
`\uXXXX` and `\UXXXXXXXX` for other code points"), independently of `rawEscapeChar`: the digits are
lower-case hex digits (`Py_hexdigits`), exactly 4 below U+10000 and 8 above, and their value is the
code point. Scope: `PyBytesWriter_Create`'s own allocation failure is not modelled; the kind is the
canonical one (the narrowest of 1, 2, 4 bytes, as for every str built by CPython).
-/

namespace PyLean.UnicodeObj.RawEncDoc

open PyLean PyLean.UnicodeObj

/-- `PyUnicode_KIND` of a canonical str. -/
def strKind (s : Str) : Nat :=
  if s.all (· < 256) then 1 else if s.all (· < 65536) then 2 else 4

/-- `PyUnicode_AsRawUnicodeEscapeString(unicode)`; `none` is an object that is not a str. -/
def pyAsRawUnicodeEscapeString : Option Str → Py Bytes
  -- :7071-7074
  | none => .error (.typeError "bad argument type for built-in operation")
  | some s =>
    let kind := strKind s
    -- :7078-7080
    if s.length = 0 then .ok []
    -- :7081-7083
    else if kind = 1 then .ok s
    -- :7087-7090
    else if s.length > (2 ^ 63 - 1) / (kind * 2 + 2) then .error (.named "MemoryError" "")
    -- :7098-7130
    else .ok (rawEscapeEncode s)

/-- A lower-case hex digit. -/
def lowerHex (x : Nat) : Prop := (48 ≤ x ∧ x ≤ 57) ∨ (97 ≤ x ∧ x ≤ 102)

/-- The value of a lower-case hex digit. -/
def digitVal (x : Nat) : Nat := if x ≤ 57 then x - 48 else x - 87

/-- The value of a string of hex digits, most significant first. -/
def hexVal (ds : List Nat) : Nat := ds.foldl (fun a x => a * 16 + digitVal x) 0

/-- What `raw_unicode_escape` writes for one code point. -/
def RawChar (ch : Nat) (bs : List Nat) : Prop :=
  (ch < 256 ∧ bs = [ch]) ∨
  (256 ≤ ch ∧ ch < 65536 ∧ ∃ ds, bs = 92 :: 117 :: ds ∧ ds.length = 4 ∧ (∀ x ∈ ds, lowerHex x) ∧
    hexVal ds = ch) ∨
  (65536 ≤ ch ∧ ∃ ds, bs = 92 :: 85 :: ds ∧ ds.length = 8 ∧ (∀ x ∈ ds, lowerHex x) ∧ hexVal ds = ch)

theorem hexLower_ok {d : Nat} (h : d < 16) : lowerHex (hexLower d) ∧ digitVal (hexLower d) = d := by
  unfold hexLower lowerHex digitVal
  by_cases hd : d < 10
  · rw [if_pos hd, if_pos (show 48 + d ≤ 57 by omega)]
    exact ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩
  · rw [if_neg hd, if_neg (show ¬ (87 + d ≤ 57) by omega)]
    exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩

theorem rawChar_of (ch : Nat) (hv : ch ≤ maxUnicode) : RawChar ch (rawEscapeChar ch) := by
  unfold rawEscapeChar RawChar
  by_cases h1 : ch < 0x100
  · rw [if_pos h1]; exact Or.inl ⟨h1, rfl⟩
  · rw [if_neg h1]
    by_cases h2 : ch < 0x10000
    · rw [if_pos h2]
      refine Or.inr (Or.inl ⟨by omega, h2, hex4 ch, rfl, by simp [hex4, hex2], ?_, ?_⟩)
      · intro x hx
        simp only [hex4, hex2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact (hexLower_ok (Nat.mod_lt _ (by omega))).1
      · simp only [hexVal, hex4, hex2, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
          (hexLower_ok (Nat.mod_lt _ (by omega : 16 > 0))).2]
        omega
    · rw [if_neg h2]
      unfold maxUnicode at hv
      refine Or.inr (Or.inr ⟨by omega, hex8 ch, rfl, by simp [hex8, hex4, hex2], ?_, ?_⟩)
      · intro x hx
        simp only [hex8, hex4, hex2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        all_goals exact (hexLower_ok (Nat.mod_lt _ (by omega))).1
      · simp only [hexVal, hex8, hex4, hex2, List.cons_append, List.nil_append, List.foldl_cons,
          List.foldl_nil, (hexLower_ok (Nat.mod_lt _ (by omega : 16 > 0))).2]
        have h48 : digitVal 48 = 0 := rfl
        simp only [h48]
        omega

theorem strKind_one {s : Str} (h : strKind s = 1) : ∀ c ∈ s, c < 256 := by
  unfold strKind at h
  split at h
  · rename_i ha
    intro c hc
    have := List.all_eq_true.1 ha c hc
    simpa using this
  · split at h <;> cases h

theorem strKind_of_all {s : Str} (h : ∀ c ∈ s, c < 256) : strKind s = 1 := by
  unfold strKind
  rw [if_pos (List.all_eq_true.2 (fun c hc => by simpa using h c hc))]

/-- `PyUnicode_AsRawUnicodeEscapeString`, for every object: not a str gives
`TypeError('bad argument type for built-in operation')`; for every str (`Str.Valid`, the type
invariant) the result is MemoryError exactly when the str is not all Latin-1 and longer than
`PY_SSIZE_T_MAX / (2 * kind + 2)`, and otherwise the bytes are the characters one after the other,
each written as `RawChar` says (Latin-1 as itself, others as `\u` and 4 or `\U` and 8 lower-case
hex digits of their value). -/
def RawEscapeEncodeExact : Prop :=
  pyAsRawUnicodeEscapeString none = .error (.typeError "bad argument type for built-in operation") ∧
  ∀ s : Str, Str.Valid s → ∃ f : Nat → List Nat, (∀ c ∈ s, RawChar c (f c)) ∧
    pyAsRawUnicodeEscapeString (some s) =
      if strKind s ≠ 1 ∧ s.length > (2 ^ 63 - 1) / (strKind s * 2 + 2) then .error (.named "MemoryError" "")
      else .ok (s.flatMap f)

theorem rawEscapeEncodeExact_proven : RawEscapeEncodeExact := by
  refine ⟨rfl, fun s hv => ⟨rawEscapeChar, fun c hc => rawChar_of c (hv c hc), ?_⟩⟩
  unfold pyAsRawUnicodeEscapeString
  dsimp only
  by_cases h0 : s.length = 0
  · rw [if_pos h0]
    have hs : s = [] := List.eq_nil_of_length_eq_zero h0
    subst hs
    simp [strKind]
  · rw [if_neg h0]
    by_cases h1 : strKind s = 1
    · rw [if_pos h1, if_neg (by omega)]
      exact congrArg Except.ok ((rawEscapeEncodeSpec_proven s).1 (strKind_one h1)).symm
    · rw [if_neg h1]
      by_cases h2 : s.length > (2 ^ 63 - 1) / (strKind s * 2 + 2)
      · rw [if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_neg h2, if_neg (fun h => h2 h.2)]
        rfl

end PyLean.UnicodeObj.RawEncDoc
