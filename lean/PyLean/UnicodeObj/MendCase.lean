import PyLean.UnicodeObj.TextCtypeFlags

/-! `_PyUnicode_IsLowercase` and `_PyUnicode_IsUppercase`, Objects/unicodectype.c:161-166 and :171-176,
CPython 3.15.2. -/

namespace PyLean.UnicodeObj.Mend

open PyLean PyLean.UnicodeObj Tables

/-- Lowercase letters of Latin-1: `a-z`, U+00AA, U+00B5, U+00BA and U+00DF-U+00FF but the division sign. -/
def latin1Lower (c : Nat) : Bool :=
  decide ((97 ≤ c ∧ c ≤ 122) ∨ c = 0xAA ∨ c = 0xB5 ∨ c = 0xBA ∨ (0xDF ≤ c ∧ c ≤ 0xFF ∧ c ≠ 0xF7))

/-- Uppercase letters of Latin-1: `A-Z` and U+00C0-U+00DE but the multiplication sign. -/
def latin1Upper (c : Nat) : Bool := decide ((65 ≤ c ∧ c ≤ 90) ∨ (0xC0 ≤ c ∧ c ≤ 0xDE ∧ c ≠ 0xD7))

def recCase (r : TypeRecord) : Bool :=
  let f := fun m => hasFlag r m
  (!f LOWER_MASK || (f CASED_MASK && !f UPPER_MASK && !f TITLE_MASK)) &&
  (!f UPPER_MASK || (f CASED_MASK && !f TITLE_MASK))

def blockCase (b : Nat) : Bool :=
  decide (blockCount ≤ b) || rangeAll (fun j => recCase (recInBlock b j)) 7 0

theorem blockCase_ok0 : rangeAll blockCase 7 0 = true := by decide +kernel
theorem blockCase_ok1 : rangeAll blockCase 7 128 = true := by decide +kernel
theorem blockCase_ok2 : rangeAll blockCase 7 256 = true := by decide +kernel

theorem blockCase_ok {b : Nat} (h : b < 384) : blockCase b = true := by
  by_cases h0 : b < 128
  · exact rangeAll_spec _ _ _ blockCase_ok0 b (Nat.zero_le _) (by omega)
  by_cases h1 : b < 256
  · exact rangeAll_spec _ _ _ blockCase_ok1 b (by omega) (by omega)
  · exact rangeAll_spec _ _ _ blockCase_ok2 b (by omega) (by omega)

theorem recCase_all {c : Nat} (h : c ≤ maxUnicode) : recCase (gettyperecord c) = true := by
  obtain ⟨h1, h2, -⟩ := c_parts h
  rw [gettyperecord_eq h]
  have hhi := rangeAll_spec _ _ _ his_ok (c >>> 7) (Nat.zero_le _) (by
    have : (2 : Nat) ^ 15 = 32768 := by decide
    omega)
  simp only [hiCheck, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hhi
  rcases hhi with hhi | ⟨hlt, -⟩
  · omega
  · have hbl := blockCase_ok (b := idx1 (c >>> 7)) (by
      have : blockCount ≤ 384 := by decide
      omega)
    simp only [blockCase, Bool.or_eq_true, decide_eq_true_eq] at hbl
    rcases hbl with hbl | hbl
    · omega
    · exact rangeAll_spec _ _ _ hbl (c &&& 127) (Nat.zero_le _) (by
        have : (2 : Nat) ^ 7 = 128 := by decide
        omega)

/-- For every code point: the bit 0x08 (0x80) of its type record; a lowercase or uppercase character is
cased, and only one of lowercase, uppercase and titlecase; on Latin-1 exactly the letters of the
charts; false above U+10FFFF. -/
def CaseOf (lower upper : Nat → Bool) : Prop :=
  (∀ c, lower c = decide ((gettyperecord c).flags &&& 0x08 ≠ 0) ∧
    upper c = decide ((gettyperecord c).flags &&& 0x80 ≠ 0)) ∧
  (∀ c, c ≤ maxUnicode →
    (lower c = true → isCased c = true ∧ upper c = false ∧ isTitlecase c = false) ∧
    (upper c = true → isCased c = true ∧ isTitlecase c = false)) ∧
  (∀ c, c < 256 → lower c = latin1Lower c ∧ upper c = latin1Upper c) ∧
  (∀ c, 0x110000 ≤ c → lower c = false ∧ upper c = false) ∧
  -- small and capital roman numeral one, and the titlecase U+01C5
  (lower 0x2170 = true ∧ upper 0x2160 = true ∧ lower 0x1C5 = false ∧ upper 0x1C5 = false)

def Case : Prop := CaseOf isLowercase isUppercase

theorem hasFlag_eq (r : TypeRecord) (m : Nat) : hasFlag r m = decide (r.flags &&& m ≠ 0) := by
  simp [hasFlag, bne, BEq.beq]

theorem case_proven : Case := by
  refine ⟨fun c => ⟨hasFlag_eq _ _, hasFlag_eq _ _⟩, fun c h => ?_, fun c h => ?_,
    fun c h => ⟨flags_above h _, flags_above h _⟩, by decide +kernel⟩
  · have r := recCase_all h
    simp only [recCase, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at r
    obtain ⟨a, b⟩ := r
    simp only [isLowercase, isUppercase, isCased, isTitlecase]
    refine ⟨fun hl => ?_, fun hu => ?_⟩
    · rcases a with a | ⟨⟨a1, a2⟩, a3⟩
      · rw [a] at hl; cases hl
      · exact ⟨a1, a2, a3⟩
    · rcases b with b | ⟨b1, b2⟩
      · rw [b] at hu; cases hu
      · exact ⟨b1, b2⟩
  · have : ∀ i, i < 256 → isLowercase i = latin1Lower i ∧ isUppercase i = latin1Upper i := by decide +kernel
    exact this c h

/-- The titlecase flag (the review's). -/
theorem title_wrong (u) : ¬ CaseOf isTitlecase u := fun h => absurd (h.2.2.1 97 (by decide)).1 (by decide +kernel)
/-- The cased flag, true for titlecase letters too. -/
theorem cased_wrong (u) : ¬ CaseOf isCased u := fun h => absurd (h.2.2.1 65 (by decide)).1 (by decide +kernel)
/-- The two exchanged. -/
theorem exchanged_wrong : ¬ CaseOf isUppercase isLowercase :=
  fun h => absurd (h.2.2.1 97 (by decide)).1 (by decide +kernel)
/-- ASCII only. -/
theorem ascii_wrong (l) : ¬ CaseOf l (fun c => decide (65 ≤ c ∧ c ≤ 90)) :=
  fun h => absurd (h.2.2.1 0xC0 (by decide)).2 (by decide +kernel)

end PyLean.UnicodeObj.Mend
