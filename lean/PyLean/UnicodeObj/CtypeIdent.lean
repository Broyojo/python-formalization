import PyLean.UnicodeObj.CtypeExact

/-!
The two identifier flags of `Objects/unicodectype.c` on every `Py_UCS4`.
-/

namespace PyLean.UnicodeObj.Cty

open Tables

/-! ## Identifiers -/

def xsQ (r : TypeRecord) : Bool := hasFlag r XID_START_MASK == hasFlag r ALPHA_MASK
def xsP (hi c : Nat) : Bool :=
  isXidStart c == ((isAlpha c && !inRuns (near2 hi alphaNotStart) c) || inRuns (near2 hi startNotAlpha) c)
theorem xs0 : rangeAll (blockQ xsMask xsQ) 7 0 = true := by decide +kernel
theorem xs1 : rangeAll (blockQ xsMask xsQ) 7 128 = true := by decide +kernel
theorem xs2 : rangeAll (blockQ xsMask xsQ) 7 256 = true := by decide +kernel
theorem xsH : rangeAll (hiQ xsMask xsHis) 14 0 = true := by decide +kernel
theorem xsC : codesP xsHis xsP = true := by decide +kernel

theorem xidStart_exact (c : Nat) :
    isXidStart c = ((isAlpha c && !inRuns alphaNotStart c) || inRuns startNotAlpha c) := by
  have hA : covers xsHis alphaNotStart = true := by decide +kernel
  have hB : covers xsHis startNotAlpha = true := by decide +kernel
  by_cases h : c ≤ maxUnicode
  · rcases pin xs0 xs1 xs2 xsH xsC h with ⟨q, n⟩ | p
    · rw [off2 hA n, off2 hB n]
      simpa [xsQ, isXidStart, isAlpha] using q
    · simp only [xsP, near2_eq, beq_iff_eq] at p
      exact p
  · have n := not_above (his := xsHis) (by decide +kernel) h
    rw [off2 hB n, isXidStart, isAlpha, flags_above (above h), flags_above (above h)]
    rfl

/-- `_PyUnicode_IsXidStart`, `unicodectype.c:85-90`, on every `Py_UCS4`: the letters but those of `alphaNotStart`, and the
characters of `startNotAlpha`. In Latin-1 the letters; the underscore is none (`PyUnicode_IsIdentifier` tests for it itself). -/
def IsXidStartExact : Prop :=
  (∀ c, isXidStart c = ((isAlpha c && !inRuns alphaNotStart c) || inRuns startNotAlpha c)) ∧
  (∀ c, c < 256 → isXidStart c = latin1Letter c) ∧
  isXidStart 95 = false ∧
  isXidStart 0x3B1 = true ∧ isXidStart 0x4E00 = true ∧ isXidStart 0x2160 = true ∧ isXidStart 0x2118 = true ∧
  isXidStart 0x10400 = true ∧ isXidStart 0x20000 = true ∧
  isXidStart 0xE33 = false ∧ isXidStart 0x37A = false ∧ isXidStart 0x300 = false ∧ isXidStart 0x660 = false ∧
  isXidStart 0x1D7CE = false ∧ isXidStart 0xE0100 = false ∧
  (∀ c, 0x110000 ≤ c → isXidStart c = false)

theorem isXidStartExact_proven : IsXidStartExact := by
  refine ⟨xidStart_exact, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun c h => flags_above h _⟩

def xcQ (r : TypeRecord) : Bool := hasFlag r XID_CONTINUE_MASK == (hasFlag r XID_START_MASK || hasFlag r DECIMAL_MASK)
def xcP (hi c : Nat) : Bool := isXidContinue c == (isXidStart c || isDecimalDigit c || inRuns (near2 hi continueOnly) c)
theorem xc0 : rangeAll (blockQ xcMask xcQ) 7 0 = true := by decide +kernel
theorem xc1 : rangeAll (blockQ xcMask xcQ) 7 128 = true := by decide +kernel
theorem xc2 : rangeAll (blockQ xcMask xcQ) 7 256 = true := by decide +kernel
theorem xcH : rangeAll (hiQ xcMask xcHis) 14 0 = true := by decide +kernel
theorem xcC : codesP xcHis xcP = true := by decide +kernel

theorem xidContinue_exact (c : Nat) :
    isXidContinue c = (isXidStart c || isDecimalDigit c || inRuns continueOnly c) := by
  have hc : covers xcHis continueOnly = true := by decide +kernel
  by_cases h : c ≤ maxUnicode
  · rcases pin xc0 xc1 xc2 xcH xcC h with ⟨q, n⟩ | p
    · rw [off2 hc n, Bool.or_false, isDecimalDigit_flag]
      simpa [xcQ, isXidStart, isXidContinue] using q
    · simp only [xcP, near2_eq, beq_iff_eq] at p
      exact p
  · rw [off2 hc (not_above (by decide +kernel) h), isDecimalDigit_flag, isXidStart, isXidContinue, flags_above (above h),
      flags_above (above h), flags_above (above h)]
    rfl

/-- `_PyUnicode_IsXidContinue`, `unicodectype.c:95-100`, on every `Py_UCS4`: XID_Start, the decimal digits, and the marks,
connectors and others of `continueOnly`. In Latin-1 the letters, digits, the underscore and U+00B7. -/
def IsXidContinueExact : Prop :=
  (∀ c, isXidContinue c = (isXidStart c || isDecimalDigit c || inRuns continueOnly c)) ∧
  (∀ c, c < 256 → isXidContinue c = (latin1Letter c || decide ((48 ≤ c ∧ c ≤ 57) ∨ c = 95 ∨ c = 0xB7))) ∧
  isXidContinue 0x300 = true ∧ isXidContinue 0x660 = true ∧ isXidContinue 0xE33 = true ∧ isXidContinue 0x203F = true ∧
  isXidContinue 0x1D7CE = true ∧ isXidContinue 0xE0100 = true ∧
  isXidContinue 0x37A = false ∧ isXidContinue 0xB2 = false ∧ isXidContinue 0x2460 = false ∧ isXidContinue 0x1F600 = false ∧
  (∀ c, 0x110000 ≤ c → isXidContinue c = false)

theorem isXidContinueExact_proven : IsXidContinueExact := by
  refine ⟨xidContinue_exact, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun c h => flags_above h _⟩

end PyLean.UnicodeObj.Cty
