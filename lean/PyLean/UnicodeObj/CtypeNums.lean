import PyLean.UnicodeObj.CtypeExact

/-!
The decimal, digit and numeric values of `Objects/unicodectype.c` on every `Py_UCS4`.
-/

namespace PyLean.UnicodeObj.Cty

open Tables

/-! ## Decimal and digit values -/

def decQ (r : TypeRecord) : Bool := !hasFlag r DECIMAL_MASK
def decP (hi c : Nat) : Bool := decide (toDecimalDigit c = valOr (near3 hi decimalRuns) c)
theorem dec0 : rangeAll (blockQ decMask decQ) 7 0 = true := by decide +kernel
theorem dec1 : rangeAll (blockQ decMask decQ) 7 128 = true := by decide +kernel
theorem dec2 : rangeAll (blockQ decMask decQ) 7 256 = true := by decide +kernel
theorem decH : rangeAll (hiQ decMask decHis) 14 0 = true := by decide +kernel
theorem decC : codesP decHis decP = true := by decide +kernel

theorem decimal_exact (c : Nat) : toDecimalDigit c = valOr decimalRuns c := by
  have hc : covers decHis (decimalRuns.map fun r => (r.1, r.2.1)) = true := by decide +kernel
  have off : c >>> 7 ∉ decHis → hasFlag (gettyperecord c) DECIMAL_MASK = false → toDecimalDigit c = valOr decimalRuns c := by
    intro h1 h2
    simp only [toDecimalDigit, h2, valOr, off3 hc h1, Bool.false_eq_true, ite_false]
  by_cases h : c ≤ maxUnicode
  · rcases pin dec0 dec1 dec2 decH decC h with ⟨q, n⟩ | p
    · exact off n (by simpa [decQ] using q)
    · simp only [decP, valOr, near3_eq, decide_eq_true_eq] at p
      exact p
  · exact off (not_above (by decide +kernel) h) (flags_above (above h) _)

def digQ (r : TypeRecord) : Bool := !hasFlag r DIGIT_MASK
def digP (hi c : Nat) : Bool := decide (toDigit c = valOr (near3 hi (decimalRuns ++ digitRuns)) c)
theorem dig0 : rangeAll (blockQ digMask digQ) 7 0 = true := by decide +kernel
theorem dig1 : rangeAll (blockQ digMask digQ) 7 128 = true := by decide +kernel
theorem dig2 : rangeAll (blockQ digMask digQ) 7 256 = true := by decide +kernel
theorem digH : rangeAll (hiQ digMask digHis) 14 0 = true := by decide +kernel
theorem digC : codesP digHis digP = true := by decide +kernel

theorem digit_exact (c : Nat) : toDigit c = valOr (decimalRuns ++ digitRuns) c := by
  have hc : covers digHis ((decimalRuns ++ digitRuns).map fun r => (r.1, r.2.1)) = true := by decide +kernel
  have off : c >>> 7 ∉ digHis → hasFlag (gettyperecord c) DIGIT_MASK = false →
      toDigit c = valOr (decimalRuns ++ digitRuns) c := by
    intro h1 h2
    simp only [toDigit, h2, valOr, off3 hc h1, Bool.false_eq_true, ite_false]
  by_cases h : c ≤ maxUnicode
  · rcases pin dig0 dig1 dig2 digH digC h with ⟨q, n⟩ | p
    · exact off n (by simpa [digQ] using q)
    · simp only [digP, valOr, near3_eq, decide_eq_true_eq] at p
      exact p
  · exact off (not_above (by decide +kernel) h) (flags_above (above h) _)

theorem valOr_neg (l : List (Nat × Nat × Nat)) (c : Nat) : (!decide (valOr l c < 0)) = (runVal l c).isSome := by
  unfold valOr
  cases runVal l c <;> simp

/-- `_PyUnicode_ToDecimalDigit`, `unicodectype.c:105-110`, on every `Py_UCS4`: the value of a character of category Nd in its run,
and -1 for every other. In Latin-1 these are the ASCII digits; superscript two is a digit and no decimal; -1 from 0x110000 on. -/
def ToDecimalDigitExact : Prop :=
  (∀ c, toDecimalDigit c = valOr decimalRuns c) ∧
  (∀ c, c < 256 → toDecimalDigit c = if 48 ≤ c ∧ c ≤ 57 then (c : Int) - 48 else -1) ∧
  (∀ k, k < 10 → toDecimalDigit (0x660 + k) = k ∧ toDecimalDigit (0xFF10 + k) = k ∧ toDecimalDigit (0x1D7EC + k) = k) ∧
  toDecimalDigit 0xB2 = -1 ∧ toDecimalDigit 0xBD = -1 ∧ toDecimalDigit 0x2160 = -1 ∧ toDecimalDigit 0x4E00 = -1 ∧
  (∀ c, 0x110000 ≤ c → toDecimalDigit c = -1)

theorem toDecimalDigitExact_proven : ToDecimalDigitExact := by
  refine ⟨decimal_exact, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun c h => ?_⟩
  simp only [toDecimalDigit, flags_above h, Bool.false_eq_true, ite_false]

/-- `_PyUnicode_IsDecimalDigit`, `unicodectype.c:112-117`: true on the runs of category Nd and nowhere else. -/
def IsDecimalDigitExact : Prop :=
  (∀ c, isDecimalDigit c = (runVal decimalRuns c).isSome) ∧
  (∀ c, c < 256 → isDecimalDigit c = decide (48 ≤ c ∧ c ≤ 57)) ∧
  isDecimalDigit 0xB2 = false ∧ isDecimalDigit 0x660 = true ∧ isDecimalDigit 0x1D7FF = true ∧ isDecimalDigit 0x2160 = false ∧
  (∀ c, 0x110000 ≤ c → isDecimalDigit c = false)

theorem isDecimalDigitExact_proven : IsDecimalDigitExact := by
  refine ⟨fun c => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun c h => ?_⟩
  · rw [← valOr_neg, ← decimal_exact]; rfl
  · rw [isDecimalDigit_flag]; exact flags_above h _

/-- `_PyUnicode_ToDigit`, `unicodectype.c:122-127`, on every `Py_UCS4`: the value of a decimal digit, or of a superscript, circled
or other digit of `digitRuns`, and -1 for every other character. -/
def ToDigitExact : Prop :=
  (∀ c, toDigit c = valOr (decimalRuns ++ digitRuns) c) ∧
  (∀ c, c < 256 → toDigit c = if 48 ≤ c ∧ c ≤ 57 then (c : Int) - 48 else if c = 0xB2 then 2 else if c = 0xB3 then 3
    else if c = 0xB9 then 1 else -1) ∧
  (∀ k, k < 10 → toDigit (0x660 + k) = k ∧ toDigit (0x1D7EC + k) = k) ∧
  toDigit 0x2460 = 1 ∧ toDigit 0x1F10A = 9 ∧ toDigit 0xBD = -1 ∧ toDigit 0x2160 = -1 ∧ toDigit 0x4E00 = -1 ∧
  (∀ c, 0x110000 ≤ c → toDigit c = -1)

theorem toDigitExact_proven : ToDigitExact := by
  refine ⟨digit_exact, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun c h => ?_⟩
  simp only [toDigit, flags_above h, Bool.false_eq_true, ite_false]

/-- `_PyUnicode_IsDigit`, `unicodectype.c:129-134`: true where there is a digit value and nowhere else. -/
def IsDigitExact : Prop :=
  (∀ c, isDigit c = (runVal (decimalRuns ++ digitRuns) c).isSome) ∧
  (∀ c, c < 256 → isDigit c = decide ((48 ≤ c ∧ c ≤ 57) ∨ c = 0xB2 ∨ c = 0xB3 ∨ c = 0xB9)) ∧
  isDigit 0x660 = true ∧ isDigit 0x2460 = true ∧ isDigit 0x1F100 = true ∧ isDigit 0xBD = false ∧ isDigit 0x2160 = false ∧
  (∀ c, 0x110000 ≤ c → isDigit c = false)

theorem isDigitExact_proven : IsDigitExact := by
  refine ⟨fun c => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun c h => ?_⟩
  · rw [← valOr_neg, ← digit_exact]; rfl
  · rw [isDigit_flag]; exact flags_above h _

/-! ## Numeric -/

def numQ (r : TypeRecord) : Bool := hasFlag r NUMERIC_MASK == hasFlag r DIGIT_MASK
def numP (hi c : Nat) : Bool := isNumeric c == (isDigit c || inRuns (near2 hi numericRuns) c)
theorem num0 : rangeAll (blockQ numMask numQ) 7 0 = true := by decide +kernel
theorem num1 : rangeAll (blockQ numMask numQ) 7 128 = true := by decide +kernel
theorem num2 : rangeAll (blockQ numMask numQ) 7 256 = true := by decide +kernel
theorem numH : rangeAll (hiQ numMask numHis) 14 0 = true := by decide +kernel
theorem numC : codesP numHis numP = true := by decide +kernel

theorem numeric_exact (c : Nat) : isNumeric c = (isDigit c || inRuns numericRuns c) := by
  have hc : covers numHis numericRuns = true := by decide +kernel
  by_cases h : c ≤ maxUnicode
  · rcases pin num0 num1 num2 numH numC h with ⟨q, n⟩ | p
    · rw [off2 hc n, Bool.or_false, isDigit_flag]
      simpa [numQ, isNumeric] using q
    · simp only [numP, near2_eq, beq_iff_eq] at p
      exact p
  · rw [off2 hc (not_above (by decide +kernel) h), Bool.or_false, isDigit_flag, isNumeric, flags_above (above h),
      flags_above (above h)]

/-- `_PyUnicode_IsNumeric`, `unicodectype.c:139-144`, on every `Py_UCS4`: a character with a digit value, or one of
`numericRuns`. It is a truth value, not the number that the comment at `:136-137` speaks of. -/
def IsNumericExact : Prop :=
  (∀ c, isNumeric c = ((runVal (decimalRuns ++ digitRuns) c).isSome || inRuns numericRuns c)) ∧
  (∀ c, c < 256 → isNumeric c = decide ((48 ≤ c ∧ c ≤ 57) ∨ c = 0xB2 ∨ c = 0xB3 ∨ c = 0xB9 ∨ c = 0xBC ∨ c = 0xBD ∨ c = 0xBE)) ∧
  isNumeric 0x660 = true ∧ isNumeric 0x2160 = true ∧ isNumeric 0x4E00 = true ∧ isNumeric 0x10107 = true ∧
  isNumeric 0x4E02 = false ∧ isNumeric 0x10400 = false ∧
  (∀ c, 0x110000 ≤ c → isNumeric c = false)

theorem isNumericExact_proven : IsNumericExact := by
  refine ⟨fun c => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun c h => flags_above h _⟩
  rw [← isDigitExact_proven.1 c]; exact numeric_exact c

end PyLean.UnicodeObj.Cty
