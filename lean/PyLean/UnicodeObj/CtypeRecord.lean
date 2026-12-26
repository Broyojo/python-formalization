import PyLean.UnicodeObj.CtypeNums
import PyLean.UnicodeObj.CtypeIdent
import PyLean.UnicodeObj.CtypeCase

/-!
`gettyperecord` of `Objects/unicodectype.c` on every `Py_UCS4`.
-/

namespace PyLean.UnicodeObj.Cty

open Tables

/-! ## The record itself -/

/-- The sum of the masks whose test holds. -/
def flagSum (l : List (Bool × Nat)) : Nat := l.foldl (fun n p => if p.1 then n + p.2 else n) 0

/-- Latin-1 small letters: `a-z`, U+00DF-U+00FF but the division sign, the micro sign and the two ordinal indicators. -/
def latin1Lower (c : Nat) : Bool :=
  decide ((97 ≤ c ∧ c ≤ 122) ∨ (0xDF ≤ c ∧ c ≤ 0xFF ∧ c ≠ 0xF7) ∨ c = 0xAA ∨ c = 0xB5 ∨ c = 0xBA)

/-- The flags of a Latin-1 record but bits 4 and 5, which `makeunicodedata.py` sets for line breaks and spaces and which no
function of `unicodectype.c` reads. -/
def latin1Flags (c : Nat) : Nat :=
  let dec := decide (48 ≤ c ∧ c ≤ 57)
  let dig := dec || decide (c = 0xB2 ∨ c = 0xB3 ∨ c = 0xB9)
  flagSum [(latin1Letter c, ALPHA_MASK), (dec, DECIMAL_MASK), (dig, DIGIT_MASK), (latin1Lower c, LOWER_MASK),
    (latin1Upper c, UPPER_MASK), (latin1Letter c, XID_START_MASK),
    (latin1Letter c || dec || decide (c = 95 ∨ c = 0xB7), XID_CONTINUE_MASK), (latin1Printable c, PRINTABLE_MASK),
    (dig || decide (c = 0xBC ∨ c = 0xBD ∨ c = 0xBE), NUMERIC_MASK), (decide (c ∈ latin1Ignorable), CASE_IGNORABLE_MASK),
    (latin1Lower c || latin1Upper c, CASED_MASK), (decide (c = 0xB5 ∨ c = 0xDF), EXTENDED_CASE_MASK)]

/-- What `gettyperecord`, `unicodectype.c:44-58`, gives for every `Py_UCS4`. From 0x110000 on it is record 0, every field of which is 0. On
Latin-1 every field is that of the character charts, but for the two extended records, whose case fields are places in
`_PyUnicode_ExtendedCase`. On every code point the digit fields are the values of the lists, or 0, and the flags of the digits,
the numbers and the identifiers are those of the lists. And whole records at both ends of the BMP and in the other planes. -/
def RecordSpec (g : Nat → TypeRecord) : Prop :=
  (∀ c, 0x110000 ≤ c → g c = ⟨0, 0, 0, 0, 0, 0⟩) ∧
  (∀ c, c < 256 →
    (g c).flags &&& 0xFFCF = latin1Flags c ∧
    (g c).decimal = (if 48 ≤ c ∧ c ≤ 57 then c - 48 else 0) ∧
    (g c).digit = (if 48 ≤ c ∧ c ≤ 57 then c - 48 else if c = 0xB2 then 2 else if c = 0xB3 then 3
      else if c = 0xB9 then 1 else 0) ∧
    (c ≠ 0xB5 → c ≠ 0xDF →
      (g c).upper = (latin1ToUpper c : Int) - c ∧ (g c).title = (latin1ToUpper c : Int) - c ∧
      (g c).lower = if latin1Upper c then 32 else 0)) ∧
  (∀ c, (hasFlag (g c) DECIMAL_MASK = (runVal decimalRuns c).isSome) ∧
    (∀ v, runVal decimalRuns c = some v → (g c).decimal = v) ∧
    (hasFlag (g c) DIGIT_MASK = (runVal (decimalRuns ++ digitRuns) c).isSome) ∧
    (∀ v, runVal (decimalRuns ++ digitRuns) c = some v → (g c).digit = v) ∧
    (hasFlag (g c) NUMERIC_MASK = ((runVal (decimalRuns ++ digitRuns) c).isSome || inRuns numericRuns c)) ∧
    (hasFlag (g c) XID_START_MASK =
      ((hasFlag (g c) ALPHA_MASK && !inRuns alphaNotStart c) || inRuns startNotAlpha c)) ∧
    (hasFlag (g c) XID_CONTINUE_MASK =
      (hasFlag (g c) XID_START_MASK || (runVal decimalRuns c).isSome || inRuns continueOnly c))) ∧
  g 0xB5 = ⟨0x1000002, 0x1100000, 0x1000002, 0, 0, 0x6709⟩ ∧
  g 0xDF = ⟨0x2000006, 0x1200003, 0x2000008, 0, 0, 0x6709⟩ ∧
  g 0x661 = ⟨0, 0, 0, 1, 1, 0xE06⟩ ∧ g 0x2160 = ⟨0, 16, 0, 0, 0, 0x2F80⟩ ∧
  g 0x4E00 = ⟨0, 0, 0, 0, 0, 0xF01⟩ ∧ g 0xFFFF = ⟨0, 0, 0, 0, 0, 0⟩ ∧
  g 0x10000 = ⟨0, 0, 0, 0, 0, 0x701⟩ ∧ g 0x10400 = ⟨0, 40, 0, 0, 0, 0x2781⟩ ∧
  g 0x1D7FF = ⟨0, 0, 0, 9, 9, 0xE06⟩ ∧ g 0x1E943 = ⟨-34, 0, -34, 0, 0, 0x2709⟩ ∧
  g 0x20001 = ⟨0, 0, 0, 0, 0, 0xF01⟩ ∧ g 0xE0100 = ⟨0, 0, 0, 0, 0, 0x1600⟩ ∧
  g 0x10FFFF = ⟨0, 0, 0, 0, 0, 0⟩

/-- `RecordSpec` of `gettyperecord`. -/
def RecordExact : Prop := RecordSpec gettyperecord

theorem valOr_some {l : List (Nat × Nat × Nat)} {c v : Nat} (h : runVal l c = some v) : valOr l c = v := by
  simp only [valOr, h]

theorem recordExact_proven : RecordExact := by
  unfold RecordExact RecordSpec
  refine ⟨fun c h => record_above h, by decide +kernel, fun c => ⟨?_, ?_, ?_, ?_, ?_, xidStart_exact c, ?_⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [← isDecimalDigit_flag]; exact isDecimalDigitExact_proven.1 c
  · intro v h
    have e := decimal_exact c
    rw [valOr_some h] at e
    simp only [toDecimalDigit] at e
    split at e <;> omega
  · rw [← isDigit_flag]; exact isDigitExact_proven.1 c
  · intro v h
    have e := digit_exact c
    rw [valOr_some h] at e
    simp only [toDigit] at e
    split at e <;> omega
  · exact isNumericExact_proven.1 c
  · rw [← isDecimalDigitExact_proven.1 c]; exact xidContinue_exact c

end PyLean.UnicodeObj.Cty
