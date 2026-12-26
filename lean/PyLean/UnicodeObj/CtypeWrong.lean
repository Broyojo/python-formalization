import PyLean.UnicodeObj.CtypeRecord

/-!
Wrong bodies for the functions of `CtypeNums.lean`, `CtypeIdent.lean`, `CtypeCase.lean` and `CtypeRecord.lean`, each of which
breaks the statement of its function. Most of them passed the older statements about these functions: they are the bodies that a
review named.
-/

namespace PyLean.UnicodeObj.Cty

open Tables

/-- `f` is not the function that `spec` describes. -/
def Rejected {α : Type} (spec f : Nat → α) : Prop := ¬∀ c, f c = spec c

theorem rejected {α : Type} [DecidableEq α] {spec f : Nat → α} (c : Nat) (h : decide (f c = spec c) = false) : Rejected spec f :=
  fun a => (of_decide_eq_false h) (a c)

/-! ## Values -/

/-- The DIGIT mask and field; the DECIMAL mask with -1 above ASCII; the DECIMAL mask with every value above ASCII 0; no test. -/
theorem toDecimalDigit_wrong :
    Rejected (valOr decimalRuns) toDigit ∧
    Rejected (valOr decimalRuns) (fun c => if c < 128 then toDecimalDigit c else -1) ∧
    Rejected (valOr decimalRuns) (fun c => if c < 128 then toDecimalDigit c else if isDecimalDigit c then 0 else -1) ∧
    Rejected (valOr decimalRuns) (fun c => (gettyperecord c).decimal) ∧
    Rejected (valOr decimalRuns) (fun c => if c < 0x10000 then toDecimalDigit c else -1) :=
  ⟨rejected 0xB2 (by decide +kernel), rejected 0x660 (by decide +kernel), rejected 0x661 (by decide +kernel),
    rejected 0x41 (by decide +kernel), rejected 0x1D7CE (by decide +kernel)⟩

/-- False above ASCII; true for superscript two; `ToDecimalDigit(ch) > 0`; a constant false. -/
theorem isDecimalDigit_wrong :
    let spec := fun c => (runVal decimalRuns c).isSome
    Rejected spec (fun c => decide (c < 128) && isDecimalDigit c) ∧ Rejected spec (fun c => isDecimalDigit c || c == 0xB2) ∧
    Rejected spec (fun c => decide (toDecimalDigit c > 0)) ∧ Rejected spec (fun _ => false) ∧ Rejected spec isDigit :=
  ⟨rejected 0x660 (by decide +kernel), rejected 0xB2 (by decide +kernel), rejected 0x30 (by decide +kernel),
    rejected 0x30 (by decide +kernel), rejected 0xB3 (by decide +kernel)⟩

/-- The DECIMAL mask and field; -1 above ASCII; a wrong value for every digit that is no decimal; the NUMERIC mask. -/
theorem toDigit_wrong :
    let spec := valOr (decimalRuns ++ digitRuns)
    Rejected spec toDecimalDigit ∧ Rejected spec (fun c => if c < 128 then toDigit c else -1) ∧
    Rejected spec (fun c => if isDecimalDigit c then toDigit c else if isDigit c then 7 else -1) ∧
    Rejected spec (fun c => if isNumeric c then (gettyperecord c).digit else -1) :=
  ⟨rejected 0xB2 (by decide +kernel), rejected 0x660 (by decide +kernel), rejected 0xB9 (by decide +kernel),
    rejected 0xBD (by decide +kernel)⟩

/-- `isDecimalDigit`; the NUMERIC flag; false above ASCII. -/
theorem isDigit_wrong :
    let spec := fun c => (runVal (decimalRuns ++ digitRuns) c).isSome
    Rejected spec isDecimalDigit ∧ Rejected spec isNumeric ∧ Rejected spec (fun c => decide (c < 128) && isDigit c) :=
  ⟨rejected 0xB2 (by decide +kernel), rejected 0xBD (by decide +kernel), rejected 0x660 (by decide +kernel)⟩

/-- A constant true; the DIGIT flag; that or U+4E00; false above the BMP. -/
theorem isNumeric_wrong :
    let spec := fun c => (runVal (decimalRuns ++ digitRuns) c).isSome || inRuns numericRuns c
    Rejected spec (fun _ => true) ∧ Rejected spec isDigit ∧ Rejected spec (fun c => isDigit c || c == 0x4E00) ∧
    Rejected spec (fun c => decide (c < 0x10000) && isNumeric c) :=
  ⟨rejected 0x41 (by decide +kernel), rejected 0xBD (by decide +kernel), rejected 0x2160 (by decide +kernel),
    rejected 0x10107 (by decide +kernel)⟩

/-! ## Identifiers -/

/-- The ASCII letters and U+2160; the letters; a constant false; the XID_Continue mask. -/
theorem isXidStart_wrong :
    let spec := fun c => (isAlpha c && !inRuns alphaNotStart c) || inRuns startNotAlpha c
    Rejected spec (fun c => (decide (c < 128) && isXidStart c) || c == 0x2160) ∧ Rejected spec isAlpha ∧
    Rejected spec (fun _ => false) ∧ Rejected spec isXidContinue :=
  ⟨rejected 0x3B1 (by decide +kernel), rejected 0xE33 (by decide +kernel), rejected 0x41 (by decide +kernel),
    rejected 0x30 (by decide +kernel)⟩

/-- XID_Start or an ASCII digit or the underscore; a constant true; the XID_Start mask; letter or decimal digit. -/
theorem isXidContinue_wrong :
    let spec := fun c => isXidStart c || isDecimalDigit c || inRuns continueOnly c
    Rejected spec (fun c => isXidStart c || decide (48 ≤ c ∧ c ≤ 57) || c == 95) ∧ Rejected spec (fun _ => true) ∧
    Rejected spec isXidStart ∧ Rejected spec (fun c => isAlpha c || isDecimalDigit c || c == 95) :=
  ⟨rejected 0x300 (by decide +kernel), rejected 0x20 (by decide +kernel), rejected 0x30 (by decide +kernel),
    rejected 0xB7 (by decide +kernel)⟩

/-! ## Case mappings -/

/-- Only the first code point; no count (`n = 1`); the count read at bit 20; the identity above ASCII. -/
theorem toLowerFull_wrong :
    let spec := fun c => if c = 0x130 then [0x69, 0x307] else [toLowercase c]
    Rejected spec (fun c => [toLowercase c]) ∧ Rejected spec (fun c => (toLowerFull c).take 1) ∧
    Rejected spec (fun c =>
      let r := gettyperecord c
      if hasFlag r EXTENDED_CASE_MASK then extendedRun (r.lower.toNat &&& 0xFFFF) ((r.lower.toNat >>> 20) &&& 7)
      else toLowerFull c) ∧
    Rejected spec (fun c => if c < 128 then toLowerFull c else [c]) ∧ Rejected spec toFoldedFull :=
  ⟨rejected 0x130 (by decide +kernel), rejected 0x130 (by decide +kernel), rejected 0x1F80 (by decide +kernel),
    rejected 0xC0 (by decide +kernel), rejected 0xDF (by decide +kernel)⟩

/-- The title mapping; only the first code point; the first two; another second code point. -/
theorem toUpperFull_wrong :
    let spec := fun c => multiOr upperMulti c (toUppercase c)
    Rejected spec toTitleFull ∧ Rejected spec (fun c => [toUppercase c]) ∧ Rejected spec (fun c => (toUpperFull c).take 2) ∧
    Rejected spec (fun c => (toUpperFull c).mapIdx fun i x => if i = 0 then x else 0x301) :=
  ⟨rejected 0xDF (by decide +kernel), rejected 0xDF (by decide +kernel), rejected 0x390 (by decide +kernel),
    rejected 0xFB03 (by decide +kernel)⟩

/-- The uppercase mapping; that wherever the first elements agree; only the first code point; the first two. -/
theorem toTitleFull_wrong :
    let spec := fun c => multiOr titleMulti c (toTitlecase c)
    Rejected spec toUpperFull ∧
    Rejected spec (fun c => if toUppercase c = toTitlecase c then toUpperFull c else toTitleFull c) ∧
    Rejected spec (fun c => [toTitlecase c]) ∧ Rejected spec (fun c => (toTitleFull c).take 2) :=
  ⟨rejected 0x1C4 (by decide +kernel), rejected 0xDF (by decide +kernel), rejected 0xDF (by decide +kernel),
    rejected 0xFB03 (by decide +kernel)⟩

/-- `ToFoldedFull` with another place and another count. -/
def foldAt (place count : Nat → Nat) (c : Nat) : List Nat :=
  let r := gettyperecord c
  let l := r.lower.toNat
  if hasFlag r EXTENDED_CASE_MASK && ((l >>> 20) &&& 7) != 0 then extendedRun (place l) (count l) else toLowerFull c

/-- The lowercase mapping, wrong at each of U+00DF, U+03C2, U+13A0 and U+1E9E; the identity above ASCII; the place without the
length of the lowercase mapping; that length as the count; no fall-through for an extended record with no folding of its own. -/
theorem toFoldedFull_wrong :
    let spec := foldSpec foldMulti foldRuns
    Rejected spec toLowerFull ∧ (∀ c ∈ [0xDF, 0x3C2, 0x13A0, 0x1E9E], toLowerFull c ≠ spec c) ∧
    Rejected spec (fun c => if c < 128 then toFoldedFull c else [c]) ∧
    Rejected spec (foldAt (fun l => l &&& 0xFFFF) fun l => (l >>> 20) &&& 7) ∧
    Rejected spec (foldAt (fun l => (l &&& 0xFFFF) + (l >>> 24)) fun l => l >>> 24) ∧
    Rejected spec (fun c => if hasFlag (gettyperecord c) EXTENDED_CASE_MASK && toFoldedFull c == toLowerFull c then [c]
      else toFoldedFull c) :=
  ⟨rejected 0xDF (by decide +kernel), by decide +kernel, rejected 0xC0 (by decide +kernel), rejected 0xDF (by decide +kernel),
    rejected 0xDF (by decide +kernel), rejected 0x130 (by decide +kernel)⟩

/-! ## The record -/

/-- `gettyperecord` that drops the low bits of `code`. -/
def recordNoLow (code : Nat) : TypeRecord :=
  recordAt (pickChunked index2Chunk 6 16 (pickChunked index1Chunk 6 16 (code >>> shift) <<< shift))

/-- Record 0 always; record 0 above the BMP; no low bits; the record of U+10000 from 0x110000 on; the digit field doubled above
ASCII; the case fields 0 above Latin-1. -/
theorem gettyperecord_wrong :
    ¬RecordSpec (fun _ => ⟨0, 0, 0, 0, 0, 0⟩) ∧
    ¬RecordSpec (fun c => if c < 0x10000 then gettyperecord c else ⟨0, 0, 0, 0, 0, 0⟩) ∧
    ¬RecordSpec recordNoLow ∧
    ¬RecordSpec (fun c => if c < 0x110000 then gettyperecord c else gettyperecord 0x10000) ∧
    ¬RecordSpec (fun c => if c < 128 then gettyperecord c else { gettyperecord c with digit := 2 * (gettyperecord c).digit }) ∧
    ¬RecordSpec (fun c => if c < 256 then gettyperecord c else { gettyperecord c with upper := 0, lower := 0, title := 0 }) := by
  unfold RecordSpec
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.2.1 65 (by decide)).1 (by decide +kernel)
  · exact absurd h.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)
  · exact absurd (h.2.1 65 (by decide)).1 (by decide +kernel)
  · exact absurd (h.1 0x110000 (by decide)) (by decide +kernel)
  · exact absurd h.2.2.2.2.2.1 (by decide +kernel)
  · exact absurd h.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel)

end PyLean.UnicodeObj.Cty
