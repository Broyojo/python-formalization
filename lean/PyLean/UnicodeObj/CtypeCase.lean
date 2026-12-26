import PyLean.UnicodeObj.CtypeExact

/-!
The four full case mappings of `Objects/unicodectype.c` on every `Py_UCS4`.
-/

namespace PyLean.UnicodeObj.Cty

open Tables

/-! ## Full case mappings -/

/-- The mapping of a record has one element, whatever the code point. -/
def oneQ (field : TypeRecord → Int) (r : TypeRecord) : Bool :=
  !hasFlag r EXTENDED_CASE_MASK || decide ((field r).toNat >>> 24 = 1)

/-- The simple mapping, as `_PyUnicode_ToUppercase`, `ToLowercase` and `ToTitlecase` have it. -/
def simpleOf (field : TypeRecord → Int) (c : Nat) : Nat :=
  if hasFlag (gettyperecord c) EXTENDED_CASE_MASK then extendedCaseAt ((field (gettyperecord c)).toNat &&& 0xFFFF)
  else addUCS4 c (field (gettyperecord c))

theorem full_one {field : TypeRecord → Int} {c : Nat} (h : oneQ field (gettyperecord c) = true) :
    toFull field c = [simpleOf field c] := by
  simp only [oneQ, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  simp only [toFull, simpleOf]
  split
  · rename_i hx
    rcases h with h | h
    · rw [hx] at h; cases h
    · rw [h]; rfl
  · rfl

theorem one_above (field : TypeRecord → Int) {c : Nat} (h : 0x110000 ≤ c) : oneQ field (gettyperecord c) = true := by
  simp only [oneQ, flags_above h, Bool.not_false, Bool.true_or]

theorem add0 {c : Nat} (h : c < 2 ^ 32) : addUCS4 c 0 = c := by
  have h2 : (2 : Int) ^ 32 = 4294967296 := by decide
  have : ((c : Int) + 0) % 2 ^ 32 = c := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [addUCS4, this]
  simp

theorem full_above {field : TypeRecord → Int} (hf : field ⟨0, 0, 0, 0, 0, 0⟩ = 0) {c : Nat} (h : 0x110000 ≤ c) (h2 : c < 2 ^ 32) :
    toFull field c = [c] := by
  have hx : hasFlag ⟨0, 0, 0, 0, 0, 0⟩ EXTENDED_CASE_MASK = false := by decide
  simp only [toFull, record_above h, hx, hf, add0 h2, Bool.false_eq_true, ite_false]

/-- The mapping of `l`, or the simple one. -/
def multiOr (l : List (Nat × List Nat)) (c simple : Nat) : List Nat := (multiOf l c).getD [simple]

def upP (_ c : Nat) : Bool := decide (toUpperFull c = multiOr upperMulti c (toUppercase c))
theorem up0 : rangeAll (blockQ upMask (oneQ TypeRecord.upper)) 7 0 = true := by decide +kernel
theorem up1 : rangeAll (blockQ upMask (oneQ TypeRecord.upper)) 7 128 = true := by decide +kernel
theorem up2 : rangeAll (blockQ upMask (oneQ TypeRecord.upper)) 7 256 = true := by decide +kernel
theorem upH : rangeAll (hiQ upMask upHis) 14 0 = true := by decide +kernel
theorem upC : codesP upHis upP = true := by decide +kernel

theorem upper_exact (c : Nat) : toUpperFull c = multiOr upperMulti c (toUppercase c) := by
  have hc : (upperMulti.all fun r => upHis.contains (r.1 >>> 7)) = true := by decide +kernel
  by_cases h : c ≤ maxUnicode
  · rcases pin up0 up1 up2 upH upC h with ⟨q, n⟩ | p
    · rw [multiOr, offM hc n]; exact full_one q
    · simpa [upP] using p
  · rw [multiOr, offM hc (not_above (by decide +kernel) h)]; exact full_one (one_above _ (above h))

def tiP (_ c : Nat) : Bool := decide (toTitleFull c = multiOr titleMulti c (toTitlecase c))
theorem ti0 : rangeAll (blockQ tiMask (oneQ TypeRecord.title)) 7 0 = true := by decide +kernel
theorem ti1 : rangeAll (blockQ tiMask (oneQ TypeRecord.title)) 7 128 = true := by decide +kernel
theorem ti2 : rangeAll (blockQ tiMask (oneQ TypeRecord.title)) 7 256 = true := by decide +kernel
theorem tiH : rangeAll (hiQ tiMask tiHis) 14 0 = true := by decide +kernel
theorem tiC : codesP tiHis tiP = true := by decide +kernel

theorem title_exact (c : Nat) : toTitleFull c = multiOr titleMulti c (toTitlecase c) := by
  have hc : (titleMulti.all fun r => tiHis.contains (r.1 >>> 7)) = true := by decide +kernel
  by_cases h : c ≤ maxUnicode
  · rcases pin ti0 ti1 ti2 tiH tiC h with ⟨q, n⟩ | p
    · rw [multiOr, offM hc n]; exact full_one q
    · simpa [tiP] using p
  · rw [multiOr, offM hc (not_above (by decide +kernel) h)]; exact full_one (one_above _ (above h))

/-- The one lowercase mapping of more than one character that has no condition (SpecialCasing.txt): `İ` to `i` and U+0307. -/
def lowerMulti : List (Nat × List Nat) := [(0x130, [0x69, 0x307])]

def loP (_ c : Nat) : Bool := decide (toLowerFull c = multiOr lowerMulti c (toLowercase c))
theorem lo0 : rangeAll (blockQ loMask (oneQ TypeRecord.lower)) 7 0 = true := by decide +kernel
theorem lo1 : rangeAll (blockQ loMask (oneQ TypeRecord.lower)) 7 128 = true := by decide +kernel
theorem lo2 : rangeAll (blockQ loMask (oneQ TypeRecord.lower)) 7 256 = true := by decide +kernel
theorem loH : rangeAll (hiQ loMask loHis) 14 0 = true := by decide +kernel
theorem loC : codesP loHis loP = true := by decide +kernel

theorem lower_exact (c : Nat) : toLowerFull c = multiOr lowerMulti c (toLowercase c) := by
  have hc : (lowerMulti.all fun r => loHis.contains (r.1 >>> 7)) = true := by decide +kernel
  by_cases h : c ≤ maxUnicode
  · rcases pin lo0 lo1 lo2 loH loC h with ⟨q, n⟩ | p
    · rw [multiOr, offM hc n]; exact full_one q
    · simpa [loP] using p
  · rw [multiOr, offM hc (not_above (by decide +kernel) h)]; exact full_one (one_above _ (above h))

/-- The folding of a record is its lowercase mapping, and has one element. -/
def foQ (r : TypeRecord) : Bool :=
  oneQ TypeRecord.lower r && !(hasFlag r EXTENDED_CASE_MASK && ((r.lower.toNat >>> 20) &&& 7) != 0)
/-- The folding by the lists: of more than one character, of one that is not the lowercase one, or the lowercase one. -/
def foldSpec (multi : List (Nat × List Nat)) (runs : List (Nat × Nat × Nat)) (c : Nat) : List Nat :=
  multiOr multi c ((runVal runs c).getD (toLowercase c))
def foP (_ c : Nat) : Bool := decide (toFoldedFull c = foldSpec foldMulti foldRuns c)
theorem fo0 : rangeAll (blockQ foMask foQ) 7 0 = true := by decide +kernel
theorem fo1 : rangeAll (blockQ foMask foQ) 7 128 = true := by decide +kernel
theorem fo2 : rangeAll (blockQ foMask foQ) 7 256 = true := by decide +kernel
theorem foH : rangeAll (hiQ foMask foHis) 14 0 = true := by decide +kernel
theorem foC : codesP foHis foP = true := by decide +kernel

theorem folded_lower {c : Nat} (h : foQ (gettyperecord c) = true) : toFoldedFull c = [toLowercase c] := by
  simp only [foQ, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [toFoldedFull, h.2, Bool.false_eq_true, ite_false]
  exact full_one h.1

theorem folded_exact (c : Nat) : toFoldedFull c = foldSpec foldMulti foldRuns c := by
  have hc : (foldMulti.all fun r => foHis.contains (r.1 >>> 7)) = true := by decide +kernel
  have hr : covers foHis (foldRuns.map fun r => (r.1, r.2.1)) = true := by decide +kernel
  have off : c >>> 7 ∉ foHis → foQ (gettyperecord c) = true → toFoldedFull c = foldSpec foldMulti foldRuns c := by
    intro n q
    rw [foldSpec, multiOr, offM hc n, off3 hr n]; exact folded_lower q
  by_cases h : c ≤ maxUnicode
  · rcases pin fo0 fo1 fo2 foH foC h with ⟨q, n⟩ | p
    · exact off n q
    · simpa [foP] using p
  · refine off (not_above (by decide +kernel) h) ?_
    simp only [foQ, one_above _ (above h), flags_above (above h), Bool.false_and, Bool.not_false, Bool.and_self]

/-- Latin-1 capitals: `A-Z` and U+00C0-U+00DE but the multiplication sign. -/
def latin1Upper (c : Nat) : Bool := decide ((65 ≤ c ∧ c ≤ 90) ∨ (0xC0 ≤ c ∧ c ≤ 0xDE ∧ c ≠ 0xD7))

/-- The capital of a Latin-1 character with a capital of one character: the micro sign has the Greek capital mu, `ÿ` has U+0178. -/
def latin1ToUpper (c : Nat) : Nat :=
  if (97 ≤ c ∧ c ≤ 122) ∨ (0xE0 ≤ c ∧ c ≤ 0xFE ∧ c ≠ 0xF7) then c - 32
  else if c = 0xB5 then 0x39C else if c = 0xFF then 0x178 else c

/-- `_PyUnicode_ToLowerFull`, `unicodectype.c:202-216`, on every `Py_UCS4`: `İ` gives two characters, every other the one of
`_PyUnicode_ToLowercase`; in Latin-1 that is `c + 32` for a capital and `c` else. -/
def ToLowerFullExact : Prop :=
  (∀ c, toLowerFull c = if c = 0x130 then [0x69, 0x307] else [toLowercase c]) ∧
  (∀ c, c < 256 → toLowerFull c = [if latin1Upper c then c + 32 else c]) ∧
  toLowerFull 0x178 = [0xFF] ∧ toLowerFull 0x3A3 = [0x3C3] ∧ toLowerFull 0x1E9E = [0xDF] ∧ toLowerFull 0x13A0 = [0xAB70] ∧
  toLowerFull 0x1F88 = [0x1F80] ∧ toLowerFull 0x10400 = [0x10428] ∧ toLowerFull 0x1E921 = [0x1E943] ∧
  toLowerFull 0xFB03 = [0xFB03] ∧ toLowerFull 0x10FFFF = [0x10FFFF] ∧
  (∀ c, 0x110000 ≤ c → c < 2 ^ 32 → toLowerFull c = [c])

theorem toLowerFullExact_proven : ToLowerFullExact := by
  refine ⟨fun c => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun c h h2 => full_above rfl h h2⟩
  rw [lower_exact, multiOr, multiOf, lowerMulti]
  by_cases h : c = 0x130
  · subst h; rfl
  · have : (0x130 == c) = false := by simpa using fun e => h (Eq.symm e)
    simp only [List.find?_cons, this, List.find?_nil, Option.map_none, Option.getD_none, ite_eq_right h]

/-- `_PyUnicode_ToUpperFull`, `unicodectype.c:234-248`, on every `Py_UCS4`: the 102 mappings of `upperMulti` with every one of
their characters, and for every other character the one of `_PyUnicode_ToUppercase`. -/
def ToUpperFullExact : Prop :=
  (∀ c, toUpperFull c = multiOr upperMulti c (toUppercase c)) ∧
  (∀ c, c < 256 → toUpperFull c = if c = 0xDF then [0x53, 0x53] else [latin1ToUpper c]) ∧
  toUpperFull 0xDF = [0x53, 0x53] ∧ toUpperFull 0xFB03 = [0x46, 0x46, 0x49] ∧ toUpperFull 0x390 = [0x399, 0x308, 0x301] ∧
  toUpperFull 0x1F80 = [0x1F08, 0x399] ∧ toUpperFull 0x1F88 = [0x1F08, 0x399] ∧ toUpperFull 0x1C5 = [0x1C4] ∧
  toUpperFull 0x130 = [0x130] ∧ toUpperFull 0x1E9E = [0x1E9E] ∧ toUpperFull 0xAB70 = [0x13A0] ∧
  toUpperFull 0x10428 = [0x10400] ∧ toUpperFull 0x1E943 = [0x1E921] ∧ toUpperFull 0x10FFFF = [0x10FFFF] ∧
  (∀ c, 0x110000 ≤ c → c < 2 ^ 32 → toUpperFull c = [c])

theorem toUpperFullExact_proven : ToUpperFullExact := by
  refine ⟨upper_exact, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun c h h2 => full_above rfl h h2⟩

/-- `_PyUnicode_ToTitleFull`, `unicodectype.c:218-232`, on every `Py_UCS4`: the 48 mappings of `titleMulti` with every one of
their characters, and for every other character the one of `_PyUnicode_ToTitlecase`. It is not the uppercase mapping: `ß` gives
`Ss`, U+1F80 gives U+1F88, U+01C4 gives U+01C5. -/
def ToTitleFullExact : Prop :=
  (∀ c, toTitleFull c = multiOr titleMulti c (toTitlecase c)) ∧
  (∀ c, c < 256 → toTitleFull c = if c = 0xDF then [0x53, 0x73] else [latin1ToUpper c]) ∧
  toTitleFull 0xDF = [0x53, 0x73] ∧ toTitleFull 0xFB03 = [0x46, 0x66, 0x69] ∧ toTitleFull 0x390 = [0x399, 0x308, 0x301] ∧
  toTitleFull 0x1F80 = [0x1F88] ∧ toTitleFull 0x1C4 = [0x1C5] ∧ toTitleFull 0x1C5 = [0x1C5] ∧ toTitleFull 0x130 = [0x130] ∧
  toTitleFull 0x10D0 = [0x10D0] ∧ toUpperFull 0x10D0 = [0x1C90] ∧
  toTitleFull 0x10428 = [0x10400] ∧ toTitleFull 0x1E943 = [0x1E921] ∧ toTitleFull 0x10FFFF = [0x10FFFF] ∧
  (∀ c, 0x110000 ≤ c → c < 2 ^ 32 → toTitleFull c = [c])

theorem toTitleFullExact_proven : ToTitleFullExact := by
  refine ⟨title_exact, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun c h h2 => full_above rfl h h2⟩

/-- `_PyUnicode_ToFoldedFull`, `unicodectype.c:250-263`, on every `Py_UCS4`: the 104 foldings of `foldMulti` with every one of
their characters; the foldings of `foldRuns`, which are one character and not the lowercase one; and for every other character,
one with an extended record too, the one of `_PyUnicode_ToLowercase`. -/
def ToFoldedFullExact : Prop :=
  (∀ c, toFoldedFull c = foldSpec foldMulti foldRuns c) ∧
  (∀ c, c < 256 → toFoldedFull c = if c = 0xDF then [0x73, 0x73] else if c = 0xB5 then [0x3BC]
    else [if latin1Upper c then c + 32 else c]) ∧
  toFoldedFull 0xDF = [0x73, 0x73] ∧ toFoldedFull 0x1E9E = [0x73, 0x73] ∧ toFoldedFull 0xFB03 = [0x66, 0x66, 0x69] ∧
  toFoldedFull 0x390 = [0x3B9, 0x308, 0x301] ∧ toFoldedFull 0x130 = [0x69, 0x307] ∧ toFoldedFull 0x3C2 = [0x3C3] ∧
  toFoldedFull 0x13A0 = [0x13A0] ∧ toFoldedFull 0xAB70 = [0x13A0] ∧ toFoldedFull 0x1F88 = [0x1F00, 0x3B9] ∧
  toFoldedFull 0x1C5 = [0x1C6] ∧ toFoldedFull 0x10400 = [0x10428] ∧ toFoldedFull 0x10FFFF = [0x10FFFF] ∧
  (∀ c, 0x110000 ≤ c → c < 2 ^ 32 → toFoldedFull c = [c])

theorem toFoldedFullExact_proven : ToFoldedFullExact := by
  refine ⟨folded_exact, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun c h h2 => ?_⟩
  simp only [toFoldedFull, flags_above h, Bool.false_and, Bool.false_eq_true, ite_false]
  exact full_above rfl h h2

end PyLean.UnicodeObj.Cty
