import PyLean.CoreLibs.Ucd.Proofs

/-! Wrong functions that the laws for the simple properties refute. -/

namespace PyLean.CoreLibs.Ucd
set_option maxRecDepth 40000

def text (s : String) (n : Nat) : String := s ++ toString n
/-- Some tables: the record i has the values i + 1, i + 2 and so on. -/
def T0 : Tables where
  index1 k := k % 3
  index2 k := k % 5
  records i := ⟨i + 1, i + 2, i + 3, i + 4, i + 5, i + 6, i + 7, i % 2⟩
  categoryNames := text "C"
  bidirectionalNames := text "B"
  widthNames := text "W"
  graphemeNames := text "G"
  incbNames := text "I"
  blocks := [⟨0, 127, 0⟩, ⟨128, 255, 1⟩, ⟨512, 600, 2⟩, ⟨700, 800, 3⟩]
  blockNames := text "Block"
  decompIndex1 k := k % 3
  decompIndex2 k := k % 7 * 3
  decompData i := if i % 3 = 0 then 513 else 64 + i
  decompPrefix p := if p = 1 then "<super>" else ""
  toDecimal c := if c = 50 then 2 else -1
  toDigit c := if c = 50 ∨ c = 178 then 2 else -1
  toNumeric c := if c = 50 then 0x4000000000000000 else if c = 65 then 0xBFF0000000000000 else 0
  xidStart c := if c = 65 then 8 else 0
  xidContinue c := if c = 50 then 8 else 0
theorem gaps0 : ∀ i j : Fin T0.blocks.length, i < j → T0.blocks[i.1].last < T0.blocks[j.1].first := by decide +kernel
theorem sorted0 : Sorted T0.blocks :=
  ⟨by decide +kernel, fun i j hi hj h => gaps0 ⟨i, hi⟩ ⟨j, hj⟩ h⟩
/-- No change, unassigned, and every value changed -/
def same0 (_ : Nat) : Old := ⟨255, 255, 255, 255, 255, 0⟩
def gone (_ : Nat) : Old := ⟨255, 0, 255, 255, 255, 0⟩
def moved (_ : Nat) : Old := ⟨9, 8, 7, 1, 6, 0x3FF0000000000000⟩
/-- The value was 0, and the number was none. -/
def small (_ : Nat) : Old := ⟨0, 8, 0, 0, 0, 0xBFF0000000000000⟩
abbrev F0 : Fns := fns
theorem getrecord_wrong1 : ¬ Law { F0 with getrecord := fun T c => T.records (T.index2 (T.index1 (c / 128) * 128 + c % 128)) } := fun q => absurd (q.getrecord T0 0x110005) (by decide +kernel)
theorem getrecord_wrong2 : ¬ Law { F0 with getrecord := fun T c => T.records (T.index2 (T.index1 (c / 256) * 256 + c % 256)) } := fun q => absurd (q.getrecord T0 400) (by decide +kernel)
theorem getrecord_wrong3 : ¬ Law { F0 with getrecord := fun T c => T.records (T.index2 (T.index1 (c / 128) + c % 128)) } := fun q => absurd (q.getrecord T0 300) (by decide +kernel)
theorem decimal_wrong1 : ¬ Law { F0 with decimal := fun T s c d => Ucd.decimal T none c d } := fun q => absurd (q.decimalOld T0 gone 50 true (by decide)) (by decide +kernel)
theorem decimal_wrong2 : ¬ Law { F0 with decimal := fun T s c d => Ucd.decimal T (s.map fun g k => if (g k).decimal = 0 then { g k with decimal := 255 } else g k) c d } := fun q => absurd (q.decimalOld T0 small 50 true (by decide)) (by decide +kernel)
theorem decimal_wrong3 : ¬ Law { F0 with decimal := fun T s c d => match Ucd.decimal T s c d with | .error e _ => .error e "not a digit" | o => o } := fun q => absurd (q.decimalNow T0 65 false (by decide)) (by decide +kernel)
theorem decimal_wrong4 : ¬ Law { F0 with decimal := fun T s c d => Ucd.decimal T s c false } := fun q => absurd (q.decimalNow T0 65 true (by decide)) (by decide +kernel)
theorem decimal_wrong5 : ¬ Law { F0 with decimal := fun T s c d => Ucd.decimal { T with toDecimal := T.toDigit } s c d } := fun q => absurd (q.decimalNow T0 178 true (by decide)) (by decide +kernel)
theorem digit_wrong1 : ¬ Law { F0 with digit := fun T s c d => if (s.map fun g => (g (ucs4 c)).category) = some 0 then .given else Ucd.digit T s c d } := fun q => absurd (q.digit T0 (some gone) 50 true (by decide)) (by decide +kernel)
theorem digit_wrong2 : ¬ Law { F0 with digit := fun T s c d => Ucd.digit { T with toDigit := T.toDecimal } s c d } := fun q => absurd (q.digit T0 none 178 true (by decide)) (by decide +kernel)
theorem digit_wrong3 : ¬ Law { F0 with digit := fun T s c d => match Ucd.digit T s c d with | .error e _ => .error e "not a decimal" | o => o } := fun q => absurd (q.digit T0 none 65 false (by decide)) (by decide +kernel)
theorem numeric_wrong1 : ¬ Law { F0 with numeric := fun T s c d => Ucd.numeric T none c d } := fun q => absurd (q.numericOld T0 gone 50 true (by decide)) (by decide +kernel)
theorem numeric_wrong2 : ¬ Law { F0 with numeric := fun T s c d => Ucd.numeric T (s.map fun g k => if (g k).numeric = MINUS1 then { g k with numeric := 0 } else g k) c d } := fun q => absurd (q.numericOld T0 small 50 true (by decide)) (by decide +kernel)
theorem numeric_wrong3 : ¬ Law { F0 with numeric := fun T s c d => if T.toNumeric (ucs4 c) = 0 then .given else Ucd.numeric T s c d } := fun q => absurd (q.numericNow T0 66 true (by decide)) (by decide +kernel)
theorem numeric_wrong4 : ¬ Law { F0 with numeric := fun T s c d => .float (T.toNumeric (ucs4 c)) } := fun q => absurd (q.numericNow T0 65 false (by decide)) (by decide +kernel)
theorem category_wrong1 : ¬ Law { F0 with category := fun T s c => Ucd.category T none c } := fun q => absurd (q.category T0 (some moved) 65 (by decide)) (by decide +kernel)
theorem category_wrong2 : ¬ Law { F0 with category := fun T s c => Ucd.category T (s.map fun g k => if (g k).category = 0 then { g k with category := 255 } else g k) c } := fun q => absurd (q.category T0 (some gone) 65 (by decide)) (by decide +kernel)
theorem category_wrong3 : ¬ Law { F0 with category := fun T s c => .str (T.bidirectionalNames (getrecord T (ucs4 c)).category) } := fun q => absurd (q.category T0 none 65 (by decide)) (by decide +kernel)
theorem bidirectional_wrong1 : ¬ Law { F0 with bidirectional := fun T s c => Ucd.bidirectional T none c } := fun q => absurd (q.bidirectional T0 (some gone) 65 (by decide)) (by decide +kernel)
theorem bidirectional_wrong2 : ¬ Law { F0 with bidirectional := fun T s c => Ucd.bidirectional T (s.map fun g k => { g k with bidir := (g k).category }) c } := fun q => absurd (q.bidirectional T0 (some moved) 65 (by decide)) (by decide +kernel)
theorem bidirectional_wrong3 : ¬ Law { F0 with bidirectional := fun T s c => Ucd.bidirectional T (s.map fun g k => if (g k).bidir = 0 then { g k with bidir := 255 } else g k) c } := fun q => absurd (q.bidirectional T0 (some small) 65 (by decide)) (by decide +kernel)
theorem combining_wrong1 : ¬ Law { F0 with combining := fun T s c => Ucd.combining T none c } := fun q => absurd (q.combining T0 (some gone) 65 (by decide)) (by decide +kernel)
theorem combining_wrong2 : ¬ Law { F0 with combining := fun T s c => match s with | some _ => 0 | none => Ucd.combining T s c } := fun q => absurd (q.combining T0 (some moved) 65 (by decide)) (by decide +kernel)
theorem combining_wrong3 : ¬ Law { F0 with combining := fun T s c => (getrecord T (ucs4 c)).bidirectional } := fun q => absurd (q.combining T0 none 65 (by decide)) (by decide +kernel)
theorem mirrored_wrong1 : ¬ Law { F0 with mirrored := fun T s c => Ucd.mirrored T none c } := fun q => absurd (q.mirrored T0 (some gone) 65 (by decide)) (by decide +kernel)
theorem mirrored_wrong2 : ¬ Law { F0 with mirrored := fun T s c => Ucd.mirrored T (s.map fun g k => if (g k).mirrored = 0 then { g k with mirrored := 255 } else g k) c } := fun q => absurd (q.mirrored T0 (some small) 65 (by decide)) (by decide +kernel)
theorem mirrored_wrong3 : ¬ Law { F0 with mirrored := fun T s c => min 1 (Ucd.mirrored T s c) } := fun q => absurd (q.mirrored T0 none 65 (by decide)) (by decide +kernel)
theorem width_wrong1 : ¬ Law { F0 with width := fun T s c => Ucd.width T none c } := fun q => absurd (q.width T0 (some gone) 65 (by decide)) (by decide +kernel)
theorem width_wrong2 : ¬ Law { F0 with width := fun T s c => Ucd.width T (s.map fun g k => { g k with width := (g k).mirrored }) c } := fun q => absurd (q.width T0 (some moved) 65 (by decide)) (by decide +kernel)
theorem width_wrong3 : ¬ Law { F0 with width := fun T s c => .str (T.categoryNames (getrecord T (ucs4 c)).width) } := fun q => absurd (q.width T0 none 65 (by decide)) (by decide +kernel)
theorem decomposition_wrong1 : ¬ Law { F0 with decomposition := fun T s c => Ucd.decomposition T none c } := fun q => absurd (q.unassigned T0 gone 65 (by decide) rfl) (by decide +kernel)
theorem decomposition_wrong2 : ¬ Law { F0 with decomposition := fun T s c => match Ucd.decomposition T s c with | .str t => .str (t ++ " 11A7") | o => o } := fun q => absurd (q.hangul T0 none 1 2 0 (by decide) (by decide) (by decide) (by simp)) (by decide +kernel)
theorem decomposition_wrong3 : ¬ Law { F0 with decomposition := fun T s c => .str (mapping T (place T.decompIndex1 T.decompIndex2 (ucs4 c))) } := fun q => absurd (q.hangul T0 none 1 2 3 (by decide) (by decide) (by decide) (by simp)) (by decide +kernel)
theorem decomposition_wrong4 : ¬ Law { F0 with decomposition := fun T s c => match Ucd.decomposition T s c with | .str t => .str (" " ++ t) | o => o } := fun q => absurd (q.decomposition T0 none 65 (by decide) (by decide) (by simp)) (by decide +kernel)
theorem decomposition_wrong5 : ¬ Law { F0 with decomposition := fun T s c => Ucd.decomposition { T with decompPrefix := fun _ => "" } s c } := fun q => absurd (q.decomposition T0 none 65 (by decide) (by decide) (by simp)) (by decide +kernel)
theorem decompRecord_wrong1 : ¬ Law { F0 with decompRecord := fun T s c => Ucd.decompRecord T none c } := fun q => absurd (q.decompRecord T0 (some gone) 65) (by decide +kernel)
theorem decompRecord_wrong2 : ¬ Law { F0 with decompRecord := fun T s c => (let r := Ucd.decompRecord T s c; (r.1 - 1, r.2)) } := fun q => absurd (q.decompRecord T0 none 65) (by decide +kernel)
theorem decompRecord_wrong3 : ¬ Law { F0 with decompRecord := fun T s c => (let r := Ucd.decompRecord T s c; (r.1, r.2.2, r.2.1)) } := fun q => absurd (q.decompRecord T0 none 65) (by decide +kernel)
theorem decompRecord_wrong4 : ¬ Law { F0 with decompRecord := fun T s c => Ucd.decompRecord T s (c % 0x110000) } := fun q => absurd (q.decompRecord T0 none 0x110041) (by decide +kernel)
theorem isxidstart_wrong1 : ¬ Law { F0 with isxidstart := fun T c => Ucd.isxidcontinue T c } := fun q => absurd (q.isxidstart T0 50 (by decide)) (by decide +kernel)
theorem isxidstart_wrong2 : ¬ Law { F0 with isxidstart := fun T c => .long (T.xidStart (ucs4 c)) } := fun q => absurd (q.isxidstart T0 65 (by decide)) (by decide +kernel)
theorem isxidstart_wrong3 : ¬ Law { F0 with isxidstart := fun T c => .bool (T.xidStart (ucs4 c) == 1) } := fun q => absurd (q.isxidstart T0 65 (by decide)) (by decide +kernel)
theorem isxidcontinue_wrong1 : ¬ Law { F0 with isxidcontinue := fun T c => Ucd.isxidstart T c } := fun q => absurd (q.isxidcontinue T0 65 (by decide)) (by decide +kernel)
theorem isxidcontinue_wrong2 : ¬ Law { F0 with isxidcontinue := fun T c => .long (T.xidContinue (ucs4 c)) } := fun q => absurd (q.isxidcontinue T0 50 (by decide)) (by decide +kernel)
theorem isxidcontinue_wrong3 : ¬ Law { F0 with isxidcontinue := fun T c => .bool (T.xidContinue (ucs4 c) == 1) } := fun q => absurd (q.isxidcontinue T0 50 (by decide)) (by decide +kernel)
theorem block_wrong1 : ¬ Law { F0 with block := fun T c => match blockLoop T (ucs4 c) 9 0 ((T.blocks.length : Int) - 2) with | some n => .str (T.blockNames n) | none => .str "No_Block" } := fun q => absurd (q.inBlock T0 800 (by decide) sorted0 ⟨700, 800, 3⟩ (by decide) (by decide) (by decide)) (by decide +kernel)
theorem block_wrong2 : ¬ Law { F0 with block := fun T c => match Ucd.block T c with | .str "No_Block" => .str "" | o => o } := fun q => absurd (q.noBlock T0 300 (by decide) sorted0 (by decide)) (by decide +kernel)
theorem block_wrong3 : ¬ Law { F0 with block := fun T c => match (T.blocks.filter fun b => b.first ≤ ucs4 c).getLast? with | some b => .str (T.blockNames b.name) | none => .str "No_Block" } := fun q => absurd (q.noBlock T0 300 (by decide) sorted0 (by decide)) (by decide +kernel)
theorem block_wrong4 : ¬ Law { F0 with block := fun T c => match T.blocks.find? fun b => decide (b.first < ucs4 c) && decide (ucs4 c ≤ b.last) with | some b => .str (T.blockNames b.name) | none => .str "No_Block" } := fun q => absurd (q.inBlock T0 128 (by decide) sorted0 ⟨128, 255, 1⟩ (by decide) (by decide) (by decide)) (by decide +kernel)
theorem graphemeBreak_wrong1 : ¬ Law { F0 with graphemeBreak := fun T c => .str (T.graphemeNames (getrecord T (ucs4 c)).incb) } := fun q => absurd (q.graphemeBreak T0 65 (by decide)) (by decide +kernel)
theorem graphemeBreak_wrong2 : ¬ Law { F0 with graphemeBreak := fun T c => .long (getrecord T (ucs4 c)).grapheme } := fun q => absurd (q.graphemeBreak T0 65 (by decide)) (by decide +kernel)
theorem graphemeBreak_wrong3 : ¬ Law { F0 with graphemeBreak := fun T c => .str (T.categoryNames (getrecord T (ucs4 c)).grapheme) } := fun q => absurd (q.graphemeBreak T0 65 (by decide)) (by decide +kernel)
theorem conjunctBreak_wrong1 : ¬ Law { F0 with conjunctBreak := fun T c => Ucd.graphemeBreak T c } := fun q => absurd (q.conjunctBreak T0 65 (by decide)) (by decide +kernel)
theorem conjunctBreak_wrong2 : ¬ Law { F0 with conjunctBreak := fun T c => .long (getrecord T (ucs4 c)).incb } := fun q => absurd (q.conjunctBreak T0 65 (by decide)) (by decide +kernel)
theorem conjunctBreak_wrong3 : ¬ Law { F0 with conjunctBreak := fun T c => .str (T.graphemeNames (getrecord T (ucs4 c)).incb) } := fun q => absurd (q.conjunctBreak T0 65 (by decide)) (by decide +kernel)
theorem pictographic_wrong1 : ¬ Law { F0 with pictographic := fun T c => .bool true } := fun q => absurd (q.pictographic T0 65 (by decide)) (by decide +kernel)
theorem pictographic_wrong2 : ¬ Law { F0 with pictographic := fun T c => .bool false } := fun q => absurd (q.pictographic T0 66 (by decide)) (by decide +kernel)
theorem pictographic_wrong3 : ¬ Law { F0 with pictographic := fun T c => .long (getrecord T (ucs4 c)).pict } := fun q => absurd (q.pictographic T0 65 (by decide)) (by decide +kernel)

end PyLean.CoreLibs.Ucd
