import PyLean.CoreLibs.Ucd.Model

/-! The laws for the simple properties. -/

namespace PyLean.CoreLibs.Ucd

/-- The place of a character in the second table of a pair -/
def place (i1 i2 : Nat → Nat) (c : Nat) : Nat := if c < 0x110000 then i2 (i1 (c / 128) * 128 + c % 128) else 0
def recordOf (T : Tables) (c : Nat) : Rec := T.records (place T.index1 T.index2 c)
/-- The value of a property in the older version: unassigned, changed, or as it is now -/
def older (self : Self) (c : Nat) (change : Old → Nat) (now : Nat) : Nat :=
  match self with
  | none => now
  | some get => if (get c).category = 0 then 0 else if change (get c) = 255 then now else change (get c)
def orDefault (d : Bool) (text : String) : Out := if d then .given else .error "ValueError" text
/-- The text of a decomposition: the prefix and the count numbers after the place i, with one space between two parts -/
def mapping (T : Tables) (i : Nat) : String :=
  let parts := (List.range (T.decompData i / 256)).map fun k => hex4 (T.decompData (i + 1 + k))
  let first := T.decompPrefix (T.decompData i % 256)
  " ".intercalate (if first = "" then parts else first :: parts)
/-- No block is empty, and the blocks are in order and do not overlap. -/
def Sorted (l : List Block) : Prop := (∀ b ∈ l, b.first ≤ b.last) ∧ ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i].last < l[j].first

structure Fns where
  getrecord : Tables → Nat → Rec
  decimal : Tables → Self → Int → Bool → Out
  digit : Tables → Self → Int → Bool → Out
  numeric : Tables → Self → Int → Bool → Out
  category : Tables → Self → Int → Out
  bidirectional : Tables → Self → Int → Out
  combining : Tables → Self → Int → Nat
  mirrored : Tables → Self → Int → Nat
  width : Tables → Self → Int → Out
  decomposition : Tables → Self → Int → Out
  decompRecord : Tables → Self → Nat → Nat × Nat × Nat
  isxidstart : Tables → Int → Out
  isxidcontinue : Tables → Int → Out
  block : Tables → Int → Out
  graphemeBreak : Tables → Int → Out
  conjunctBreak : Tables → Int → Out
  pictographic : Tables → Int → Out
def fns : Fns := ⟨Ucd.getrecord, Ucd.decimal, Ucd.digit, Ucd.numeric, Ucd.category, Ucd.bidirectional, Ucd.combining, Ucd.mirrored, Ucd.width, Ucd.decomposition, Ucd.decompRecord, Ucd.isxidstart, Ucd.isxidcontinue, Ucd.block, Ucd.graphemeBreak, Ucd.conjunctBreak, Ucd.pictographic⟩

/-- c is a character: an int from 0 to 0x10FFFF -/
structure Law (F : Fns) : Prop where
  getrecord : ∀ T c, F.getrecord T c = T.records (if c < 0x110000 then T.index2 (T.index1 (c / 128) * 128 + c % 128) else 0)
  decimalNow : ∀ T (c : Nat) d, c < 0x110000 → F.decimal T none c d = if 0 ≤ T.toDecimal c then .long (T.toDecimal c) else orDefault d "not a decimal"
  decimalOld : ∀ T get (c : Nat) d, c < 0x110000 → F.decimal T (some get) c d =
    if (get c).category = 0 then orDefault d "not a decimal" else if (get c).decimal = 255 then F.decimal T none c d else .long (get c).decimal
  digit : ∀ T self (c : Nat) d, c < 0x110000 → F.digit T self c d = if 0 ≤ T.toDigit c then .long (T.toDigit c) else orDefault d "not a digit"
  numericNow : ∀ T (c : Nat) d, c < 0x110000 → F.numeric T none c d = if T.toNumeric c = 0xBFF0000000000000 then orDefault d "not a numeric character" else .float (T.toNumeric c)
  numericOld : ∀ T get (c : Nat) d, c < 0x110000 → F.numeric T (some get) c d =
    if (get c).category = 0 ∨ (get c).numeric = 0xBFF0000000000000 then orDefault d "not a numeric character" else if (get c).numeric = 0 ∨ (get c).numeric = 2 ^ 63 then F.numeric T none c d else .float (get c).numeric
  category : ∀ T self (c : Nat), c < 0x110000 → F.category T self c = .str (T.categoryNames (older self c (·.category) (recordOf T c).category))
  bidirectional : ∀ T self (c : Nat), c < 0x110000 → F.bidirectional T self c = .str (T.bidirectionalNames (older self c (·.bidir) (recordOf T c).bidirectional))
  combining : ∀ T self (c : Nat), c < 0x110000 → F.combining T self c = older self c (fun _ => 255) (recordOf T c).combining
  mirrored : ∀ T self (c : Nat), c < 0x110000 → F.mirrored T self c = older self c (·.mirrored) (recordOf T c).mirrored
  width : ∀ T self (c : Nat), c < 0x110000 → F.width T self c = .str (T.widthNames (older self c (·.width) (recordOf T c).width))
  unassigned : ∀ T get (c : Nat), c < 0x110000 → (get c).category = 0 → F.decomposition T (some get) c = .str ""
  /-- A Hangul syllable is made of its leading consonant l, its vowel v and its trailing consonant t, which is 0 for none. -/
  hangul : ∀ T self l v t, l < 19 → v < 21 → t < 28 → (∀ get, self = some get → (get (0xAC00 + (l * 21 + v) * 28 + t)).category ≠ 0) →
    F.decomposition T self ((0xAC00 + (l * 21 + v) * 28 + t : Nat) : Int) = .str (if t = 0 then hex4 (0x1100 + l) ++ " " ++ hex4 (0x1161 + v) else hex4 (0x1100 + l) ++ " " ++ hex4 (0x1161 + v) ++ " " ++ hex4 (0x11A7 + t))
  decomposition : ∀ T self (c : Nat), c < 0x110000 → ¬ (0xAC00 ≤ c ∧ c ≤ 0xD7A3) → (∀ get, self = some get → (get c).category ≠ 0) → F.decomposition T self c = .str (mapping T (place T.decompIndex1 T.decompIndex2 c))
  decompRecord : ∀ T self c, F.decompRecord T self c = (let i := if older self c (fun _ => 255) 1 = 0 then 0 else place T.decompIndex1 T.decompIndex2 c; (i + 1, T.decompData i % 256, T.decompData i / 256))
  isxidstart : ∀ T (c : Nat), c < 0x110000 → F.isxidstart T c = .bool (decide (T.xidStart c ≠ 0))
  isxidcontinue : ∀ T (c : Nat), c < 0x110000 → F.isxidcontinue T c = .bool (decide (T.xidContinue c ≠ 0))
  inBlock : ∀ T (c : Nat), c < 0x110000 → Sorted T.blocks → ∀ b ∈ T.blocks, b.first ≤ c → c ≤ b.last → F.block T c = .str (T.blockNames b.name)
  noBlock : ∀ T (c : Nat), c < 0x110000 → Sorted T.blocks → (∀ b ∈ T.blocks, ¬ (b.first ≤ c ∧ c ≤ b.last)) → F.block T c = .str "No_Block"
  graphemeBreak : ∀ T (c : Nat), c < 0x110000 → F.graphemeBreak T c = .str (T.graphemeNames (recordOf T c).grapheme)
  conjunctBreak : ∀ T (c : Nat), c < 0x110000 → F.conjunctBreak T c = .str (T.incbNames (recordOf T c).incb)
  pictographic : ∀ T (c : Nat), c < 0x110000 → F.pictographic T c = .bool (decide ((recordOf T c).pict ≠ 0))

end PyLean.CoreLibs.Ucd
