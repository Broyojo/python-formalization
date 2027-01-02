import PyLean.Registry

/-!
The simple properties of Modules/unicodedata.c, with the database of this version and the changes to an older one.

The tables that Tools/unicode/makeunicodedata.py writes are arguments, and so are the functions of Objects/unicodectype.c. A character is the int that the parsing of the arguments gives. A double is the number of its 64 bits.
-/

namespace PyLean.CoreLibs.Ucd

/-- _PyUnicode_DatabaseRecord without normalization_quick_check, unicodedata.c:50-67 -/
structure Rec where
  category : Nat
  combining : Nat
  bidirectional : Nat
  mirrored : Nat
  width : Nat
  grapheme : Nat
  incb : Nat
  pict : Nat
  deriving DecidableEq
/-- change_record, unicodedata.c:69-77 -/
structure Old where
  bidir : Nat
  category : Nat
  decimal : Nat
  mirrored : Nat
  width : Nat
  numeric : Nat
  deriving DecidableEq
structure Block where
  first : Nat
  last : Nat
  name : Nat
  deriving DecidableEq
structure Tables where
  index1 : Nat → Nat
  index2 : Nat → Nat
  records : Nat → Rec
  categoryNames : Nat → String
  bidirectionalNames : Nat → String
  widthNames : Nat → String
  graphemeNames : Nat → String
  incbNames : Nat → String
  blocks : List Block
  blockNames : Nat → String
  decompIndex1 : Nat → Nat
  decompIndex2 : Nat → Nat
  decompData : Nat → Nat
  decompPrefix : Nat → String
  /-- _PyUnicode_ToDecimalDigit() and so on -/
  toDecimal : Nat → Int
  toDigit : Nat → Int
  toNumeric : Nat → Nat
  xidStart : Nat → Int
  xidContinue : Nat → Int
/-- The call at the end that makes the result, or an exception: default is the object that was given -/
inductive Out
  | long (n : Int) | float (bits : Nat) | str (s : String) | bool (b : Bool) | given | error (cls text : String)
  deriving DecidableEq, Repr
/-- UCD_Check() and the method getrecord: none for the module and for NULL -/
abbrev Self := Option (Nat → Old)

def ucs4 (chr : Int) : Nat := (chr % 2 ^ 32).toNat
variable (T : Tables)
/-- unicodedata.c:86-97 -/
def getrecord (code : Nat) : Rec :=
  let index := if code ≥ 0x110000 then 0
    else
      let index := T.index1 (code >>> 7)
      T.index2 ((index <<< 7) + (code &&& 127))
  T.records index
/-- The bits of -1.0 -/
def MINUS1 : Nat := 0xBFF0000000000000
/-- x != 0.0 for the bits of a number -/
def nonzero (bits : Nat) : Bool := bits != 0 && bits != 0x8000000000000000
/-- unicodedata.c:172-206; hasDefault: default_value is not NULL -/
def decimal (self : Self) (chr : Int) (hasDefault : Bool) : Out :=
  let c := ucs4 chr
  let have_old : Option Int := match self with
    | some get =>
      let old := get c
      if old.category = 0 then some (-1) else if old.decimal ≠ 0xFF then some old.decimal else none
    | none => none
  let rc := match have_old with | some rc => rc | none => T.toDecimal c
  if rc < 0 then (if hasDefault then .given else .error "ValueError" "not a decimal") else .long rc
/-- unicodedata.c:224-240 -/
def digit (_self : Self) (chr : Int) (hasDefault : Bool) : Out :=
  let rc := T.toDigit (ucs4 chr)
  if rc < 0 then (if hasDefault then .given else .error "ValueError" "not a digit") else .long rc
/-- unicodedata.c:258-291 -/
def numeric (self : Self) (chr : Int) (hasDefault : Bool) : Out :=
  let c := ucs4 chr
  let have_old : Option Nat := match self with
    | some get =>
      let old := get c
      if old.category = 0 then some MINUS1 else if nonzero old.numeric then some old.numeric else none
    | none => none
  let rc := match have_old with | some rc => rc | none => T.toNumeric c
  if rc = MINUS1 then (if hasDefault then .given else .error "ValueError" "not a numeric character") else .float rc
/-- unicodedata.c:305-317 -/
def category (self : Self) (chr : Int) : Out :=
  let c := ucs4 chr
  let index := (getrecord T c).category
  let index := match self with
    | some get => let old := get c; if old.category ≠ 0xFF then old.category else index
    | none => index
  .str (T.categoryNames index)
/-- unicodedata.c:333-347 -/
def bidirectional (self : Self) (chr : Int) : Out :=
  let c := ucs4 chr
  let index := (getrecord T c).bidirectional
  let index := match self with
    | some get => let old := get c; if old.category = 0 then 0 else if old.bidir ≠ 0xFF then old.bidir else index
    | none => index
  .str (T.bidirectionalNames index)
/-- unicodedata.c:363-375 -/
def combining (self : Self) (chr : Int) : Nat :=
  let c := ucs4 chr
  let index := (getrecord T c).combining
  match self with
  | some get => if (get c).category = 0 then 0 else index
  | none => index
/-- unicodedata.c:392-406 -/
def mirrored (self : Self) (chr : Int) : Nat :=
  let c := ucs4 chr
  let index := (getrecord T c).mirrored
  match self with
  | some get => let old := get c; if old.category = 0 then 0 else if old.mirrored ≠ 0xFF then old.mirrored else index
  | none => index
/-- unicodedata.c:420-434 -/
def width (self : Self) (chr : Int) : Out :=
  let c := ucs4 chr
  let index := (getrecord T c).width
  let index := match self with
    | some get => let old := get c; if old.category = 0 then 0 else if old.width ≠ 0xFF then old.width else index
    | none => index
  .str (T.widthNames index)

/-- "%04X" -/
def hex4 (n : Nat) : String :=
  let s := (Nat.toDigits 16 n).map Char.toUpper
  String.ofList (List.replicate (4 - s.length) '0' ++ s)
/-- unicodedata.c:519-529: the numbers after index, each after a space unless the text is empty -/
def decompLoop : Nat → Nat → String → String
  | 0, _, decomp => decomp
  | count + 1, index, decomp =>
    let decomp := if decomp.length ≠ 0 then decomp ++ " " else decomp
    decompLoop count (index + 1) (decomp ++ hex4 (T.decompData (index + 1)))
/-- unicodedata.c:472-478 and 543-544: an older database in which the character was not assigned -/
def unassigned (self : Self) (c : Nat) : Bool :=
  match self with
  | some get => decide ((get c).category = 0)
  | none => false
/-- unicodedata.c:461-531 -/
def decomposition (self : Self) (chr : Int) : Out :=
  let c := ucs4 chr
  let code : Int := (chr + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
  if unassigned self c then .str ""
  else if 0xAC00 ≤ code ∧ code < 0xAC00 + 19 * (21 * 28) then
    let SIndex := code.toNat - 0xAC00
    let L := 0x1100 + SIndex / (21 * 28)
    let V := 0x1161 + (SIndex % (21 * 28)) / 28
    let Tr := 0x11A7 + SIndex % 28
    if Tr ≠ 0x11A7 then .str (hex4 L ++ " " ++ hex4 V ++ " " ++ hex4 Tr) else .str (hex4 L ++ " " ++ hex4 V)
  else
    let index := if code < 0 ∨ code ≥ 0x110000 then 0
      else
        let index := T.decompIndex1 (code.toNat >>> 7)
        T.decompIndex2 ((index <<< 7) + (code.toNat &&& 127))
    let count := T.decompData index >>> 8
    let prefix_index := T.decompData index &&& 255
    .str (decompLoop T count index (T.decompPrefix prefix_index))
/-- unicodedata.c:534-557: index, prefix, count -/
def decompRecord (self : Self) (code : Nat) : Nat × Nat × Nat :=
  let index :=
    if code ≥ 0x110000 then 0
    else if unassigned self code then 0
    else
      let index := T.decompIndex1 (code >>> 7)
      T.decompIndex2 ((index <<< 7) + (code &&& 127))
  (index + 1, T.decompData index &&& 255, T.decompData index >>> 8)

/-- unicodedata.c:1702-1706 and 1719-1723: PyBool_FromLong() -/
def isxidstart (chr : Int) : Out := .bool (T.xidStart (ucs4 chr) != 0)
def isxidcontinue (chr : Int) : Out := .bool (T.xidContinue (ucs4 chr) != 0)
/-- unicodedata.c:2173-2184, with the bounds lo and hi; the turns are at most as many as there are blocks -/
def blockLoop (c : Nat) : Nat → Int → Int → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≤ hi then
      let mid := (lo + hi).toNat / 2
      let b := T.blocks.getD mid ⟨0, 0, 0⟩
      if c < b.first then blockLoop c fuel lo ((mid : Int) - 1)
      else if c > b.last then blockLoop c fuel ((mid : Int) + 1) hi
      else some b.name
    else none
/-- unicodedata.c:2167-2188 -/
def block (chr : Int) : Out :=
  match blockLoop T (ucs4 chr) (T.blocks.length + 1) 0 ((T.blocks.length : Int) - 1) with
  | some name => .str (T.blockNames name)
  | none => .str "No_Block"
/-- unicodedata.c:2200-2206 -/
def graphemeBreak (chr : Int) : Out := .str (T.graphemeNames (getrecord T (ucs4 chr)).grapheme)
/-- unicodedata.c:2218-2224 -/
def conjunctBreak (chr : Int) : Out := .str (T.incbNames (getrecord T (ucs4 chr)).incb)
/-- unicodedata.c:2237-2243 -/
def pictographic (chr : Int) : Out := .bool ((getrecord T (ucs4 chr)).pict != 0)

end PyLean.CoreLibs.Ucd
