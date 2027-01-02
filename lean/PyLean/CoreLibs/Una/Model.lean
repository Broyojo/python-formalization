import PyLean.CoreLibs.Ucd.Model
import PyLean.CoreLibs.Sgh.Loop

/-!
The names of Modules/unicodedata.c: the packed table of the names, the names that are computed, aliases and named sequences.

A char is its byte. The memory at a char * is a function from the distance. An int does not overflow.
-/

namespace PyLean.CoreLibs.Una
open PyLean.CoreLibs PyLean.CoreLibs.Loop

/-- Py_TOUPPER() and Py_TOLOWER() of a byte -/
def up (c : Nat) : Nat := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c
def low (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-! The packed table -/
/-- packed_name_dawg -/
abbrev Bytes := Nat → Nat
def byte (B : Bytes) (i : Nat) : Nat := B i % 256
/-- unicodedata.c:1196-1210. A sixth byte would be shifted by 35 places, which C does not define: the model stops there. -/
def varintLoop (B : Bytes) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, index, _, res => (index, res)
  | n + 1, index, shift, res =>
    let b := byte B index
    let res := res ||| ((b &&& 0x7f) <<< shift)
    if b &&& 0x80 = 0 then (index + 1, res) else varintLoop B n (index + 1) (shift + 7) res
def varint (B : Bytes) (index : Nat) : Nat × Nat := varintLoop B 5 index 0 0
/-- unicodedata.c:1213-1230 -/
def matchLoop (B : Bytes) (label : Nat) (name : Nat → Nat) (pos : Nat) : Nat → Nat → Int
  | 0, _ => 1
  | n + 1, i => if byte B (label + i) ≠ up (name (pos + i)) then (if i > 0 then -1 else 0) else matchLoop B label name pos n (i + 1)
def matchEdge (B : Bytes) (name : Nat → Nat) (namelen size label pos : Nat) : Int := if size > 1 ∧ pos + size > namelen then 0 else matchLoop B label name pos size 0
/-- unicodedata.c:1245-1251 -/
def decodeNode (B : Bytes) (off : Nat) : Nat × Bool := let (off, num) := varint B off; (off, decide (num &&& 1 ≠ 0))
/-- unicodedata.c:1254-1259 -/
def isFinal (B : Bytes) (off : Nat) : Bool := decide ((varint B off).2 &&& 1 ≠ 0)
/-- unicodedata.c:1262-1267 -/
def descendants (B : Bytes) (off : Nat) : Nat := (varint B off).2 >>> 1
structure Edge where
  last : Bool
  size : Nat
  label : Nat
  target : Nat
  deriving DecidableEq
/-- unicodedata.c:1310-1331; none for -1 -/
def decodeEdge (B : Bytes) (isFirst : Bool) (prev off : Nat) : Option Edge :=
  let (off, num) := varint B off
  if num = 0 ∧ isFirst = true then none
  else
    let last := decide (num &&& 1 ≠ 0)
    let num := num >>> 1
    let one := num &&& 1
    let num := num >>> 1
    let (size, off) := if one ≠ 0 then (1, off) else (byte B off, off + 1)
    some ⟨last, size, off, prev + num⟩
/-- Where a loop is: at a node, or at an edge, with is_first_edge and prev_target_node_offset -/
inductive Mode
  | node (off : Nat) | edges (isFirst : Bool) (prev off : Nat)
  deriving DecidableEq
/-- stringpos, result, and final of the node -/
structure Look where
  mode : Mode
  final : Bool
  pos : Nat
  result : Nat
  deriving DecidableEq
/-- unicodedata.c:1340-1376 -/
def lookTurn (B : Bytes) (name : Nat → Nat) (namelen : Nat) (s : Look) : Look ⊕ Int :=
  match s.mode with
  | .node off =>
    if s.pos < namelen then let (off, final) := decodeNode B off; .inl { s with mode := .edges true off off, final := final }
    else if isFinal B off then .inr s.result else .inr (-1)
  | .edges isFirst prev off =>
    match decodeEdge B isFirst prev off with
    | none => .inr (-1)
    | some e =>
      let matched := matchEdge B name namelen e.size e.label s.pos
      if matched = -1 then .inr (-1)
      else if matched ≠ 0 then .inl ⟨.node e.target, s.final, s.pos + e.size, if s.final then s.result + 1 else s.result⟩
      else if e.last then .inr (-1)
      else .inl { s with mode := .edges false e.target (e.label + e.size), result := s.result + descendants B e.target }
/-- unicodedata.c:1334-1377 -/
def lookupDawg (B : Bytes) (fuel : Nat) (name : Nat → Nat) (namelen : Nat) : Option Int := turns (lookTurn B name namelen) fuel ⟨.node 0, false, 0, 0⟩
/-- unicodedata.c:1385-1429; what was written to buffer, from its begin -/
def invTurn (B : Bytes) (buflen : Nat) (s : Mode × Nat × List Nat) : (Mode × Nat × List Nat) ⊕ Bool × List Nat :=
  let (mode, pos, buffer) := s
  match mode with
  | .node off =>
    let (off, final) := decodeNode B off
    if final then
      if pos = 0 then (if buffer.length + 1 = buflen then .inr (false, buffer) else .inr (true, buffer ++ [0]))
      else .inl (.edges true off off, pos - 1, buffer)
    else .inl (.edges true off off, pos, buffer)
  | .edges isFirst prev off =>
    match decodeEdge B isFirst prev off with
    | none => .inr (false, buffer)
    | some e =>
      let count := descendants B e.target
      if pos < count then
        if buffer.length + e.size ≥ buflen then .inr (false, buffer)
        else .inl (.node e.target, pos, buffer ++ (List.range e.size).map fun i => byte B (e.label + i))
      else if !e.last then .inl (.edges false e.target (e.label + e.size), pos - count, buffer)
      else .inr (false, buffer)
/-- unicodedata.c:1380-1430 -/
def inverseDawg (B : Bytes) (fuel : Nat) (buflen pos : Nat) : Option (Bool × List Nat) := turns (invTurn B buflen) fuel (.node 0, pos, [])

/-! The names that are computed -/
/-- hangul_syllables[...][column], unicodedata.c:1141-1170, without the zeros at the end -/
def syllables : Nat → List (List Nat)
  | 0 => [[71], [71, 71], [78], [68], [68, 68], [82], [77], [66], [66, 66], [83], [83, 83], [], [74], [74, 74], [67], [75], [84], [80], [72]]
  | 1 => [[65], [65, 69], [89, 65], [89, 65, 69], [69, 79], [69], [89, 69, 79], [89, 69], [79], [87, 65], [87, 65, 69], [79, 69], [89, 79], [85], [87, 69, 79], [87, 69], [87, 73], [89, 85], [69, 85], [89, 73], [73]]
  | 2 => [[], [71], [71, 71], [71, 83], [78], [78, 74], [78, 72], [68], [76], [76, 71], [76, 77], [76, 66], [76, 83], [76, 84], [76, 80], [76, 72], [77], [66], [66, 83], [83], [83, 83], [78, 71], [74], [67], [75], [84], [80], [72]]
  | _ => []
/-- derived_name_ranges, unicodename_db.h:18471-18493 -/
def ranges : List (Nat × Nat × Nat) := [(0x3400, 0x4DBF, 1), (0x4E00, 0x9FFF, 1), (0xAC00, 0xD7A3, 0), (0xF900, 0xFA6D, 3), (0xFA70, 0xFAD9, 3), (0x13460, 0x143FA, 4), (0x17000, 0x187FF, 2), (0x18B00, 0x18CD5, 5), (0x18CFF, 0x18CFF, 5), (0x18D00, 0x18D1E, 2), (0x1B170, 0x1B2FB, 6), (0x20000, 0x2A6DF, 1), (0x2A700, 0x2B73F, 1), (0x2B740, 0x2B81D, 1), (0x2B820, 0x2CEAD, 1), (0x2CEB0, 0x2EBE0, 1), (0x2EBF0, 0x2EE5D, 1), (0x2F800, 0x2FA1D, 3), (0x30000, 0x3134A, 1), (0x31350, 0x323AF, 1), (0x323B0, 0x33479, 1)]
/-- derived_name_prefixes, unicodename_db.h:18494-18502:
`HANGUL SYLLABLE `
`CJK UNIFIED IDEOGRAPH-`
`TANGUT IDEOGRAPH-`
`CJK COMPATIBILITY IDEOGRAPH-`
`EGYPTIAN HIEROGLYPH-`
`KHITAN SMALL SCRIPT CHARACTER-`
`NUSHU CHARACTER-` -/
def prefixes : List (List Nat) := [
  [72, 65, 78, 71, 85, 76, 32, 83, 89, 76, 76, 65, 66, 76, 69, 32],
  [67, 74, 75, 32, 85, 78, 73, 70, 73, 69, 68, 32, 73, 68, 69, 79, 71, 82, 65, 80, 72, 45],
  [84, 65, 78, 71, 85, 84, 32, 73, 68, 69, 79, 71, 82, 65, 80, 72, 45],
  [67, 74, 75, 32, 67, 79, 77, 80, 65, 84, 73, 66, 73, 76, 73, 84, 89, 32, 73, 68, 69, 79, 71, 82, 65, 80, 72, 45],
  [69, 71, 89, 80, 84, 73, 65, 78, 32, 72, 73, 69, 82, 79, 71, 76, 89, 80, 72, 45],
  [75, 72, 73, 84, 65, 78, 32, 83, 77, 65, 76, 76, 32, 83, 67, 82, 73, 80, 84, 32, 67, 72, 65, 82, 65, 67, 84, 69, 82, 45],
  [78, 85, 83, 72, 85, 32, 67, 72, 65, 82, 65, 67, 84, 69, 82, 45]]
/-- unicodedata.c:1173-1184 -/
def findPrefix (code : Nat) : List (Nat × Nat × Nat) → Int
  | [] => -1
  | (a, b, id) :: l => if code < a then -1 else if code ≤ b then id else findPrefix code l
/-- PyOS_strnicmp(str, s, strlen(s)) == 0 -/
def same (str : Nat → Nat) (s : List Nat) : Bool := (List.range s.length).all fun i => low (str i) = low (s.getD i 0)
/-- unicodedata.c:1514-1531: len and pos, which has what it had before when there is none -/
def findSyllable (str : Nat → Nat) (count column : Nat) (pos : Int) : Nat × Int :=
  let r := (List.range count).foldl (fun (p : Int × Int) i =>
    let s := (syllables column).getD i []
    if (s.length : Int) ≤ p.1 then p else if same str s then ((s.length : Int), (i : Int)) else p) (-1, pos)
  (if r.1 = -1 then 0 else r.1.toNat, r.2)
/-- unicodedata.c:1547-1574; none for (Py_UCS4)-1 -/
def hexLoop (name : Nat → Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, v => some v
  | n + 1, i, v =>
    let c := up (name i)
    if 48 ≤ c ∧ c ≤ 57 then hexLoop name n (i + 1) (v * 16 + (c - 48))
    else if 65 ≤ c ∧ c ≤ 70 then hexLoop name n (i + 1) (v * 16 + (c - 65 + 10))
    else none
def parseHex (name : Nat → Nat) (namelen : Int) : Option Nat :=
  if namelen < 4 ∨ namelen > 6 then none
  else if name 0 = 48 then none
  else match hexLoop name namelen.toNat 0 0 with
    | none => none
    | some v => if v > 0x10ffff then none else some v
def digit (d : Nat) : Nat := if d < 10 then 48 + d else 55 + d
/-- %04X for a number below 16 ** 8 -/
def hexd : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, c => (if c / 16 = 0 then [] else hexd n (c / 16)) ++ [digit (c % 16)]
def fmt04X (c : Nat) : List Nat := let d := hexd 8 c; List.replicate (4 - d.length) 48 ++ d

/-! The functions around them -/
/-- The tables that are not written out here: packed_name_dawg, dawg_codepoint_to_pos_index1 and 2, dawg_pos_to_codepoint, name_aliases, named_sequences without what is beyond seqlen -/
structure Tables where
  B : Bytes
  pos1 : Nat → Nat
  pos2 : Nat → Nat
  code : Nat → Nat
  alias : Nat → Nat
  seqs : Nat → List Nat
def NOTFOUND : Nat := 35536
def isAlias (c : Nat) : Bool := 0xf0000 ≤ c && c < 0xf01e1
def isSeq (c : Nat) : Bool := 0xf0200 ≤ c && c < 0xf03cd
/-- category_changed of an older database; none for the module and for NULL -/
abbrev Self := Option (Nat → Nat)
/-- unicodedata.c:1448-1458: an older database does not tell this one -/
def refuses (self : Self) (code : Nat) : Bool := match self with | some old => decide (isAlias code ∨ isSeq code) || decide (old code = 0) | none => false
/-- unicodedata.c:1434-1502; the answer, and what was written to buffer from its begin -/
def getucname (T : Tables) (self : Self) (fuel : Nat) (code buflen : Nat) (withAll : Bool) : Option (Bool × List Nat) :=
  if code ≥ 0x110000 then some (false, [])
  else if withAll = false ∧ (isAlias code ∨ isSeq code) then some (false, [])
  else if refuses self code then some (false, [])
  else
    let prefixid := findPrefix code ranges
    if prefixid = 0 then
      let SIndex := code - 0xAC00
      let L := SIndex / 588
      let V := (SIndex % 588) / 28
      let T := SIndex % 28
      if buflen < 27 then some (false, [])
      else some (true, prefixes.getD 0 [] ++ (syllables 0).getD L [] ++ (syllables 1).getD V [] ++ (syllables 2).getD T [] ++ [0])
    else if prefixid > 0 then
      let s := prefixes.getD prefixid.toNat [] ++ fmt04X code
      let written := if buflen = 0 then [] else s.take (buflen - 1) ++ [0]
      if s.length ≥ buflen then some (false, written) else some (true, written)
    else
      let offset := T.pos1 (code >>> 8)
      let offset := T.pos2 ((offset <<< 8) + (code &&& 255))
      if offset = NOTFOUND then some (false, []) else inverseDawg T.B fuel buflen offset
/-- unicodedata.c:1505-1511 -/
def capiGetucname (T : Tables) (fuel : Nat) (code buflen : Nat) (withAll : Bool) : Option (Bool × List Nat) := getucname T none fuel code buflen withAll
/-- unicodedata.c:1577-1628; some (some code) for 1 -/
def getcode (T : Tables) (fuel : Nat) (name : Nat → Nat) (namelen : Nat) : Option (Option Nat) :=
  let i := (prefixes.findIdx? fun p => same name p).getD prefixes.length
  if i = 0 then
    let pos := 16
    let (len, L) := findSyllable (fun j => name (pos + j)) 19 0 (-1)
    let pos := pos + len
    let (len, V) := findSyllable (fun j => name (pos + j)) 21 1 (-1)
    let pos := pos + len
    let (len, T) := findSyllable (fun j => name (pos + j)) 28 2 (-1)
    let pos := pos + len
    if L ≠ -1 ∧ V ≠ -1 ∧ T ≠ -1 ∧ pos = namelen then some (some (0xAC00 + (L * 21 + V) * 28 + T).toNat) else some none
  else if i < prefixes.length then
    let prefixlen := (prefixes.getD i []).length
    match parseHex (fun j => name (prefixlen + j)) ((namelen : Int) - prefixlen) with
    | none => if findPrefix 0xFFFFFFFF ranges ≠ i then some none else some (some 0xFFFFFFFF)
    | some v => if findPrefix v ranges ≠ i then some none else some (some v)
  else
    match lookupDawg T.B fuel name namelen with
    | none => none
    | some position => if position < 0 then some none else some (some (T.code position.toNat))
/-- unicodedata.c:1534-1544: the answer and *code -/
def checkAlias (T : Tables) (code : Nat) (withSeq : Bool) : Bool × Nat :=
  if withSeq = false ∧ isSeq code then (false, code)
  else if isAlias code then (true, T.alias (code - 0xf0000)) else (true, code)
/-- unicodedata.c:1632-1639: the answer, and what was written to *code, if anything -/
def capiGetcode (T : Tables) (fuel : Nat) (name : Nat → Nat) (namelen : Nat) (withSeq : Bool) : Option (Bool × Option Nat) :=
  match getcode T fuel name namelen with
  | none => none
  | some none => some (false, none)
  | some (some code) => let (ok, code) := checkAlias T code withSeq; some (ok, some code)
/-- A str of these bytes or characters, the object default_value, or an exception: its text, and the bytes of %s -/
inductive Out
  | bytes (s : List Nat) | chars (s : List Nat) | default | valueError (text : String) | keyError (text : String) (s : List Nat)
  deriving DecidableEq
/-- The bytes up to the first 0 -/
def cstring (s : List Nat) : List Nat := s.takeWhile (· ≠ 0)
/-- unicodedata.c:1672-1689 -/
def name (T : Tables) (self : Self) (fuel : Nat) (chr : Int) (hasDefault : Bool) : Option Out :=
  match getucname T self fuel (Ucd.ucs4 chr) 256 false with
  | none => none
  | some (false, _) => some (if hasDefault then .default else .valueError "no such name")
  | some (true, buffer) => some (.bytes (cstring buffer))
/-- unicodedata.c:1739-1773; a 0 comes after the bytes of name -/
def lookup (T : Tables) (self : Self) (fuel : Nat) (name : List Nat) : Option Out :=
  if name.length > 256 then some (.keyError "name too long" [])
  else match getcode T fuel (fun i => name.getD i 0) name.length with
    | none => none
    | some none => some (.keyError "undefined character name '%s'" (cstring name))
    | some (some code) =>
      if self.isSome ∧ (isAlias code ∨ isSeq code) then some (.keyError "undefined character name '%s'" (cstring name))
      else if isSeq code then some (.chars (T.seqs (code - 0xf0200)))
      else if isAlias code then some (.chars [T.alias (code - 0xf0000)])
      else some (.chars [code])

end PyLean.CoreLibs.Una
