import PyLean.Core

/-! The location table of a code object: Objects/codeobject.c:597-686, 1020-1301, 1319-1347, 1392-1402, 1423-1440, 1485-1497, 2713-2725, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Lct

/-- Bytes in memory: 0 is where the table begins. What stands before and behind it can be anything. -/
abbrev Mem := Int → Nat
/-- An unsigned int made an int, and an int that ran over (undefined in C, the low 32 bits on the machines at hand) -/
def i32 (n : Nat) : Int := if n % 2 ^ 32 < 2 ^ 31 then (n % 2 ^ 32 : Nat) else (n % 2 ^ 32 : Nat) - 2 ^ 32
def wrap (x : Int) : Int := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
/-- PyCodeAddressRange: opaque.lo_next, opaque.limit, ar_start, ar_end, opaque.computed_line, ar_line -/
structure Range where
  lo : Int
  limit : Int
  start : Int
  fin : Int
  comp : Int
  line : Int
  deriving DecidableEq

section
variable (m : Mem) (fuel : Nat)
/-- The loop of scan_varint() (:603-607) -/
def scanLoop_ : Nat → Int → Nat → Nat → Nat → Nat
  | 0, _, _, val, _ => val
  | f + 1, p, read, val, shift => if read &&& 64 ≠ 0 then scanLoop_ f (p + 1) (m p) (val ||| (m p &&& 63) <<< (shift + 6) % 2 ^ 32) (shift + 6) else val
/-- scan_varint() (:597-609) -/
def scanVarint_ (p : Int) : Int := i32 (scanLoop_ m fuel (p + 1) (m p) (m p &&& 63) 0)
/-- scan_signed_varint() (:611-621) -/
def scanSigned_ (p : Int) : Int :=
  let uval := (scanVarint_ m fuel p % 2 ^ 32).toNat
  if uval &&& 1 ≠ 0 then -((uval >>> 1 : Nat) : Int) else (uval >>> 1 : Nat)
/-- get_line_delta() (:623-643) -/
def lineDelta_ (p : Int) : Int := match m p >>> 3 &&& 15 with
  | 15 => 0
  | 13 => scanSigned_ m fuel (p + 1)
  | 14 => scanSigned_ m fuel (p + 1)
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | _ => 0

/-- write_varint(), write_signed_varint(), write_location_entry_start() (Include/internal/pycore_code.h:408-439): the bytes -/
def writeVarint_ : Nat → Nat → List Nat
  | 0, v => [v % 256]
  | f + 1, v => if v ≥ 64 then (64 ||| v &&& 63) :: writeVarint_ f (v >>> 6) else [v % 256]
def writeSigned_ (v : Int) : List Nat := writeVarint_ 6 (if v < 0 then ((-v).toNat % 2 ^ 32) <<< 1 % 2 ^ 32 ||| 1 else v.toNat <<< 1 % 2 ^ 32)
def writeStart_ (code length : Nat) : Nat := 128 ||| code <<< 3 % 256 ||| (length - 1) % 256
/-- The inner loop of remove_column_info() (:675-678) -/
def skip_ (n : Int) : Nat → Int → Int
  | 0, p => p
  | f + 1, p => if p < n ∧ m p &&& 128 = 0 then skip_ n f (p + 1) else p
/-- remove_column_info() (:645-686) without the size of its buffer; n is the length of the table. -/
def removeLoop_ (n : Int) : Nat → Int → List Nat → List Nat
  | 0, _, out => out
  | f + 1, offset, out =>
    if offset < n then
      let out := if m offset >>> 3 &&& 15 = 15 then out ++ [m offset] else out ++ writeStart_ 13 ((m offset &&& 7) + 1) :: writeSigned_ (lineDelta_ m fuel offset)
      removeLoop_ n f (skip_ m n fuel (offset + 1)) out
    else out
def removeColumns_ (n : Nat) : List Nat := removeLoop_ m fuel n fuel 0 []

/-- _PyLineTable_InitAddressRange() (:1055-1064) -/
def initRange_ (length first : Int) : Range := { lo := 0, limit := length, start := -1, fin := 0, comp := first, line := -1 }
/-- is_no_line_marker() (:1094-1098), at_end() (:1276-1279) -/
def noLine_ (b : Nat) : Bool := b >>> 3 == 0x1f
def atEnd_ (r : Range) : Bool := decide (r.lo ≥ r.limit)
/-- next_code_delta() (:1107-1112) -/
def nextDelta_ (r : Range) : Int := ((m r.lo &&& 7) + 1 : Nat) * 2
/-- The loop of previous_code_delta() (:1122-1125), and of retreat() (:1166-1168) -/
def back_ : Nat → Int → Int
  | 0, p => p
  | f + 1, p => if m p &&& 128 = 0 then back_ f (p - 1) else p
/-- previous_code_delta() (:1114-1127) -/
def prevDelta_ (r : Range) : Int := if r.start = 0 then 1 else ((m (back_ m fuel (r.lo - 1)) &&& 7) + 1 : Nat) * 2
/-- read_byte() (:1129-1133), read_varint() (:1135-1147), read_signed_varint() (:1149-1159) -/
def readByte_ (r : Range) : Nat × Range := (m r.lo, { r with lo := r.lo + 1 })
def readLoop_ : Nat → Range → Nat → Nat → Nat → Nat × Range
  | 0, r, _, val, _ => (val, r)
  | f + 1, r, read, val, shift => if read &&& 64 ≠ 0 then
      let (read, r) := readByte_ m r
      readLoop_ f r read (val ||| (read &&& 63) <<< (shift + 6) % 2 ^ 32) (shift + 6)
    else (val, r)
def readVarint_ (r : Range) : Int × Range :=
  let (read, r) := readByte_ m r
  let (val, r) := readLoop_ m fuel r read (read &&& 63) 0
  (i32 val, r)
def readSigned_ (r : Range) : Int × Range :=
  let (v, r) := readVarint_ m fuel r
  let uval := (v % 2 ^ 32).toNat
  (if uval &&& 1 ≠ 0 then -((uval >>> 1 : Nat) : Int) else (uval >>> 1 : Nat), r)
/-- retreat() (:1161-1179) -/
def retreat_ (r : Range) : Range :=
  let lo := back_ m fuel (r.lo - 1)
  let r := { r with lo := lo, comp := wrap (r.comp - lineDelta_ m fuel lo), fin := r.start }
  let r := { r with start := r.start - prevDelta_ m fuel r }
  { r with line := if noLine_ (m (lo - 1)) then -1 else r.comp }
/-- advance() (:1181-1199) -/
def advance_ (r : Range) : Range :=
  let r := { r with comp := wrap (r.comp + lineDelta_ m fuel r.lo) }
  let r := { r with line := if noLine_ (m r.lo) then -1 else r.comp }
  let r := { r with start := r.fin }
  let r := { r with fin := r.fin + nextDelta_ m r }
  { r with lo := skip_ m r.limit fuel (r.lo + 1) }
/-- *endline, *column, *endcolumn -/
structure Cols where
  endline : Int
  column : Int
  endcolumn : Int
  deriving DecidableEq
/-- advance_with_locations() (:1201-1254) -/
def advanceLoc_ (r : Range) : Range × Cols :=
  let (first, r) := readByte_ m r
  let code := first >>> 3 &&& 15
  let r := { r with start := r.fin, fin := r.fin + ((first &&& 7) + 1 : Nat) * 2 }
  match code with
  | 15 => ({ r with line := -1 }, ⟨-1, -1, -1⟩)
  | 14 =>
    let (d, r) := readSigned_ m fuel r
    let r := { r with comp := wrap (r.comp + d) }
    let r := { r with line := r.comp }
    let (e, r) := readVarint_ m fuel r
    let (c, r) := readVarint_ m fuel r
    let (c', r) := readVarint_ m fuel r
    (r, ⟨wrap (r.line + e), wrap (c - 1), wrap (c' - 1)⟩)
  | 13 =>
    let (d, r) := readSigned_ m fuel r
    let r := { r with comp := wrap (r.comp + d) }
    ({ r with line := r.comp }, ⟨r.comp, -1, -1⟩)
  | 10 | 11 | 12 =>
    let r := { r with comp := wrap (r.comp + ((code : Int) - 10)) }
    let r := { r with line := r.comp }
    let (c, r) := readByte_ m r
    let (c', r) := readByte_ m r
    (r, ⟨r.comp, c, c'⟩)
  | _ =>
    let (second, r) := readByte_ m r
    let column := code <<< 3 ||| second >>> 4
    ({ r with line := r.comp }, ⟨r.comp, column, (column + (second &&& 15) : Nat)⟩)
/-- _PyLineTable_PreviousAddressRange() (:1281-1290), _PyLineTable_NextAddressRange() (:1292-1301) -/
def previous_ (r : Range) : Bool × Range := if r.start ≤ 0 then (false, r) else (true, retreat_ m fuel r)
def next_ (r : Range) : Bool × Range := if atEnd_ r = true then (false, r) else (true, advance_ m fuel r)
/-- _PyCode_CheckLineNumber() (:1076-1092) -/
def forth_ (lasti : Int) : Nat → Range → Bool × Range
  | 0, r => (true, r)
  | f + 1, r => if r.fin ≤ lasti then (match next_ m fuel r with | (false, r) => (false, r) | (true, r) => forth_ lasti f r) else (true, r)
def down_ (lasti : Int) : Nat → Range → Bool × Range
  | 0, r => (true, r)
  | f + 1, r => if r.start > lasti then (match previous_ m fuel r with | (false, r) => (false, r) | (true, r) => down_ lasti f r) else (true, r)
def check_ (lasti : Int) (r : Range) : Int × Range := match forth_ m fuel lasti fuel r with
  | (false, r) => (-1, r)
  | (true, r) => match down_ m fuel lasti fuel r with
    | (false, r) => (-1, r)
    | (true, r) => (r.line, r)
end

/-- What these functions read of a code object. lines is _Py_Instrumentation_GetLine() with the line data of the monitoring, when there are such. -/
structure Code where
  mem : Mem
  length : Nat
  first : Int
  nbytes : Int
  lines : Option (Int → Int) := none
/-- _PyCode_InitAddressRange() (:1066-1074) -/
def codeRange_ (c : Code) : Int × Range := let r := initRange_ c.length c.first; (r.line, r)
/-- PyCode_Addr2Line() (:1019-1036) -/
def addr2Line_ (fuel : Nat) (c : Code) (addrq : Int) : Int :=
  if addrq < 0 then c.first else match c.lines with
  | some g => g (addrq / 2)
  | none => (check_ c.mem fuel addrq (codeRange_ c).2).1
/-- _PyCode_SafeAddr2Line() (:1038-1053) -/
def safeAddr2Line_ (fuel : Nat) (c : Code) (addrq : Int) : Int :=
  if addrq < 0 then c.first else match c.lines with
  | some g => g (addrq / 2)
  | none => if ¬(addrq ≥ 0 ∧ addrq < c.nbytes) then -1 else (check_ c.mem fuel addrq (codeRange_ c).2).1
/-- PyCode_Addr2Location() (:1255-1273): start_line, end_line, start_column, end_column -/
def addr2Location_ (fuel : Nat) (c : Code) (addrq : Int) : Int × Cols :=
  if addrq < 0 then (c.first, ⟨c.first, 0, 0⟩) else
  let r := (check_ c.mem fuel addrq (codeRange_ c).2).2
  let (r, l) := advanceLoc_ c.mem fuel (retreat_ c.mem fuel r)
  (r.line, l)

/-- _source_offset_converter() (:1319-1326): `none` for None -/
def offset_ (v : Int) : Option Int := if v = -1 then none else some v
/-- new_linesiterator() (:1392-1402): its range; the code object is held. -/
def newLines_ (c : Code) : Range := (codeRange_ c).2
/-- The loop of lineiter_next() (:1338-1343) -/
def merge_ (m : Mem) (fuel : Nat) (line : Int) : Nat → Range → Range
  | 0, r => r
  | f + 1, r => match next_ m fuel r with
    | (false, r) => r
    | (true, r) => if r.line ≠ line then (previous_ m fuel r).2 else merge_ m fuel line f r
/-- lineiter_next() (:1328-1347): NULL without an exception, or a new tuple -/
def lineNext_ (fuel : Nat) (c : Code) (r : Range) : Option (Int × Int × Option Int) × Range := match next_ c.mem fuel r with
  | (false, r) => (none, r)
  | (true, r) => let s := merge_ c.mem fuel r.line fuel r; (some (r.start, s.fin, offset_ r.line), s)
/-- positionsiterator: pi_range, pi_offset, the three ints -/
structure Pos where
  range : Range
  offset : Int
  cols : Cols
  deriving DecidableEq
/-- code_positionsiterator() (:1485-1497); PyType_GenericAlloc() gives zeros. -/
def newPositions_ (c : Code) : Pos := let r := (codeRange_ c).2; ⟨r, r.fin, ⟨0, 0, 0⟩⟩
/-- positionsiter_next() (:1423-1440) -/
def posNext_ (fuel : Nat) (c : Code) (p : Pos) : Option (Option Int × Option Int × Option Int × Option Int) × Pos :=
  let give (p : Pos) := let p := { p with offset := p.offset + 2 }; (some (offset_ p.range.line, offset_ p.cols.endline, offset_ p.cols.column, offset_ p.cols.endcolumn), p)
  if p.offset ≥ p.range.fin then
    if atEnd_ p.range = true then (none, p) else
    let (r, l) := advanceLoc_ c.mem fuel p.range
    give { p with range := r, cols := l }
  else give p
/-- code_linesiterator() (:2713-2718), code_branchesiterator() (:2720-2725): the second argument is not looked at; branches is _PyInstrumentation_BranchesIterator(). -/
def linesIterator_ {A : Type} (c : Code) (_ : A) : Range := newLines_ c
def branchesIterator_ {A O S : Type} (branches : Code → S → O × S) (c : Code) (_ : A) (s : S) : O × S := branches c s
end PyLean.CoreLibs.Lct
