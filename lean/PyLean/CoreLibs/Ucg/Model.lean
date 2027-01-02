import PyLean.CoreLibs.Ucd.Model

/-!
The grapheme clusters of Modules/unicodedata.c: the rules, the iterator and its segments.

The records of the characters come from the tables of CoreLibs/Ucd. A str is the list of its characters. The numbers of the states are those of the enums.
-/

namespace PyLean.CoreLibs.Ucg
open PyLean.CoreLibs.Ucd (Tables Rec getrecord)

/-- GCB_CR, GCB_LF and so on, unicodedata_db.h:757-770 -/
def PREPEND := 1
def CR := 2
def LF := 3
def CONTROL := 4
def EXTEND := 5
def RI := 6
def SPACINGMARK := 7
def HL := 8
def HV := 9
def HT := 10
def LV := 11
def LVT := 12
def ZWJ := 13
/-- _PyGraphemeBreak, unicodedata.c:1799-1808 -/
structure Iter where
  str : List Nat
  start : Nat
  pos : Nat
  stop : Nat
  gcb : Nat
  ep : Nat
  incb : Nat
  ri : Bool
  deriving DecidableEq

/-- unicodedata.c:1810-1824; the states are Init 0, Started 1, ZWJ 2, Matched 3 -/
def updatePict (state gcb : Nat) (pict : Bool) : Nat :=
  if pict then (if state = 2 then 3 else 1)
  else if state = 1 ∨ state = 3 then
    if gcb = EXTEND then 1 else if gcb = ZWJ then 2 else 0
  else 0
/-- unicodedata.c:1827-1841; the states are Init 0, Started 1, Linker 2, Matched 3, and incb is None 0, Linker 1, Consonant 2, Extend 3 -/
def updateIncb (state incb : Nat) : Nat :=
  if incb = 2 then (if state = 2 then 3 else 1)
  else if state ≠ 0 then
    if incb = 3 then (if state = 2 then 2 else 1) else if incb = 1 then 2 else 0
  else 0
/-- unicodedata.c:1844-1852 -/
def updateRi (flag : Bool) (gcb : Nat) : Bool := if gcb = RI then !flag else false
/-- unicodedata.c:1855-1935 -/
def graphemeBreak (prev curr ep : Nat) (ri : Bool) (incb : Nat) : Bool :=
  if prev = CR ∧ curr = LF then false
  else if prev = CR ∨ prev = LF ∨ prev = CONTROL then true
  else if curr = CR ∨ curr = LF ∨ curr = CONTROL then true
  else if prev = HL ∧ (curr = HL ∨ curr = HV ∨ curr = LV ∨ curr = LVT) then false
  else if (prev = LV ∨ prev = HV) ∧ (curr = HV ∨ curr = HT) then false
  else if (prev = LVT ∨ prev = HT) ∧ curr = HT then false
  else if curr = EXTEND ∨ curr = ZWJ then false
  else if curr = SPACINGMARK then false
  else if prev = PREPEND then false
  else if incb = 3 then false
  else if ep = 3 then false
  else if prev = RI ∧ curr = prev then ri
  else true
/-- unicodedata.c:1938-1948 -/
def init (str : List Nat) (start stop : Nat) : Iter := ⟨str, start, start, stop, 0, 0, 0, false⟩
variable (T : Tables)
/-- unicodedata.c:1960-1978, with the turns that are left -/
def nextLoop : Nat → Iter → Nat × Iter
  | 0, it => (it.pos, { it with start := it.pos })
  | n + 1, it =>
    if it.pos < it.stop then
      let record := getrecord T (it.str.getD it.pos 0)
      let gcb := record.grapheme
      let it := { it with ep := updatePict it.ep gcb (record.pict != 0) }
      let it := { it with ri := updateRi it.ri gcb }
      let it := { it with incb := updateIncb it.incb record.incb }
      let prev := it.gcb
      let it := { it with gcb := gcb }
      if it.pos ≠ it.start ∧ graphemeBreak prev gcb it.ep it.ri it.incb then (it.pos, { it with start := it.pos, pos := it.pos + 1 })
      else nextLoop n { it with pos := it.pos + 1 }
    else (it.pos, { it with start := it.pos })
/-- unicodedata.c:1951-1979: none is -1 -/
def nextBreak (it : Iter) : Option Nat × Iter :=
  if it.start ≥ it.stop then (none, it) else let (r, it) := nextLoop T (it.stop - it.pos + 1) it; (some r, it)
/-- SegmentObject -/
structure Segment where
  str : List Nat
  start : Nat
  stop : Nat
  deriving DecidableEq
/-- NULL without an exception, NULL with the MemoryError of PyObject_GC_New(), or a new object -/
inductive Made (α : Type) | over | noMemory | new (a : α)
  deriving DecidableEq
/-- unicodedata.c:2079-2100; memory: PyObject_GC_New() makes the object -/
def iternext (memory : Bool) (it : Iter) : Made Segment × Iter :=
  let start := it.start
  let (pos, it) := nextBreak T it
  match pos with
  | none => (.over, it)
  | some pos => if !memory then (.noMemory, it) else (.new ⟨it.str, start, pos⟩, it)
/-- unicodedata.c:2138-2155 with ADJUST_INDICES, 28-45 -/
def iterGraphemes (memory : Bool) (str : List Nat) (start stop : Int) : Made Iter :=
  if !memory then .noMemory
  else
    let len : Int := str.length
    let stop := if stop > len then len else if stop < 0 then (let e := stop + len; if e < 0 then 0 else e) else stop
    let start := if start < 0 then (let s := start + len; if s < 0 then 0 else s) else start
    .new (init str start.toNat stop.toNat)
/-- unicodedata.c:2010-2014: PyUnicode_Substring() -/
def segmentStr (s : Segment) : List Nat := (s.str.drop s.start).take (s.stop - s.start)
/-- unicodedata.c:2017-2021 -/
def segmentRepr (s : Segment) : String := s!"<Segment {s.start}:{s.stop}>"

end PyLean.CoreLibs.Ucg
