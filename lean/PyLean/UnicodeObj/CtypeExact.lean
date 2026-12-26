import PyLean.UnicodeObj.TextCtypeFlags
import PyLean.UnicodeObj.CtypeRuns

/-!
The functions of `Objects/unicodectype.c` that return a value, an identifier flag or a full case mapping, each on every
`Py_UCS4`, against the lists of `CtypeRuns.lean`.

`Ctype.lean` mirrors the bodies; the tables it reads (`Tables.lean`) are generated from `Objects/unicodetype_db.h`, so they are
data and not a proof about how `makeunicodedata.py` made them. A list has one entry for each run of characters, and the statements
say that the function is the list, everywhere: a wrong mask, a wrong field, a wrong offset or count, or a record that is lost above
some code point makes them false. `CtypeWrong.lean` has such functions. The numbers are in `CtypeNums.lean`, the
identifier flags in `CtypeIdent.lean`, the case mappings in `CtypeCase.lean`, the records in `CtypeRecord.lean`.

The proofs follow the two stages of the tables, as in `TextTable.lean`: a block of `index2` with no record of interest is checked
once, and only the code points that lead to one of the others are looked at one by one.
-/

namespace PyLean.UnicodeObj.Cty

open Tables

/-! ## Lists of runs -/

/-- `c` lies in the run. -/
def inRun (r : Nat × Nat) (c : Nat) : Bool := decide (r.1 ≤ c) && decide (c ≤ r.2)

/-- `c` lies in a run of `l`. -/
def inRuns (l : List (Nat × Nat)) (c : Nat) : Bool := l.any fun r => inRun r c

/-- The value of `c`, which goes up by one along a run `(first, last, value of first)`; `none` outside of the runs. -/
def runVal (l : List (Nat × Nat × Nat)) (c : Nat) : Option Nat :=
  (l.find? fun r => inRun (r.1, r.2.1) c).map fun r => r.2.2 + (c - r.1)

/-- The value, or -1. -/
def valOr (l : List (Nat × Nat × Nat)) (c : Nat) : Int :=
  match runVal l c with
  | some v => v
  | none => -1

/-- The mapping of `c` if it has more than one character. -/
def multiOf (l : List (Nat × List Nat)) (c : Nat) : Option (List Nat) := (l.find? fun r => r.1 == c).map (·.2)

/-! ## From blocks to code points -/

def bit (mask b : Nat) : Bool := ((mask >>> b) &&& 1) != 0

def blockQ (mask : Nat) (Q : TypeRecord → Bool) (b : Nat) : Bool :=
  decide (blockCount ≤ b) || bit mask b || rangeAll (fun j => Q (recInBlock b j)) 7 0

def hiQ (mask : Nat) (his : List Nat) (hi : Nat) : Bool :=
  decide (0x2200 ≤ hi) || !bit mask (idx1 hi) || his.contains hi

/-- `P (c >>> 7) c` on the code points `c` of `his`. -/
def codesP (his : List Nat) (P : Nat → Nat → Bool) : Bool :=
  his.all fun hi => rangeAll (fun c => P hi c) 7 (hi * 128)

theorem pin {mask : Nat} {Q : TypeRecord → Bool} {his : List Nat} {P : Nat → Nat → Bool}
    (h0 : rangeAll (blockQ mask Q) 7 0 = true) (h1 : rangeAll (blockQ mask Q) 7 128 = true)
    (h2 : rangeAll (blockQ mask Q) 7 256 = true) (hh : rangeAll (hiQ mask his) 14 0 = true)
    (hp : codesP his P = true) {c : Nat} (h : c ≤ maxUnicode) :
    (Q (gettyperecord c) = true ∧ c >>> 7 ∉ his) ∨ P (c >>> 7) c = true := by
  obtain ⟨c1, c2, c3⟩ := c_parts h
  have e7 : (2 : Nat) ^ 7 = 128 := by decide
  have e14 : (2 : Nat) ^ 14 = 16384 := by decide
  by_cases hm : c >>> 7 ∈ his
  · right
    exact rangeAll_spec _ _ _ (List.all_eq_true.1 hp _ hm) c (by omega) (by omega)
  · left
    refine ⟨?_, hm⟩
    have hq := rangeAll_spec _ _ _ hh (c >>> 7) (Nat.zero_le _) (by omega)
    simp only [hiQ, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem] at hq
    have hhi := rangeAll_spec _ _ _ his_ok (c >>> 7) (Nat.zero_le _) (by
      have : (2 : Nat) ^ 15 = 32768 := by decide
      omega)
    simp only [hiCheck, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hhi
    have hb : idx1 (c >>> 7) < blockCount := by
      rcases hhi with hhi | hhi
      · omega
      · exact hhi.1
    have hbl : blockQ mask Q (idx1 (c >>> 7)) = true := by
      have hc : blockCount ≤ 384 := by decide
      by_cases g0 : idx1 (c >>> 7) < 128
      · exact rangeAll_spec _ _ _ h0 _ (Nat.zero_le _) (by omega)
      by_cases g1 : idx1 (c >>> 7) < 256
      · exact rangeAll_spec _ _ _ h1 _ (by omega) (by omega)
      · exact rangeAll_spec _ _ _ h2 _ (by omega) (by omega)
    simp only [blockQ, Bool.or_eq_true, decide_eq_true_eq] at hbl
    rw [gettyperecord_eq h]
    rcases hbl with (hbl | hbl) | hbl
    · omega
    · rcases hq with (hq | hq) | hq
      · omega
      · rw [hbl] at hq; cases hq
      · exact absurd hq hm
    · exact rangeAll_spec _ _ _ hbl (c &&& 127) (Nat.zero_le _) (by omega)

/-- The runs that meet the 128 code points at `hi`. -/
def near2 (hi : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.filter fun r => decide (r.1 ≤ hi * 128 + 127) && decide (hi * 128 ≤ r.2)
def near3 (hi : Nat) (l : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  l.filter fun r => decide (r.1 ≤ hi * 128 + 127) && decide (hi * 128 ≤ r.2.1)

theorem hi_bounds (c : Nat) : (c >>> 7) * 128 ≤ c ∧ c ≤ (c >>> 7) * 128 + 127 := by
  have : c >>> 7 = c / 128 := by simp [Nat.shiftRight_eq_div_pow]
  omega

theorem near2_eq (l : List (Nat × Nat)) (c : Nat) : inRuns (near2 (c >>> 7) l) c = inRuns l c := by
  obtain ⟨h1, h2⟩ := hi_bounds c
  rw [Bool.eq_iff_iff]
  simp only [inRuns, near2, List.any_eq_true, List.mem_filter, inRun, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨a, -⟩, b⟩; exact ⟨r, a, b⟩
  · rintro ⟨r, a, b⟩; exact ⟨r, ⟨a, by omega, by omega⟩, b⟩

theorem near3_eq (l : List (Nat × Nat × Nat)) (c : Nat) : runVal (near3 (c >>> 7) l) c = runVal l c := by
  obtain ⟨h1, h2⟩ := hi_bounds c
  have : (near3 (c >>> 7) l).find? (fun r => inRun (r.1, r.2.1) c) = l.find? fun r => inRun (r.1, r.2.1) c := by
    unfold near3
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.filter_cons]
      by_cases hr : inRun (r.1, r.2.1) c = true
      · have hn : (decide (r.1 ≤ (c >>> 7) * 128 + 127) && decide ((c >>> 7) * 128 ≤ r.2.1)) = true := by
          simp only [inRun, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
          omega
        rw [ite_eq_left hn]; simp only [List.find?_cons, hr]
      · have hr : inRun (r.1, r.2.1) c = false := by simpa using hr
        simp only [List.find?_cons, hr]
        rw [← ih]
        split
        · simp only [List.find?_cons, hr]
        · rfl
  simp only [runVal, this]

/-- Every run lies over `his`. -/
def covers (his : List Nat) (l : List (Nat × Nat)) : Bool :=
  l.all fun r => (List.range (r.2 / 128 + 1 - r.1 / 128)).all fun k => his.contains (r.1 / 128 + k)

theorem covers_spec {his : List Nat} {l : List (Nat × Nat)} (h : covers his l = true) {c : Nat} (hc : inRuns l c = true) :
    c >>> 7 ∈ his := by
  simp only [inRuns, List.any_eq_true, inRun, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨r, hr, h1, h2⟩ := hc
  have a := List.all_eq_true.1 (List.all_eq_true.1 h r hr) (c / 128 - r.1 / 128) (List.mem_range.2 (by omega))
  have e : r.1 / 128 + (c / 128 - r.1 / 128) = c / 128 := by omega
  rw [e] at a
  have e2 : c >>> 7 = c / 128 := by simp [Nat.shiftRight_eq_div_pow]
  rw [e2]
  simpa using a

theorem off2 {his : List Nat} {l : List (Nat × Nat)} (h : covers his l = true) {c : Nat} (hc : c >>> 7 ∉ his) :
    inRuns l c = false := by
  cases e : inRuns l c with
  | false => rfl
  | true => exact absurd (covers_spec h e) hc

theorem off3 {his : List Nat} {l : List (Nat × Nat × Nat)} (h : covers his (l.map fun r => (r.1, r.2.1)) = true) {c : Nat}
    (hc : c >>> 7 ∉ his) : runVal l c = none := by
  have := off2 h hc
  simp only [inRuns, List.any_map, List.any_eq_false, Function.comp] at this
  simp only [runVal, Option.map_eq_none_iff, List.find?_eq_none]
  exact this

theorem offM {his : List Nat} {l : List (Nat × List Nat)} (h : (l.all fun r => his.contains (r.1 >>> 7)) = true) {c : Nat}
    (hc : c >>> 7 ∉ his) : multiOf l c = none := by
  simp only [multiOf, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  rintro r hr rfl
  exact hc (by simpa using List.all_eq_true.1 h r hr)

theorem hi_above {c : Nat} (h : ¬c ≤ maxUnicode) : 0x2200 ≤ c >>> 7 := by
  have hm : maxUnicode = 0x10FFFF := rfl
  have : c >>> 7 = c / 128 := by simp [Nat.shiftRight_eq_div_pow]
  omega

theorem not_above {his : List Nat} (h : his.all (· < 0x2200) = true) {c : Nat} (hc : ¬c ≤ maxUnicode) : c >>> 7 ∉ his := by
  intro hm
  have := List.all_eq_true.1 h _ hm
  have := hi_above hc
  simp only [decide_eq_true_eq] at *
  omega

theorem above {c : Nat} (h : ¬c ≤ maxUnicode) : 0x110000 ≤ c := by
  have hm : maxUnicode = 0x10FFFF := rfl
  omega

/-- `gettyperecord` for `code >= 0x110000`, `unicodectype.c:49-50`. -/
theorem record_above {c : Nat} (h : 0x110000 ≤ c) : gettyperecord c = ⟨0, 0, 0, 0, 0, 0⟩ := by
  have : gettyperecord c = recordAt 0 := by simp [gettyperecord, h]
  rw [this]
  decide +kernel

end PyLean.UnicodeObj.Cty
