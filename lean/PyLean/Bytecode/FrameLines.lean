import PyLean.Bytecode.FrameStack

/-!
`marklines` (`Objects/frameobject.c:1580-1604`, 3.15.2) over the line table of a code object, with
the walk `_PyLineTable_NextAddressRange` it is built on (`Objects/codeobject.c`). Positions are in
code units, not bytes (`ar_start / sizeof(_Py_CODEUNIT)`). Lines are unbounded: the `int` sum
`computed_line` is taken not to overflow.
-/

namespace PyLean.Bytecode.FrameObj

/-- `PyCodeAddressRange`, Include/cpython/code.h: `lo` is `opaque.lo_next` from the start of the
table. -/
structure AddrRange where
  lo : Nat
  start : Nat
  end_ : Nat
  computed : Int
  line : Int
  deriving Repr, DecidableEq

/-- `scan_varint`, Objects/codeobject.c:597-609: 6-bit groups, the lowest first. -/
def scanVarint (t : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, shift =>
    let read := t.getD p 0
    ((read &&& 63) <<< shift) + (if read &&& 64 != 0 then scanVarint t fuel (p + 1) (shift + 6) else 0)

/-- `scan_signed_varint`, :611-621. -/
def scanSignedVarint (t : Array Nat) (p : Nat) : Int :=
  let uval := scanVarint t (t.size + 1) p 0
  if uval &&& 1 != 0 then -((uval >>> 1 : Nat) : Int) else (uval >>> 1 : Nat)

/-- `get_line_delta`, :623-644. -/
def getLineDelta (t : Array Nat) (p : Nat) : Int :=
  match (t.getD p 0 >>> 3) &&& 15 with
  | 13 | 14 => scanSignedVarint t (p + 1)
  | 11 => 1
  | 12 => 2
  | _ => 0

/-- The `do ... while` of `advance`: from `p`, the next byte with bit 7, or the end. -/
def skipEntry (t : Array Nat) : Nat → Nat → Nat
  | 0, p => p
  | fuel + 1, p => if p < t.size ∧ t.getD p 0 &&& 128 = 0 then skipEntry t fuel (p + 1) else p

/-- `advance`, :1181-1199. -/
def advance (t : Array Nat) (r : AddrRange) : AddrRange :=
  let computed := r.computed + getLineDelta t r.lo
  { computed
    line := if t.getD r.lo 0 >>> 3 = 0x1f then -1 else computed
    start := r.end_
    end_ := r.end_ + (t.getD r.lo 0 &&& 7) + 1
    lo := skipEntry t t.size (r.lo + 1) }

/-- `_PyLineTable_NextAddressRange`, :1292-1301. -/
def nextRange (t : Array Nat) (r : AddrRange) : Option AddrRange :=
  if r.lo ≥ t.size then none else some (advance t r)

/-- `_PyCode_InitAddressRange`, :1055-1074 (`ar_start` is -1 there, and is not read). -/
def initRange (firstLine : Int) : AddrRange := { lo := 0, start := 0, end_ := 0, computed := firstLine, line := -1 }

/-- The `while` loop of `marklines`, :1596-1602. -/
def markGo (t : Array Nat) : Nat → AddrRange → Int → Array Int → Array Int
  | 0, _, _, ls => ls
  | fuel + 1, r, last, ls =>
    match nextRange t r with
    | none => ls
    | some r =>
      if r.line ≠ last ∧ r.line ≠ -1 then markGo t fuel r r.line (ls.setIfInBounds r.start r.line)
      else markGo t fuel r last ls

/-- `marklines(code, len)`, :1580-1604, with its array allocated. -/
def marklines (t : Array Nat) (firstLine : Int) (len : Nat) : Array Int :=
  markGo t (t.size + 1) (initRange firstLine) (-1) (Array.replicate len (-1))

/-- The address ranges of a line table in order: the first unit and the line of each, -1 for a
range without a line. -/
def rangesFrom (t : Array Nat) : Nat → AddrRange → List (Nat × Int)
  | 0, _ => []
  | fuel + 1, r =>
    match nextRange t r with
    | none => []
    | some r => (r.start, r.line) :: rangesFrom t fuel r

def ranges (t : Array Nat) (firstLine : Int) : List (Nat × Int) := rangesFrom t (t.size + 1) (initRange firstLine)

/-- The line of the last range that has one, -1 when none has. -/
def lastLine (rs : List (Nat × Int)) : Int := rs.foldl (fun l r => if r.2 = -1 then l else r.2) (-1)

/-- `marklines` for every line table: one entry for each code unit; unit `u` is marked with the
line `l` exactly when a range with line `l` starts there and the last range before it that has a
line has another one (or none has). Every other unit is -1: inside a range, at a range without a
line, and where the line of the previous ranges goes on, also after ranges without a line. -/
def MarkLinesSpec (F : Array Nat → Int → Nat → Array Int) : Prop :=
  ∀ (t : Array Nat) (firstLine : Int) (len : Nat), (F t firstLine len).size = len ∧
    ∀ u < len, ∀ l : Int, l ≠ -1 → ((F t firstLine len).getD u (-1) = l ↔
      ∃ before after, ranges t firstLine = before ++ (u, l) :: after ∧ lastLine before ≠ l)

def MarkLinesAll : Prop := MarkLinesSpec marklines

/-- One step of the loop on a range. -/
def markStep (acc : Array Int × Int) (r : Nat × Int) : Array Int × Int :=
  if r.2 ≠ acc.2 ∧ r.2 ≠ -1 then (acc.1.setIfInBounds r.1 r.2, r.2) else acc

theorem markGo_eq (t : Array Nat) : ∀ (fuel : Nat) (r : AddrRange) (last : Int) (ls : Array Int),
    markGo t fuel r last ls = ((rangesFrom t fuel r).foldl markStep (ls, last)).1 := by
  intro fuel
  induction fuel with
  | zero => intro r last ls; rfl
  | succ n ih =>
    intro r last ls
    unfold markGo rangesFrom
    cases nextRange t r with
    | none => rfl
    | some r' =>
      simp only [List.foldl_cons]
      by_cases h : r'.line ≠ last ∧ r'.line ≠ -1
      · rw [ite_eq_left h, ih]; simp only [markStep]; rw [ite_eq_left h]
      · rw [ite_eq_right h, ih]; simp only [markStep]; rw [ite_eq_right h]

/-- The ranges come in the order of their units, and do not meet. -/
theorem ranges_sorted (t : Array Nat) : ∀ (fuel : Nat) (r : AddrRange),
    (∀ x ∈ rangesFrom t fuel r, r.end_ ≤ x.1) ∧ (rangesFrom t fuel r).Pairwise (fun a b => a.1 < b.1) := by
  intro fuel
  induction fuel with
  | zero => intro r; simp [rangesFrom]
  | succ n ih =>
    intro r
    unfold rangesFrom nextRange
    by_cases h : r.lo ≥ t.size
    · simp [h]
    · simp only [h, ite_false]
      have := ih (advance t r)
      have e : (advance t r).start = r.end_ := rfl
      have e2 : r.end_ < (advance t r).end_ := by simp only [advance]; omega
      constructor
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.le_of_eq e.symm
        · have := this.1 x hx; omega
      · refine List.pairwise_cons.2 ⟨fun x hx => ?_, this.2⟩
        have := this.1 x hx
        simp only [e]; omega

theorem mark_inv (len : Nat) : ∀ (n : Nat) (rs : List (Nat × Int)), rs.length = n → rs.Pairwise (fun a b => a.1 < b.1) →
    let r := rs.foldl markStep (Array.replicate len (-1), -1)
    r.1.size = len ∧ r.2 = lastLine rs ∧ ∀ u < len, ∀ l : Int, l ≠ -1 →
      (r.1.getD u (-1) = l ↔ ∃ before after, rs = before ++ (u, l) :: after ∧ lastLine before ≠ l) := by
  intro n
  induction n with
  | zero =>
    intro rs hn _
    obtain rfl := List.length_eq_zero_iff.1 hn
    refine ⟨by simp, rfl, fun u hu l hl => ?_⟩
    simp only [List.foldl_nil, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hu, ite_true, Option.getD_some]
    constructor
    · intro h; exact absurd h.symm hl
    · rintro ⟨b, a, h, _⟩; simp at h
  | succ n ih =>
    intro rs hn hp
    obtain ⟨rs, x, rfl⟩ : ∃ a x, rs = a ++ [x] := by
      rcases List.eq_nil_or_concat rs with h | ⟨a, x, h⟩
      · subst h; simp at hn
      · exact ⟨a, x, by simpa using h⟩
    have hp' := List.pairwise_append.1 hp
    obtain ⟨h1, h2, h3⟩ := ih rs (by simpa using hn) hp'.1
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize rs.foldl markStep (Array.replicate len (-1), -1) = r at h1 h2 h3
    obtain ⟨ls, last⟩ := r
    simp only at h1 h2 h3
    obtain ⟨v, m⟩ := x
    have hlast : lastLine (rs ++ [(v, m)]) = if m = -1 then lastLine rs else m := by
      simp [lastLine, List.foldl_append]
    -- splitting the longer list
    have hsplit : ∀ (u : Nat) (l : Int), (∃ before after, rs ++ [(v, m)] = before ++ (u, l) :: after ∧ lastLine before ≠ l) ↔
        (∃ before after, rs = before ++ (u, l) :: after ∧ lastLine before ≠ l) ∨ (u = v ∧ l = m ∧ lastLine rs ≠ l) := by
      intro u l
      constructor
      · rintro ⟨b, a, h, hb⟩
        rcases List.eq_nil_or_concat a with rfl | ⟨a', y, rfl⟩
        · have := List.append_inj' h rfl
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
          exact .inr ⟨this.2.1.symm, this.2.2.symm, by rw [this.1]; exact hb⟩
        · have h' : rs ++ [(v, m)] = (b ++ (u, l) :: a') ++ [y] := by rw [h]; simp
          exact .inl ⟨b, a', (List.append_inj' h' rfl).1, hb⟩
      · rintro (⟨b, a, h, hb⟩ | ⟨rfl, rfl, hb⟩)
        · exact ⟨b, a ++ [(v, m)], by rw [h]; simp, hb⟩
        · exact ⟨rs, [], rfl, hb⟩
    have fresh : v < len → ls.getD v (-1) = -1 := by
      intro hv
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨b, a, h, _⟩ := (h3 v hv _ hne).1 rfl
      have := hp'.2.2 (v, ls.getD v (-1)) (by rw [h]; simp) (v, m) (by simp)
      exact absurd this (Nat.lt_irrefl _)
    unfold markStep
    by_cases h : m ≠ last ∧ m ≠ -1
    · rw [ite_eq_left h]
      refine ⟨by simpa using h1, by rw [hlast, ite_eq_right h.2], fun u hu l hl => ?_⟩
      rw [hsplit, ← h3 u hu l hl]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases huv : v = u
      · subst huv
        have := fresh hu
        rw [Array.getD_eq_getD_getElem?] at this
        simp only [ite_true, h1, hu, Option.getD_some, this]
        constructor
        · rintro rfl; exact .inr ⟨trivial, rfl, by rw [← h2]; exact fun e => h.1 e.symm⟩
        · rintro (e | ⟨_, e, _⟩)
          · exact absurd e.symm hl
          · exact e.symm
      · simp only [huv, ite_false]
        exact ⟨.inl, fun e => e.elim id fun e => absurd e.1.symm huv⟩
    · rw [ite_eq_right h]
      refine ⟨h1, ?_, fun u hu l hl => ?_⟩
      · rw [hlast]
        by_cases hm : m = -1
        · rw [ite_eq_left hm]; exact h2
        · rw [ite_eq_right hm]; exact Classical.byContradiction fun hne => h ⟨fun e => hne e.symm, hm⟩
      · rw [hsplit, ← h3 u hu l hl]
        refine ⟨.inl, fun e => e.elim id ?_⟩
        rintro ⟨_, rfl, hb⟩
        exact absurd ⟨by simp only [h2]; exact fun e => hb e.symm, hl⟩ h

theorem markLinesAll_proven : MarkLinesAll := by
  intro t firstLine len
  have h := mark_inv len _ (ranges t firstLine) rfl (ranges_sorted t _ _).2
  have e : marklines t firstLine len = ((ranges t firstLine).foldl markStep (Array.replicate len (-1), -1)).1 :=
    markGo_eq t _ _ _ _
  rw [e]
  exact ⟨h.1, h.2.2⟩

theorem marklines_unique {F : Array Nat → Int → Nat → Array Int} (h : MarkLinesSpec F) (t : Array Nat)
    (firstLine : Int) (len : Nat) : F t firstLine len = marklines t firstLine len := by
  have a := h t firstLine len
  have b := markLinesAll_proven t firstLine len
  refine Array.ext (a.1.trans b.1.symm) fun u h1 h2 => ?_
  have hu : u < len := by rw [← a.1]; exact h1
  have ea : (F t firstLine len).getD u (-1) = (F t firstLine len)[u] := by simp [Array.getD, h1]
  have eb : (marklines t firstLine len).getD u (-1) = (marklines t firstLine len)[u] := by simp [Array.getD, h2]
  rw [← ea, ← eb]
  by_cases hl : (F t firstLine len).getD u (-1) = -1
  · rw [hl]
    refine Classical.byContradiction fun hne => ?_
    have := (a.2 u hu _ (fun e => hne e.symm)).2 ((b.2 u hu _ (fun e => hne e.symm)).1 rfl)
    exact hne (hl.symm.trans this)
  · exact ((b.2 u hu _ hl).2 ((a.2 u hu _ hl).1 rfl)).symm

/-! ## Wrong functions -/

/-- Marks every range that has a line, also when the line goes on. -/
def markAll (t : Array Nat) (firstLine : Int) (len : Nat) : Array Int :=
  (ranges t firstLine).foldl (fun ls r => if r.2 = -1 then ls else ls.setIfInBounds r.1 r.2) (Array.replicate len (-1))
/-- A range without a line makes the next one count as new. -/
def markReset (t : Array Nat) (firstLine : Int) (len : Nat) : Array Int :=
  ((ranges t firstLine).foldl (fun acc r =>
    (if r.2 ≠ acc.2 ∧ r.2 ≠ -1 then acc.1.setIfInBounds r.1 r.2 else acc.1, r.2)) (Array.replicate len (-1), -1)).1
/-- Marks only the first range of each line. -/
def markOnce (t : Array Nat) (firstLine : Int) (len : Nat) : Array Int :=
  (ranges t firstLine).foldl (fun ls r => if r.2 = -1 ∨ ls.toList.contains r.2 then ls else ls.setIfInBounds r.1 r.2)
    (Array.replicate len (-1))

/-- Ranges of one unit, by the change of the line: codes 10, 11 (one line), 13 (signed varint), 15. -/
def tSame : Array Nat := #[0xd0, 0, 0, 0xd0, 0, 0]
def tGap : Array Nat := #[0xd0, 0, 0, 0xf8, 0xd0, 0, 0]
def tBack : Array Nat := #[0xd0, 0, 0, 0xd8, 0, 0, 0xe8, 3]

theorem not_markAll : ¬ MarkLinesSpec markAll := fun h => absurd (marklines_unique h tSame 5 2) (by decide +kernel)
theorem not_markReset : ¬ MarkLinesSpec markReset := fun h => absurd (marklines_unique h tGap 5 3) (by decide +kernel)
theorem not_markOnce : ¬ MarkLinesSpec markOnce := fun h => absurd (marklines_unique h tBack 5 3) (by decide +kernel)
theorem not_markNone : ¬ MarkLinesSpec (fun _ _ len => Array.replicate len (-1)) := fun h =>
  absurd (marklines_unique h tSame 5 2) (by decide +kernel)

end PyLean.Bytecode.FrameObj
