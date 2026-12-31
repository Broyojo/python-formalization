import PyLean.CoreLibs.Lct.Model

/-! What the functions on the location table give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Lct

/-- A number in groups of six bits, the lowest first, each group but the last with 64 on top, in at most k bytes; and the bytes behind it -/
def num : Nat → List Nat → Option (Nat × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, b :: l => if 128 ≤ b then none else if b < 64 then some (b, l) else (num k l).map fun p => (b - 64 + 64 * p.1, p.2)
/-- The lowest bit of the 32 is the sign. -/
def signed (v : Nat) : Int := if v % 2 = 1 then -((v % 2 ^ 32 / 2 : Nat) : Int) else (v % 2 ^ 32 / 2 : Nat)
/-- Where the code of an entry stands: the end line relative to the first one, the two columns, -1 for none -/
structure Place where
  more : Int
  column : Int
  endcolumn : Int
  deriving DecidableEq
/-- An entry: its code units, the step from the line before, and the place; `none` for no location at all -/
structure Ent where
  units : Nat
  delta : Int
  place : Option Place
  deriving DecidableEq
/-- The bytes of one entry: a first one from 128 on, which has the kind (four bits) and the units, and as many below 128 as the kind needs, a number in at most six -/
def entry : List Nat → Option Ent
  | [] => none
  | h :: l =>
    if h < 128 ∨ 256 ≤ h then none else
    let kind := h / 8 % 16
    let units := h % 8 + 1
    if kind = 15 then (if l = [] then some ⟨units, 0, none⟩ else none)
    else if kind = 14 then match num 6 l with
      | none => none
      | some (d, l) => match num 6 l with
        | none => none
        | some (e, l) => match num 6 l with
          | none => none
          | some (c, l) => match num 6 l with
            | some (c', []) => some ⟨units, signed d, some ⟨i32 e, wrap (i32 c - 1), wrap (i32 c' - 1)⟩⟩
            | _ => none
    else if kind = 13 then match num 6 l with
      | some (d, []) => some ⟨units, signed d, some ⟨0, -1, -1⟩⟩
      | _ => none
    else if 10 ≤ kind then match l with
      | [a, b] => if a < 128 ∧ b < 128 then some ⟨units, kind - 10, some ⟨0, a, b⟩⟩ else none
      | _ => none
    else match l with
      | [a] => if a < 128 then some ⟨units, 0, some ⟨0, kind * 8 + a / 16, kind * 8 + a / 16 + a % 16⟩⟩ else none
      | _ => none
/-- A table: entries one after another, each with its bytes -/
abbrev Table := List (List Nat × Ent)
def Good (t : Table) : Prop := ∀ c ∈ t, entry c.1 = some c.2
def bytes (t : Table) : List Nat := t.flatMap (·.1)
/-- The bytes stand in memory from p on. -/
def Holds (m : Mem) (p : Int) (l : List Nat) : Prop := ∀ i (h : i < l.length), m (p + i) = l[i]
def size (t : Table) : Int := (bytes t).length
/-- The code of these entries in bytes, and the line behind them -/
def width (t : Table) : Int := 2 * (t.map (·.2.units)).sum
def lineOf (first : Int) (t : Table) : Int := wrap (first + (t.map (·.2.delta)).sum)
/-- The range when the entries `done` lie behind it, of a table of n bytes: it is the one of the last of them. -/
def lineAt (first : Int) (done : Table) : Int := match done.getLast? with
  | none => -1
  | some c => if c.2.place = none then -1 else lineOf first done
def at_ (first n : Int) (done : Table) : Range := { lo := size done, limit := n, start := if done = [] then -1 else width done.dropLast, fin := width done, comp := lineOf first done, line := lineAt first done }
/-- The place of the last entry -/
def placeAt (first : Int) (done : Table) : Int × Cols := match done.getLast? with
  | none => (-1, ⟨-1, -1, -1⟩)
  | some c => match c.2.place with
    | none => (-1, ⟨-1, -1, -1⟩)
    | some p => (lineOf first done, ⟨wrap (lineOf first done + p.more), p.column, p.endcolumn⟩)
/-- The ranges of the entries `rest` behind `done`: start, end, line -/
def ranges (first : Int) (done : Table) : Table → List (Int × Int × Int)
  | [] => []
  | c :: rest => (width done, width (done ++ [c]), lineAt first (done ++ [c])) :: ranges first (done ++ [c]) rest
/-- Neighbours with the same line are one. -/
def joined : List (Int × Int × Int) → List (Int × Int × Int)
  | [] => []
  | x :: l => match joined l with
    | [] => [x]
    | y :: r => if x.2.2 = y.2.2 then (x.1, y.2.1, x.2.2) :: r else x :: y :: r
/-- One place for each code unit -/
def places (first : Int) (done : Table) : Table → List (Int × Cols)
  | [] => []
  | c :: rest => List.replicate c.2.units (placeAt first (done ++ [c])) ++ places first (done ++ [c]) rest
def orNone (v : Int) : Option Int := if v = -1 then none else some v
def shown (p : Int × Cols) : Option Int × Option Int × Option Int × Option Int := (orNone p.1, orNone p.2.endline, orNone p.2.column, orNone p.2.endcolumn)
/-- A number as groups of six bits -/
def groups (v : Nat) : List Nat := if h : v < 64 then [v] else (64 + v % 64) :: groups (v / 64)
termination_by v
/-- An entry without its columns -/
def bare (c : List Nat × Ent) : List Nat := if c.2.place = none then c.1 else (232 + (c.2.units - 1)) :: groups (if c.2.delta < 0 then 2 * c.2.delta.natAbs + 1 else 2 * c.2.delta.natAbs)
def I32 (x : Int) : Prop := -2 ^ 31 ≤ x ∧ x < 2 ^ 31
/-- The state after j calls -/
def after {S R : Type} (f : S → R × S) (s : S) : Nat → S
  | 0 => s
  | j + 1 => (f (after f s j)).2

structure Fns where
  scanVarint : Mem → Nat → Int → Int
  scanSigned : Mem → Nat → Int → Int
  lineDelta : Mem → Nat → Int → Int
  removeColumns : Mem → Nat → Nat → List Nat
  initRange : Int → Int → Range
  noLine : Nat → Bool
  atEnd : Range → Bool
  nextDelta : Mem → Range → Int
  prevDelta : Mem → Nat → Range → Int
  readByte : Mem → Range → Nat × Range
  readVarint : Mem → Nat → Range → Int × Range
  readSigned : Mem → Nat → Range → Int × Range
  retreat : Mem → Nat → Range → Range
  advance : Mem → Nat → Range → Range
  advanceLoc : Mem → Nat → Range → Range × Cols
  previous : Mem → Nat → Range → Bool × Range
  next : Mem → Nat → Range → Bool × Range
  check : Mem → Nat → Int → Range → Int × Range
  codeRange : Code → Int × Range
  addr2Line : Nat → Code → Int → Int
  safeAddr2Line : Nat → Code → Int → Int
  addr2Location : Nat → Code → Int → Int × Cols
  offset : Int → Option Int
  newLines : Code → Range
  lineNext : Nat → Code → Range → Option (Int × Int × Option Int) × Range
  newPositions : Code → Pos
  posNext : Nat → Code → Pos → Option (Option Int × Option Int × Option Int × Option Int) × Pos
  linesIterator : ∀ {A : Type}, Code → A → Range
  branchesIterator : ∀ {A O S : Type}, (Code → S → O × S) → Code → A → S → O × S
def fns : Fns := ⟨scanVarint_, scanSigned_, lineDelta_, removeColumns_, initRange_, noLine_, atEnd_, nextDelta_, prevDelta_, readByte_, readVarint_, readSigned_, retreat_, advance_, advanceLoc_, previous_, next_, check_, codeRange_, addr2Line_, safeAddr2Line_, addr2Location_, offset_, newLines_, lineNext_, newPositions_, posNext_, linesIterator_, branchesIterator_⟩

/-- m has the table t from 0 on, the first line is an int, and there are more rounds than bytes. -/
structure Laid (m : Mem) (fuel : Nat) (first : Int) (t : Table) : Prop where
  good : Good t
  mem : Holds m 0 (bytes t)
  int : I32 first
  rounds : (bytes t).length < fuel
/-- The code object c has the table t. -/
def Has (c : Code) (fuel : Nat) (t : Table) : Prop := Laid c.mem fuel c.first t ∧ c.length = (bytes t).length
/-- What the line of the byte a of the code is: that of its entry; -1 behind the last -/
def IsLine (first : Int) (t : Table) (a x : Int) : Prop := (∀ done c rest, t = done ++ c :: rest → width done ≤ a → a < width (done ++ [c]) → x = lineAt first (done ++ [c])) ∧ (width t ≤ a → x = -1)

structure Law (F : Fns) : Prop where
  scanVarint : ∀ m fuel p l v r, num 6 l = some (v, r) → Holds m p l → l.length < fuel → F.scanVarint m fuel p = i32 v
  scanSigned : ∀ m fuel p l v r, num 6 l = some (v, r) → Holds m p l → l.length < fuel → F.scanSigned m fuel p = signed v
  lineDelta : ∀ m fuel p l e, entry l = some e → Holds m p l → l.length < fuel → F.lineDelta m fuel p = e.delta
  removeColumns : ∀ m fuel first t, Laid m fuel first t → F.removeColumns m fuel (bytes t).length = t.flatMap bare
  initRange : ∀ n first, F.initRange n first = { lo := 0, limit := n, start := -1, fin := 0, comp := first, line := -1 }
  noLine : ∀ b, F.noLine b = true ↔ 248 ≤ b ∧ b < 256
  atEnd : ∀ r, F.atEnd r = true ↔ r.limit ≤ r.lo
  nextDelta : ∀ m r l e, entry l = some e → Holds m r.lo l → F.nextDelta m r = 2 * e.units
  prevDelta : ∀ m fuel r, (r.start = 0 → F.prevDelta m fuel r = 1) ∧ ∀ l e, r.start ≠ 0 → entry l = some e → Holds m (r.lo - l.length) l → l.length < fuel → F.prevDelta m fuel r = 2 * e.units
  readByte : ∀ m r, F.readByte m r = (m r.lo, { r with lo := r.lo + 1 })
  readVarint : ∀ m fuel r l v rest, num 6 l = some (v, rest) → Holds m r.lo l → l.length < fuel → F.readVarint m fuel r = (i32 v, { r with lo := r.lo + (l.length - rest.length) })
  readSigned : ∀ m fuel r l v rest, num 6 l = some (v, rest) → Holds m r.lo l → l.length < fuel → F.readSigned m fuel r = (signed v, { r with lo := r.lo + (l.length - rest.length) })
  retreat : ∀ m fuel first done c rest, Laid m fuel first (done ++ c :: rest) → (done ≠ [] → F.retreat m fuel (at_ first (size (done ++ c :: rest)) (done ++ [c])) = at_ first (size (done ++ c :: rest)) done) ∧
    (done = [] → F.retreat m fuel (at_ first (size (done ++ c :: rest)) (done ++ [c])) = { at_ first (size (done ++ c :: rest)) [] with line := if 248 ≤ m (-1) ∧ m (-1) < 256 then -1 else first })
  advance : ∀ m fuel first done c rest, Laid m fuel first (done ++ c :: rest) → F.advance m fuel (at_ first (size (done ++ c :: rest)) done) = at_ first (size (done ++ c :: rest)) (done ++ [c])
  advanceLoc : ∀ m fuel first done c rest start line, Laid m fuel first (done ++ c :: rest) → F.advanceLoc m fuel { at_ first (size (done ++ c :: rest)) done with start := start, line := line } = (at_ first (size (done ++ c :: rest)) (done ++ [c]), (placeAt first (done ++ [c])).2)
  previous : ∀ m fuel first done rest, Laid m fuel first (done ++ rest) → (done.length ≤ 1 → F.previous m fuel (at_ first (size (done ++ rest)) done) = (false, at_ first (size (done ++ rest)) done)) ∧
    ∀ before c, before ≠ [] → done = before ++ [c] → F.previous m fuel (at_ first (size (done ++ rest)) done) = (true, at_ first (size (done ++ rest)) before)
  next : ∀ m fuel first done rest, Laid m fuel first (done ++ rest) → (rest = [] → F.next m fuel (at_ first (size (done ++ rest)) done) = (false, at_ first (size (done ++ rest)) done)) ∧
    ∀ c more, rest = c :: more → F.next m fuel (at_ first (size (done ++ rest)) done) = (true, at_ first (size (done ++ rest)) (done ++ [c]))
  check : ∀ m fuel first t from_ to_ a, Laid m fuel first t → t = from_ ++ to_ → (a < 0 → F.check m fuel a (at_ first (size t) from_) = (-1, at_ first (size t) (from_.take 1))) ∧
    (∀ done c rest, t = done ++ c :: rest → width done ≤ a → a < width (done ++ [c]) → F.check m fuel a (at_ first (size t) from_) = (lineAt first (done ++ [c]), at_ first (size t) (done ++ [c]))) ∧
    (0 ≤ a → width t ≤ a → F.check m fuel a (at_ first (size t) from_) = (-1, at_ first (size t) t))
  codeRange : ∀ c, F.codeRange c = (-1, F.initRange c.length c.first)
  addr2Line : ∀ fuel c t a, Has c fuel t → (a < 0 → F.addr2Line fuel c a = c.first) ∧ (∀ g, 0 ≤ a → c.lines = some g → F.addr2Line fuel c a = g (a / 2)) ∧ (0 ≤ a → c.lines = none → IsLine c.first t a (F.addr2Line fuel c a))
  safeAddr2Line : ∀ fuel c t a, Has c fuel t → (a < 0 → F.safeAddr2Line fuel c a = c.first) ∧ (∀ g, 0 ≤ a → c.lines = some g → F.safeAddr2Line fuel c a = g (a / 2)) ∧
    (0 ≤ a → c.lines = none → (c.nbytes ≤ a → F.safeAddr2Line fuel c a = -1) ∧ (a < c.nbytes → IsLine c.first t a (F.safeAddr2Line fuel c a)))
  addr2Location : ∀ fuel c t a, Has c fuel t → (a < 0 → F.addr2Location fuel c a = (c.first, ⟨c.first, 0, 0⟩)) ∧
    (∀ done e rest, t = done ++ e :: rest → width done ≤ a → a < width (done ++ [e]) → F.addr2Location fuel c a = placeAt c.first (done ++ [e])) ∧
    (0 ≤ a → t ≠ [] → width t ≤ a → F.addr2Location fuel c a = placeAt c.first t)
  offset : ∀ v, F.offset v = orNone v
  newLines : ∀ c, F.newLines c = (F.codeRange c).2
  lineNext : ∀ fuel c t j, Has c fuel t → (F.lineNext fuel c (after (F.lineNext fuel c) (F.newLines c) j)).1 = (joined (ranges c.first [] t))[j]?.map fun x => (x.1, x.2.1, orNone x.2.2)
  newPositions : ∀ c, F.newPositions c = ⟨(F.codeRange c).2, 0, ⟨0, 0, 0⟩⟩
  posNext : ∀ fuel c t j, Has c fuel t → (F.posNext fuel c (after (F.posNext fuel c) (F.newPositions c) j)).1 = (places c.first [] t)[j]?.map shown
  linesIterator : ∀ {A : Type} c (x : A), F.linesIterator c x = F.newLines c
  branchesIterator : ∀ {A O S : Type} (branches : Code → S → O × S) c (x : A) s, F.branchesIterator branches c x s = branches c s
end PyLean.CoreLibs.Lct
