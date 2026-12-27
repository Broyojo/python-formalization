import PyLean.CoreLibs.DisMod.Gen

/-! Lib/dis.py, CPython 3.15.2: `Formatter`, `print_instructions` and the widths. What is printed is the list of the texts, each with its line feed left out. The file takes every text. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type}
/-- `Formatter`, :443-462; `line_offset` is not kept. -/
structure Fmt where
  lineW : Nat := 0
  offW : Nat := 0
  labW : Nat := 0
  caches : Bool := false
  positions : Bool := false
  deriving DecidableEq, Repr
def spaces (n : Nat) : PStr := List.replicate n 32
/-- `s.rjust(w)` and `s.ljust(w)`; a negative width is 0. -/
def rjust (w : Nat) (s : PStr) : PStr := spaces (w - s.length) ++ s
def ljust (w : Nat) (s : PStr) : PStr := s ++ spaces (w - s.length)
/-- `rstrip()` for a text that has no other white space at its end. -/
def rstrip (s : PStr) : PStr := (s.reverse.dropWhile (· = 32)).reverse
def orQ (p : Option Int) : PStr := match p with | none => cs "?" | some n => dec n
def noLine : PStr := cs "  --"
def posText (p : Pos) : PStr := if p.line = none ∧ p.endLine = none ∧ p.col = none ∧ p.endCol = none then noLine else orQ p.line ++ cs ":" ++ orQ p.col ++ cs "-" ++ orQ p.endLine ++ cs ":" ++ orQ p.endCol
/-- The column of the source, :499-520. -/
def lineCol (f : Fmt) (i : Instr U) : List PStr :=
  if f.lineW ≠ 0 then
    if f.positions then match i.positions with | some p => [ljust f.lineW (posText p)] | none => [spaces f.lineW]
    else if i.startsLine then [rjust f.lineW (match i.line with | some n => dec n | none => noLine)] else [spaces f.lineW]
  else []
/-- `print_instruction_line`, :482-542. -/
def printLine (f : Fmt) (i : Instr U) (cur : Bool) : List PStr :=
  let fields := lineCol f i ++ [match i.label with | some l => rjust f.labW (cs "L" ++ dec l ++ cs ":") | none => spaces f.labW] ++ (if f.offW > 0 then [rjust f.offW (dec i.offset) ++ cs "  "] else []) ++
    [if cur then cs "-->" else cs "   "] ++ [ljust 20 i.opname] ++ (match i.arg with | some a => rjust (5 - (i.opname.length - 20)) (dec a) :: (if i.argrepr ≠ [] then [cs "(" ++ i.argrepr ++ cs ")"] else []) | none => [])
  (if f.lineW > 0 ∧ i.startsLine ∧ i.offset > 0 then [[]] else []) ++ [rstrip (join (cs " ") fields)]
def leNat (l : List Nat) : Nat := l.foldr (fun b n => b + 256 * n) 0
/-- The CACHE that is shown for a code unit of a cache, :474-479. -/
def cacheInstr (i : Instr U) (o : Int) (r : PStr) : Instr U := { opname := cs "CACHE", opcode := 0, arg := some 0, argval := .none, argrepr := r, offset := o, start := o, startsLine := false, line := none, label := none, positions := i.positions }
/-- `for i in range(size)`, :467-480, from the round `k` on. -/
def sizeGo (f : Fmt) (i : Instr U) (name : PStr) (data : List Nat) (k : Nat) (o : Int) : Nat → List PStr
  | 0 => []
  | n + 1 => printLine f (cacheInstr i (o + 2) (if k = 0 then name ++ cs ": " ++ dec (leNat data) else [])) false ++ sizeGo f i name data (k + 1) (o + 2) n
def cachesGo (f : Fmt) (i : Instr U) (o : Int) : List (PStr × Nat × List Nat) → List PStr
  | [] => []
  | (n, s, d) :: l => sizeGo f i n d 0 o s ++ cachesGo f i (o + 2 * s) l
/-- `print_instruction`, :464-480, on a machine with little-endian numbers. -/
def printInstr (f : Fmt) (i : Instr U) (cur : Bool) : List PStr := printLine f i cur ++ if f.caches then cachesGo f i i.offset (i.cache.getD []) else []
/-- `print_exception_table`, :544-553, for entries with the labels start, end and target. -/
def printTable (es : List ((Int × Int × Int) × Entry)) : List PStr :=
  if es ≠ [] then cs "ExceptionTable:" :: es.map fun e => cs "  L" ++ dec e.1.1 ++ cs " to L" ++ dec e.1.2.1 ++ cs " -> L" ++ dec e.1.2.2 ++ cs " [" ++ dec e.2.depth ++ cs "]" ++ (if e.2.lasti then cs " lasti" else []) else []
/-- `str(instr)`, :434-438. -/
def instrStr (i : Instr U) : PStr := (printInstr {} i false).flatMap (· ++ [10])
/-- `is_current_instr`, :928-929. -/
def current (lasti : Int) (i : Instr U) : R Bool := if i.offset ≤ lasti then do let n ← place (← deoptop i.opcode); pure (decide (lasti ≤ i.offset + 2 * cacheN n)) else .ok false
/-- What was printed, and the exception, if one ends it. -/
abbrev Text := Gen PStr
def printAll (f : Fmt) (lasti : Int) (es : List ((Int × Int × Int) × Entry)) (e : Option (String × String)) : List (Instr U) → Text
  | [] => match e with | some e => ([], some e) | none => (printTable es, none)
  | i :: l => match current lasti i with | .error e => ([], some e) | .ok b => let t := printAll f lasti es e l; (printInstr f i b ++ t.1, t.2)
/-- `print_instructions`, :925-932: each instruction is printed before the next one is asked for. -/
def printInstrs (f : Fmt) (lasti : Int) (es : List ((Int × Int × Int) × Entry)) (g : Gen (Instr U)) : Text := printAll f lasti es g.2 g.1

/-! ### Widths -/

/-- `max(l, default=-1)`. -/
def maxD : List Int → Int
  | [] => -1
  | [a] => a
  | a :: l => max a (maxD l)
/-- `_get_lineno_width`, :879-889, for the values of the dict. -/
def linenoWidth (starts : Option (List (Option Int))) : Nat := match starts with
  | none => 0
  | some l =>
    let m := maxD (l.filterMap fun x => if x = some 0 then none else x)
    if m = -1 then 0 else let w := max 3 (dec m).length; if w < 4 ∧ none ∈ l then 4 else w
def Pos.parts (p : Pos) : List (Option Int) := [p.line, p.endLine, p.col, p.endCol]
def numW (x : Option Int) : Nat := match x with | none => 1 | some n => (dec n).length
/-- The loop, :899-902. -/
def posStep (s : Bool × Nat) (p : Pos) : Bool × Nat := (s.1 || p.parts.any Option.isSome, max ((p.parts.map numW).sum) s.2)
/-- `_get_positions_width`, :891-906. -/
def positionsWidth (l : List Pos) : Nat :=
  let s := l.foldl posStep (false, 0)
  if s.1 then 1 + max 4 (3 + s.2) else 0

/-! ### Statements -/

/-- The columns, each followed by a space, without the spaces at the end: the source, the label, the offset, the arrow, the name, the argument and its text. An empty line goes before the first instruction of a line, but not at the offset 0. -/
def LineIs (i : Fmt × Instr U × Bool) (r : List PStr) : Prop := ∃ src off arg : PStr,
  ((i.1.lineW = 0 → src = []) ∧ (0 < i.1.lineW → (i.1.positions = true → (∀ p, i.2.1.positions = some p → src = ljust i.1.lineW (posText p) ++ [32]) ∧ (i.2.1.positions = none → src = spaces (i.1.lineW + 1))) ∧
    (i.1.positions = false → (i.2.1.startsLine = true → (∀ n, i.2.1.line = some n → src = rjust i.1.lineW (dec n) ++ [32]) ∧ (i.2.1.line = none → src = rjust i.1.lineW (cs "  --") ++ [32])) ∧ (i.2.1.startsLine = false → src = spaces (i.1.lineW + 1))))) ∧
  ((i.1.offW = 0 → off = []) ∧ (0 < i.1.offW → off = rjust i.1.offW (dec i.2.1.offset) ++ cs "   ")) ∧
  ((i.2.1.arg = none → arg = []) ∧ ∀ a, i.2.1.arg = some a → (i.2.1.argrepr = [] → arg = rjust (25 - max 20 i.2.1.opname.length) (dec a)) ∧ (i.2.1.argrepr ≠ [] → arg = rjust (25 - max 20 i.2.1.opname.length) (dec a) ++ cs " (" ++ i.2.1.argrepr ++ cs ")")) ∧
  r = (if 0 < i.1.lineW ∧ i.2.1.startsLine = true ∧ 0 < i.2.1.offset then [[]] else []) ++ [rstrip (src ++ (match i.2.1.label with | some l => rjust i.1.labW (cs "L" ++ dec l ++ cs ":") | none => spaces i.1.labW) ++ [32] ++ off ++ (if i.2.2 then cs "--> " else cs "    ") ++ ljust 20 i.2.1.opname ++ [32] ++ arg)]
/-- The code units of the caches: each entry has its name and number on the first, and nothing on the others. -/
def cacheUnits (l : List (PStr × Nat × List Nat)) : List PStr := l.flatMap fun e => (List.range e.2.1).map fun k => if k = 0 then e.1 ++ cs ": " ++ dec (leNat e.2.2) else []
/-- The line of the instruction; with `show_caches` also one for each code unit of its caches, at the offsets that follow. -/
def InstrLinesIs (i : Fmt × Instr U × Bool) (r : List PStr) : Prop := ∃ m, LineIs i m ∧ (i.1.caches = false ∨ i.2.1.cache = none → r = m) ∧
  (i.1.caches = true → ∀ c, i.2.1.cache = some c → ∃ ls : List (List PStr), ls.length = (cacheUnits c).length ∧ r = m ++ ls.flatten ∧
    ∀ (k : Nat) s, (cacheUnits c)[k]? = some s → ∃ l, ls[k]? = some l ∧ LineIs (i.1, cacheInstr i.2.1 (i.2.1.offset + 2 * (k + 1)) s, false) l)
theorem rstrip_sp (s : PStr) : rstrip (s ++ [32]) = rstrip s := by simp [rstrip]
theorem join_sp : ∀ (l : List PStr), l ≠ [] → join (cs " ") l ++ [32] = l.flatMap (· ++ [32])
  | [], h => absurd rfl h
  | [a], _ => by simp [join]
  | a :: b :: l, _ => by
    have := join_sp (b :: l) (by simp)
    rw [List.flatMap_cons, ← this]; simp [join, show cs " " = [32] from rfl]
theorem spaces_succ (n : Nat) : spaces (n + 1) = spaces n ++ [32] := by unfold spaces; rw [List.replicate_succ']
theorem lineE : OnlyP (LineIs (U := U)) fun i => printLine i.1 i.2.1 i.2.2 := by
  rintro ⟨f, i, cur⟩ r
  let src : PStr := (lineCol f i).flatMap (· ++ [32])
  let off : PStr := if f.offW = 0 then [] else rjust f.offW (dec i.offset) ++ cs "   "
  let arg : PStr := match i.arg with | none => [] | some a => rjust (25 - max 20 i.opname.length) (dec a) ++ if i.argrepr = [] then [] else cs " (" ++ i.argrepr ++ cs ")"
  have e : printLine f i cur = (if 0 < f.lineW ∧ i.startsLine = true ∧ 0 < i.offset then [[]] else []) ++ [rstrip (src ++ (match i.label with | some l => rjust f.labW (cs "L" ++ dec l ++ cs ":") | none => spaces f.labW) ++ [32] ++ off ++ (if cur then cs "--> " else cs "    ") ++ ljust 20 i.opname ++ [32] ++ arg)] := by
    unfold printLine; dsimp only
    congr 2
    have h5 : 5 - (i.opname.length - 20) = 25 - max 20 i.opname.length := by omega
    rw [h5, ← rstrip_sp, join_sp _ (by simp)]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    have ho : (if f.offW > 0 then [rjust f.offW (dec i.offset) ++ cs "  "] else []).flatMap (· ++ [32]) = off := by
      by_cases h : f.offW = 0
      · simp [off, h]
      · simp [off, h, show f.offW > 0 by omega, show cs "   " = cs "  " ++ [32] from rfl]
    have hc : (if cur then cs "-->" else cs "   ") ++ [32] = if cur then cs "--> " else cs "    " := by cases cur <;> rfl
    rw [ho, ← hc]
    cases ha : i.arg with
    | none => simp [arg, ha, src]
    | some a =>
      by_cases hr : i.argrepr = []
      · simp only [arg, ha, hr, ne_eq, not_true, ite_false, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simp only [← List.append_assoc]; rw [rstrip_sp]
      · simp only [arg, ha, hr, ne_eq, not_false_eq_true, ite_false, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [show cs " (" = [32] ++ cs "(" from rfl]
        simp only [← List.append_assoc]; rw [rstrip_sp]
  have hs : ∀ s : PStr, ((f.lineW = 0 → s = []) ∧ (0 < f.lineW → (f.positions = true → (∀ p, i.positions = some p → s = ljust f.lineW (posText p) ++ [32]) ∧ (i.positions = none → s = spaces (f.lineW + 1))) ∧
    (f.positions = false → (i.startsLine = true → (∀ n, i.line = some n → s = rjust f.lineW (dec n) ++ [32]) ∧ (i.line = none → s = rjust f.lineW (cs "  --") ++ [32])) ∧ (i.startsLine = false → s = spaces (f.lineW + 1))))) ↔ s = src := by
    intro s
    by_cases h : f.lineW = 0
    · simp [src, lineCol, h]
    · have h' : 0 < f.lineW := by omega
      cases hp : f.positions <;> cases hq : i.positions <;> cases hl : i.startsLine <;> cases hn : i.line <;> simp [src, lineCol, h, h', hp, hq, hl, hn, spaces_succ, noLine]
  have ho : ∀ s : PStr, ((f.offW = 0 → s = []) ∧ (0 < f.offW → s = rjust f.offW (dec i.offset) ++ cs "   ")) ↔ s = off := by
    intro s; by_cases h : f.offW = 0
    · simp [off, h]
    · simp [off, h, show 0 < f.offW by omega]
  have ha : ∀ s : PStr, ((i.arg = none → s = []) ∧ ∀ a, i.arg = some a → (i.argrepr = [] → s = rjust (25 - max 20 i.opname.length) (dec a)) ∧ (i.argrepr ≠ [] → s = rjust (25 - max 20 i.opname.length) (dec a) ++ cs " (" ++ i.argrepr ++ cs ")")) ↔ s = arg := by
    intro s
    cases ha : i.arg with
    | none => simp [arg, ha]
    | some a => by_cases hr : i.argrepr = [] <;> simp [arg, ha, hr]
  unfold LineIs; dsimp only
  simp only [hs, ho, ha]
  rw [e]
  constructor
  · rintro ⟨_, _, _, rfl, rfl, rfl, h⟩; exact h
  · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩
theorem sizeGo_eq (f : Fmt) (i : Instr U) (name : PStr) (d : List Nat) : ∀ (n k : Nat) (o : Int), sizeGo f i name d k o n = ((List.range n).map fun j => printLine f (cacheInstr i (o + 2 * ((j : Nat) + 1)) (if k + j = 0 then name ++ cs ": " ++ dec (leNat d) else [])) false).flatten
  | 0, k, o => rfl
  | n + 1, k, o => by
    unfold sizeGo; rw [sizeGo_eq f i name d n, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    congr 2
    · refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp]; congr 2
      · push_cast; omega
      · simp
def unitLines (f : Fmt) (i : Instr U) (o : Int) (l : List PStr) : List (List PStr) := l.mapIdx fun k s => printLine f (cacheInstr i (o + 2 * ((k : Nat) + 1)) s) false
theorem cachesGo_eq (f : Fmt) (i : Instr U) : ∀ (l : List (PStr × Nat × List Nat)) (o : Int), cachesGo f i o l = (unitLines f i o (cacheUnits l)).flatten
  | [], o => rfl
  | (n, s, d) :: l, o => by
    unfold cachesGo cacheUnits; rw [List.flatMap_cons, cachesGo_eq f i l, sizeGo_eq]
    unfold unitLines; rw [List.mapIdx_append, List.flatten_append]
    congr 2
    · rw [List.mapIdx_eq_mapIdx_iff.2 (fun _ _ => rfl)]
      apply List.ext_getElem
      · simp
      · intro k h1 h2; simp
    · congr 1; funext k t; congr 2; simp; omega
theorem instrLinesE : OnlyP (InstrLinesIs (U := U)) fun i => printInstr i.1 i.2.1 i.2.2 := by
  rintro ⟨f, i, cur⟩ r
  unfold InstrLinesIs printInstr; dsimp only
  simp only [lineE _ _, exists_eq_left]
  cases hc : f.caches with
  | false => simp
  | true =>
    cases hi : i.cache with
    | none => simp [cachesGo]
    | some c =>
      simp only [reduceCtorEq, or_self, false_implies, true_and, true_implies, Option.some.injEq, forall_eq', ite_true, Option.getD_some, cachesGo_eq]
      constructor
      · rintro ⟨ls, h1, rfl, h2⟩
        congr 2
        apply List.ext_getElem?
        intro k
        cases hk : (cacheUnits c)[k]? with
        | none => rw [List.getElem?_eq_none (by rw [h1]; exact List.getElem?_eq_none_iff.1 hk)]; simp [unitLines, hk]
        | some s => obtain ⟨l, h3, h4⟩ := h2 k s hk; rw [h3, h4]; simp [unitLines, hk]
      · intro h; exact ⟨unitLines f i i.offset (cacheUnits c), by simp [unitLines], h, fun k s hk => ⟨_, by simp [unitLines, hk], rfl⟩⟩
end PyLean.CoreLibs.DisMod
