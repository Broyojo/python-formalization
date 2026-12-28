import PyLean.TextLibs.Pdb.Find

/-! Wrong functions for the laws of Pdb/Find.lean, the refutation, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err)

/-- The law leaves one answer. -/
theorem scanned_only {comp : T → Comp} {name : T} {l : List T} {last : Option E} {r r' : Ans} (h : Scanned comp name l last r) (h' : Scanned comp name l last r') : r = r' := by
  by_cases all : ∀ i j t, Tried name l i j t → comp t = .exc
  · cases last with
    | none => rw [(h.2 all).2 rfl, (h'.2 all).2 rfl]
    | some e => rw [(h.2 all).1 e rfl, (h'.2 all).1 e rfl]
  · have ex : ∃ j i t, Tried name l i j t ∧ comp t ≠ .exc := by
      apply Classical.byContradiction; intro n
      exact all fun i j t h1 => Classical.byContradiction fun h2 => n ⟨j, i, t, h1, h2⟩
    have least : ∀ n j, j < n → (∃ i t, Tried name l i j t ∧ comp t ≠ .exc) → ∃ j i t, Tried name l i j t ∧ comp t ≠ .exc ∧ ∀ i' j' t', Tried name l i' j' t' → j' < j → comp t' = .exc := by
      intro n
      induction n with
      | zero => intro j h; omega
      | succ n ih =>
        intro j hj ⟨i, t, h1, h2⟩
        by_cases c : ∃ j', j' < j ∧ ∃ i t, Tried name l i j' t ∧ comp t ≠ .exc
        · obtain ⟨j', c1, c2⟩ := c; exact ih j' (by omega) c2
        · exact ⟨j, i, t, h1, h2, fun i' j' t' h3 h4 => Classical.byContradiction fun h5 => c ⟨j', h4, i', t', h3, h5⟩⟩
    obtain ⟨j, hj⟩ := ex
    obtain ⟨j, i, t, h1, h2, h3⟩ := least (j + 1) j (Nat.lt_succ_self j) hj
    have a := h.1 i j t h1 h2 h3; have b := h'.1 i j t h1 h2 h3
    cases hc : comp t with
    | exc => exact absurd hc h2
    | base e => rw [a.1 e hc, b.1 e hc]
    | code c =>
      cases hf : c.find? fun c => c.name == name with
      | none =>
        have hf : ∀ y ∈ c, y.name ≠ name := fun y hy => by simpa using List.find?_eq_none.1 hf y hy
        rw [(a.2 c hc).2 hf, (b.2 c hc).2 hf]
      | some x =>
        obtain ⟨h4, as, bs, h5, h6⟩ := List.find?_eq_some_iff_append.1 hf
        have h4 : x.name = name := by simpa using h4
        have h6 : ∀ y ∈ as, y.name ≠ name := fun y hy => by simpa using h6 y hy
        rw [(a.2 c hc).1 as x bs h5 h4 h6, (b.2 c hc).1 as x bs h5 h4 h6]

def R : T := cs "RESUME"
theorem first_wrong (p : Code → Int) (l : List Instr) (h : p ⟨[], 1, l⟩ ≠ ffel ⟨[], 1, l⟩) (a : List Instr) (r x : Instr) (b : List Instr) (e : l = a ++ r :: x :: b) (hr : r.op = cs "RESUME") (ha : ∀ y ∈ a, y.op ≠ cs "RESUME") : ¬FirstLaw p := fun L => h (by
  have h1 := (L ⟨[], 1, l⟩).1 a r x b e hr ha; have h2 := (firstLaw_proven ⟨[], 1, l⟩).1 a r x b e hr ha
  cases hx : x.line with
  | none => rw [h1.2 hx, h2.2 hx]
  | some n => rw [h1.1 n hx, h2.1 n hx])
/-- Always co_firstlineno -/
theorem first_wrong1 : ¬FirstLaw (·.first) := first_wrong _ [⟨R, some 1⟩, ⟨[], some 2⟩] (by decide +kernel) [] _ _ [] rfl rfl (by simp)
/-- The line of the RESUME -/
theorem first_wrong2 : ¬FirstLaw (fun c => ((c.instrs.find? fun i => i.op == cs "RESUME").bind (·.line)).getD c.first) := first_wrong _ [⟨R, some 1⟩, ⟨[], some 2⟩] (by decide +kernel) [] _ _ [] rfl rfl (by simp)
/-- An instruction without a line is passed over -/
theorem first_wrong3 : ¬FirstLaw (fun c => (((c.instrs.dropWhile fun i => i.op != cs "RESUME").drop 1).findSome? (·.line)).getD c.first) := first_wrong _ [⟨R, some 1⟩, ⟨[], none⟩, ⟨[], some 3⟩] (by decide +kernel) [] _ _ _ rfl rfl (by simp)
/-- The first line of all -/
theorem first_wrong4 : ¬FirstLaw (fun c => (c.instrs.findSome? (·.line)).getD c.first) := first_wrong _ [⟨[], some 5⟩, ⟨R, some 1⟩, ⟨[], some 2⟩] (by decide +kernel) [_] _ _ [] rfl rfl (by decide +kernel)
/-- An offset at the start of a line is of the line before -/
theorem lasti_wrong1 : ¬LastiLaw (fun l i => lasti l (i - 1)) := fun L => by have := (L 4).1 [(0, some 1)] (4, some 2) [] (by decide) (by simp); revert this; decide
/-- The first entry -/
theorem lasti_wrong2 : ¬LastiLaw (fun l i => match l.find? fun p => decide (p.1 ≤ i) with | some p => p.2 | none => some 0) := fun L => by have := (L 4).1 [(0, some 1)] (4, some 2) [] (by decide) (by simp); revert this; decide
/-- None without an entry, as `_get_lineno` of bdb -/
theorem lasti_wrong3 : ¬LastiLaw (fun l i => (l.reverse.find? fun p => decide (p.1 ≤ i)).bind (·.2)) := fun L => by have := (L 4).2 [] (by simp); revert this; decide
/-- An entry without a line is passed over -/
theorem lasti_wrong4 : ¬LastiLaw (fun l i => match l.reverse.find? fun p => decide (p.1 ≤ i) && p.2.isSome with | some p => p.2 | none => some 0) := fun L => by have := (L 4).1 [(0, some 1)] (4, none) [] (by decide) (by simp); revert this; decide

/-- `def f():` and its body: the first line alone does not compile. The second code object is another f. -/
def fc : List Code := [⟨cs "f", 1, [⟨R, some 1⟩, ⟨[], some 2⟩]⟩, ⟨cs "f", 1, [⟨R, some 1⟩, ⟨[], some 9⟩]⟩]
def l1 : T := cs "def f():\n"
def l2 : T := cs " pass\n"
def compF (t : T) : Comp := if t = l1 ++ l2 ∨ t = l1 ++ l2 ++ l2 then .code fc else .exc
def val (r : Ans) : Option (Option Int) := match r with | .ok v => some v | .error _ => none
abbrev Find := (T → Comp) → Src → List T → T → Ans
theorem find_wrong (p : Find) (comp : T → Comp) (l : List T) (e : Option E) (h : val (p comp (.lines l e) [] (cs "f")) ≠ val (findFunction comp (.lines l e) [] (cs "f"))) : ¬FindLaw p := fun L => h (by
  rw [scanned_only ((L comp [] (cs "f")).2.1 l e) ((findLaw_proven comp [] (cs "f")).2.1 l e)])
/-- The line of the def -/
theorem find_wrong1 : ¬FindLaw (fun c s k n => findFunction (fun t => match c t with | .code l => .code (l.map fun x => { x with instrs := [] }) | x => x) s k n) := find_wrong _ compF [l2, l1, l2] none (by decide +kernel)
/-- The last code object with the name -/
theorem find_wrong2 : ¬FindLaw (fun c s k n => findFunction (fun t => match c t with | .code l => .code l.reverse | x => x) s k n) := find_wrong _ compF [l1, l2] none (by decide +kernel)
/-- A second def does not start anew -/
theorem find_wrong3 : ¬FindLaw (fun c s k n => match s with | .lines (a :: l) e => if isDef n a = true then scan (fun t => c t) n e 1 1 [] (a :: l.map fun x => if isDef n x = true then 32 :: x else x) else findFunction c s k n | _ => findFunction c s k n) := find_wrong _ compF [l1, l1, l2] none (by decide +kernel)
/-- The first text that does not compile ends it -/
theorem find_wrong4 : ¬FindLaw (fun c s k n => findFunction (fun t => match c t with | .exc => .base ⟨"SyntaxError", []⟩ | x => x) s k n) := find_wrong _ compF [l1, l2] none (by decide +kernel)
/-- An exception of the reading is None -/
theorem find_wrong5 : ¬FindLaw (fun c s k n => match s with | .lines l _ => findFunction c (.lines l none) k n | _ => findFunction c s k n) := find_wrong _ compF [l1] (some ⟨"UnicodeDecodeError", []⟩) (by decide +kernel)
/-- linecache is not asked -/
theorem find_wrong6 : ¬FindLaw (fun c s k n => match s with | .os => .ok none | _ => findFunction c s k n) := fun L => by
  have := congrArg val (scanned_only ((L compF [l1, l2] (cs "f")).2.2.2 (by decide)) ((findLaw_proven compF [l1, l2] (cs "f")).2.2.2 (by decide))); revert this; decide +kernel
/-- No code object with the name is None, as a repair would have it -/
theorem find_wrong7 : ¬FindLaw (fun c s k n => match findFunction c s k n with | .error e => if e.cls = "StopIteration" then .ok none else .error e | r => r) := find_wrong _ (fun _ => .code []) [l1] none (by decide +kernel)
theorem isDef_wrong1 : ¬∀ n l, (after (cs "def ") l).any (fun t => (after (n ++ cs "(") t).length = 1) = true ↔ IsDef n l := fun h => by
  have := (h (cs "f") (cs "async def  f [T] (")).2 ((isDef_iff _ _).1 (by decide +kernel)); revert this; decide +kernel
/-- No check -/
theorem backend_wrong1 : ¬BackendLaw (fun b _ => (.ok (), b)) getBackend rstrRepr := fun L => by have := congrArg Prod.snd ((L (cs "x") []).2.1 (by decide) (by decide)); revert this; decide
/-- The exception comes, but the backend is set -/
theorem backend_wrong2 : ¬BackendLaw (fun b cur => ((setBackend b cur).1, b)) getBackend rstrRepr := fun L => by have := congrArg Prod.snd ((L (cs "x") []).2.1 (by decide) (by decide)); revert this; decide
/-- get gives the first default -/
theorem backend_wrong3 : ¬BackendLaw setBackend (fun cur => (cs "settrace", cur)) rstrRepr := fun L => by have := (L [] []).2.2.1; revert this; decide

/-! ### A function with type parameters -/
def g1 : T := cs "def g[T](x):\n"
def g2 : T := cs "    return x\n"
/-- What compile gives in CPython for the texts of these two lines: a SyntaxError for the first alone; for both a module with one code object, '<generic parameters of g>'. That of g is among the constants of that one. -/
def compG (t : T) : Comp := if t = g1 ++ g2 then .code [⟨cs "<generic parameters of g>", 1, [⟨R, some 1⟩, ⟨cs "LOAD_CONST", some 1⟩]⟩] else .exc
def okA : Ans → Bool | .ok _ => true | .error _ => false
/-- find_function finds the def that its pattern matches, or gives None -/
def GenericHere : Prop := isDef (cs "g") g1 = true ∧ ∃ r, findFunction compG (.lines [g1, g2] none) [] (cs "g") = .ok r
theorem genericHere_refuted : ¬GenericHere := fun ⟨_, r, h⟩ =>
  absurd (show okA (findFunction compG (.lines [g1, g2] none) [] (cs "g")) = true by rw [h]; rfl) (by decide +kernel)

def LinesHere : Prop := FirstLaw ffel ∧ LastiLaw lasti
theorem linesHere : LinesHere := ⟨firstLaw_proven, lastiLaw_proven⟩
def FindHere : Prop := FindLaw findFunction ∧ ∀ name line, isDef name line = true ↔ IsDef name line
theorem findHere : FindHere := ⟨findLaw_proven, isDef_iff⟩
def BackendHere : Prop := BackendLaw setBackend getBackend rstrRepr
theorem backendHere : BackendHere := backendLaw_proven
end PyLean.TextLibs.Pdb
