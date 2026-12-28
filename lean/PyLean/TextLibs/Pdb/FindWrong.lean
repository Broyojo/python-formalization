import PyLean.TextLibs.Pdb.Find

/-! Wrong functions for the laws of Pdb/Find.lean, the refutation, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err)

/-- The law leaves one answer. -/
theorem scanned_only {comp : T → Comp} {name file : T} {l : List T} {last : Option E} {r r' : Ans} (h : Scanned comp name file l last r) (h' : Scanned comp name file l last r') : r = r' := by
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
def val (r : Ans) : Option (Option (T × T × Int)) := match r with | .ok v => some v | .error _ => none
abbrev Find := Io → T → T → Ans
def af : T := cs "a.py"
/-- compile knows the texts of `comp`, for this file and mode; for others it gives another code. -/
def ioOf (comp : T → Comp) (src : Src) (cache : List T) : Io := ⟨fun f => if f = af then src else .os, fun f => if f = af then cache else [], fun t f m => if f = af ∧ m = cs "exec" then comp t else .base ⟨"ValueError", []⟩⟩
theorem open_af (comp : T → Comp) (src : Src) (cache : List T) : (ioOf comp src cache).openf af = src := by show (if af = af then src else .os) = src; exact if_pos rfl
theorem find_wrong (p : Find) (comp : T → Comp) (l : List T) (e : Option E) (h : val (p (ioOf comp (.lines l e) []) (cs "f") af) ≠ val (findFunction (ioOf comp (.lines l e) []) (cs "f") af)) : ¬FindLaw p := fun L => h (by
  rw [scanned_only ((L (ioOf comp (.lines l e) []) (cs "f") af).2.1 l e (open_af ..)) ((findLaw_proven (ioOf comp (.lines l e) []) (cs "f") af).2.1 l e (open_af ..))])
theorem find_os (p : Find) (comp : T → Comp) (cache : List T) (hc : cache ≠ []) (h : val (p (ioOf comp .os cache) (cs "f") af) ≠ val (findFunction (ioOf comp .os cache) (cs "f") af)) : ¬FindLaw p := fun L => h (by
  have k : (ioOf comp .os cache).cache af ≠ [] := by show (if af = af then cache else []) ≠ []; rw [if_pos rfl]; exact hc
  obtain ⟨l, a1, a2⟩ := ((L (ioOf comp .os cache) (cs "f") af).2.2 (open_af ..)).2 k
  obtain ⟨l', b1, b2⟩ := ((findLaw_proven (ioOf comp .os cache) (cs "f") af).2.2 (open_af ..)).2 k
  have : l = l' := (lines_only l _ a1).trans (lines_only l' _ b1).symm
  subst this; rw [scanned_only a2 b2])
/-- compile seen through g -/
def through (g : Comp → Comp) (io : Io) : Io := { io with compile := fun t f m => g (io.compile t f m) }
/-- The line of the def -/
theorem find_wrong1 : ¬FindLaw (fun io => findFunction (through (fun | .code l => .code (l.map fun x => { x with instrs := [] }) | x => x) io)) := find_wrong _ compF [l2, l1, l2] none (by decide +kernel)
/-- The last code object with the name -/
theorem find_wrong2 : ¬FindLaw (fun io => findFunction (through (fun | .code l => .code l.reverse | x => x) io)) := find_wrong _ compF [l1, l2] none (by decide +kernel)
/-- A second def does not start anew -/
theorem find_wrong3 : ¬FindLaw (fun io n f => match io.openf f with | .lines (a :: l) e => if isDef n a = true then scan (fun t => io.compile t f (cs "exec")) n f e 1 1 [] (a :: l.map fun x => if isDef n x = true then 32 :: x else x) else findFunction io n f | _ => findFunction io n f) := find_wrong _ compF [l1, l1, l2] none (by decide +kernel)
/-- The first text that does not compile ends it -/
theorem find_wrong4 : ¬FindLaw (fun io => findFunction (through (fun | .exc => .base ⟨"SyntaxError", []⟩ | x => x) io)) := find_wrong _ compF [l1, l2] none (by decide +kernel)
/-- An exception of the reading is None -/
theorem find_wrong5 : ¬FindLaw (fun io => findFunction { io with openf := fun f => match io.openf f with | .lines l _ => .lines l none | x => x }) := find_wrong _ compF [l1] (some ⟨"UnicodeDecodeError", []⟩) (by decide +kernel)
/-- linecache is not asked -/
theorem find_wrong6 : ¬FindLaw (fun io n f => match io.openf f with | .os => .ok none | _ => findFunction io n f) := find_os _ compF [l1, l2] (by decide) (by decide +kernel)
/-- No code object with the name is None, as a repair would have it -/
theorem find_wrong7 : ¬FindLaw (fun io n f => match findFunction io n f with | .error e => if e.cls = "StopIteration" then .ok none else .error e | r => r) := find_wrong _ (fun _ => .code []) [l1] none (by decide +kernel)
/-- The entries of linecache are taken for the lines -/
theorem find_wrong8 : ¬FindLaw (fun io n f => match io.openf f with | .os => findFunction { io with openf := fun _ => .lines (io.cache f) none } n f | _ => findFunction io n f) :=
  find_os _ (fun t => if t = cs "def f(): return 1" then .code fc else .exc) [cs "def f(): return 1", cs "x = ("] (by decide) (by decide +kernel)
/-- The entries are joined by line ends -/
theorem find_wrong9 : ¬FindLaw (fun io => findFunction { io with cache := fun f => (io.cache f).map (· ++ [10]) }) := find_os _ compF [l1, l2] (by decide) (by decide +kernel)
/-- compile without the name of the file, or in another mode -/
theorem find_wrong10 : ¬FindLaw (fun io => findFunction { io with compile := fun t _ m => io.compile t (cs "<string>") m }) := find_wrong _ compF [l1, l2] none (by decide +kernel)
theorem find_wrong11 : ¬FindLaw (fun io => findFunction { io with compile := fun t f _ => io.compile t f (cs "single") }) := find_wrong _ compF [l1, l2] none (by decide +kernel)
/-- The file and the name change places in the answer -/
theorem find_wrong12 : ¬FindLaw (fun io n f => (findFunction io n f).map (·.map fun (a, b, c) => (b, a, c))) := find_wrong _ compF [l1, l2] none (by decide +kernel)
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
def GenericHere : Prop := isDef (cs "g") g1 = true ∧ ∃ r, findFunction ⟨fun _ => .lines [g1, g2] none, fun _ => [], fun t _ _ => compG t⟩ (cs "g") af = .ok r
theorem genericHere_refuted : ¬GenericHere := fun ⟨_, r, h⟩ =>
  absurd (show okA (findFunction ⟨fun _ => .lines [g1, g2] none, fun _ => [], fun t _ _ => compG t⟩ (cs "g") af) = true by rw [h]; rfl) (by decide +kernel)

def LinesHere : Prop := FirstLaw ffel ∧ LastiLaw lasti
theorem linesHere : LinesHere := ⟨firstLaw_proven, lastiLaw_proven⟩
def FindHere : Prop := FindLaw findFunction ∧ ∀ name line, isDef name line = true ↔ IsDef name line
theorem findHere : FindHere := ⟨findLaw_proven, isDef_iff⟩
def BackendHere : Prop := BackendLaw setBackend getBackend rstrRepr
theorem backendHere : BackendHere := backendLaw_proven
end PyLean.TextLibs.Pdb
