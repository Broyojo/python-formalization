import PyLean.TextLibs.ReParserTok

/-!
Model of `SubPattern.dump` (`Lib/re/_parser.py:120-161`), the tree that `re.compile(p, re.DEBUG)`
prints, and of `SubPattern.__init__` and `__getitem__` (:113-118, :168-171).
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re

/-- `str(op)`: a `_NamedIntConstant` prints as its name (`Lib/re/_constants.py:65-66`). -/
def atStr : AtCode → Str
  | .beginning => lit "AT_BEGINNING" | .beginningString => lit "AT_BEGINNING_STRING"
  | .boundary => lit "AT_BOUNDARY" | .nonBoundary => lit "AT_NON_BOUNDARY"
  | .end_ => lit "AT_END" | .endString => lit "AT_END_STRING"

def catStr : Cat → Str
  | .digit => lit "CATEGORY_DIGIT" | .notDigit => lit "CATEGORY_NOT_DIGIT"
  | .space => lit "CATEGORY_SPACE" | .notSpace => lit "CATEGORY_NOT_SPACE"
  | .word => lit "CATEGORY_WORD" | .notWord => lit "CATEGORY_NOT_WORD"

/-- `str` of a repeat bound: `MAXREPEAT` is a named constant, and no other bound equals it. -/
def boundStr (n : Nat) : Str := if n = MAXREPEAT then lit "MAXREPEAT" else dec n

/-- `str(d)` for a lookaround direction. -/
def intStr (d : Int) : Str := lit (toString d)

def kindStr : RepeatKind → Str
  | .max => lit "MAX_REPEAT" | .min => lit "MIN_REPEAT" | .possessive => lit "POSSESSIVE_REPEAT"

/-- `level*"  "`. -/
def indent (level : Nat) : Str := (List.replicate level [32, 32]).flatten

/-- `for op, a in av: print((level+1)*"  " + str(op), a)`, `Lib/re/_parser.py:127-128`. -/
def dumpSet (level : Nat) : List SetItem → Str → Str
  | [], out => out
  | .literal c :: r, out => dumpSet level r (out ++ indent (level + 1) ++ lit "LITERAL " ++ dec c ++ [10])
  | .range lo hi :: r, out =>
    dumpSet level r (out ++ indent (level + 1) ++ lit "RANGE (" ++ dec lo ++ lit ", " ++ dec hi ++ lit ")" ++ [10])
  | .category c :: r, out => dumpSet level r (out ++ indent (level + 1) ++ lit "CATEGORY " ++ catStr c ++ [10])
  | .negate :: r, out => dumpSet level r (out ++ indent (level + 1) ++ lit "NEGATE None" ++ [10])

/-- The `else` branch of the element loop, `Lib/re/_parser.py:153-157`, on elements that are not
`SubPattern`s: the text and `nl`. -/
def dumpPrims : List Str → Bool → Str → Str × Bool
  | [], nl, out => (out, nl)
  | a :: r, nl, out => dumpPrims r false ((if !nl then out ++ [32] else out) ++ a)

mutual
  /-- `dump(level)`, `Lib/re/_parser.py:120-161`, with the text printed so far. An `av` that is a tuple
  goes through the branch of :145-159: its plain elements, then the `SubPattern` that ends it. -/
  def dumpOps (level : Nat) : List Node → Str → Str
    | [], out => out
    | n :: r, out => dumpOps level r (dumpOp level n out)

  def dumpOp (level : Nat) : Node → Str → Str
    | .literal c, out => out ++ indent level ++ lit "LITERAL" ++ ([] ++ [32] ++ dec c) ++ [10]      -- :160-161
    | .notLiteral c, out => out ++ indent level ++ lit "NOT_LITERAL" ++ ([] ++ [32] ++ dec c) ++ [10]
    | .any, out => out ++ indent level ++ lit "ANY" ++ ([] ++ [32] ++ lit "None") ++ [10]
    | .at_ a, out => out ++ indent level ++ lit "AT" ++ ([] ++ [32] ++ atStr a) ++ [10]
    | .groupref g, out => out ++ indent level ++ lit "GROUPREF" ++ ([] ++ [32] ++ dec g) ++ [10]
    | .in_ s, out => dumpSet level s (out ++ indent level ++ lit "IN" ++ [10])                      -- :124-128
    | .branch alts, out => dumpAlts level 0 alts (out ++ indent level ++ lit "BRANCH" ++ [10])      -- :129-134
    | .grouprefExists g yes no, out =>                                                              -- :135-141
      let out := out ++ indent level ++ lit "GROUPREF_EXISTS" ++ ([] ++ [32] ++ dec g) ++ [10]
      let out := dumpOps (level + 1) yes out
      match no with
      | none => out
      | some [] => out
      | some (n :: r) =>
        dumpOps (level + 1) r (dumpOp (level + 1) n (out ++ indent level ++ lit "ELSE" ++ [10]))
    | .atomic p, out =>                                                                             -- :142-144
      dumpOps (level + 1) p (out ++ indent level ++ lit "ATOMIC_GROUP" ++ [10])
    | .subpattern g add del p, out =>                                                               -- :145-159
      let gs := match g with
        | some g => dec g
        | none => lit "None"
      let (out, nl) := dumpPrims [gs, dec add, dec del] false (out ++ indent level ++ lit "SUBPATTERN")
      dumpOps (level + 1) p (if !nl then out ++ [10] else out)
    | .repeat_ k lo hi p, out =>
      let (out, nl) := dumpPrims [boundStr lo, boundStr hi] false (out ++ indent level ++ kindStr k)
      dumpOps (level + 1) p (if !nl then out ++ [10] else out)
    | .assert_ d p, out =>
      let (out, nl) := dumpPrims [intStr d] false (out ++ indent level ++ lit "ASSERT")
      dumpOps (level + 1) p (if !nl then out ++ [10] else out)
    | .assertNot d p, out =>
      let (out, nl) := dumpPrims [intStr d] false (out ++ indent level ++ lit "ASSERT_NOT")
      dumpOps (level + 1) p (if !nl then out ++ [10] else out)
    | .failure, out =>                                                                              -- `av` is `()`
      let (out, nl) := dumpPrims [] false (out ++ indent level ++ lit "FAILURE")
      if !nl then out ++ [10] else out

  /-- `for i, a in enumerate(av[1])`, :131-134. -/
  def dumpAlts (level i : Nat) : List (List Node) → Str → Str
    | [], out => out
    | a :: r, out =>
      dumpAlts level (i + 1) r
        (dumpOps (level + 1) a (if i ≠ 0 then out ++ indent level ++ lit "OR" ++ [10] else out))
end

/-! ### `SubPattern` objects -/

/-- The lists of the running program, by identity; the index is the list. -/
abbrev Heap (α : Type) := List (List α)

/-- A `SubPattern`: the `State` it holds (by identity), its `data` list (by identity) and `width`. -/
structure SPObj where
  state : Nat
  data : Nat
  width : Option (Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `SubPattern.__init__(state, data=None)`, `Lib/re/_parser.py:113-118`. -/
def spInit {α : Type} (state : Nat) (data : Option Nat) : M (Heap α) SPObj := do
  let data ← (match data with
    | none => fun h => (.ok h.length, h ++ [[]])                                 -- `data = []`: a new list
    | some d => pure d)
  pure { state, data, width := none }

/-- `list.__getitem__` of an int: one wrap of a negative index, then the bounds. -/
def listItem {α : Type} (l : List α) (i : Int) : Except Exc α :=
  let i := if i < 0 then i + l.length else i
  match (if i < 0 then none else l[i.toNat]?) with
  | some x => .ok x
  | none => .error (.index (lit "list index out of range"))

/-- A bound of a slice with step 1: `PySlice_AdjustIndices`, `Objects/sliceobject.c:264-304` (the cut :273-291). -/
def clip (len : Nat) (dflt : Nat) : Option Int → Nat
  | none => dflt
  | some i => if i < 0 then (i + len).toNat else Nat.min i.toNat len

/-- `l[a:b]`. -/
def listSlice {α : Type} (l : List α) (a b : Option Int) : List α :=
  (l.take (clip l.length l.length b)).drop (clip l.length 0 a)

/-- An index: `i`, or the slice `a:b` (step 1, the only one the parser uses). -/
inductive Idx where
  | int (i : Int)
  | slice (a b : Option Int)

/-- `SubPattern.__getitem__`, `Lib/re/_parser.py:168-171`: a new `SubPattern` on a new list for a
slice, the item for an int. -/
def spGetitem {α : Type} (p : SPObj) (index : Idx) : M (Heap α) (SPObj ⊕ α) := do
  let l := (← M.get).getD p.data []
  match index with
  | .slice a b => do
    let d ← (fun h => (.ok h.length, h ++ [listSlice l a b]))
    pure (.inl (← spInit p.state (some d)))
  | .int i => do
    let x ← M.lift (listItem l i)
    pure (.inr x)

end PyLean.TextLibs.Re.Psr
