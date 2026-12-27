import PyLean.CoreLibs.AnnotLib.Obj

/-! Lib/annotationlib.py, first part: templates as trees, `_Stringifier` and `_StringifierDict`. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-! ### Templates, :623-684 -/

/-- The characters that `str.strip()` removes. -/
def isSpace (c : Nat) : Bool := (9 ≤ c && c ≤ 13) || (28 ≤ c && c ≤ 32) || c = 0x85 || c = 0xa0 || c = 0x1680 || (0x2000 ≤ c && c ≤ 0x200a) || c = 0x2028 || c = 0x2029 || c = 0x202f || c = 0x205f || c = 0x3000
/-- `part.conversion`: None or a character. -/
def convV : Option Nat → V
  | none => .k .none
  | some c => .k (.str [c])
/-- `_template_to_ast_constructor`, :623-641. -/
def tmplCtor (l : List V) : A :=
  aCall (aName (cs "Template")) (l.map fun part => match part with
    | .itp v e c sp => aCall (aName (cs "Interpolation")) [aConst v, aStr e, aConst (convV c), aStr sp] []
    | part => aConst part) []
/-- `ord(part.conversion) if part.conversion else -1`. -/
def convI : Option Nat → Int
  | none => -1
  | some c => c
/-- The loop of `_template_to_ast_literal`, :648-662; `parsed` is what is left of it from `interp_count` on. -/
def litLoop : List V → List A → R (List A)
  | [], _ => .ok []
  | .itp _ e c sp :: l, parsed => match parsed with
    | [] => .error ("IndexError", cs "tuple index out of range")
    | t :: ts => do
      let m ← litLoop l ts
      pure (.node "Interpolation" [t, .lit (.k (.str e)), .int (convI c), if sp ≠ [] then aStr sp else .nul] :: m)
  | part :: l, parsed => do let m ← litLoop l parsed; pure (aConst part :: m)
def tmplLit (l : List V) (parsed : List A) : R A := do let v ← litLoop l parsed; pure (.node "TemplateStr" [.seq v])
/-- `template.interpolations`, their expressions. -/
def exprs (l : List V) : List PStr := l.filterMap fun p => match p with | .itp _ e _ _ => some e | _ => none
/-- The classes that `except SyntaxError` catches. -/
def isSyntax (e : Er) : Bool := e.1 = "SyntaxError" || e.1 = "IndentationError" || e.1 = "TabError"
/-- `_template_to_ast`, :666-684. -/
def tmplAst (l : List V) : R A :=
  if (exprs l).any (fun e => e.all isSpace) then .ok (tmplCtor l)
  else match (exprs l).mapM E.parse with
    | .ok parsed => tmplLit l parsed
    | .error e => if isSyntax e then .ok (tmplCtor l) else .error e

/-! ### `_Stringifier` -/

/-- `dict.update`. -/
def upd (h l : Names) : Names := l.foldl (fun h p => dset h p.1 p.2) h
def updO (h : Names) : Option Names → Names
  | none => h
  | some l => upd h l
/-- `__get_ast`, :460-464. -/
def treeOf (f : Fr) : A := match f.node with
  | .name s => aName s
  | .ast a => a
  | .none => .nul
/-- The name of `create_unique_name`, :719-722. -/
def uniq (n : Nat) : PStr := cs "__annotationlib_name_" ++ cs (toString n) ++ cs "__"
/-- :436-438; the state is `next_id`. -/
def fresh (v : V) : M Nat (A × Option Names) := fun n => (.ok (aName (uniq n), some [(uniq n, v)]), n + 1)
def trees (l : List (A × Option Names)) : List A := l.map (·.1)
def namesOf (l : List (A × Option Names)) : Names := l.foldl (fun h p => updO h p.2) []
/-- The keys and values of a dict one after the other. -/
def flat (l : List ((A × Option Names) × (A × Option Names))) : List (A × Option Names) := l.flatMap fun p => [p.1, p.2]
mutual
/-- `__convert_to_ast`, :397-438. `fmt` is `self.__stringifier_dict__.format`. The updates of `extra_names` have no effect outside, and are written after the loop. -/
def conv (s : St) (fmt : Nat) : V → M Nat (A × Option Names)
  | .st j => if (s.fr j).isRef then if fmt = 4 then pure (aConst (.st j), none) else fresh (.st j) else pure (treeOf (s.fr j), (s.fr j).extra)
  | .tmpl l => do let a ← lift (tmplAst E l); pure (a, none)
  | .k c => if fmt = 4 ∨ c.simple = true then pure (aConst (.k c), none) else fresh (.k c)
  | .dict l => if fmt = 4 then pure (aConst (.dict l), none) else do
    let r ← convD s fmt l; pure (aDict (r.map (·.1.1)) (r.map (·.2.1)), some (namesOf (flat r)))
  | .list l => if fmt = 4 then pure (aConst (.list l), none) else do let r ← convL s fmt l; pure (aList (trees r), some (namesOf r))
  | .tup l => if fmt = 4 then pure (aConst (.tup l), none) else do let r ← convL s fmt l; pure (aTup (trees r), some (namesOf r))
  | .set l => if fmt = 4 then pure (aConst (.set l), none) else do let r ← convL s fmt l; pure (aSet (trees r), some (namesOf r))
  | v => if fmt = 4 then pure (aConst v, none) else fresh v
def convL (s : St) (fmt : Nat) : List V → M Nat (List (A × Option Names))
  | [] => pure []
  | a :: l => do let x ← conv s fmt a; let r ← convL s fmt l; pure (x :: r)
def convD (s : St) (fmt : Nat) : List (V × V) → M Nat (List ((A × Option Names) × (A × Option Names)))
  | [] => pure []
  | (k, v) :: l => do let x ← conv s fmt k; let y ← conv s fmt v; let r ← convD s fmt l; pure ((x, y) :: r)
end
/-- `f` for each item. -/
def seqM {σ α β : Type} (f : α → M σ β) : List α → M σ (List β)
  | [] => pure []
  | a :: l => do let x ← f a; let r ← seqM f l; pure (x :: r)
/-- `conv` of the slice, :444-450: None stays None. -/
def convS (s : St) (fmt : Nat) (v : V) : M Nat (A × Option Names) := if v = .k .none then pure (.nul, none) else conv E s fmt v
/-- `__convert_to_ast_getitem`, :440-458. -/
def convG (s : St) (fmt : Nat) : V → M Nat (A × Option Names)
  | .slice a b c => do
    let x ← convS E s fmt a; let y ← convS E s fmt b; let z ← convS E s fmt c
    pure (aSlice x.1 y.1 z.1, some (namesOf [x, y, z]))
  | v => conv E s fmt v
/-- A conversion for the object `i`: with the format and the `next_id` of its `_StringifierDict`. -/
def within {α : Type} (i : Nat) (f : St → Nat → M Nat α) : M St α := fun s =>
  let d := s.sd (s.dictOf i); let r := f s d.format d.nextId
  (r.1, s.setSd (s.dictOf i) { d with nextId := r.2 })
/-- `__make_new`, :466-481. -/
def makeNew (i : Nat) (node : A) (extra : Option Names) : M St V := fun s =>
  let f := s.fr i; let x := updO (updO [] f.extra) extra; let d := s.sd (s.dictOf i)
  (.ok (.st s.frs.length), (s.add { isRef := false, node := .ast node, globals := f.globals, owner := f.owner, isClass := f.isClass, sd := f.sd, extra := if x = [] then none else some x }).setSd (s.dictOf i) { d with made := d.made ++ [s.frs.length] })
/-- The tree of the object `i`. -/
def treeM (i : Nat) : M St A := fun s => (.ok (treeOf (s.fr i)), s)
/-- The index as a tree, :493-503. -/
def getIdx (i : Nat) : V → M St (A × Option Names)
  | .tup l => do let r ← within i fun s fmt => seqM (convG E s fmt) l; pure (aTup (trees r), some (namesOf r))
  | v => within i fun s fmt => convG E s fmt v
/-- `__getitem__`, :488-505. -/
def getItem (i : Nat) (other : V) : M St V := fun s =>
  if (s.fr i).node = .name (cs "__classdict__") then (.error ("KeyError", []), s) else (do
    let r ← getIdx E i other
    let t ← treeM i
    makeNew i (aSub t r.1) r.2 : M St V) s
/-- `__getattr__`, :507-508. -/
def getAttr (i : Nat) (a : PStr) : M St V := do let t ← treeM i; makeNew i (aAttr t a) none
/-- `__call__`, :510-524. -/
def call (i : Nat) (args : List V) (kwargs : List (PStr × V)) : M St V := do
  let r ← within i fun s fmt => do
    let r ← seqM (conv E s fmt) args; let q ← seqM (fun (p : PStr × V) => conv E s fmt p.2) kwargs; pure (r, q)
  let t ← treeM i
  makeNew i (aCall t (trees r.1) ((kwargs.zip r.2).map fun p => aKw p.1.1 p.2.1)) (some (namesOf (r.1 ++ r.2)))
/-- `__iter__`, :526-527: the one item that the generator gives. -/
def iter (i : Nat) : M St (List V) := do let t ← treeM i; let x ← makeNew i (aStar t) none; pure [x]
/-- `__repr__`, :529-532. -/
def reprS (i : Nat) (s : St) : R PStr := match (s.fr i).node with
  | .name n => .ok n
  | .ast a => E.unparse s a
  | .none => E.unparse s .nul
/-- `__format__`, :534-535. -/
def format (_i : Nat) (_spec : PStr) : M St PStr := lift (tErr (cs "Cannot stringify annotation containing string formatting"))
/-- `_make_binop(op)`, :537-544, and what it returns. -/
def binop (op : String) (i : Nat) (other : V) : M St V := do let r ← within i fun s fmt => conv E s fmt other; let t ← treeM i; makeNew i (aBin t op r.1) r.2
/-- `_make_rbinop(op)`, :562-569. -/
def rbinop (op : String) (i : Nat) (other : V) : M St V := do let r ← within i fun s fmt => conv E s fmt other; let t ← treeM i; makeNew i (aBin r.1 op t) r.2
/-- `_make_compare(op)`, :587-599. -/
def compare (op : String) (i : Nat) (other : V) : M St V := do let r ← within i fun s fmt => conv E s fmt other; let t ← treeM i; makeNew i (aCmp t op r.1) r.2
/-- `_make_unary_op(op)`, :610-614. -/
def unop (op : String) (i : Nat) : M St V := do let t ← treeM i; makeNew i (aUn op t) none
/-- `__hash__`, :485-486: `id(self)`; the identity of an object is its number. -/
def hashS (i : Nat) (s : St) : R Nat × St := (.ok i, s)
/-- The arguments of `_Stringifier(node, ...)`; `node` is None here if it is neither a tree nor a str. -/
structure New where
  node : Nd
  globals : Option Nat
  owner : Option Nat
  isClass : V
  cell : Cell
  sd : Option Nat
  extra : Option Names
  deriving DecidableEq
/-- `_Stringifier.__init__`, :370-395. -/
def initS (n : New) : R Fr :=
  if n.node = .none then .error ("AssertionError", []) else
  .ok { isRef := false, arg := none, isArg := .k (.bool false), isClass := n.isClass, module := .k .none, code := none, node := n.node, globals := n.globals, extra := n.extra, cell := n.cell, owner := n.owner, sd := n.sd, cache := none }

/-! ### `_StringifierDict`, :687-722 -/

def initD (ns : Names) (globals owner : Option Nat) (isClass : V) (format : Nat) : SD := ⟨ns, ns, globals, owner, isClass, [], 1, format⟩
/-- `__missing__` of the dict `d`, :698-707. The key is a str. -/
def missing (d : Nat) (key : PStr) : M St V := fun s =>
  let q := s.sd d
  (.ok (.st s.frs.length), (s.add { isRef := false, node := .name key, globals := q.globals, owner := q.owner, isClass := q.isClass, sd := some d }).setSd d { q with made := q.made ++ [s.frs.length] })
/-- `d[key]`: the item, or `__missing__`. -/
def lookup (d : Nat) (key : PStr) : M St V := fun s => match (s.sd d).items.lookup key with
  | some v => (.ok v, s)
  | none => missing d key s
/-- The body of the loop of `transmogrify`, :711-717. -/
def toRef (cells : Cell) (f : Fr) : Fr :=
  let f := { f with isRef := true, sd := none }
  let f := match f.node with | .name s => { f with arg := some s, node := .none } | _ => f
  if cells ≠ .none ∧ f.cell = .none then { f with cell := cells } else f
/-- `transmogrify`, :709-717. -/
def transmogrify (d : Nat) (cells : Cell) (s : St) : St := (s.sd d).made.foldl (fun s i => s.setFr i (toRef cells (s.fr i))) s
/-- `create_unique_name`, :719-722. -/
def createName (d : Nat) : M St PStr := fun s => let q := s.sd d; (.ok (uniq q.nextId), s.setSd d { q with nextId := q.nextId + 1 })
end PyLean.CoreLibs.AnnotLib
