import PyLean.PyGrammar.Unparse.Vis.Stmt
import PyLean.PyGrammar.Unparse.Vis.Str

/-! The visitors of expressions, patterns, arguments, type parameters, modules, classes and functions, Lib/_ast_unparse.py: `vX` is
the body of `visit_X`, `SX` its outcome, step by step. -/

namespace PyLean.PyGrammar.Unparse.Vis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)

/-! ### `_Precedence` -/

/-- `_Precedence(i)`: the member with this value, or `ValueError`. -/
def precMember (i : Int) : Py Nat :=
  match (List.range' 1 18).find? (fun (n : Nat) => (n : Int) == i) with
  | some n => .ok n
  | none => .error (.valueError s!"{i} is not a valid _Precedence")
/-- `_Precedence.next`, :38-42. -/
def next (p : Nat) : Nat :=
  match precMember (p + 1) with
  | .ok n => n
  | .error _ => p

theorem next_eq (p : Nat) : next p = pNext p := by
  unfold pNext
  split
  · rename_i h
    have : (List.range' 1 18).find? (fun (n : Nat) => (n : Int) == (p + 1 : Int)) = none := by
      rw [List.find?_eq_none]; intro n m
      have : n < 1 + 18 := (List.mem_range'_1.1 m).2
      simp only [pAtom] at h; simp only [beq_iff_eq]; omega
    simp only [next, precMember, this]
  · rename_i h
    have hp : p < 18 := by simpa [pAtom] using h
    have : ∀ p < 18, next p = p + 1 := by decide
    exact this p hp
@[vis] theorem next_named : next pNamedExpr = pTuple := by decide
@[vis] theorem next_test : next pTest = pOr := by decide
@[vis] theorem next_cmp : next pCmp = pExpr := by decide
@[vis] theorem next_bor : next pBor = pBxor := by decide

section
variable {σ O β : Type} (W : World σ O)

/-! ### Names, constants and displays -/

/-- `visit_FunctionType`, :220-227. -/
def vFunctionType (node : O) : M σ O Unit := do
  delimit W "(" ")" (sepField W ", " node "argtypes")
  wr W " -> "
  child W node "returns"
def SFunctionType (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Children W ", " node "argtypes" (s.txt W "(") R fun s => Child W node "returns" ((s.txt W ")").txt W " -> ") R (Done R)

/-- `visit_NamedExpr`, :234-239. -/
def vNamedExpr (node : O) : M σ O Unit := requireParens W pNamedExpr node do
  setPrecedence W pAtom [← W.getattr node "target", ← W.getattr node "value"]
  child W node "target"
  wr W " := "
  child W node "value"
def SNamedExpr (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Parens W pNamedExpr node s R (fun s k =>
    Then (W.getattr node "target" s) R fun t s => Then (W.getattr node "value" s) R fun v s => SetPrec W pAtom R (fun s =>
    Child W node "target" s R fun s => Child W node "value" (s.txt W " := ") R k) [t, v] s) (Done R)

/-- `visit_Await`, :313-319, `visit_Yield`, :321-327, and `visit_YieldFrom`, :329-335. -/
def vAwait (node : O) : M σ O Unit := requireParens W pAwait node do
  wr W "await"
  if ← has W node "value" then
    wr W " "
    setField W pAtom node "value"
    child W node "value"
def vYield (node : O) : M σ O Unit := requireParens W pYield node do
  wr W "yield"
  if ← has W node "value" then
    wr W " "
    setField W pAtom node "value"
    child W node "value"
def vYieldFrom (node : O) : M σ O Unit := requireParens W pYield node do
  wr W "yield from "
  if !(← has W node "value") then raise (.py (.valueError "Node can't be used without a value attribute."))
  setField W pAtom node "value"
  child W node "value"
def SAwait (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Parens W pAwait node s R (fun s k => Has W node "value" (s.txt W "await") R fun b s =>
    if b then ChildAt W pAtom node "value" (s.txt W " ") R k else k s) (Done R)
def SYield (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Parens W pYield node s R (fun s k => Has W node "value" (s.txt W "yield") R fun b s =>
    if b then ChildAt W pAtom node "value" (s.txt W " ") R k else k s) (Done R)
def SYieldFrom (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Parens W pYield node s R (fun s k => Has W node "value" (s.txt W "yield from ") R fun b s =>
    if !b then R = (.error (.py (.valueError "Node can't be used without a value attribute.")), s)
    else ChildAt W pAtom node "value" s R k) (Done R)

/-- `visit_Name`, :684-685. -/
def vName (node : O) : M σ O Unit := writeField W node "id"
def SName (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "id" s) R fun v s => Done R (s.put [v])

/-- `_write_constant(value)`, :693-703. -/
def writeConstant (value : O) : M σ O Unit := do
  if ← W.isinst value ["float", "complex"] then
    let r ← W.repr value
    let r ← W.replace r (cs "inf") (cs "1e309")
    write [← W.replace r (cs "nan") (cs "(1e309-1e309)")]
  else write [← W.repr value]
/-- After `_write_constant(value)`: `repr(value)`, and for a float or a complex with the source of an infinity for each `inf` and
then of a NaN for each `nan`. -/
def Const (value : O) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.isinst value ["float", "complex"] s) R fun b s => Then (W.repr value s) R fun r s =>
  if b then
    Then (W.replace r (cs "inf") (cs "1e309") s) R fun r s =>
    Then (W.replace r (cs "nan") (cs "(1e309-1e309)") s) R fun r s => k (s.put [r])
  else k (s.put [r])
@[vis] theorem then_writeConstant (v : O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (writeConstant W v s) R k ↔ Const W v s R (k ()) := by
  simp only [writeConstant, Const, vis]
  refine then_congr fun b s => ?_
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false]

/-- `visit_Constant`, :705-715. -/
def vConstant (node : O) : M σ O Unit := do
  let value ← W.getattr node "value"
  if ← W.isinst value ["tuple"] then
    delimit W "(" ")" (itemsView W (writeConstant W) value)
  else if W.isDots value then wr W "..."
  else
    wrIf W (← W.eqStr (← W.getattr node "kind") (cs "u")) "u"
    writeConstant W (← W.getattr node "value")
def SConstant (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "value" s) R fun v s => Then (W.isinst v ["tuple"] s) R fun b s =>
  if b then Items W v (s.txt W "(") R (fun x s r => Const W x s r (Done r)) fun s => Done R (s.txt W ")")
  else if W.isDots v then Done R (s.txt W "...")
  else Then (W.getattr node "kind" s) R fun kind s => Then (W.eqStr kind (cs "u") s) R fun u s =>
    Then (W.getattr node "value" (s.txtIf W (u = true) "u")) R fun v s => Const W v s R (Done R)

/-- `visit_MatchSingleton`, :1091-1092. -/
def vMatchSingleton (node : O) : M σ O Unit := do writeConstant W (← W.getattr node "value")
def SMatchSingleton (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "value" s) R fun v s => Const W v s R (Done R)

/-- `visit_List`, :717-719. -/
def vList (node : O) : M σ O Unit := delimit W "[" "]" (sepField W ", " node "elts")
def SList (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Children W ", " node "elts" (s.txt W "[") R fun s => Done R (s.txt W "]")

/-- `for gen in node.generators: self.traverse(gen)`. -/
def generators (node : O) : M σ O Unit := do forIn_ W (← W.getattr node "generators") (fun _ gen => W.traverse gen) ()
/-- The generators one after the other. -/
def Generators (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.getattr node "generators" s) R fun gs s =>
  ForIn W gs s R (fun _ g s again => Then (W.traverse g s) R again) () fun _ s => k s
@[vis] theorem then_generators (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (generators W node s) R k ↔ Generators W node s R (k ()) := by simp only [generators, Generators, vis]

/-- `visit_ListComp`, :721-725, `visit_GeneratorExp`, :727-731, and `visit_SetComp`, :733-737. -/
def vListComp (node : O) : M σ O Unit := delimit W "[" "]" do
  child W node "elt"
  generators W node
def vGeneratorExp (node : O) : M σ O Unit := delimit W "(" ")" do
  child W node "elt"
  generators W node
def vSetComp (node : O) : M σ O Unit := delimit W "{" "}" do
  child W node "elt"
  generators W node
def SListComp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "elt" (s.txt W "[") R fun s => Generators W node s R fun s => Done R (s.txt W "]")
def SGeneratorExp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "elt" (s.txt W "(") R fun s => Generators W node s R fun s => Done R (s.txt W ")")
def SSetComp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "elt" (s.txt W "{") R fun s => Generators W node s R fun s => Done R (s.txt W "}")

/-- `visit_DictComp`, :739-749. -/
def vDictComp (node : O) : M σ O Unit := delimit W "{" "}" do
  if ← has W node "value" then
    child W node "key"
    wr W ": "
    child W node "value"
  else
    wr W "**"
    child W node "key"
  generators W node
def SDictComp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let gens (s : US σ O) : Prop := Generators W node s R fun s => Done R (s.txt W "}")
  Has W node "value" (s.txt W "{") R fun b s =>
  if b then Child W node "key" s R fun s => Child W node "value" (s.txt W ": ") R gens
  else Child W node "key" (s.txt W "**") R gens

/-- `visit_comprehension`, :751-763. -/
def vComprehension (node : O) : M σ O Unit := do
  wrElse W (← has W node "is_async") " async for " " for "
  setField W pTuple node "target"
  child W node "target"
  wr W " in "
  let it ← W.getattr node "iter"
  setPrecedence W (next pTest) (it :: (← W.star (← W.getattr node "ifs")))
  child W node "iter"
  forIn_ W (← W.getattr node "ifs") (fun _ c => do
    wr W " if "
    W.traverse c) ()
def SComprehension (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Has W node "is_async" s R fun b s => ChildAt W pTuple node "target" (s.txt W (if b then " async for " else " for ")) R fun s =>
  Then (W.getattr node "iter" (s.txt W " in ")) R fun it s => Then (W.getattr node "ifs" s) R fun ifs s =>
  Then (W.star ifs s) R fun ifs s => SetPrec W pOr R (fun s => Child W node "iter" s R fun s =>
    Then (W.getattr node "ifs" s) R fun ifs s =>
    ForIn W ifs s R (fun _ c s again => Then (W.traverse c (s.txt W " if ")) R again) () fun _ s => Done R s) (it :: ifs) s

/-- `visit_IfExp`, :765-773. -/
def vIfExp (node : O) : M σ O Unit := requireParens W pTest node do
  setPrecedence W (next pTest) [← W.getattr node "body", ← W.getattr node "test"]
  child W node "body"
  wr W " if "
  child W node "test"
  wr W " else "
  setField W pTest node "orelse"
  child W node "orelse"
def SIfExp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Parens W pTest node s R (fun s k =>
    Then (W.getattr node "body" s) R fun b s => Then (W.getattr node "test" s) R fun t s => SetPrec W pOr R (fun s =>
    Child W node "body" s R fun s => Child W node "test" (s.txt W " if ") R fun s =>
    ChildAt W pTest node "orelse" (s.txt W " else ") R k) [b, t] s) (Done R)

/-- `visit_Set`, :775-782. -/
def vSet (node : O) : M σ O Unit := do
  if ← has W node "elts" then delimit W "{" "}" (sepField W ", " node "elts")
  else wr W "{*()}"
def SSet (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Has W node "elts" s R fun b s =>
  if b then Children W ", " node "elts" (s.txt W "{") R fun s => Done R (s.txt W "}") else Done R (s.txt W "{*()}")

/-- `write_item(item)` of `visit_Dict`, :785-799. -/
def dictItem (item : O) : M σ O Unit := do
  let (k, v) ← W.unpack2 item
  if W.isNone k then
    wr W "**"
    setPrecedence W pExpr [v]
    W.traverse v
  else
    W.traverse k
    wr W ": "
    W.traverse v
/-- `visit_Dict`, :784-804. -/
def vDict (node : O) : M σ O Unit := delimit W "{" "}" do
  let z ← W.zip false (← W.getattr node "keys") (← W.getattr node "values")
  interleave W (wr W ", ") (fun _ x => dictItem W x) z ()
/-- `**value` for a key that is `None`, the value at the precedence of `|`, and `key: value` for another. -/
def DictItem (item : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.unpack2 item s) R fun x s =>
  if W.isNone x.1 then SetPrec W pExpr R (fun s => R = W.traverse x.2 s) [x.2] (s.txt W "**")
  else Then (W.traverse x.1 s) R fun _ s => R = W.traverse x.2 (s.txt W ": ")
def SDict (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "keys" (s.txt W "{")) R fun ks s => Then (W.getattr node "values" s) R fun vs s =>
  Then (W.zip false ks vs s) R fun z s => SepTxt W ", " z s R (fun _ x s r => DictItem W x s r) () fun s => Done R (s.txt W "}")

/-- `visit_Tuple`, :806-812. -/
def vTuple (node : O) : M σ O Unit := do
  let c ← if (← W.len (← W.getattr node "elts")) = 0 then pure true else do pure (decide ((← getPrecedence W node) > pTuple))
  delimitIf W "(" ")" c do itemsView W W.traverse (← W.getattr node "elts")
def STuple (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let body (parens : Bool) (s : US σ O) : Prop :=
    Then (W.getattr node "elts" (s.txtIf W (parens = true) "(")) R fun v s =>
    Items W v s R (fun x s r => r = W.traverse x s) fun s => Done R (s.txtIf W (parens = true) ")")
  Then (W.getattr node "elts" s) R fun v s => Then (W.len v s) R fun n s =>
  if n = 0 then body true s else Prec W node s R fun p s => body (decide (p > pTuple)) s

/-! ### Operators -/

/-- `unop`, :814, and `unop_precedence`, :815-820. -/
def unopTable : List (String × String) := [("Invert", "~"), ("Not", "not"), ("UAdd", "+"), ("USub", "-")]
def unopPrec : List (String × Nat) := [("not", pNot), ("~", pFactor), ("+", pFactor), ("-", pFactor)]
/-- `visit_UnaryOp`, :822-832. -/
def vUnaryOp (node : O) : M σ O Unit := do
  let operator ← lookup unopTable (← opName W node)
  let p ← lookup unopPrec operator
  requireParens W p node do
    wr W operator
    if p != pFactor then wr W " "
    setField W p node "operand"
    child W node "operand"
/-- The text of each operator, and its precedence, which the operand has too; there is a space after `not`. -/
def unops : List (String × (String × Nat)) := [("Invert", "~", pFactor), ("Not", "not", pNot), ("UAdd", "+", pFactor), ("USub", "-", pFactor)]
def SUnaryOp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  OpName W node s R fun c s => Look unops c s R fun (op, p) s =>
  Parens W p node s R (fun s k => ChildAt W p node "operand" ((s.txt W op).txtIf W (p = pNot) " ") R k) (Done R)

/-- `binop_precedence`, :850-864, and `binop_rassoc`, :866. -/
def binopPrec : List (String × Nat) := [("+", pArith), ("-", pArith), ("*", pTerm), ("@", pTerm), ("/", pTerm), ("%", pTerm),
  ("<<", pShift), (">>", pShift), ("|", pBor), ("^", pBxor), ("&", pBand), ("//", pTerm), ("**", pPower)]
def binopRassoc : List String := ["**"]
/-- `visit_BinOp`, :867-882. -/
def vBinOp (node : O) : M σ O Unit := do
  let operator ← lookup binopTable (← opName W node)
  let p ← lookup binopPrec operator
  requireParens W p node do
    let (left, right) := if binopRassoc.contains operator then (next p, p) else (p, next p)
    setField W left node "left"
    child W node "left"
    wr W (" " ++ operator ++ " ")
    setField W right node "right"
    child W node "right"
/-- The text of each operator, its precedence, and the ones of its left and its right operand: one more on the right, and for the
power on the left. -/
def binops : List (String × (String × Nat × Nat × Nat)) := [("Add", " + ", pArith, pArith, pTerm), ("Sub", " - ", pArith, pArith, pTerm),
  ("Mult", " * ", pTerm, pTerm, pFactor), ("MatMult", " @ ", pTerm, pTerm, pFactor), ("Div", " / ", pTerm, pTerm, pFactor),
  ("Mod", " % ", pTerm, pTerm, pFactor), ("LShift", " << ", pShift, pShift, pArith), ("RShift", " >> ", pShift, pShift, pArith),
  ("BitOr", " | ", pBor, pBor, pBxor), ("BitXor", " ^ ", pBxor, pBxor, pBand), ("BitAnd", " & ", pBand, pBand, pShift),
  ("FloorDiv", " // ", pTerm, pTerm, pFactor), ("Pow", " ** ", pPower, pAwait, pPower)]
def SBinOp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  OpName W node s R fun c s => Look binops c s R fun (op, p, l, r) s =>
  Parens W p node s R (fun s k => ChildAt W l node "left" s R fun s => ChildAt W r node "right" (s.txt W op) R k) (Done R)

/-- `cmpops`, :884-895. -/
def cmpTable : List (String × String) := [("Eq", "=="), ("NotEq", "!="), ("Lt", "<"), ("LtE", "<="), ("Gt", ">"), ("GtE", ">="),
  ("Is", "is"), ("IsNot", "is not"), ("In", "in"), ("NotIn", "not in")]
/-- `visit_Compare`, :897-903. -/
def vCompare (node : O) : M σ O Unit := requireParens W pCmp node do
  let left ← W.getattr node "left"
  setPrecedence W (next pCmp) (left :: (← W.star (← W.getattr node "comparators")))
  child W node "left"
  let z ← W.zip false (← W.getattr node "ops") (← W.getattr node "comparators")
  forIn_ W z (fun _ x => do
    let (o, e) ← W.unpack2 x
    wr W (" " ++ (← lookup cmpTable (← W.clsName o)) ++ " ")
    W.traverse e) ()
def SCompare (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Parens W pCmp node s R (fun s k =>
    Then (W.getattr node "left" s) R fun l s => Then (W.getattr node "comparators" s) R fun cs s => Then (W.star cs s) R fun cs s =>
    SetPrec W pExpr R (fun s => Child W node "left" s R fun s =>
      Then (W.getattr node "ops" s) R fun os s => Then (W.getattr node "comparators" s) R fun cs s =>
      Then (W.zip false os cs s) R fun z s => ForIn W z s R (fun _ x s again =>
        Then (W.unpack2 x s) R fun x s => Then (W.clsName x.1 s) R fun c s => Look cmpTable c s R fun op s =>
        Then (W.traverse x.2 (s.txt W (" " ++ op ++ " "))) R again) () fun _ s => k s) (l :: cs) s) (Done R)

/-- `boolops`, :905, and `boolop_precedence`, :906. -/
def boolTable : List (String × String) := [("And", "and"), ("Or", "or")]
def boolPrec : List (String × Nat) := [("and", pAnd), ("or", pOr)]
/-- `visit_BoolOp`, :908-920; the closure `increasing_level_traverse` has the variable `operator_precedence`. -/
def vBoolOp (node : O) : M σ O Unit := do
  let operator ← lookup boolTable (← opName W node)
  let p ← lookup boolPrec operator
  requireParens W p node do
    interleave W (wr W (" " ++ operator ++ " ")) (fun p x => do
      let p := next p
      setPrecedence W p [x]
      W.traverse x
      return p) (← W.getattr node "values") p
/-- Operands one after the other, each one level higher than the one before, up to the highest: the first is one above the
operator. -/
def SBoolOp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  OpName W node s R fun c s =>
  Look [("And", " and ", pAnd), ("Or", " or ", pOr)] c s R fun (op, p) s =>
  Parens W p node s R (fun s k => Then (W.getattr node "values" s) R fun vs s =>
    SepTxt W op vs s R (fun p x s r => SetPrec W (pNext p) r (fun s =>
      Then (W.traverse x s) r fun _ s => r = (.ok (pNext p), s)) [x] s) p k) (Done R)

/-! ### Attributes, calls and subscripts -/

/-- `visit_Attribute`, :922-931. -/
def vAttribute (node : O) : M σ O Unit := do
  setField W pAtom node "value"
  child W node "value"
  let c ← if ← W.isinst (← W.getattr node "value") ["Constant"] then
      W.isinst (← W.getattr (← W.getattr node "value") "value") ["int"]
    else pure false
  wrIf W c " "
  wr W "."
  writeField W node "attr"
def SAttribute (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let rest (isInt : Bool) (s : US σ O) : Prop :=
    Then (W.getattr node "attr" ((s.txtIf W (isInt = true) " ").txt W ".")) R fun a s => Done R (s.put [a])
  ChildAt W pAtom node "value" s R fun s => Then (W.getattr node "value" s) R fun v s => Then (W.isinst v ["Constant"] s) R fun b s =>
  if b then Then (W.getattr node "value" s) R fun v s => Then (W.getattr v "value" s) R fun x s => Then (W.isinst x ["int"] s) R rest
  else rest false s

/-- `for e in node.name: if comma: self.write(", ") else: comma = True; self.traverse(e)`. -/
def commaLoop (node : O) (name : String) (comma : Bool) : M σ O Bool := do
  forIn_ W (← W.getattr node name) (fun comma e => do
    wrIf W comma ", "
    W.traverse e
    return true) comma
/-- The children in `node.name`, with `", "` before each one but the first of all. -/
def Commas (node : O) (name : String) (comma : Bool) (s : US σ O) (R : Out (US σ O) O β) (k : Bool → US σ O → Prop) : Prop :=
  Then (W.getattr node name s) R fun es s => ForIn W es s R (fun comma e s again =>
    Then (W.traverse e (s.txtIf W (comma = true) ", ")) R fun _ s => again true s) comma k
@[vis] theorem then_commaLoop (node : O) (n : String) (c : Bool) (s : US σ O) (R : Out (US σ O) O β) (k : Bool → US σ O → Prop) :
    Then (commaLoop W node n c s) R k ↔ Commas W node n c s R k := by
  simp only [commaLoop, Commas, vis]

/-- `visit_Call`, :933-949. -/
def vCall (node : O) : M σ O Unit := do
  setField W pAtom node "func"
  child W node "func"
  delimit W "(" ")" do
    let comma ← commaLoop W node "args" false
    let _ ← commaLoop W node "keywords" comma
def SCall (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  ChildAt W pAtom node "func" s R fun s => Commas W node "args" false (s.txt W "(") R fun comma s =>
  Commas W node "keywords" comma s R fun _ s => Done R (s.txt W ")")

/-- `visit_Subscript`, :951-965. -/
def vSubscript (node : O) : M σ O Unit := do
  setField W pAtom node "value"
  child W node "value"
  delimit W "[" "]" do
    let sl ← W.getattr node "slice"
    let c ← if ← W.isinst sl ["Tuple"] then has W sl "elts" else pure false
    if c then itemsView W W.traverse (← W.getattr (← W.getattr node "slice") "elts")
    else child W node "slice"
/-- A `Tuple` with elements goes without its parentheses. -/
def SSubscript (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let close (s : US σ O) : Prop := Done R (s.txt W "]")
  let slice (bare : Bool) (s : US σ O) : Prop :=
    if bare then Then (W.getattr node "slice" s) R fun t s => Then (W.getattr t "elts" s) R fun v s =>
      Items W v s R (fun x s r => r = W.traverse x s) close
    else Child W node "slice" s R close
  ChildAt W pAtom node "value" s R fun s => Then (W.getattr node "slice" (s.txt W "[")) R fun t s =>
  Then (W.isinst t ["Tuple"] s) R fun b s => if b then Has W t "elts" s R slice else slice false s

/-- `visit_Starred`, :967-970. -/
def vStarred (node : O) : M σ O Unit := do
  wr W "*"
  setField W pExpr node "value"
  child W node "value"
def SStarred (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := ChildAt W pExpr node "value" (s.txt W "*") R (Done R)

/-- `visit_Ellipsis`, :972-973. -/
def vEllipsis (_node : O) : M σ O Unit := wr W "..."
def SEllipsis (_node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := Done R (s.txt W "...")

/-- `visit_Slice`, :975-983. -/
def vSlice (node : O) : M σ O Unit := do
  if ← has W node "lower" then child W node "lower"
  wr W ":"
  if ← has W node "upper" then child W node "upper"
  if ← has W node "step" then
    wr W ":"
    child W node "step"
def SSlice (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let step (s : US σ O) : Prop := Has W node "step" s R fun b s => if b then Child W node "step" (s.txt W ":") R (Done R) else Done R s
  let upper (s : US σ O) : Prop := Has W node "upper" (s.txt W ":") R fun b s => if b then Child W node "upper" s R step else step s
  Has W node "lower" s R fun b s => if b then Child W node "lower" s R upper else upper s

/-! ### Arguments -/

/-- `if node.name: self.write(t); self.traverse(node.name)`. -/
def Opt (t : String) (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Has W node name s R fun b s => if b then Child W node name (s.txt W t) R k else k s

/-- `visit_arg`, :992-996. -/
def vArg (node : O) : M σ O Unit := do
  writeField W node "arg"
  if ← has W node "annotation" then
    wr W ": "
    child W node "annotation"
def SArg (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "arg" s) R fun a s => Opt W ": " node "annotation" (s.put [a]) R (Done R)

/-- `self.traverse(a); if d: self.write("="); self.traverse(d)`. -/
def argDef (a d : O) : M σ O Unit := do
  W.traverse a
  if ← W.truth d then
    wr W "="
    W.traverse d
/-- `if node.name.annotation: self.write(": "); self.traverse(node.name.annotation)`. -/
def annot (node : O) (name : String) : M σ O Unit := do
  if ← has W (← W.getattr node name) "annotation" then
    wr W ": "
    child W (← W.getattr node name) "annotation"
/-- One of the normal arguments, :1003-1014: `first`, and the index of the argument from 1. -/
def argPass (node : O) (b : Bool × Nat) (elements : O) : M σ O (Bool × Nat) := do
  let (a, d) ← W.unpack2 elements
  wrIf W (!b.1) ", "
  argDef W a d
  wrIf W (b.2 == (← W.len (← W.getattr node "posonlyargs"))) ", /"
  return (false, b.2 + 1)
/-- The rest from :1029, after `first`. -/
def kwOnly (node : O) (first : Bool) : M σ O Unit := do
  if ← has W node "kwonlyargs" then
    let kw ← W.getattr node "kwonlyargs"
    forIn_ W (← W.zip false kw (← W.getattr node "kw_defaults")) (fun _ x => do
      let (a, d) ← W.unpack2 x
      wr W ", "
      argDef W a d) ()
  if ← has W node "kwarg" then
    wrIf W (!first) ", "
    wrP W (← W.cat (cs "**") (← W.getattr (← W.getattr node "kwarg") "arg"))
    annot W node "kwarg"
/-- `visit_arguments`, :998-1047. -/
def vArguments (node : O) : M σ O Unit := do
  let all ← W.add (← W.getattr node "posonlyargs") (← W.getattr node "args")
  let n ← W.len all
  let m ← W.len (← W.getattr node "defaults")
  let defaults ← W.add (W.list (List.replicate (n - m) W.none)) (← W.getattr node "defaults")
  let (first, _) ← forIn_ W (← W.zip false all defaults) (argPass W node) (true, 1)
  let star ← if ← has W node "vararg" then pure true else has W node "kwonlyargs"
  if star then
    wrIf W (!first) ", "
    wr W "*"
    if ← has W node "vararg" then
      writeField W (← W.getattr node "vararg") "arg"
      annot W node "vararg"
    kwOnly W node false
  else kwOnly W node first
/-- An argument `a` and `=` with its default, if that is true. -/
def ArgDef (a d : O) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.traverse a s) R fun _ s => Then (W.truth d s) R fun b s => if b then Then (W.traverse d (s.txt W "=")) R fun _ s => k s else k s
/-- `: ` and the annotation of the argument `node.name`, if it has one. -/
def Annot (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.getattr node name s) R fun a s => Has W a "annotation" s R fun b s =>
  if b then Then (W.getattr node name (s.txt W ": ")) R fun a s => Child W a "annotation" s R k else k s
/-- The `**` argument. -/
def KwArg (node : O) (first : Bool) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Has W node "kwarg" s R fun b s =>
  if b then
    Then (W.getattr node "kwarg" (s.txtIf W ((!first) = true) ", ")) R fun a s => Then (W.getattr a "arg" s) R fun a s =>
    Then (W.cat (cs "**") a s) R fun t s => Annot W node "kwarg" (s.put [W.str t]) R (Done R)
  else Done R s
/-- The keyword-only arguments, with their defaults by position, and then the `**` argument. -/
def KwOnly (node : O) (first : Bool) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Has W node "kwonlyargs" s R fun b s =>
  if b then
    Then (W.getattr node "kwonlyargs" s) R fun as s => Then (W.getattr node "kw_defaults" s) R fun ds s =>
    Then (W.zip false as ds s) R fun z s => ForIn W z s R (fun _ x s again => Then (W.unpack2 x s) R fun x s =>
      ArgDef W x.1 x.2 (s.txt W ", ") R (again ())) () fun _ s => KwArg W node first s R
  else KwArg W node first s R
@[vis] theorem then_argDef (a d : O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (argDef W a d s) R k ↔ ArgDef W a d s R (k ()) := by simp only [argDef, ArgDef, vis]
@[vis] theorem then_annot (node : O) (n : String) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (annot W node n s) R k ↔ Annot W node n s R (k ()) := by simp only [annot, Annot, vis]
@[vis] theorem then_kwOnly (node : O) (first : Bool) (s : US σ O) (R : Out (US σ O) O Unit) :
    Then (kwOnly W node first s) R (fun _ s => Done R s) ↔ KwOnly W node first s R := by
  simp only [kwOnly, KwOnly, KwArg, vis]
/-- The arguments that need no name, those before the end that `defaults` reaches without one, and `, /` after the last
positional-only one; then `*` with the `vararg`, or alone if there are keyword-only arguments; then these; then `**`. -/
def SArguments (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let star (first : Bool) (s : US σ O) : Prop :=
    Has W node "vararg" ((s.txtIf W ((!first) = true) ", ").txt W "*") R fun b s =>
    if b then
      Then (W.getattr node "vararg" s) R fun a s => Then (W.getattr a "arg" s) R fun t s =>
      Annot W node "vararg" (s.put [t]) R fun s => KwOnly W node false s R
    else KwOnly W node false s R
  Then (W.getattr node "posonlyargs" s) R fun po s => Then (W.getattr node "args" s) R fun as s => Then (W.add po as s) R fun all s =>
  Then (W.len all s) R fun n s => Then (W.getattr node "defaults" s) R fun ds s => Then (W.len ds s) R fun m s =>
  Then (W.getattr node "defaults" s) R fun ds s => Then (W.add (W.list (List.replicate (n - m) W.none)) ds s) R fun ds s =>
  Then (W.zip false all ds s) R fun z s => ForIn W z s R (fun (b : Bool × Nat) x s again => Then (W.unpack2 x s) R fun x s =>
      ArgDef W x.1 x.2 (s.txtIf W ((!b.1) = true) ", ") R fun s =>
      Then (W.getattr node "posonlyargs" s) R fun po s => Then (W.len po s) R fun j s =>
      again (false, b.2 + 1) (s.txtIf W ((b.2 == j) = true) ", /")) (true, 1) fun b s =>
  Has W node "vararg" s R fun v s =>
  if v then star b.1 s else Has W node "kwonlyargs" s R fun kw s => if kw then star b.1 s else KwOnly W node b.1 s R

/-- `visit_keyword`, :1049-1055. -/
def vKeyword (node : O) : M σ O Unit := do
  if W.isNone (← W.getattr node "arg") then wr W "**"
  else
    writeField W node "arg"
    wr W "="
  child W node "value"
def SKeyword (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "arg" s) R fun a s =>
  if W.isNone a then Child W node "value" (s.txt W "**") R (Done R)
  else Then (W.getattr node "arg" s) R fun a s => Child W node "value" ((s.put [a]).txt W "=") R (Done R)

/-- `visit_Lambda`, :1057-1066. -/
def vLambda (node : O) : M σ O Unit := requireParens W pTest node do
  wr W "lambda"
  let buffer ← buffered (child W node "args")
  writeIf (!buffer.isEmpty) (W.str (cs " ") :: buffer)
  wr W ": "
  setField W pTest node "body"
  child W node "body"
/-- The arguments go to a list of their own, and are written with a space before them if there is a part in it. -/
def SLambda (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Parens W pTest node s R (fun s k =>
    let s := s.txt W "lambda"
    Child W node "args" s.newBuf R fun s' =>
      let buffer := s'.bufs.getD s.bufs.length []
      let s' := { s' with cur := s.cur }
      ChildAt W pTest node "body" ((if !buffer.isEmpty then s'.put (W.str (cs " ") :: buffer) else s').txt W ": ") R k) (Done R)

/-! ### Patterns -/

/-- `visit_MatchValue`, :1088-1089. -/
def vMatchValue (node : O) : M σ O Unit := child W node "value"
def SMatchValue (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := Child W node "value" s R (Done R)

/-- `visit_MatchSequence`, :1094-1098. -/
def vMatchSequence (node : O) : M σ O Unit := delimit W "[" "]" (sepField W ", " node "patterns")
def SMatchSequence (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Children W ", " node "patterns" (s.txt W "[") R fun s => Done R (s.txt W "]")

/-- `visit_MatchStar`, :1100-1104. -/
def vMatchStar (node : O) : M σ O Unit := do
  let name ← W.getattr node "name"
  let name := if W.isNone name then W.str (cs "_") else name
  wrP W (cs "*" ++ (← W.format name))
def SMatchStar (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "name" s) R fun name s => Then (W.format (if W.isNone name then W.str (cs "_") else name) s) R fun t s =>
  Done R (s.put [W.str (cs "*" ++ t)])

/-- `visit_MatchMapping`, :1106-1124. -/
def vMatchMapping (node : O) : M σ O Unit := delimit W "{" "}" do
  let keys ← W.getattr node "keys"
  let z ← W.zip true keys (← W.getattr node "patterns")
  interleave W (wr W ", ") (fun _ pair => do
    let (k, p) ← W.unpack2 pair
    W.traverse k
    wr W ": "
    W.traverse p) z ()
  let rest ← W.getattr node "rest"
  if W.isNone rest then return ()
  else
    wrIf W (← W.truth keys) ", "
    wrP W (cs "**" ++ (← W.format rest))
def SMatchMapping (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "keys" (s.txt W "{")) R fun keys s => Then (W.getattr node "patterns" s) R fun ps s =>
  Then (W.zip true keys ps s) R fun z s =>
  SepTxt W ", " z s R (fun _ pair s r => Then (W.unpack2 pair s) r fun x s => Then (W.traverse x.1 s) r fun _ s =>
    r = W.traverse x.2 (s.txt W ": ")) () fun s =>
  Then (W.getattr node "rest" s) R fun rest s =>
  if W.isNone rest then Done R (s.txt W "}")
  else Then (W.truth keys s) R fun b s => Then (W.format rest (s.txtIf W (b = true) ", ")) R fun t s =>
    Done R ((s.put [W.str (cs "**" ++ t)]).txt W "}")

/-- `visit_MatchClass`, :1126-1147. -/
def vMatchClass (node : O) : M σ O Unit := do
  setField W pAtom node "cls"
  child W node "cls"
  delimit W "(" ")" do
    let patterns ← W.getattr node "patterns"
    interleave W (wr W ", ") (fun _ x => W.traverse x) patterns ()
    let attrs ← W.getattr node "kwd_attrs"
    if ← W.truth attrs then
      wrIf W (← W.truth patterns) ", "
      let z ← W.zip true attrs (← W.getattr node "kwd_patterns")
      interleave W (wr W ", ") (fun _ pair => do
        let (attr, pattern) ← W.unpack2 pair
        wrP W ((← W.format attr) ++ cs "=")
        W.traverse pattern) z ()
def SMatchClass (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  ChildAt W pAtom node "cls" s R fun s => Then (W.getattr node "patterns" (s.txt W "(")) R fun ps s =>
  SepTxt W ", " ps s R (fun _ x s r => r = W.traverse x s) () fun s =>
  Then (W.getattr node "kwd_attrs" s) R fun attrs s => Then (W.truth attrs s) R fun b s =>
  if b then Then (W.truth ps s) R fun c s => Then (W.getattr node "kwd_patterns" (s.txtIf W (c = true) ", ")) R fun kps s =>
    Then (W.zip true attrs kps s) R fun z s =>
    SepTxt W ", " z s R (fun _ pair s r => Then (W.unpack2 pair s) r fun x s => Then (W.format x.1 s) r fun t s =>
      r = W.traverse x.2 (s.put [W.str (t ++ cs "=")])) () fun s => Done R (s.txt W ")")
  else Done R (s.txt W ")")

/-- `visit_MatchAs`, :1149-1160. -/
def vMatchAs (node : O) : M σ O Unit := do
  let name ← W.getattr node "name"
  let pattern ← W.getattr node "pattern"
  if W.isNone name then wr W "_"
  else if W.isNone pattern then writeField W node "name"
  else requireParens W pTest node do
    setField W pBor node "pattern"
    child W node "pattern"
    wrP W (cs " as " ++ (← W.format (← W.getattr node "name")))
def SMatchAs (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "name" s) R fun name s => Then (W.getattr node "pattern" s) R fun p s =>
  if W.isNone name then Done R (s.txt W "_")
  else if W.isNone p then Then (W.getattr node "name" s) R fun v s => Done R (s.put [v])
  else Parens W pTest node s R (fun s k => ChildAt W pBor node "pattern" s R fun s => Then (W.getattr node "name" s) R fun v s =>
    Then (W.format v s) R fun t s => k (s.put [W.str (cs " as " ++ t)])) (Done R)

/-- `visit_MatchOr`, :1162-1165. -/
def vMatchOr (node : O) : M σ O Unit := requireParens W pBor node do
  setPrecedence W (next pBor) (← W.star (← W.getattr node "patterns"))
  sepField W " | " node "patterns"
def SMatchOr (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Parens W pBor node s R (fun s k => Then (W.getattr node "patterns" s) R fun ps s => Then (W.star ps s) R fun ps s =>
    SetPrec W pBxor R (fun s => Children W " | " node "patterns" s R k) ps s) (Done R)

/-! ### Type parameters -/

/-- `_type_params_helper(type_params)`, :440-443. -/
def typeParams (params : O) : M σ O Unit := do
  let c ← if !W.isNone params then do pure (decide ((← W.len params) > 0)) else pure false
  if c then delimit W "[" "]" (interleave W (wr W ", ") (fun _ x => W.traverse x) params ())
/-- After `_type_params_helper(params)`: the parameters in brackets, and nothing for `None` or none. -/
def TypeParams (params : O) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  if W.isNone params then k s else Then (W.len params s) R fun n s =>
  if n > 0 then SepTxt W ", " params (s.txt W "[") R (fun _ x s r => r = W.traverse x s) () fun s => k (s.txt W "]") else k s
@[vis] theorem then_typeParams (params : O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (typeParams W params s) R k ↔ TypeParams W params s R (k ()) := by
  cases h : W.isNone params <;> simp only [typeParams, TypeParams, vis, h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, decide_eq_true_eq]
def STypeParams (params : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := TypeParams W params s R (Done R)

/-- `visit_TypeVar`, :445-452, `visit_TypeVarTuple`, :454-458, and `visit_ParamSpec`, :460-464. -/
def vTypeVar (node : O) : M σ O Unit := do
  writeField W node "name"
  if ← has W node "bound" then
    wr W ": "
    child W node "bound"
  if ← has W node "default_value" then
    wr W " = "
    child W node "default_value"
def vTypeVarTuple (node : O) : M σ O Unit := do
  wrP W (← W.cat (cs "*") (← W.getattr node "name"))
  if ← has W node "default_value" then
    wr W " = "
    child W node "default_value"
def vParamSpec (node : O) : M σ O Unit := do
  wrP W (← W.cat (cs "**") (← W.getattr node "name"))
  if ← has W node "default_value" then
    wr W " = "
    child W node "default_value"
def STypeVar (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "name" s) R fun v s => Opt W ": " node "bound" (s.put [v]) R fun s =>
  Opt W " = " node "default_value" s R (Done R)
def STypeVarTuple (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "name" s) R fun v s => Then (W.cat (cs "*") v s) R fun t s =>
  Opt W " = " node "default_value" (s.put [W.str t]) R (Done R)
def SParamSpec (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "name" s) R fun v s => Then (W.cat (cs "**") v s) R fun t s =>
  Opt W " = " node "default_value" (s.put [W.str t]) R (Done R)

/-- `visit_TypeAlias`, :466-471. -/
def vTypeAlias (node : O) : M σ O Unit := do
  fill W "type "
  child W node "name"
  typeParams W (← W.getattr node "type_params")
  wr W " = "
  child W node "value"
def STypeAlias (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Child W node "name" (s.line W true "type ") R fun s => Then (W.getattr node "type_params" s) R fun ps s =>
  TypeParams W ps s R fun s => Child W node "value" (s.txt W " = ") R (Done R)

/-! ### Docstrings, modules, classes and functions -/

/-- `_write_docstring(node)`, :687-691. -/
def writeDocstring (node : O) : M σ O Unit := do
  fill W "" false
  wrIf W (← W.eqStr (← W.getattr node "kind") (cs "u")) "u"
  let t ← W.strOf (← W.getattr node "value")
  writeStr W t multiQuotes
/-- The first quote of `litOf` for the text `t`, the literal, and the quote again. -/
def quoted (t : PStr) (qs : List PStr) (escapeSpecial : Bool) : PStr :=
  (litOf t qs escapeSpecial).2.headD [] ++ (litOf t qs escapeSpecial).1 ++ (litOf t qs escapeSpecial).2.headD []
/-- After `_write_docstring(node)`: the literal in triple quotes in a line of its own, with the prefix `u` if `kind` is that. -/
def Docstring (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.getattr node "kind" (s.line W false "")) R fun kind s => Then (W.eqStr kind (cs "u") s) R fun u s =>
  Then (W.getattr node "value" (s.txtIf W (u = true) "u")) R fun v s => Then (W.strOf v s) R fun t s =>
  k (s.put [W.str (quoted t multiQuotes false)])
@[vis] theorem then_writeStr (t : PStr) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (writeStr W t multiQuotes s) R k ↔ k () (s.put [W.str (quoted t multiQuotes false)]) := by
  rw [writeStr_run W t multiQuotes (by unfold Quotes; decide) s, then_ok]; rfl
@[vis] theorem then_writeDocstring (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (writeDocstring W node s) R k ↔ Docstring W node s R (k ()) := by
  simp only [writeDocstring, Docstring, vis]
def SDocstring (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := Docstring W node s R (Done R)

/-- `_write_docstring_and_traverse_body(node)`, :196-201. -/
def docBody (node : O) : M σ O Unit := do
  let d ← rawDoc W node
  let c ← match d with
    | some d => W.truth d
    | none => pure false
  if c then
    writeDocstring W (d.getD W.none)
    W.traverse (← W.tail (← W.getattr node "body"))
  else child W node "body"
/-- After `_write_docstring_and_traverse_body(node)`: a docstring as such, and then the rest of the body. -/
def DocBody (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  RawDoc W node s R fun d s =>
  match d with
  | none => Child W node "body" s R k
  | some d => Then (W.truth d s) R fun b s =>
    if b then Docstring W d s R fun s => Then (W.getattr node "body" s) R fun v s => Then (W.tail v s) R fun v s =>
      Then (W.traverse v s) R fun _ s => k s
    else Child W node "body" s R k
@[vis] theorem then_docBody (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (docBody W node s) R k ↔ DocBody W node s R (k ()) := by
  simp only [docBody, DocBody, vis]
  have h : ∀ {k k' : Option O → US σ O → Prop}, (∀ d s, k d s ↔ k' d s) → (RawDoc W node s R k ↔ RawDoc W node s R k') := by
    intro k k' h; have : k = k' := by funext d s; exact propext (h d s)
    rw [this]
  refine h fun d s => ?_
  cases d <;> simp only [vis, Option.getD, Bool.false_eq_true, ite_false]
def SDocBody (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := DocBody W node s R (Done R)

/-- The dict of `visit_Module`, :204-207. -/
def ignores (node : O) : M σ O (List (O × PStr)) := do
  forIn_ W (← W.getattr node "type_ignores") (fun d ignore => do
    let line ← W.getattr ignore "lineno"
    let tag ← W.format (← W.getattr ignore "tag")
    W.dset d line (cs "ignore" ++ tag)) []
def Ignores (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : List (O × PStr) → US σ O → Prop) : Prop :=
  Then (W.getattr node "type_ignores" s) R fun is s => ForIn W is s R (fun d i s again =>
    Then (W.getattr i "lineno" s) R fun line s => Then (W.getattr i "tag" s) R fun tag s => Then (W.format tag s) R fun tag s =>
    Then (W.dset d line (cs "ignore" ++ tag) s) R again) [] k
@[vis] theorem then_ignores (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : List (O × PStr) → US σ O → Prop) :
    Then (ignores W node s) R k ↔ Ignores W node s R k := by simp only [ignores, Ignores, vis]
/-- `visit_Module`, :203-211. -/
def vModule (node : O) : M σ O Unit := do
  let d ← ignores W node
  modS fun s => { s with ign := d }
  finallyX (docBody W node) (modS fun s => { s with ign := [] })
/-- `ignore` and the tag, for the line of each `type_ignores`, a later one in place of an earlier; the body; and then no more of
them, after an exception too. -/
def SModule (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Ignores W node s R fun d s => ∃ r, SDocBody W node { s with ign := d } r ∧ R = (r.1, { r.2 with ign := [] })
/-- `visit_Interactive`, :213-218. -/
def vInteractive (node : O) : M σ O Unit := do
  modS fun s => { s with inter := true }
  finallyX (docBody W node) (modS fun s => { s with inter := false })
def SInteractive (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  ∃ r, SDocBody W node { s with inter := true } r ∧ R = (r.1, { r.2 with inter := false })

/-- `maybe_newline()` and the decorators, :392-395 and :424-427. -/
def decorators (node : O) : M σ O Unit := do
  maybeNewline W
  forIn_ W (← W.getattr node "decorator_list") (fun _ deco => do
    fill W "@" false
    W.traverse deco) ()
/-- After the decorators: a newline, if there is a part in the source, and each decorator after `@` in a new line. -/
def Decorators (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.getattr node "decorator_list" (if s.source = [] then s else s.txt W "\n")) R fun ds s =>
  ForIn W ds s R (fun _ d s again => Then (W.traverse d (s.line W false "@")) R again) () fun _ s => k s
@[vis] theorem then_maybeNewline (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (maybeNewline W s) R k ↔ k () (if s.source = [] then s else s.txt W "\n") := by
  by_cases h : s.source = [] <;> simp [maybeNewline, vis, h]
@[vis] theorem then_decorators (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (decorators W node s) R k ↔ Decorators W node s R (k ()) := by simp only [decorators, Decorators, vis]
/-- `if hasattr(node, "type_params"): self._type_params_helper(node.type_params)`. -/
def typeParamsOf (node : O) : M σ O Unit := do
  if ← W.hasattr node "type_params" then typeParams W (← W.getattr node "type_params")
/-- The type parameters, if the node has an attribute for them. -/
def TypeParamsOf (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.hasattr node "type_params" s) R fun b s =>
  if b then Then (W.getattr node "type_params" s) R fun ps s => TypeParams W ps s R k else k s
@[vis] theorem then_typeParamsOf (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (typeParamsOf W node s) R k ↔ TypeParamsOf W node s R (k ()) := by simp only [typeParamsOf, TypeParamsOf, vis]

/-- `visit_ClassDef`, :391-415. -/
def vClassDef (node : O) : M σ O Unit := do
  decorators W node
  fillP W (← W.cat (cs "class ") (← W.getattr node "name")) false
  typeParamsOf W node
  let bases ← W.getattr node "bases"
  let condition ← if ← W.truth bases then pure bases else W.getattr node "keywords"
  delimitIf W "(" ")" (← W.truth condition) do
    let comma ← commaLoop W node "bases" false
    let _ ← commaLoop W node "keywords" comma
  block W none (docBody W node)
def SClassDef (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let rest (c : O) (s : US σ O) : Prop :=
    Then (W.truth c s) R fun b s => Commas W node "bases" false (s.txtIf W (b = true) "(") R fun comma s =>
    Commas W node "keywords" comma s R fun _ s => DocBody W node ((s.txtIf W (b = true) ")").opened W none) R fun s => Done R s.back
  Decorators W node s R fun s => Then (W.getattr node "name" s) R fun v s => Then (W.cat (cs "class ") v s) R fun t s =>
  TypeParamsOf W node (s.lineP W false t) R fun s => Then (W.getattr node "bases" s) R fun bases s => Then (W.truth bases s) R fun b s =>
  if b then rest bases s else Then (W.getattr node "keywords" s) R rest

/-- `_function_helper(node, fill_suffix)`, :423-438. -/
def functionHelper (suffix : String) (node : O) : M σ O Unit := do
  decorators W node
  fillP W (← W.cat (cs (suffix ++ " ")) (← W.getattr node "name")) false
  typeParamsOf W node
  delimit W "(" ")" (child W node "args")
  if ← has W node "returns" then
    wr W " -> "
    child W node "returns"
  let extra ← typeComment W node
  block W extra (docBody W node)
def SFunctionHelper (suffix : String) (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Decorators W node s R fun s => Then (W.getattr node "name" s) R fun v s => Then (W.cat (cs (suffix ++ " ")) v s) R fun t s =>
  TypeParamsOf W node (s.lineP W false t) R fun s => Child W node "args" (s.txt W "(") R fun s =>
  Opt W " -> " node "returns" (s.txt W ")") R fun s => TypeComment W node s R fun extra s =>
  DocBody W node (s.opened W extra) R fun s => Done R s.back
/-- `visit_FunctionDef`, :417-418, and `visit_AsyncFunctionDef`, :420-421. -/
def vFunctionDef (node : O) : M σ O Unit := functionHelper W "def" node
def vAsyncFunctionDef (node : O) : M σ O Unit := functionHelper W "async def" node

/-! ### f-strings and t-strings -/

/-- `visit(node)`, :189-194: the text. -/
def visit (node : O) : M σ O PStr := do
  modS (·.newBuf)
  W.traverse node
  let s ← getS
  W.join s.source
def SVisit (node : O) (s : US σ O) (R : Out (US σ O) O PStr) : Prop :=
  Then (W.traverse node s.newBuf) R fun _ s => R = W.join s.source s

/-- `__init__()`, :54-60. -/
def init : M σ O Unit := do
  modS (·.newBuf)
  modS fun s => { s with prec := [] }
  modS fun s => { s with ign := [] }
  modS fun s => { s with indent := 0 }
  modS fun s => { s with star := false }
  modS fun s => { s with inter := false }

/-- An object of the class before `__init__`, which has no attributes yet: the values here are never read. -/
def US.blank (x : σ) : US σ O := ⟨[], 0, [], [], 0, false, false, x⟩

/-- `_unparse_interpolation_value(inner)`, :656-659: another unparser with its own attributes, `self` stays as it is. -/
def unparseValue (inner : O) : M σ O PStr := fun s =>
  let r := (do
    init
    setPrecedence W (next pTest) [inner]
    visit W inner : M σ O PStr) (US.blank s.ext)
  (r.1, { s with ext := r.2.ext })
/-- The outcome of `_unparse_interpolation_value(inner)`: the text that a new unparser gives for `inner`, at the precedence above a
lambda. -/
def SUnparseValue (inner : O) (s : US σ O) (R : Out (US σ O) O PStr) : Prop :=
  ∃ r, SetPrec W pOr r (fun s => SVisit W inner s r) [inner] (US.fresh s.ext) ∧ R = (r.1, { s with ext := r.2.ext })

/-- `_write_interpolation(node, use_str_attr)`, :661-675. -/
def writeInterpolation (useStr : Bool) (node : O) : M σ O Unit := delimit W "{" "}" do
  let expr ← if useStr then W.getattr node "str" else do pure (W.str (← unparseValue W (← W.getattr node "value")))
  wrIf W (← W.truth (← W.startswith expr (cs "{"))) " "
  write [expr]
  if ← W.neInt (← W.getattr node "conversion") (-1) then wrP W (cs "!" ++ (← W.chr (← W.getattr node "conversion")))
  if ← has W node "format_spec" then
    wr W ":"
    W.inner (← W.getattr node "format_spec") true
/-- `{`, the expression, with a space before it if it begins with a brace, `!` and the conversion if that is not -1, `:` and the
format spec if there is one, and `}`. -/
def SInterpolation (useStr : Bool) (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  let close (s : US σ O) : Prop := Done R (s.txt W "}")
  let spec (s : US σ O) : Prop := Has W node "format_spec" s R fun b s =>
    if b then Then (W.getattr node "format_spec" (s.txt W ":")) R fun f s => Then (W.inner f true s) R fun _ s => close s else close s
  let rest (expr : O) (s : US σ O) : Prop :=
    Then (W.startswith expr (cs "{") s) R fun b s => Then (W.truth b s) R fun b s =>
    Then (W.getattr node "conversion" ((s.txtIf W (b = true) " ").put [expr])) R fun c s => Then (W.neInt c (-1) s) R fun b s =>
    if b then Then (W.getattr node "conversion" s) R fun c s => Then (W.chr c s) R fun t s => spec (s.put [W.str (cs "!" ++ t)])
    else spec s
  if useStr then Then (W.getattr node "str" (s.txt W "{")) R rest
  else Then (W.getattr node "value" (s.txt W "{")) R fun v s => ∃ r, SUnparseValue W v s r ∧ Then r R fun t s => rest (W.str t) s

/-- `visit_FormattedValue`, :677-678, and `visit_Interpolation`, :680-682. -/
def vFormattedValue (node : O) : M σ O Unit := writeInterpolation W false node
def vInterpolation (node : O) : M σ O Unit := do writeInterpolation W (!W.isNone (← W.getattr node "str")) node
def SFormattedValue (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop := SInterpolation W false node s R
/-- The `str` as it is, unless it is `None`. -/
def SInterp (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "str" s) R fun v s => SInterpolation W (!W.isNone v) node s R

/-- `_write_ftstring(values, prefix)`, :618-627. -/
def writeFt (pre : String) (values : O) : M σ O Unit := do
  wr W pre
  let parts ← forIn_ W values (fun parts value => do
    let buffer ← buffered (W.inner value false)
    let t ← W.join buffer
    let c ← W.isinst value ["Constant"]
    return parts ++ [(t, c)]) []
  ftstringHelper W parts
/-- The prefix, and `ftOf` of the texts that `_write_ftstring_inner` writes for the values, each in a list of its own, a `Constant`
as a constant part. -/
def SWriteFt (pre : String) (values : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  ForIn W values (s.txt W pre) R (fun parts v s again => Then (W.inner v false s.newBuf) R fun _ s' =>
    Then (W.join (s'.bufs.getD s.bufs.length []) { s' with cur := s.cur }) R fun t s => Then (W.isinst v ["Constant"] s) R fun c s =>
    again (parts ++ [(t, c)]) s) [] fun parts s =>
  match ftOf parts with
  | .ok t => Done R (s.put [W.str t])
  | .error e => R = (.error (.py e), s)
/-- `visit_JoinedStr`, :629-630, and `visit_TemplateStr`, :632-633. -/
def vJoinedStr (node : O) : M σ O Unit := do writeFt W "f" (← W.getattr node "values")
def vTemplateStr (node : O) : M σ O Unit := do writeFt W "t" (← W.getattr node "values")
def SJoinedStr (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "values" s) R fun v s => SWriteFt W "f" v s R
def STemplateStr (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.getattr node "values" s) R fun v s => SWriteFt W "t" v s R

/-- `_write_ftstring_inner(node, is_format_spec)`, :635-654, as in `innerP` of AnyObj.lean. -/
def innerBody (node : O) (spec : Bool) : M σ O Unit := do
  if ← W.isinst node ["JoinedStr"] then
    forIn_ W (← W.getattr node "values") (fun _ x => W.inner x spec) ()
  else if ← (do if ← W.isinst node ["Constant"] then W.isinst (← W.getattr node "value") ["str"] else pure false) then
    let v ← W.replace (← W.getattr node "value") (cs "{") (cs "{{")
    let v ← W.replace v (cs "}") (cs "}}")
    let v ← if spec then do
        let v ← W.replace v (cs "\\") (cs "\\\\")
        let v ← W.replace v (cs "'") (cs "\\'")
        let v ← W.replace v (cs "\"") (cs "\\\"")
        W.replace v (cs "\n") (cs "\\n")
      else pure v
    write [v]
  else if ← W.isinst node ["FormattedValue"] then vFormattedValue W node
  else if ← W.isinst node ["Interpolation"] then vInterpolation W node
  else raise (.py (.valueError "~Unexpected node inside JoinedStr"))

/-- `traverse(node)`, :179-184. -/
def traverse (node : O) : M σ O Unit := do
  if ← W.isinst node ["list"] then forIn_ W node (fun _ item => W.traverse item) ()
  else W.nvisit node
def STraverse (node : O) (s : US σ O) (R : Out (US σ O) O Unit) : Prop :=
  Then (W.isinst node ["list"] s) R fun b s =>
  if b then ForIn W node s R (fun _ x s again => Then (W.traverse x s) R again) () fun _ s => Done R s
  else R = W.nvisit node s

/-! ### Proofs -/

local macro "steps" "[" f:ident "," S:ident "]" : tactic =>
  `(tactic| (intro σ O W node s R; rw [done_iff]; simp only [$f:ident, $S:ident, vis, SetPrec, ChildAt, Opt, exists_eq_left, ite_true, ite_false,
    Bool.false_eq_true]))

theorem dictItem_iff (x : O) (s : US σ O) (r : Out (US σ O) O Unit) : DictItem W x s r ↔ r = dictItem W x s := by
  simp only [DictItem, dictItem, vis, SetPrec]
theorem const_iff (x : O) (s : US σ O) (r : Out (US σ O) O Unit) : r = writeConstant W x s ↔ Const W x s r (Done r) := by
  rw [done_iff]; simp only [vis]

theorem interpolation_iff (b : Bool) (node : O) (s : US σ O) (R : Out (US σ O) O Unit) :
    SInterpolation W b node s R ↔ R = writeInterpolation W b node s := by
  have h (v : O) (s : US σ O) (r : Out (US σ O) O PStr) : SUnparseValue W v s r ↔ r = unparseValue W v s := by
    have h' (r : Out (US σ O) O PStr) : SetPrec W pOr r (fun s => SVisit W v s r) [v] (US.fresh s.ext) ↔
        r = (do
          init
          setPrecedence W (next pTest) [v]
          visit W v : M σ O PStr) (US.blank s.ext) := by
      simp only [init, visit, SVisit, vis, SetPrec]; rfl
    simp only [SUnparseValue, h', exists_eq_left]; rfl
  rw [done_iff]
  cases b <;> simp only [SInterpolation, writeInterpolation, vis, h, exists_eq_left, ite_true, ite_false, Bool.false_eq_true]

@[vis] theorem then_ftstringHelper (parts : List (PStr × Bool)) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (ftstringHelper W parts s) R k ↔ match ftOf parts with
      | .ok t => k () (s.put [W.str t])
      | .error e => R = (.error (.py e), s) := by
  rw [ftstringHelper_run]; cases ftOf parts <;> simp only [then_ok, then_error]
theorem writeFt_iff (p : String) (v : O) (s : US σ O) (R : Out (US σ O) O Unit) :
    SWriteFt W p v s R ↔ R = writeFt W p v s := by
  rw [done_iff]; simp only [SWriteFt, writeFt, vis]

theorem interp_is : Exactly vInterpolation SInterp := by
  steps [vInterpolation, SInterp]; simp only [interpolation_iff, then_done]
theorem typeParams_is : Exactly typeParams STypeParams := by
  intro σ O W node s R; rw [done_iff]; simp only [STypeParams, vis]
theorem writeDocstring_is : Exactly writeDocstring SDocstring := by
  intro σ O W node s R; rw [done_iff]; simp only [SDocstring, vis]
theorem docBody_is : Exactly docBody SDocBody := by
  intro σ O W node s R; rw [done_iff]; simp only [SDocBody, vis]
theorem traverse_is : Exactly traverse STraverse := by steps [traverse, STraverse]; simp only [then_done]
theorem functionHelper_is (t : String) : Exactly (fun W => functionHelper W t) (fun W => SFunctionHelper W t) := by
  steps [functionHelper, SFunctionHelper]
theorem functionType_is : Exactly vFunctionType SFunctionType := by steps [vFunctionType, SFunctionType]
theorem namedExpr_is : Exactly vNamedExpr SNamedExpr := by steps [vNamedExpr, SNamedExpr]
theorem await_is : Exactly vAwait SAwait := by steps [vAwait, SAwait]
theorem yield_is : Exactly vYield SYield := by steps [vYield, SYield]
theorem yieldFrom_is : Exactly vYieldFrom SYieldFrom := by steps [vYieldFrom, SYieldFrom]
theorem name_is : Exactly vName SName := by steps [vName, SName]
theorem constant_is : Exactly vConstant SConstant := by
  steps [vConstant, SConstant]; simp only [const_iff]
theorem matchSingleton_is : Exactly vMatchSingleton SMatchSingleton := by steps [vMatchSingleton, SMatchSingleton]
theorem list_is : Exactly vList SList := by steps [vList, SList]
theorem listComp_is : Exactly vListComp SListComp := by steps [vListComp, SListComp]
theorem generatorExp_is : Exactly vGeneratorExp SGeneratorExp := by steps [vGeneratorExp, SGeneratorExp]
theorem setComp_is : Exactly vSetComp SSetComp := by steps [vSetComp, SSetComp]
theorem dictComp_is : Exactly vDictComp SDictComp := by steps [vDictComp, SDictComp]
theorem comprehension_is : Exactly vComprehension SComprehension := by steps [vComprehension, SComprehension]
theorem ifExp_is : Exactly vIfExp SIfExp := by steps [vIfExp, SIfExp]
theorem set_is : Exactly vSet SSet := by steps [vSet, SSet]
theorem dict_is : Exactly vDict SDict := by
  steps [vDict, SDict]; simp only [dictItem_iff]
theorem tuple_is : Exactly vTuple STuple := by steps [vTuple, STuple]
theorem unaryOp_is : Exactly vUnaryOp SUnaryOp := by
  steps [vUnaryOp, SUnaryOp]
  refine then_congr fun o s => then_congr fun c s => ?_
  rcases Classical.em (c ∈ ["Invert", "Not", "UAdd", "USub"]) with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [Look, List.lookup, unops, unopTable, unopPrec, pNot, pFactor, US.txtIf] <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [Look, List.lookup_cons, beq_eq_false_iff_ne.2, h, unops, unopTable, unopPrec, pNot, pFactor, US.txtIf]
theorem binOp_is : Exactly vBinOp SBinOp := by
  steps [vBinOp, SBinOp]
  refine then_congr fun o s => then_congr fun c s => ?_
  rcases Classical.em (c ∈ ["Add", "Sub", "Mult", "MatMult", "Div", "Mod", "LShift", "RShift", "BitOr", "BitXor", "BitAnd", "FloorDiv", "Pow"]) with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Look, List.lookup, binops, binopTable, binopPrec, binopRassoc, next_eq, pNext, pArith, pTerm, pShift, pBor, pBxor, pBand,
      pPower, pFactor, pAwait, pAtom] <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [Look, List.lookup_cons, beq_eq_false_iff_ne.2, h, binops, binopTable, binopPrec]
theorem compare_is : Exactly vCompare SCompare := by steps [vCompare, SCompare]
theorem boolOp_is : Exactly vBoolOp SBoolOp := by
  steps [vBoolOp, SBoolOp]; simp only [next_eq]
  refine then_congr fun o s => then_congr fun c s => ?_
  rcases Classical.em (c ∈ ["And", "Or"]) with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl <;> simp [Look, List.lookup, boolTable, boolPrec]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [Look, List.lookup_cons, beq_eq_false_iff_ne.2, h, boolTable, boolPrec]
theorem attribute_is : Exactly vAttribute SAttribute := by steps [vAttribute, SAttribute]
theorem call_is : Exactly vCall SCall := by steps [vCall, SCall]
theorem subscript_is : Exactly vSubscript SSubscript := by steps [vSubscript, SSubscript]
theorem starred_is : Exactly vStarred SStarred := by steps [vStarred, SStarred]
theorem ellipsis_is : Exactly vEllipsis SEllipsis := by steps [vEllipsis, SEllipsis]
theorem slice_is : Exactly vSlice SSlice := by steps [vSlice, SSlice]
theorem arg_is : Exactly vArg SArg := by steps [vArg, SArg]
theorem arguments_is : Exactly vArguments SArguments := by
  steps [vArguments, SArguments]; simp only [argPass, vis]
theorem keyword_is : Exactly vKeyword SKeyword := by steps [vKeyword, SKeyword]
theorem lambda_is : Exactly vLambda SLambda := by steps [vLambda, SLambda]
theorem matchValue_is : Exactly vMatchValue SMatchValue := by steps [vMatchValue, SMatchValue]
theorem matchSequence_is : Exactly vMatchSequence SMatchSequence := by steps [vMatchSequence, SMatchSequence]
theorem matchStar_is : Exactly vMatchStar SMatchStar := by steps [vMatchStar, SMatchStar]
theorem matchMapping_is : Exactly vMatchMapping SMatchMapping := by steps [vMatchMapping, SMatchMapping]
theorem matchClass_is : Exactly vMatchClass SMatchClass := by steps [vMatchClass, SMatchClass]
theorem matchAs_is : Exactly vMatchAs SMatchAs := by steps [vMatchAs, SMatchAs]
theorem matchOr_is : Exactly vMatchOr SMatchOr := by steps [vMatchOr, SMatchOr]
theorem typeVar_is : Exactly vTypeVar STypeVar := by steps [vTypeVar, STypeVar]
theorem typeVarTuple_is : Exactly vTypeVarTuple STypeVarTuple := by steps [vTypeVarTuple, STypeVarTuple]
theorem paramSpec_is : Exactly vParamSpec SParamSpec := by steps [vParamSpec, SParamSpec]
theorem typeAlias_is : Exactly vTypeAlias STypeAlias := by steps [vTypeAlias, STypeAlias]
theorem module_is : Exactly vModule SModule := by
  intro σ O W node s R; rw [done_iff]
  simp only [vModule, SModule, vis, docBody_is σ O W node, exists_eq_left, finallyS_run, then_done]
theorem interactive_is : Exactly vInteractive SInteractive := by
  intro σ O W node s R; rw [done_iff]
  simp only [vInteractive, SInteractive, vis, docBody_is σ O W node, exists_eq_left, finallyS_run, then_done]
theorem classDef_is : Exactly vClassDef SClassDef := by steps [vClassDef, SClassDef]
theorem formattedValue_is : Exactly vFormattedValue SFormattedValue := by
  intro σ O W node s R; simp only [vFormattedValue, SFormattedValue, interpolation_iff]
theorem joinedStr_is : Exactly vJoinedStr SJoinedStr := by
  steps [vJoinedStr, SJoinedStr]; simp only [writeFt_iff, then_done]
theorem templateStr_is : Exactly vTemplateStr STemplateStr := by
  steps [vTemplateStr, STemplateStr]; simp only [writeFt_iff, then_done]

end
end PyLean.PyGrammar.Unparse.Vis
