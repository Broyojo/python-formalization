import PyLean.PyGrammar.Unparse.Vis.Helpers
import PyLean.PyGrammar.Unparse.Vis.Tree

/-! Wrong versions of visitors, each refuted by the statement about the visitor: on a tree its text is another one. -/

namespace PyLean.PyGrammar.Unparse.Vis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)

abbrev Body := {σ O : Type} → World σ O → O → M σ O Unit
abbrev Spec := {σ O : Type} → World σ O → O → US σ O → Out (US σ O) O Unit → Prop

/-- The parts of the source after `g` on the tree `v`. -/
def shown (g : Body) (v : V) (s : US Ext V) : List PStr :=
  (g (tree 40 6) v s).2.source.map fun
    | .str t => t
    | _ => []
theorem refute {f g : Body} {S : Spec} (h : Exactly f S) (v : V) (s : US Ext V) (ne : shown f v s ≠ shown g v s) : ¬Exactly g S := by
  intro h'
  have e := (h' Ext V (tree 40 6) v s _).1 ((h Ext V (tree 40 6) v s _).2 rfl)
  exact ne (by unfold shown; rw [e])

def s0 : US Ext V := US.fresh {}
/-- A new unparser with the precedence `p` for `v`. -/
def at_ (p : Nat) (v : V) : US Ext V := { s0 with prec := [(v, p)] }

def nd (i : Nat) (c : String) (attrs : List (String × V)) : V := .node i c (("lineno", .int 1) :: attrs) (attrs.map (·.1))
def nm (i : Nat) (t : String) : V := nd i "Name" [("id", .str (cs t))]
def num (i : Nat) (n : Int) : V := nd i "Constant" [("value", .int n), ("kind", .none)]
def op (c : String) : V := nd 90 c []
def a : V := nm 1 "a"
def b : V := nm 2 "b"
def c : V := nm 3 "c"
def bin (i : Nat) (o : String) (l r : V) : V := nd i "BinOp" [("left", l), ("op", op o), ("right", r)]
def ps : V := .list [nd 80 "Pass" []]

variable {σ O : Type}

/-- `return ` with a space always. -/
def wReturn (W : World σ O) (node : O) : M σ O Unit := do
  fill W "return "
  if ← has W node "value" then child W node "value"
theorem wReturn_refuted : ¬Exactly wReturn SReturn :=
  refute return_is (nd 5 "Return" [("value", .none)]) s0 (by decide +kernel)

/-- `import` for a lazy import too. -/
def wImport (W : World σ O) (node : O) : M σ O Unit := do
  fill W "import "
  sepField W ", " node "names"
theorem wImport_refuted : ¬Exactly wImport SImport :=
  refute import_is (nd 5 "Import" [("names", .list []), ("is_lazy", .int 1)]) s0 (by decide +kernel)

/-- The targets with the precedence they have. -/
def wAssign (W : World σ O) (node : O) : M σ O Unit := do
  fill W ""
  forIn_ W (← W.getattr node "targets") (fun _ target => do
    W.traverse target
    wr W " = ") ()
  child W node "value"
  let t ← typeComment W node
  if t.getD [] != [] then wrP W (t.getD [])
def tup (i : Nat) (xs : List V) : V := nd i "Tuple" [("elts", .list xs)]
theorem wAssign_refuted : ¬Exactly wAssign SAssign :=
  refute assign_is (nd 5 "Assign" [("targets", .list [tup 6 [a, b]]), ("value", c), ("type_comment", .none)]) s0 (by decide +kernel)

/-- `except` in a `try ... except*` too. -/
def wHandler (W : World σ O) (node : O) : M σ O Unit := do
  modS fun s => { s with star := false }
  vExceptHandler W node
theorem wHandler_refuted : ¬Exactly wHandler SExceptHandler :=
  refute exceptHandler_is (nd 5 "ExceptHandler" [("type", a), ("name", .none), ("body", ps)]) { s0 with star := true } (by decide +kernel)

/-- `else` with an `if` in it, and no `elif`. -/
def wIf (W : World σ O) (node : O) : M σ O Unit := do
  fill W "if " false
  child W node "test"
  blockField W none node "body"
  if ← has W node "orelse" then
    fill W "else" false
    blockField W none node "orelse"
def if_ (i : Nat) (t : V) (e : List V) : V := nd i "If" [("test", t), ("body", ps), ("orelse", .list e)]
theorem wIf_refuted : ¬Exactly wIf SIf := refute if_is (if_ 5 a [if_ 6 b []]) s0 (by decide +kernel)

/-- The right operand at the precedence of the operator: `a - (b - c)` without its parentheses. -/
def wBinOp (W : World σ O) (node : O) : M σ O Unit := do
  let operator ← lookup binopTable (← opName W node)
  let p ← lookup binopPrec operator
  requireParens W p node do
    setField W p node "left"
    child W node "left"
    wr W (" " ++ operator ++ " ")
    setField W p node "right"
    child W node "right"
theorem wBinOp_refuted : ¬Exactly wBinOp SBinOp := refute binOp_is (bin 5 "Sub" a (bin 6 "Sub" b c)) s0 (by decide +kernel)
/-- The power as left-associative as the others: `(a ** b) ** c` without its parentheses. -/
def wPow (W : World σ O) (node : O) : M σ O Unit := do
  let operator ← lookup binopTable (← opName W node)
  let p ← lookup binopPrec operator
  requireParens W p node do
    setField W p node "left"
    child W node "left"
    wr W (" " ++ operator ++ " ")
    setField W (next p) node "right"
    child W node "right"
theorem wPow_refuted : ¬Exactly wPow SBinOp := refute binOp_is (bin 5 "Pow" (bin 6 "Pow" a b) c) s0 (by decide +kernel)

/-- No space after `not`. -/
def wUnaryOp (W : World σ O) (node : O) : M σ O Unit := do
  let operator ← lookup unopTable (← opName W node)
  let p ← lookup unopPrec operator
  requireParens W p node do
    wr W operator
    setField W p node "operand"
    child W node "operand"
theorem wUnaryOp_refuted : ¬Exactly wUnaryOp SUnaryOp :=
  refute unaryOp_is (nd 5 "UnaryOp" [("op", op "Not"), ("operand", a)]) s0 (by decide +kernel)

/-- Every operand one level above the operator. -/
def wBoolOp (W : World σ O) (node : O) : M σ O Unit := do
  let operator ← lookup boolTable (← opName W node)
  let p ← lookup boolPrec operator
  requireParens W p node do
    interleave W (wr W (" " ++ operator ++ " ")) (fun _ x => do
      setPrecedence W (next p) [x]
      W.traverse x) (← W.getattr node "values") ()
def bool_ (i : Nat) (o : String) (xs : List V) : V := nd i "BoolOp" [("op", op o), ("values", .list xs)]
theorem wBoolOp_refuted : ¬Exactly wBoolOp SBoolOp :=
  refute boolOp_is (bool_ 5 "Or" [a, bool_ 6 "And" [b, c]]) s0 (by decide +kernel)

/-- No comma after a single element. -/
def wTuple (W : World σ O) (node : O) : M σ O Unit := do
  let c ← if (← W.len (← W.getattr node "elts")) = 0 then pure true else do pure (decide ((← getPrecedence W node) > pTuple))
  delimitIf W "(" ")" c do sepField W ", " node "elts"
theorem wTuple_refuted : ¬Exactly wTuple STuple := refute tuple_is (tup 5 [a]) s0 (by decide +kernel)
/-- No parentheses for an empty one that needs none by its precedence. -/
def wTuple0 (W : World σ O) (node : O) : M σ O Unit := do
  requireParens W pTuple node do itemsView W W.traverse (← W.getattr node "elts")
theorem wTuple0_refuted : ¬Exactly wTuple0 STuple := refute tuple_is (tup 5 []) (at_ pTuple (tup 5 [])) (by decide +kernel)

/-- `{}` for an empty set. -/
def wSet (W : World σ O) (node : O) : M σ O Unit := delimit W "{" "}" (sepField W ", " node "elts")
theorem wSet_refuted : ¬Exactly wSet SSet := refute set_is (nd 5 "Set" [("elts", .list [])]) s0 (by decide +kernel)

/-- `1.real` for the attribute of an `int`. -/
def wAttribute (W : World σ O) (node : O) : M σ O Unit := do
  setField W pAtom node "value"
  child W node "value"
  wr W "."
  writeField W node "attr"
theorem wAttribute_refuted : ¬Exactly wAttribute SAttribute :=
  refute attribute_is (nd 5 "Attribute" [("value", num 6 1), ("attr", .str (cs "real"))]) s0 (by decide +kernel)

/-- No comma between the arguments and the keywords. -/
def wCall (W : World σ O) (node : O) : M σ O Unit := do
  setField W pAtom node "func"
  child W node "func"
  delimit W "(" ")" do
    let _ ← commaLoop W node "args" false
    let _ ← commaLoop W node "keywords" false
theorem wCall_refuted : ¬Exactly wCall SCall := refute call_is
  (nd 5 "Call" [("func", a), ("args", .list [b]), ("keywords", .list [nd 6 "keyword" [("arg", .none), ("value", c)]])]) s0 (by decide +kernel)

/-- `a[(b, c)]` for `a[b, c]`. -/
def wSubscript (W : World σ O) (node : O) : M σ O Unit := do
  setField W pAtom node "value"
  child W node "value"
  delimit W "[" "]" (child W node "slice")
theorem wSubscript_refuted : ¬Exactly wSubscript SSubscript :=
  refute subscript_is (nd 5 "Subscript" [("value", a), ("slice", tup 6 [b, c])]) s0 (by decide +kernel)

/-- `**a or b` in a dict without parentheses. -/
def wDict (W : World σ O) (node : O) : M σ O Unit := delimit W "{" "}" do
  let z ← W.zip false (← W.getattr node "keys") (← W.getattr node "values")
  interleave W (wr W ", ") (fun _ x => do
    let (k, v) ← W.unpack2 x
    if W.isNone k then wr W "**" else do
      W.traverse k
      wr W ": "
    W.traverse v) z ()
theorem wDict_refuted : ¬Exactly wDict SDict :=
  let d := bool_ 6 "Or" [a, b]
  refute dict_is (nd 5 "Dict" [("keys", .list [.none]), ("values", .list [d])]) (at_ pTest d) (by decide +kernel)

/-- A space after `lambda` without arguments. -/
def wLambda (W : World σ O) (node : O) : M σ O Unit := requireParens W pTest node do
  wr W "lambda "
  child W node "args"
  wr W ": "
  setField W pTest node "body"
  child W node "body"
def args0 (pos args dflts kwonly : List V) : V := nd 70 "arguments" [("posonlyargs", .list pos), ("args", .list args), ("vararg", .none),
  ("kwonlyargs", .list kwonly), ("kw_defaults", .list (kwonly.map fun _ => .none)), ("kwarg", .none), ("defaults", .list dflts)]
theorem wLambda_refuted : ¬Exactly wLambda SLambda :=
  refute lambda_is (nd 5 "Lambda" [("args", args0 [] [] [] []), ("body", a)]) s0 (by decide +kernel)

/-- The normal arguments alone, without `/` and what comes after them. -/
def wArguments (W : World σ O) (node : O) : M σ O Unit := do
  let all ← W.add (← W.getattr node "posonlyargs") (← W.getattr node "args")
  interleave W (wr W ", ") (fun _ x => W.traverse x) all ()
def arg (i : Nat) (t : String) : V := nd i "arg" [("arg", .str (cs t)), ("annotation", .none)]
theorem wArguments_refuted : ¬Exactly wArguments SArguments := refute arguments_is (args0 [arg 5 "x"] [] [] []) s0 (by decide +kernel)
/-- `*` only for a `vararg`. -/
theorem noStar_refuted : ¬Exactly (fun W node => vArguments { W with truth := fun _ => pure false } node) SArguments :=
  refute arguments_is (args0 [] [] [] [arg 5 "x"]) s0 (by decide +kernel)

/-- `for` for an asynchronous one too. -/
def wComprehension (W : World σ O) (node : O) : M σ O Unit := vComprehension { W with truth := fun _ => pure false } node
theorem wComprehension_refuted : ¬Exactly wComprehension SComprehension :=
  refute comprehension_is (nd 5 "comprehension" [("target", a), ("iter", b), ("ifs", .list []), ("is_async", .int 1)]) s0 (by decide +kernel)

/-- No comma before `**rest`. -/
def wMapping (W : World σ O) (node : O) : M σ O Unit := vMatchMapping { W with truth := fun _ => pure false } node
def mv (i : Nat) : V := nd i "MatchValue" [("value", num 60 1)]
theorem wMapping_refuted : ¬Exactly wMapping SMatchMapping := refute matchMapping_is
  (nd 5 "MatchMapping" [("keys", .list [num 6 1]), ("patterns", .list [mv 7]), ("rest", .str (cs "r"))]) s0 (by decide +kernel)

/-- `a as b` without parentheses at a higher precedence. -/
def wMatchAs (W : World σ O) (node : O) : M σ O Unit := do
  if W.isNone (← W.getattr node "name") then wr W "_"
  else if W.isNone (← W.getattr node "pattern") then writeField W node "name"
  else
    setField W pBor node "pattern"
    child W node "pattern"
    wrP W (cs " as " ++ (← W.format (← W.getattr node "name")))
theorem wMatchAs_refuted : ¬Exactly wMatchAs SMatchAs :=
  let v := nd 5 "MatchAs" [("pattern", mv 7), ("name", .str (cs "b"))]
  refute matchAs_is v (at_ pBxor v) (by decide +kernel)

/-- No empty line and no `return` annotation. -/
def wFunction (W : World σ O) (node : O) : M σ O Unit := functionHelper { W with truth := fun _ => pure false } "def" node
theorem wFunction_refuted : ¬Exactly wFunction (fun W => SFunctionHelper W "def") := refute (functionHelper_is "def")
  (nd 5 "FunctionDef" [("name", .str (cs "f")), ("args", args0 [] [] [] []), ("body", ps), ("decorator_list", .list []), ("returns", a),
    ("type_comment", .none)]) s0 (by decide +kernel)

/-- `next` past the last member. -/
theorem wNext_refuted : ¬∀ p, 1 ≤ p → p ≤ pAtom → p + 1 = if p = pAtom then pAtom else p + 1 := fun h => absurd (h 18 (by decide) (by decide)) (by decide)

end PyLean.PyGrammar.Unparse.Vis
