import PyLean.PyGrammar.Unparse.CVis.Strings
import PyLean.PyGrammar.Unparse.Vis.Tree

/-! A `World` in which the bodies of CVis/ run on the trees of Vis/Tree.lean: the writers are texts by number, and an error indicator
that is set without a failure is kept beside them. -/

namespace PyLean.PyGrammar.Unparse.CVis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)
open Vis (V)

structure St where
  bufs : List PStr := []
  /-- The error indicator. -/
  pending : Bool := false

abbrev CM := JM St V

def field (as : List (String × V)) (n : String) : V := (as.lookup n).getD .none
def opt : V → Option V
  | .none => none
  | v => some v
def seq : V → List V
  | .list xs => xs
  | _ => []
def int : V → Int
  | .int i => i
  | .bool b => if b then 1 else 0
  | _ => 0
def cls : V → String
  | .node _ c _ _ => c
  | _ => ""
/-- The numbers of the enums, Include/internal/pycore_ast.h:23-32. -/
def opNum (v : V) : Int :=
  (([("And", 1), ("Or", 2), ("Add", 1), ("Sub", 2), ("Mult", 3), ("MatMult", 4), ("Div", 5), ("Mod", 6), ("Pow", 7), ("LShift", 8),
    ("RShift", 9), ("BitOr", 10), ("BitXor", 11), ("BitAnd", 12), ("FloorDiv", 13), ("Invert", 1), ("Not", 2), ("UAdd", 3), ("USub", 4),
    ("Eq", 1), ("NotEq", 2), ("Lt", 3), ("LtE", 4), ("Gt", 5), ("GtE", 6), ("Is", 7), ("IsNot", 8), ("In", 9), ("NotIn", 10)] :
    List (String × Int)).lookup (cls v)).getD 0

def argOf : V → Arg V V
  | .node _ _ as _ => ⟨field as "arg", opt (field as "annotation")⟩
  | _ => ⟨.none, none⟩
def argsOf : V → Args V V
  | .node _ _ as _ => ⟨(seq (field as "posonlyargs")).map argOf, (seq (field as "args")).map argOf, (opt (field as "vararg")).map argOf,
    (seq (field as "kwonlyargs")).map argOf, (seq (field as "kw_defaults")).map opt, (opt (field as "kwarg")).map argOf, seq (field as "defaults")⟩
  | _ => ⟨[], [], none, [], [], none, []⟩
def compOf : V → Comp V
  | .node _ _ as _ => ⟨field as "target", field as "iter", seq (field as "ifs"), int (field as "is_async") != 0⟩
  | _ => ⟨.none, .none, [], false⟩
def kwOf : V → Kw V V
  | .node _ _ as _ => ⟨opt (field as "arg"), field as "value"⟩
  | _ => ⟨none, .none⟩

def nodeOf : V → Node V V
  | .node _ c as _ =>
    let f := field as
    let gens := (seq (f "generators")).map compOf
    match c with
    | "BoolOp" => .boolOp (opNum (f "op")) (seq (f "values"))
    | "NamedExpr" => .namedExpr (f "target") (f "value")
    | "BinOp" => .binOp (f "left") (opNum (f "op")) (f "right")
    | "UnaryOp" => .unaryOp (opNum (f "op")) (f "operand")
    | "Lambda" => .lambda (argsOf (f "args")) (f "body")
    | "IfExp" => .ifExp (f "test") (f "body") (f "orelse")
    | "Dict" => .dict ((seq (f "keys")).map opt) (seq (f "values"))
    | "Set" => .set (seq (f "elts"))
    | "ListComp" => .listComp (f "elt") gens
    | "SetComp" => .setComp (f "elt") gens
    | "DictComp" => .dictComp (f "key") (opt (f "value")) gens
    | "GeneratorExp" => .generatorExp (f "elt") gens
    | "Await" => .await (f "value")
    | "Yield" => .yield (opt (f "value"))
    | "YieldFrom" => .yieldFrom (f "value")
    | "Compare" => .compare (f "left") ((seq (f "ops")).map opNum) (seq (f "comparators"))
    | "Call" => .call (f "func") (seq (f "args")) ((seq (f "keywords")).map kwOf)
    | "FormattedValue" => .formattedValue (f "value") (int (f "conversion")) (opt (f "format_spec"))
    | "Interpolation" => .interpolation (f "value") (f "str") (int (f "conversion")) (opt (f "format_spec"))
    | "JoinedStr" => .joinedStr (seq (f "values"))
    | "TemplateStr" => .templateStr (seq (f "values"))
    | "Constant" => .constant (f "value") (opt (f "kind"))
    | "Attribute" => .attribute (f "value") (f "attr")
    | "Subscript" => .subscript (f "value") (f "slice")
    | "Starred" => .starred (f "value")
    | "Name" => .name (f "id")
    | "List" => .list (seq (f "elts"))
    | "Tuple" => .tuple (seq (f "elts"))
    | "Slice" => .slice (opt (f "lower")) (opt (f "upper")) (opt (f "step"))
    | _ => .other 0
  | _ => .other 0

def put (w : Nat) (t : PStr) : CM Unit := fun s => (.ok (), { s with bufs := s.bufs.modify w (· ++ t) })
def reprC (v : V) : CM PStr :=
  match v.repr with
  | some t => pure t
  | none => match v with
    | .int _ => raise (.py (.valueError intReprLimit))
    | _ => raise .fuel
def notStr (v : V) : Bool := match v with
  | .str _ => false
  | _ => true

def ops (ex : Nat → V → Int → CM Unit) (el : Nat → V → Bool → CM Unit) (co : Nat → V → CM Unit) : World St Nat V V where
  node := nodeOf
  wchar w c := put w [c]
  wutf8 w t := put w (cs t)
  wstr w o := do match o with
    | .str t => put w t
    | o => put w (← reprC o)
  create := fun s => (.ok s.bufs.length, { s with bufs := s.bufs ++ [[]] })
  finish w := fun s => (.ok (.str (s.bufs.getD w [])), s)
  discard _ s := s
  repr o := do return .str (← reprC o)
  replace o a b := match o with
    | .str t => pure (.str (Any.strReplace (cs a) (cs b) t))
    | o => raise (.py (.typeError s!"must be str, not {o.typeName}"))
  findBrace o s := match o with
    | .str t => (if t.headD 0 = 123 then 0 else -1, s)
    | _ => (-2, { s with pending := true })
  isInfFloat o := match o with | .float b => b &&& 0x7FFFFFFFFFFFFFFF == 0x7FF0000000000000 | _ => false
  isComplex o := match o with | .complex _ _ => true | _ => false
  isLong o := match o with | .int _ => true | _ => false
  isEllipsis o := match o with | .dots => true | _ => false
  items o := match o with | .tuple xs => some xs | _ => none
  expr := ex
  elem := el
  const := co

def tree : Nat → World St Nat V V
  | 0 => ops (fun _ _ _ => raise .fuel) (fun _ _ _ => raise .fuel) fun _ _ => raise .fuel
  | n + 1 =>
    let W := tree n
    ops (aExpr W) (fstringElement W) (aConstant W)

/-- `_PyAST_ExprAsUnicode(e)`. -/
def unparse (depth : Nat) (e : V) : Out St V V := pyAstExprAsUnicode (tree depth) e {}

end PyLean.PyGrammar.Unparse.CVis
