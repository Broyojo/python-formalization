import PyLean.PyGrammar.Check.FoldHelpers

/-!
What the walkers of `Python/ast_preprocess.c` do, stated without the table `visits` and without fuel:
`Pre g S P e out ev` says that `out` is the preprocessed form of `e`, and that making it takes the steps
`ev`, in that order. One clause per node kind; each names the children walked, in order, and every
other field stands unchanged in the result.

`S` are the enclosing contexts and `P` the enclosing node kinds, innermost first. A step is a call of
`Py_EnterRecursiveCall` (the walkers of statements, expressions and patterns make one per node) or a
`SyntaxWarning` handed to the warnings machinery (`Ev`).

`WalkProof.lean` proves that `Pre` has exactly one result for every tree of ASDL shape and that the
walkers compute it.
-/

namespace PyLean.PyGrammar.Check

open PyLean

/-! ### Trees of ASDL shape -/

mutual
  /-- A node or scalar of ASDL type `b`: a constructor of that type with the fields the ASDL lists
  and, when its type has attributes, a location. -/
  def okOne (b : FieldBase) : Ast → Bool
    | .node c fs l => c.asdlType? == some b && okFields c.fields fs && (!c.hasLoc || l.isSome)
    | .ident _ => b == .identifier
    | .str _ => b == .string
    | .int _ => b == .int
    | .const _ => b == .constant
    | _ => false

  /-- A field `b`, `b?`, `b*` or `b?*`. An empty sequence is `.seq []`, also where C has a `NULL`
  one (`asdl_seq_LEN` of it is 0). -/
  def okField (b : FieldBase) (q : FieldQuant) : Ast → Bool
    | .null => q == .opt
    | .seq xs => (q == .seq && okList b false xs) || (q == .optSeq && okList b true xs)
    | .node c fs l => (q == .one || q == .opt) &&
        (c.asdlType? == some b && okFields c.fields fs && (!c.hasLoc || l.isSome))
    | .ident _ => (q == .one || q == .opt) && b == .identifier
    | .str _ => (q == .one || q == .opt) && b == .string
    | .int _ => (q == .one || q == .opt) && b == .int
    | .const _ => (q == .one || q == .opt) && b == .constant
    | .tok _ => false

  /-- The items of a sequence; `n` says whether `NULL` may be one. -/
  def okList (b : FieldBase) (n : Bool) : List Ast → Bool
    | [] => true
    | .null :: xs => n && okList b n xs
    | x :: xs => okOne b x && okList b n xs

  /-- The fields of a constructor, against its ASDL row. -/
  def okFields : List (String × FieldBase × FieldQuant) → List Ast → Bool
    | [], [] => true
    | (_, b, q) :: r, x :: xs => okField b q x && okFields r xs
    | _, _ => false
end

/-! ### Bodies -/

/-- The statements begin with a docstring: an `Expr` of a `str` constant. -/
def startsWithDoc : List Ast → Bool
  | .node .Expr [.node .Constant (.const (.str _) :: _) _] _ :: _ => true
  | _ => false

/-- What `astfold_body` walks (`Python/ast_preprocess.c:469-477`): at optimize level 2 and above a
docstring is dropped, and a body that has nothing else becomes a `Pass` of 4 columns where it began. -/
def bodyIn (opt : Int) (xs : List Ast) : List Ast :=
  if startsWithDoc xs = true ∧ 2 ≤ opt then
    match xs with
    | [.node _ _ l] =>
      [.node .Pass [] (l.map fun p => ⟨p.lineno, p.colOffset, p.lineno, p.colOffset + 4⟩)]
    | _ => xs.tail
  else xs

/-- The string of the first statement in a `JoinedStr` at the statement's location. -/
def asJoined : List Ast → List Ast
  | .node .Expr [v] l :: rest => .node .Expr [.node .JoinedStr [.seq [v]] l] l :: rest
  | ys => ys

/-- What it makes of the walked statements `ys` (`:478-494`): when they begin with a string that was
not the body's docstring (the docstring was dropped and another string statement followed it), the
string goes into a `JoinedStr` at the statement's location, so that nothing later takes it for one. -/
def bodyOut (opt : Int) (xs ys : List Ast) : List Ast :=
  if startsWithDoc xs = true ∧ opt < 2 then ys
  else if startsWithDoc ys then asJoined ys
  else ys

/-! ### Single nodes -/

/-- The warning of `BEFORE_RETURN` and `BEFORE_LOOP_EXIT` (`Python/ast_preprocess.c:81-107`): with
warnings on, when the innermost context is a `finally` body. -/
def exitWarn (g : Cfg) (S : List Encl) (kw : String) (l : Option Loc) : List Ev :=
  match g.en, S, l with
  | true, .fin :: _, some p =>
    [.warn (s!"'{kw}' in a 'finally' block", p.lineno, p.colOffset + 1, p.endLineno, p.endColOffset + 1)]
  | _, _, _ => []

/-- `fold_binop` in the given mode (its result is stated by `FormatFoldTwin` and `FormatFoldFolds`). -/
def foldBinopIn (syn : Bool) (n : Ast) : Ast := foldBinop { syntaxCheckOnly := syn } n

/-- A `Name` that `astfold_expr` folds: `__debug__` in `Load` context. -/
def isDebugName (id : List Nat) (ctx : Ctor) : Bool := id == debugId && ctx == .Load

/-- The kinds with nothing to walk into. -/
def isLeaf : Ctor → Bool
  | .Constant | .Import | .ImportFrom | .Global | .Nonlocal | .Pass | .MatchSingleton | .MatchStar => true
  | _ => false

/-- `Lit` for each key of a `MatchMapping`, in place. -/
inductive LitList (g : Cfg) : List Ast → List Ast → Prop
  | nil : LitList g [] []
  | cons {x x' : Ast} {xs xs' : List Ast} : Lit g x x' → LitList g xs xs' → LitList g (x :: xs) (x' :: xs')

/-! ### The relation -/

/-- `Pre g S P e out ev`: walking `e` inside the contexts `S` and nodes `P` gives `out`, by the steps
`ev`. The clauses follow `Python/ast_preprocess.c`; the lines are those of the `case` or walker. -/
inductive Pre (g : Cfg) : List Encl → List Ctor → Ast → Ast → List Ev → Prop
  /-- `CALL_OPT` and `CALL_SEQ` skip a `NULL` (`:412-424`). -/
  | null {S : List Encl} {P : List Ctor} : Pre g S P .null .null []
  /-- `CALL_SEQ` (`:416-424`): the items in order. -/
  | nil {S : List Encl} {P : List Ctor} : Pre g S P (.seq []) (.seq []) []
  | cons {S : List Encl} {P : List Ctor} {x x' : Ast} {xs xs' : List Ast} {e1 e2 : List Ev} :
      Pre g S P x x' e1 → Pre g S P (.seq xs) (.seq xs') e2 →
      Pre g S P (.seq (x :: xs)) (.seq (x' :: xs')) (e1 ++ e2)
  /-- `Constant` (`:635-637`, "nothing further to do"), `Import`, `ImportFrom`, `Global`, `Nonlocal`,
  `Pass` (`:825-830`), `MatchSingleton` (`:912-913`), `MatchStar` (`:926-927`): unchanged. -/
  | leaf {S : List Encl} {P : List Ctor} {c : Ctor} {fs : List Ast} {l : Option Loc} :
      isLeaf c = true → Pre g S P (.node c fs l) (.node c fs l) [.enter (c :: P)]
  /-- `Name` (`:622-631`), outside syntax-check mode, `__debug__` in `Load` context: `Constant(True)`
  at optimize level 0, `Constant(False)` at any other, `kind` absent, where the name was. -/
  | debug {S : List Encl} {P : List Ctor} {id : List Nat} {ctx : Ctor} {cf : List Ast}
      {cl l : Option Loc} :
      g.syn = false → isDebugName id ctx = true →
      Pre g S P (.node .Name [.ident id, .node ctx cf cl] l)
        (.node .Constant [.const (if g.opt = 0 then .true_ else .false_), .null] l)
        [.enter (.Name :: P)]
  /-- `Name` otherwise: unchanged. -/
  | name {S : List Encl} {P : List Ctor} {id : List Nat} {ctx : Ctor} {cf : List Ast}
      {cl l : Option Loc} :
      (g.syn = true ∨ isDebugName id ctx = false) →
      Pre g S P (.node .Name [.ident id, .node ctx cf cl] l)
        (.node .Name [.ident id, .node ctx cf cl] l) [.enter (.Name :: P)]
  /-- `BoolOp` (:523-525): `values`. -/
  | boolOp {S : List Encl} {P : List Ctor} {l : Option Loc} {op values values' : Ast}
      {e1 : List Ev} :
      Pre g S (.BoolOp :: P) values values' e1 →
      Pre g S P (.node .BoolOp [op, values] l) (.node .BoolOp [op, values'] l)
        (.enter (.BoolOp :: P) :: e1)
  /-- `NamedExpr` (:632-634): `value`; not `target`. -/
  | namedExpr {S : List Encl} {P : List Ctor} {l : Option Loc} {target value value' : Ast}
      {e1 : List Ev} :
      Pre g S (.NamedExpr :: P) value value' e1 →
      Pre g S P (.node .NamedExpr [target, value] l) (.node .NamedExpr [target, value'] l)
        (.enter (.NamedExpr :: P) :: e1)
  /-- `BinOp` (:526-530): `left`, `right`, then `fold_binop` on the node. -/
  | binOp {S : List Encl} {P : List Ctor} {l : Option Loc} {left op right left' right' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.BinOp :: P) left left' e1 →
      Pre g S (.BinOp :: P) right right' e2 →
      Pre g S P (.node .BinOp [left, op, right] l)
        (foldBinopIn g.syn (.node .BinOp [left', op, right'] l))
        (.enter (.BinOp :: P) :: (e1 ++ e2))
  /-- `UnaryOp` (:531-533): `operand`. -/
  | unaryOp {S : List Encl} {P : List Ctor} {l : Option Loc} {op operand operand' : Ast}
      {e1 : List Ev} :
      Pre g S (.UnaryOp :: P) operand operand' e1 →
      Pre g S P (.node .UnaryOp [op, operand] l) (.node .UnaryOp [op, operand'] l)
        (.enter (.UnaryOp :: P) :: e1)
  /-- `Lambda` (:534-537): `args`, `body`. -/
  | lambda {S : List Encl} {P : List Ctor} {l : Option Loc} {args body args' body' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.Lambda :: P) args args' e1 →
      Pre g S (.Lambda :: P) body body' e2 →
      Pre g S P (.node .Lambda [args, body] l) (.node .Lambda [args', body'] l)
        (.enter (.Lambda :: P) :: (e1 ++ e2))
  /-- `IfExp` (:538-542): `test`, `body`, `orelse`. -/
  | ifExp {S : List Encl} {P : List Ctor} {l : Option Loc}
      {test body orelse test' body' orelse' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.IfExp :: P) test test' e1 →
      Pre g S (.IfExp :: P) body body' e2 →
      Pre g S (.IfExp :: P) orelse orelse' e3 →
      Pre g S P (.node .IfExp [test, body, orelse] l) (.node .IfExp [test', body', orelse'] l)
        (.enter (.IfExp :: P) :: (e1 ++ e2 ++ e3))
  /-- `Dict` (:543-546): `keys`, `values`. -/
  | dict {S : List Encl} {P : List Ctor} {l : Option Loc} {keys values keys' values' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.Dict :: P) keys keys' e1 →
      Pre g S (.Dict :: P) values values' e2 →
      Pre g S P (.node .Dict [keys, values] l) (.node .Dict [keys', values'] l)
        (.enter (.Dict :: P) :: (e1 ++ e2))
  /-- `Set` (:547-549): `elts`. -/
  | set {S : List Encl} {P : List Ctor} {l : Option Loc} {elts elts' : Ast} {e1 : List Ev} :
      Pre g S (.Set :: P) elts elts' e1 →
      Pre g S P (.node .Set [elts] l) (.node .Set [elts'] l) (.enter (.Set :: P) :: e1)
  /-- `ListComp` (:550-553): `elt`, `generators`. -/
  | listComp {S : List Encl} {P : List Ctor} {l : Option Loc} {elt gens elt' gens' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.ListComp :: P) elt elt' e1 →
      Pre g S (.ListComp :: P) gens gens' e2 →
      Pre g S P (.node .ListComp [elt, gens] l) (.node .ListComp [elt', gens'] l)
        (.enter (.ListComp :: P) :: (e1 ++ e2))
  /-- `SetComp` (:554-557): `elt`, `generators`. -/
  | setComp {S : List Encl} {P : List Ctor} {l : Option Loc} {elt gens elt' gens' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.SetComp :: P) elt elt' e1 →
      Pre g S (.SetComp :: P) gens gens' e2 →
      Pre g S P (.node .SetComp [elt, gens] l) (.node .SetComp [elt', gens'] l)
        (.enter (.SetComp :: P) :: (e1 ++ e2))
  /-- `DictComp` (:558-564): `key`, `value`, `generators`. -/
  | dictComp {S : List Encl} {P : List Ctor} {l : Option Loc}
      {key value gens key' value' gens' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.DictComp :: P) key key' e1 →
      Pre g S (.DictComp :: P) value value' e2 →
      Pre g S (.DictComp :: P) gens gens' e3 →
      Pre g S P (.node .DictComp [key, value, gens] l) (.node .DictComp [key', value', gens'] l)
        (.enter (.DictComp :: P) :: (e1 ++ e2 ++ e3))
  /-- `GeneratorExp` (:565-568): `elt`, `generators`. -/
  | generatorExp {S : List Encl} {P : List Ctor} {l : Option Loc} {elt gens elt' gens' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.GeneratorExp :: P) elt elt' e1 →
      Pre g S (.GeneratorExp :: P) gens gens' e2 →
      Pre g S P (.node .GeneratorExp [elt, gens] l) (.node .GeneratorExp [elt', gens'] l)
        (.enter (.GeneratorExp :: P) :: (e1 ++ e2))
  /-- `Await` (:569-571): `value`. -/
  | await {S : List Encl} {P : List Ctor} {l : Option Loc} {value value' : Ast} {e1 : List Ev} :
      Pre g S (.Await :: P) value value' e1 →
      Pre g S P (.node .Await [value] l) (.node .Await [value'] l) (.enter (.Await :: P) :: e1)
  /-- `Yield` (:572-574): `value`. -/
  | yield {S : List Encl} {P : List Ctor} {l : Option Loc} {value value' : Ast} {e1 : List Ev} :
      Pre g S (.Yield :: P) value value' e1 →
      Pre g S P (.node .Yield [value] l) (.node .Yield [value'] l) (.enter (.Yield :: P) :: e1)
  /-- `YieldFrom` (:575-577): `value`. -/
  | yieldFrom {S : List Encl} {P : List Ctor} {l : Option Loc} {value value' : Ast}
      {e1 : List Ev} :
      Pre g S (.YieldFrom :: P) value value' e1 →
      Pre g S P (.node .YieldFrom [value] l) (.node .YieldFrom [value'] l)
        (.enter (.YieldFrom :: P) :: e1)
  /-- `Compare` (:578-581): `left`, `comparators`. -/
  | compare {S : List Encl} {P : List Ctor} {l : Option Loc} {left ops comps left' comps' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.Compare :: P) left left' e1 →
      Pre g S (.Compare :: P) comps comps' e2 →
      Pre g S P (.node .Compare [left, ops, comps] l) (.node .Compare [left', ops, comps'] l)
        (.enter (.Compare :: P) :: (e1 ++ e2))
  /-- `Call` (:582-586): `func`, `args`, `keywords`. -/
  | call {S : List Encl} {P : List Ctor} {l : Option Loc}
      {func args keywords func' args' keywords' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.Call :: P) func func' e1 →
      Pre g S (.Call :: P) args args' e2 →
      Pre g S (.Call :: P) keywords keywords' e3 →
      Pre g S P (.node .Call [func, args, keywords] l) (.node .Call [func', args', keywords'] l)
        (.enter (.Call :: P) :: (e1 ++ e2 ++ e3))
  /-- `FormattedValue` (:587-590): `value`, `format_spec`. -/
  | formattedValue {S : List Encl} {P : List Ctor} {l : Option Loc}
      {value conv spec value' spec' : Ast} {e1 e2 : List Ev} :
      Pre g S (.FormattedValue :: P) value value' e1 →
      Pre g S (.FormattedValue :: P) spec spec' e2 →
      Pre g S P (.node .FormattedValue [value, conv, spec] l)
        (.node .FormattedValue [value', conv, spec'] l)
        (.enter (.FormattedValue :: P) :: (e1 ++ e2))
  /-- `Interpolation` (:591-594): `value`, `format_spec`; not `str`. -/
  | interpolation {S : List Encl} {P : List Ctor} {l : Option Loc}
      {value str conv spec value' spec' : Ast} {e1 e2 : List Ev} :
      Pre g S (.Interpolation :: P) value value' e1 →
      Pre g S (.Interpolation :: P) spec spec' e2 →
      Pre g S P (.node .Interpolation [value, str, conv, spec] l)
        (.node .Interpolation [value', str, conv, spec'] l)
        (.enter (.Interpolation :: P) :: (e1 ++ e2))
  /-- `JoinedStr` (:595-597): `values`. -/
  | joinedStr {S : List Encl} {P : List Ctor} {l : Option Loc} {values values' : Ast}
      {e1 : List Ev} :
      Pre g S (.JoinedStr :: P) values values' e1 →
      Pre g S P (.node .JoinedStr [values] l) (.node .JoinedStr [values'] l)
        (.enter (.JoinedStr :: P) :: e1)
  /-- `TemplateStr` (:598-600): `values`. -/
  | templateStr {S : List Encl} {P : List Ctor} {l : Option Loc} {values values' : Ast}
      {e1 : List Ev} :
      Pre g S (.TemplateStr :: P) values values' e1 →
      Pre g S P (.node .TemplateStr [values] l) (.node .TemplateStr [values'] l)
        (.enter (.TemplateStr :: P) :: e1)
  /-- `Attribute` (:601-603): `value`. -/
  | attrib {S : List Encl} {P : List Ctor} {l : Option Loc} {value attr ctx value' : Ast}
      {e1 : List Ev} :
      Pre g S (.Attribute :: P) value value' e1 →
      Pre g S P (.node .Attribute [value, attr, ctx] l) (.node .Attribute [value', attr, ctx] l)
        (.enter (.Attribute :: P) :: e1)
  /-- `Subscript` (:604-607): `value`, `slice`. -/
  | subscript {S : List Encl} {P : List Ctor} {l : Option Loc}
      {value slice ctx value' slice' : Ast} {e1 e2 : List Ev} :
      Pre g S (.Subscript :: P) value value' e1 →
      Pre g S (.Subscript :: P) slice slice' e2 →
      Pre g S P (.node .Subscript [value, slice, ctx] l) (.node .Subscript [value', slice', ctx] l)
        (.enter (.Subscript :: P) :: (e1 ++ e2))
  /-- `Starred` (:608-610): `value`. -/
  | starred {S : List Encl} {P : List Ctor} {l : Option Loc} {value ctx value' : Ast}
      {e1 : List Ev} :
      Pre g S (.Starred :: P) value value' e1 →
      Pre g S P (.node .Starred [value, ctx] l) (.node .Starred [value', ctx] l)
        (.enter (.Starred :: P) :: e1)
  /-- `Slice` (:611-615): `lower`, `upper`, `step`. -/
  | slice {S : List Encl} {P : List Ctor} {l : Option Loc}
      {lower upper step lower' upper' step' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.Slice :: P) lower lower' e1 →
      Pre g S (.Slice :: P) upper upper' e2 →
      Pre g S (.Slice :: P) step step' e3 →
      Pre g S P (.node .Slice [lower, upper, step] l) (.node .Slice [lower', upper', step'] l)
        (.enter (.Slice :: P) :: (e1 ++ e2 ++ e3))
  /-- `List` (:616-618): `elts`. -/
  | list {S : List Encl} {P : List Ctor} {l : Option Loc} {elts ctx elts' : Ast} {e1 : List Ev} :
      Pre g S (.List :: P) elts elts' e1 →
      Pre g S P (.node .List [elts, ctx] l) (.node .List [elts', ctx] l)
        (.enter (.List :: P) :: e1)
  /-- `Tuple` (:619-621): `elts`. -/
  | tuple {S : List Encl} {P : List Ctor} {l : Option Loc} {elts ctx elts' : Ast} {e1 : List Ev} :
      Pre g S (.Tuple :: P) elts elts' e1 →
      Pre g S P (.node .Tuple [elts, ctx] l) (.node .Tuple [elts', ctx] l)
        (.enter (.Tuple :: P) :: e1)
  -- keyword, comprehension, arguments, arg, withitem, excepthandler, match_case, type_param:
  -- these walkers make no recursion check
  /-- `keyword` (:646-650): `value`. -/
  | keyword {S : List Encl} {P : List Ctor} {l : Option Loc} {arg value value' : Ast}
      {e1 : List Ev} :
      Pre g S (.keyword_ :: P) value value' e1 →
      Pre g S P (.node .keyword_ [arg, value] l) (.node .keyword_ [arg, value'] l) e1
  /-- `comprehension` (:653-659): `target`, `iter`, `ifs`. -/
  | comprehension {S : List Encl} {P : List Ctor} {l : Option Loc}
      {target iter ifs isAsync target' iter' ifs' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.comprehension_ :: P) target target' e1 →
      Pre g S (.comprehension_ :: P) iter iter' e2 →
      Pre g S (.comprehension_ :: P) ifs ifs' e3 →
      Pre g S P (.node .comprehension_ [target, iter, ifs, isAsync] l)
        (.node .comprehension_ [target', iter', ifs', isAsync] l) (e1 ++ e2 ++ e3)
  /-- `arguments` (:662-672): `posonlyargs`, `args`, `vararg`, `kwonlyargs`, `kw_defaults`, `kwarg`,
  `defaults`. -/
  | arguments {S : List Encl} {P : List Ctor} {l : Option Loc}
      {posonly args vararg kwonly kwDefaults kwarg defaults posonly' args' vararg' kwonly' kwDefaults' kwarg' defaults' : Ast}
      {e1 e2 e3 e4 e5 e6 e7 : List Ev} :
      Pre g S (.arguments_ :: P) posonly posonly' e1 →
      Pre g S (.arguments_ :: P) args args' e2 →
      Pre g S (.arguments_ :: P) vararg vararg' e3 →
      Pre g S (.arguments_ :: P) kwonly kwonly' e4 →
      Pre g S (.arguments_ :: P) kwDefaults kwDefaults' e5 →
      Pre g S (.arguments_ :: P) kwarg kwarg' e6 →
      Pre g S (.arguments_ :: P) defaults defaults' e7 →
      Pre g S P (.node .arguments_ [posonly, args, vararg, kwonly, kwDefaults, kwarg, defaults] l)
        (.node .arguments_ [posonly', args', vararg', kwonly', kwDefaults', kwarg', defaults'] l)
        (e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7)
  /-- `arg` (:675-681): `annotation` unless annotations are postponed. -/
  | arg {S : List Encl} {P : List Ctor} {l : Option Loc}
      {arg annotation comment annotation' : Ast} {e1 : List Ev} :
      (g.fut = true → annotation' = annotation ∧ e1 = []) →
      (g.fut = false → Pre g S (.arg_ :: P) annotation annotation' e1) →
      Pre g S P (.node .arg_ [arg, annotation, comment] l)
        (.node .arg_ [arg, annotation', comment] l) e1
  /-- `withitem` (:853-858): `context_expr`, `optional_vars`. -/
  | withitem {S : List Encl} {P : List Ctor} {l : Option Loc} {ctxExpr vars ctxExpr' vars' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.withitem_ :: P) ctxExpr ctxExpr' e1 →
      Pre g S (.withitem_ :: P) vars vars' e2 →
      Pre g S P (.node .withitem_ [ctxExpr, vars] l) (.node .withitem_ [ctxExpr', vars'] l)
        (e1 ++ e2)
  /-- `ExceptHandler` (:842-845): `type`, `body`. -/
  | exceptHandler {S : List Encl} {P : List Ctor} {l : Option Loc}
      {typ name body typ' body' : Ast} {e1 e2 : List Ev} :
      Pre g S (.ExceptHandler :: P) typ typ' e1 →
      Pre g S (.ExceptHandler :: P) body body' e2 →
      Pre g S P (.node .ExceptHandler [typ, name, body] l)
        (.node .ExceptHandler [typ', name, body'] l) (e1 ++ e2)
  /-- `match_case` (:944-950): `pattern`, `guard`, `body`. -/
  | matchCase {S : List Encl} {P : List Ctor} {l : Option Loc}
      {pattern guard body pattern' guard' body' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.match_case_ :: P) pattern pattern' e1 →
      Pre g S (.match_case_ :: P) guard guard' e2 →
      Pre g S (.match_case_ :: P) body body' e3 →
      Pre g S P (.node .match_case_ [pattern, guard, body] l)
        (.node .match_case_ [pattern', guard', body'] l) (e1 ++ e2 ++ e3)
  /-- `TypeVar` (:956-959): `bound`, `default_value`. -/
  | typeVar {S : List Encl} {P : List Ctor} {l : Option Loc}
      {name bound default bound' default' : Ast} {e1 e2 : List Ev} :
      Pre g S (.TypeVar :: P) bound bound' e1 →
      Pre g S (.TypeVar :: P) default default' e2 →
      Pre g S P (.node .TypeVar [name, bound, default] l)
        (.node .TypeVar [name, bound', default'] l) (e1 ++ e2)
  /-- `ParamSpec` (:960-962): `default_value`. -/
  | paramSpec {S : List Encl} {P : List Ctor} {l : Option Loc} {name default default' : Ast}
      {e1 : List Ev} :
      Pre g S (.ParamSpec :: P) default default' e1 →
      Pre g S P (.node .ParamSpec [name, default] l) (.node .ParamSpec [name, default'] l) e1
  /-- `TypeVarTuple` (:963-965): `default_value`. -/
  | typeVarTuple {S : List Encl} {P : List Ctor} {l : Option Loc} {name default default' : Ast}
      {e1 : List Ev} :
      Pre g S (.TypeVarTuple :: P) default default' e1 →
      Pre g S P (.node .TypeVarTuple [name, default] l) (.node .TypeVarTuple [name, default'] l) e1
  -- statements
  /-- `FunctionDef` (:688-698): `type_params`, `args`, `body` as a body in a function body,
  `decorator_list`, `returns` unless annotations are postponed. -/
  | functionDef {S : List Encl} {P : List Ctor} {l : Option Loc}
      {name args decorators returns comment params params' args' decorators' returns' : Ast}
      {body body' : List Ast} {e1 e2 e3 e4 e5 : List Ev} :
      Pre g S (.FunctionDef :: P) params params' e1 →
      Pre g S (.FunctionDef :: P) args args' e2 →
      Pre g (.func :: S) (.FunctionDef :: P) (.seq (bodyIn g.opt body)) (.seq body') e3 →
      Pre g S (.FunctionDef :: P) decorators decorators' e4 →
      (g.fut = true → returns' = returns ∧ e5 = []) →
      (g.fut = false → Pre g S (.FunctionDef :: P) returns returns' e5) →
      Pre g S P (.node .FunctionDef [name, args, .seq body, decorators, returns, comment, params]
          l)
        (.node .FunctionDef [name, args', (.seq (bodyOut g.opt body body')), decorators', returns',
          comment, params'] l)
        (.enter (.FunctionDef :: P) :: (e1 ++ e2 ++ e3 ++ e4 ++ e5))
  /-- `AsyncFunctionDef` (:700-710): `type_params`, `args`, `body` as a body in a function body,
  `decorator_list`, `returns` unless annotations are postponed. -/
  | asyncFunctionDef {S : List Encl} {P : List Ctor} {l : Option Loc}
      {name args decorators returns comment params params' args' decorators' returns' : Ast}
      {body body' : List Ast} {e1 e2 e3 e4 e5 : List Ev} :
      Pre g S (.AsyncFunctionDef :: P) params params' e1 →
      Pre g S (.AsyncFunctionDef :: P) args args' e2 →
      Pre g (.func :: S) (.AsyncFunctionDef :: P) (.seq (bodyIn g.opt body)) (.seq body') e3 →
      Pre g S (.AsyncFunctionDef :: P) decorators decorators' e4 →
      (g.fut = true → returns' = returns ∧ e5 = []) →
      (g.fut = false → Pre g S (.AsyncFunctionDef :: P) returns returns' e5) →
      Pre g S P (.node .AsyncFunctionDef [name, args, .seq body, decorators, returns, comment,
          params] l)
        (.node .AsyncFunctionDef [name, args', (.seq (bodyOut g.opt body body')), decorators',
          returns', comment, params'] l)
        (.enter (.AsyncFunctionDef :: P) :: (e1 ++ e2 ++ e3 ++ e4 ++ e5))
  /-- `ClassDef` (:712-718): `type_params`, `bases`, `keywords`, `body` as a body, `decorator_list`.
  -/
  | classDef {S : List Encl} {P : List Ctor} {l : Option Loc}
      {name bases keywords decorators params params' bases' keywords' decorators' : Ast}
      {body body' : List Ast} {e1 e2 e3 e4 e5 : List Ev} :
      Pre g S (.ClassDef :: P) params params' e1 →
      Pre g S (.ClassDef :: P) bases bases' e2 →
      Pre g S (.ClassDef :: P) keywords keywords' e3 →
      Pre g S (.ClassDef :: P) (.seq (bodyIn g.opt body)) (.seq body') e4 →
      Pre g S (.ClassDef :: P) decorators decorators' e5 →
      Pre g S P (.node .ClassDef [name, bases, keywords, .seq body, decorators, params] l)
        (.node .ClassDef [name, bases', keywords', (.seq (bodyOut g.opt body body')), decorators',
          params'] l)
        (.enter (.ClassDef :: P) :: (e1 ++ e2 ++ e3 ++ e4 ++ e5))
  /-- `Return` (:719-722): the check of `BEFORE_RETURN`, then `value`. -/
  | return_ {S : List Encl} {P : List Ctor} {l : Option Loc} {value value' : Ast} {e1 : List Ev} :
      Pre g S (.Return :: P) value value' e1 →
      Pre g S P (.node .Return [value] l) (.node .Return [value'] l)
        (.enter (.Return :: P) :: (exitWarn g S "return" l ++ e1))
  /-- `Delete` (:723-725): `targets`. -/
  | delete {S : List Encl} {P : List Ctor} {l : Option Loc} {targets targets' : Ast}
      {e1 : List Ev} :
      Pre g S (.Delete :: P) targets targets' e1 →
      Pre g S P (.node .Delete [targets] l) (.node .Delete [targets'] l)
        (.enter (.Delete :: P) :: e1)
  /-- `Assign` (:726-729): `targets`, `value`. -/
  | assign {S : List Encl} {P : List Ctor} {l : Option Loc}
      {targets value comment targets' value' : Ast} {e1 e2 : List Ev} :
      Pre g S (.Assign :: P) targets targets' e1 →
      Pre g S (.Assign :: P) value value' e2 →
      Pre g S P (.node .Assign [targets, value, comment] l)
        (.node .Assign [targets', value', comment] l) (.enter (.Assign :: P) :: (e1 ++ e2))
  /-- `AugAssign` (:730-733): `target`, `value`. -/
  | augAssign {S : List Encl} {P : List Ctor} {l : Option Loc}
      {target op value target' value' : Ast} {e1 e2 : List Ev} :
      Pre g S (.AugAssign :: P) target target' e1 →
      Pre g S (.AugAssign :: P) value value' e2 →
      Pre g S P (.node .AugAssign [target, op, value] l) (.node .AugAssign [target', op, value'] l)
        (.enter (.AugAssign :: P) :: (e1 ++ e2))
  /-- `AnnAssign` (:734-740): `target`, `annotation` unless annotations are postponed, `value`. -/
  | annAssign {S : List Encl} {P : List Ctor} {l : Option Loc}
      {target annotation value simple target' annotation' value' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.AnnAssign :: P) target target' e1 →
      (g.fut = true → annotation' = annotation ∧ e2 = []) →
      (g.fut = false → Pre g S (.AnnAssign :: P) annotation annotation' e2) →
      Pre g S (.AnnAssign :: P) value value' e3 →
      Pre g S P (.node .AnnAssign [target, annotation, value, simple] l)
        (.node .AnnAssign [target', annotation', value', simple] l)
        (.enter (.AnnAssign :: P) :: (e1 ++ e2 ++ e3))
  /-- `TypeAlias` (:741-745): `name`, `type_params`, `value`. -/
  | typeAlias {S : List Encl} {P : List Ctor} {l : Option Loc}
      {name params value name' params' value' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.TypeAlias :: P) name name' e1 →
      Pre g S (.TypeAlias :: P) params params' e2 →
      Pre g S (.TypeAlias :: P) value value' e3 →
      Pre g S P (.node .TypeAlias [name, params, value] l)
        (.node .TypeAlias [name', params', value'] l)
        (.enter (.TypeAlias :: P) :: (e1 ++ e2 ++ e3))
  /-- `For` (:746-753): `target`, `iter`, `body` in a loop body, `orelse`. -/
  | for_ {S : List Encl} {P : List Ctor} {l : Option Loc}
      {target iter body orelse comment target' iter' body' orelse' : Ast}
      {e1 e2 e3 e4 : List Ev} :
      Pre g S (.For :: P) target target' e1 →
      Pre g S (.For :: P) iter iter' e2 →
      Pre g (.loop :: S) (.For :: P) body body' e3 →
      Pre g S (.For :: P) orelse orelse' e4 →
      Pre g S P (.node .For [target, iter, body, orelse, comment] l)
        (.node .For [target', iter', body', orelse', comment] l)
        (.enter (.For :: P) :: (e1 ++ e2 ++ e3 ++ e4))
  /-- `AsyncFor` (:755-762): `target`, `iter`, `body` in a loop body, `orelse`. -/
  | asyncFor {S : List Encl} {P : List Ctor} {l : Option Loc}
      {target iter body orelse comment target' iter' body' orelse' : Ast}
      {e1 e2 e3 e4 : List Ev} :
      Pre g S (.AsyncFor :: P) target target' e1 →
      Pre g S (.AsyncFor :: P) iter iter' e2 →
      Pre g (.loop :: S) (.AsyncFor :: P) body body' e3 →
      Pre g S (.AsyncFor :: P) orelse orelse' e4 →
      Pre g S P (.node .AsyncFor [target, iter, body, orelse, comment] l)
        (.node .AsyncFor [target', iter', body', orelse', comment] l)
        (.enter (.AsyncFor :: P) :: (e1 ++ e2 ++ e3 ++ e4))
  /-- `While` (:764-770): `test`, `body` in a loop body, `orelse`. -/
  | while_ {S : List Encl} {P : List Ctor} {l : Option Loc}
      {test body orelse test' body' orelse' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.While :: P) test test' e1 →
      Pre g (.loop :: S) (.While :: P) body body' e2 →
      Pre g S (.While :: P) orelse orelse' e3 →
      Pre g S P (.node .While [test, body, orelse] l) (.node .While [test', body', orelse'] l)
        (.enter (.While :: P) :: (e1 ++ e2 ++ e3))
  /-- `If` (:772-776): `test`, `body`, `orelse`. -/
  | if_ {S : List Encl} {P : List Ctor} {l : Option Loc}
      {test body orelse test' body' orelse' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.If :: P) test test' e1 →
      Pre g S (.If :: P) body body' e2 →
      Pre g S (.If :: P) orelse orelse' e3 →
      Pre g S P (.node .If [test, body, orelse] l) (.node .If [test', body', orelse'] l)
        (.enter (.If :: P) :: (e1 ++ e2 ++ e3))
  /-- `With` (:777-780): `items`, `body`. -/
  | with_ {S : List Encl} {P : List Ctor} {l : Option Loc} {items body comment items' body' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.With :: P) items items' e1 →
      Pre g S (.With :: P) body body' e2 →
      Pre g S P (.node .With [items, body, comment] l) (.node .With [items', body', comment] l)
        (.enter (.With :: P) :: (e1 ++ e2))
  /-- `AsyncWith` (:781-784): `items`, `body`. -/
  | asyncWith {S : List Encl} {P : List Ctor} {l : Option Loc}
      {items body comment items' body' : Ast} {e1 e2 : List Ev} :
      Pre g S (.AsyncWith :: P) items items' e1 →
      Pre g S (.AsyncWith :: P) body body' e2 →
      Pre g S P (.node .AsyncWith [items, body, comment] l)
        (.node .AsyncWith [items', body', comment] l) (.enter (.AsyncWith :: P) :: (e1 ++ e2))
  /-- `Raise` (:785-788): `exc`, `cause`. -/
  | raise_ {S : List Encl} {P : List Ctor} {l : Option Loc} {exc cause exc' cause' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.Raise :: P) exc exc' e1 →
      Pre g S (.Raise :: P) cause cause' e2 →
      Pre g S P (.node .Raise [exc, cause] l) (.node .Raise [exc', cause'] l)
        (.enter (.Raise :: P) :: (e1 ++ e2))
  /-- `Try` (:789-796): `body`, `handlers`, `orelse`, `finalbody` in a `finally` body. -/
  | try_ {S : List Encl} {P : List Ctor} {l : Option Loc}
      {body handlers orelse final body' handlers' orelse' final' : Ast} {e1 e2 e3 e4 : List Ev} :
      Pre g S (.Try :: P) body body' e1 →
      Pre g S (.Try :: P) handlers handlers' e2 →
      Pre g S (.Try :: P) orelse orelse' e3 →
      Pre g (.fin :: S) (.Try :: P) final final' e4 →
      Pre g S P (.node .Try [body, handlers, orelse, final] l)
        (.node .Try [body', handlers', orelse', final'] l)
        (.enter (.Try :: P) :: (e1 ++ e2 ++ e3 ++ e4))
  /-- `TryStar` (:798-805): `body`, `handlers`, `orelse`, `finalbody` in a `finally` body. -/
  | tryStar {S : List Encl} {P : List Ctor} {l : Option Loc}
      {body handlers orelse final body' handlers' orelse' final' : Ast} {e1 e2 e3 e4 : List Ev} :
      Pre g S (.TryStar :: P) body body' e1 →
      Pre g S (.TryStar :: P) handlers handlers' e2 →
      Pre g S (.TryStar :: P) orelse orelse' e3 →
      Pre g (.fin :: S) (.TryStar :: P) final final' e4 →
      Pre g S P (.node .TryStar [body, handlers, orelse, final] l)
        (.node .TryStar [body', handlers', orelse', final'] l)
        (.enter (.TryStar :: P) :: (e1 ++ e2 ++ e3 ++ e4))
  /-- `Assert` (:807-810): `test`, `msg`. -/
  | assert_ {S : List Encl} {P : List Ctor} {l : Option Loc} {test msg test' msg' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.Assert :: P) test test' e1 →
      Pre g S (.Assert :: P) msg msg' e2 →
      Pre g S P (.node .Assert [test, msg] l) (.node .Assert [test', msg'] l)
        (.enter (.Assert :: P) :: (e1 ++ e2))
  /-- `Expr` (:811-813): `value`. -/
  | expr {S : List Encl} {P : List Ctor} {l : Option Loc} {value value' : Ast} {e1 : List Ev} :
      Pre g S (.Expr :: P) value value' e1 →
      Pre g S P (.node .Expr [value] l) (.node .Expr [value'] l) (.enter (.Expr :: P) :: e1)
  /-- `Match` (:814-817): `subject`, `cases`. -/
  | match_ {S : List Encl} {P : List Ctor} {l : Option Loc} {subject cases subject' cases' : Ast}
      {e1 e2 : List Ev} :
      Pre g S (.Match :: P) subject subject' e1 →
      Pre g S (.Match :: P) cases cases' e2 →
      Pre g S P (.node .Match [subject, cases] l) (.node .Match [subject', cases'] l)
        (.enter (.Match :: P) :: (e1 ++ e2))
  /-- `Break` (`:818-820`): the check of `BEFORE_LOOP_EXIT`. -/
  | break_ {S : List Encl} {P : List Ctor} {fs : List Ast} {l : Option Loc} :
      Pre g S P (.node .Break fs l) (.node .Break fs l) (.enter (.Break :: P) :: exitWarn g S "break" l)
  /-- `Continue` (`:821-823`): the same. -/
  | continue_ {S : List Encl} {P : List Ctor} {fs : List Ast} {l : Option Loc} :
      Pre g S P (.node .Continue fs l) (.node .Continue fs l)
        (.enter (.Continue :: P) :: exitWarn g S "continue" l)
  -- patterns
  /-- `MatchValue` (`:909-911`): the value goes through `fold_const_match_patterns` only. -/
  | matchValue {S : List Encl} {P : List Ctor} {v v' : Ast} {l : Option Loc} :
      Lit g v v' → Pre g S P (.node .MatchValue [v] l) (.node .MatchValue [v'] l) [.enter (.MatchValue :: P)]
  /-- `MatchMapping` (`:917-920`): each key through `fold_const_match_patterns`, then the patterns. -/
  | matchMapping {S : List Encl} {P : List Ctor} {keys keys' : List Ast} {patterns patterns' rest : Ast}
      {l : Option Loc} {e1 : List Ev} :
      LitList g keys keys' → Pre g S (.MatchMapping :: P) patterns patterns' e1 →
      Pre g S P (.node .MatchMapping [.seq keys, patterns, rest] l)
        (.node .MatchMapping [.seq keys', patterns', rest] l) (.enter (.MatchMapping :: P) :: e1)
  /-- `MatchSequence` (:914-916): `patterns`. -/
  | matchSequence {S : List Encl} {P : List Ctor} {l : Option Loc} {patterns patterns' : Ast}
      {e1 : List Ev} :
      Pre g S (.MatchSequence :: P) patterns patterns' e1 →
      Pre g S P (.node .MatchSequence [patterns] l) (.node .MatchSequence [patterns'] l)
        (.enter (.MatchSequence :: P) :: e1)
  /-- `MatchClass` (:921-925): `cls`, `patterns`, `kwd_patterns`. -/
  | matchClass {S : List Encl} {P : List Ctor} {l : Option Loc}
      {cls patterns attrs kwPatterns cls' patterns' kwPatterns' : Ast} {e1 e2 e3 : List Ev} :
      Pre g S (.MatchClass :: P) cls cls' e1 →
      Pre g S (.MatchClass :: P) patterns patterns' e2 →
      Pre g S (.MatchClass :: P) kwPatterns kwPatterns' e3 →
      Pre g S P (.node .MatchClass [cls, patterns, attrs, kwPatterns] l)
        (.node .MatchClass [cls', patterns', attrs, kwPatterns'] l)
        (.enter (.MatchClass :: P) :: (e1 ++ e2 ++ e3))
  /-- `MatchAs` (:928-932): `pattern`. -/
  | matchAs {S : List Encl} {P : List Ctor} {l : Option Loc} {pattern name pattern' : Ast}
      {e1 : List Ev} :
      Pre g S (.MatchAs :: P) pattern pattern' e1 →
      Pre g S P (.node .MatchAs [pattern, name] l) (.node .MatchAs [pattern', name] l)
        (.enter (.MatchAs :: P) :: e1)
  /-- `MatchOr` (:933-935): `patterns`. -/
  | matchOr {S : List Encl} {P : List Ctor} {l : Option Loc} {patterns patterns' : Ast}
      {e1 : List Ev} :
      Pre g S (.MatchOr :: P) patterns patterns' e1 →
      Pre g S P (.node .MatchOr [patterns] l) (.node .MatchOr [patterns'] l)
        (.enter (.MatchOr :: P) :: e1)

/-- `astfold_mod` (`Python/ast_preprocess.c:496-516`): `Module` as a body with its docstring rules,
`Interactive` statement by statement without them, `Expression` its expression, `FunctionType`
unchanged. The `type_ignores` are not looked at. -/
inductive PreMod (g : Cfg) : Ast → Ast → List Ev → Prop
  | module {body body' : List Ast} {ignores : Ast} {l : Option Loc} {ev : List Ev} :
      Pre g [] [] (.seq (bodyIn g.opt body)) (.seq body') ev →
      PreMod g (.node .Module [.seq body, ignores] l)
        (.node .Module [.seq (bodyOut g.opt body body'), ignores] l) ev
  | interactive {body body' : List Ast} {l : Option Loc} {ev : List Ev} :
      Pre g [] [] (.seq body) (.seq body') ev →
      PreMod g (.node .Interactive [.seq body] l) (.node .Interactive [.seq body'] l) ev
  | expression {body body' : Ast} {l : Option Loc} {ev : List Ev} :
      Pre g [] [] body body' ev →
      PreMod g (.node .Expression [body] l) (.node .Expression [body'] l) ev
  | functionType {fs : List Ast} {l : Option Loc} :
      PreMod g (.node .FunctionType fs l) (.node .FunctionType fs l) []

end PyLean.PyGrammar.Check
