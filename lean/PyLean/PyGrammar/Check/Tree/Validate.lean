import PyLean.PyGrammar.Check.Tree.Syntax

/-!
`Python/ast.c`, the validator, as a mirror over the C tree (`Tree/Syntax.lean`): one Lean function
per C function, with the checks and calls in the order of the C code. There is no fuel: the
recursion is on the tree.

`ENTER_RECURSIVE()` (`:13-16`) is `Py_EnterRecursiveCall(" during compilation")`, which compares the
C stack pointer with a limit (`Python/ceval.c:298-336`). Where the stack pointer stands depends on
the C functions in progress, so the check is an oracle `used` on that list, innermost function
first: `none` when there is room, `some k` when the limit is passed with `k` kB in use. Nothing is
assumed about it. (`Py_FatalError` past the second, hard limit is not modelled.) `LEAVE_RECURSIVE()`
does nothing in 3.15, so the `return 0;` statements that skip it need no note.

A loop over a list of product nodes that C writes inside a function is a separate Lean function
with the name of the loop; it adds no C function to the list.
-/

namespace PyLean.PyGrammar.Check.Tree

open PyLean

/-- The C functions, for the list of those in progress. -/
inductive CFn where
  | name | comprehension | keywords | args | arguments | constant | expr | matchValue | capture
  | pattern | patterns | importNames | assignlist | body | stmt | stmts | exprs | typeParam
  | typeParams | validate
  deriving Repr, DecidableEq

/-- What `Py_EnterRecursiveCall` finds, given the C functions in progress. -/
abbrev Stack := List CFn → Option Int

/-- `ENTER_RECURSIVE()`, `Python/ast.c:13-16` and `Python/ceval.c:324-334`. -/
def enterRecursive (used : Stack) (fns : List CFn) : V :=
  match used fns with
  | none => ok1
  | some k => .error (.named "RecursionError" ("Stack overflow (used " ++ toString k ++
      " kB)" ++ " during compilation"))

/-- `VALIDATE_POSITIONS(node)`, `Python/ast.c:30-49`. -/
def validatePositions (l : Loc) : V :=
  if l.lineno > l.endLineno then
    verr ("AST node line range (" ++ toString l.lineno ++ ", " ++ toString l.endLineno ++
      ") is not valid")
  else if (l.lineno < 0 ∧ l.endLineno ≠ l.lineno) ∨
      (l.colOffset < 0 ∧ l.colOffset ≠ l.endColOffset) then
    verr ("AST node column range (" ++ toString l.colOffset ++ ", " ++ toString l.endColOffset ++
      ") for line range (" ++ toString l.lineno ++ ", " ++ toString l.endLineno ++
      ") is not valid")
  else if l.lineno = l.endLineno ∧ l.colOffset > l.endColOffset then
    verr ("line " ++ toString l.lineno ++ ", column " ++ toString l.colOffset ++ "-" ++
      toString l.endColOffset ++ " is not a valid range")
  else ok1

/-- The code points of an ASCII C string. -/
def ascii (s : String) : Ident := s.toList.map Char.toNat

/-- The loop of `validate_name` over what is left of `forbidden`. -/
def validateNameLoop (name : Ident) : List String → V
  | [] => ok1
  | f :: rest =>
    if name = ascii f then verr ("identifier field can't represent '" ++ f ++ "' constant")
    else validateNameLoop name rest

/-- `validate_name`, `Python/ast.c:52-69`. -/
def validateName (name : Ident) : V := validateNameLoop name ["None", "True", "False"]

/-- `expr_context_name`, `Python/ast.c:113-125`. -/
def ctxName : ECtx → String
  | .load => "Load"
  | .store => "Store"
  | .del => "Del"

/-- `_validate_nonempty_seq`, `Python/ast.c:704-710`; it reads the length of the sequence only. -/
def validateNonemptySeq {α : Type} (seq : List α) (what owner : String) : V :=
  if seq.length ≠ 0 then ok1
  else verr ("empty " ++ what ++ " on " ++ owner)

/-- `validate_capture`, `Python/ast.c:541-549`. -/
def validateCapture (name : Ident) : V :=
  if name = ascii "_" then verr "can't capture name '_' in patterns"
  else validateName name

/-- The loop of `validate_import_names`, `:720-726`. -/
def validateAliases : List Alias → V
  | [] => ok1
  | a :: rest =>
    (validateName a.name).and fun _ =>
    (match a.asname with
      | none => ok1
      | some n => validateName n).and fun _ =>
    validateAliases rest

/-- `validate_import_names`, `Python/ast.c:714-728`. -/
def validateImportNames (seq : List Alias) (what owner : String) : V :=
  (validateNonemptySeq seq what owner).and fun _ => validateAliases seq

/-- The first switch of `validate_expr` with the test after it, `Python/ast.c:219-256`. -/
def checkContext (e : Expr) (ctx : ECtx) : V :=
  let actual : Py (Option ECtx) :=
    match e with
    | .attribute _ _ _ c => .ok (some c)
    | .subscript _ _ _ c => .ok (some c)
    | .starred _ _ c => .ok (some c)
    | .name _ id c =>
      match validateName id with
      | .error x => .error x
      | .ok () => .ok (some c)
    | .list _ _ c => .ok (some c)
    | .tuple _ _ c => .ok (some c)
    | _ =>
      if ctx ≠ .load then
        .error (.valueError ("expression which can't be assigned to in " ++ ctxName ctx ++
          " context"))
      else .ok none
  match actual with
  | .error x => .error x
  | .ok none => ok1
  | .ok (some a) =>
    if a ≠ ctx then
      verr ("expression must have " ++ ctxName ctx ++ " context but has " ++ ctxName a ++
        " instead")
    else ok1

/-- `exp->kind == Name_kind` -/
def Expr.isName : Expr → Bool
  | .name .. => true
  | _ => false

/-- `validate_constant`, `Python/ast.c:157-207` (`Check/Constant.lean`): inside `d` tuples or
frozensets, `d + 1` calls of it are in progress. -/
def validateConstantRef (used : Stack) (fns : List CFn) (o : CObj) : V :=
  validateConst (fun d => enterRecursive used (List.replicate (d + 1) .constant ++ fns)) 0 o

mutual
  /-- `validate_comprehension`, `Python/ast.c:72-87`. -/
  def validateComprehension (used : Stack) (fns : List CFn) (gens : List Comprehension) : V :=
    if gens.length = 0 then verr "comprehension with no generators"
    else comprehensionLoop used fns gens
  termination_by 2 * sizeOf gens + 1

  /-- Its loop, `:79-85`. -/
  def comprehensionLoop (used : Stack) (fns : List CFn) : List Comprehension → V
    | [] => ok1
    | .mk target iter ifs _ :: rest =>
      (validateExpr used (.comprehension :: fns) target .store).and fun _ =>
      (validateExpr used (.comprehension :: fns) iter .load).and fun _ =>
      (validateExprs used (.comprehension :: fns) ifs .load false).and fun _ =>
      comprehensionLoop used fns rest
  termination_by gens => 2 * sizeOf gens

  /-- `validate_keywords`, `Python/ast.c:90-97`. -/
  def validateKeywords (used : Stack) (fns : List CFn) : List Keyword → V
    | [] => ok1
    | .mk _ _ value :: rest =>
      (validateExpr used (.keywords :: fns) value .load).and fun _ =>
      validateKeywords used fns rest
  termination_by ks => 2 * sizeOf ks

  /-- `!x || validate_expr(x, ctx)` for an optional expression, called from the function on top
  of `fns`. -/
  def validateOpt (used : Stack) (fns : List CFn) : Option Expr → ECtx → V
    | none, _ => ok1
    | some e, ctx => validateExpr used fns e ctx
  termination_by e _ => 2 * sizeOf e

  /-- `validate_args`, `Python/ast.c:100-110`. -/
  def validateArgs (used : Stack) (fns : List CFn) : List Arg → V
    | [] => ok1
    | .mk loc _ annotation _ :: rest =>
      (validatePositions loc).and fun _ =>
      (validateOpt used (.args :: fns) annotation .load).and fun _ =>
      validateArgs used fns rest
  termination_by as => 2 * sizeOf as

  /-- `args->vararg && args->vararg->annotation && !validate_expr(...)`, `:135-138`, `:141-144`. -/
  def validateVararg (used : Stack) (fns : List CFn) : Option Arg → V
    | none => ok1
    | some (.mk _ _ annotation _) => validateOpt used fns annotation .load
  termination_by a => 2 * sizeOf a

  /-- `validate_arguments`, `Python/ast.c:128-154`. -/
  def validateArguments (used : Stack) (fns : List CFn) : Arguments → V
    | .mk posonlyargs args vararg kwonlyargs kwDefaults kwarg defaults =>
      (validateArgs used (.arguments :: fns) posonlyargs).and fun _ =>
      (validateArgs used (.arguments :: fns) args).and fun _ =>
      (validateVararg used (.arguments :: fns) vararg).and fun _ =>
      (validateArgs used (.arguments :: fns) kwonlyargs).and fun _ =>
      (validateVararg used (.arguments :: fns) kwarg).and fun _ =>
      if defaults.length > posonlyargs.length + args.length then
        verr "more positional defaults than args on arguments"
      else if kwDefaults.length ≠ kwonlyargs.length then
        verr "length of kwonlyargs is not the same as kw_defaults on arguments"
      else
        (validateExprs used (.arguments :: fns) defaults .load false).and fun _ =>
        validateExprs used (.arguments :: fns) kwDefaults .load true
  termination_by a => 2 * sizeOf a

  /-- `validate_expr`, `Python/ast.c:210-412`. -/
  def validateExpr (used : Stack) (fns : List CFn) (exp : Expr) (ctx : ECtx) : V :=
    (validatePositions exp.loc).and fun _ =>
    (enterRecursive used (.expr :: fns)).and fun _ =>
    (checkContext exp ctx).and fun _ =>
    match exp with
    | .boolOp _ _ values =>
      if values.length < 2 then verr "BoolOp with less than 2 values"
      else validateExprs used (.expr :: fns) values .load false
    | .binOp _ left _ right =>
      (validateExpr used (.expr :: fns) left .load).and fun _ =>
      validateExpr used (.expr :: fns) right .load
    | .unaryOp _ _ operand => validateExpr used (.expr :: fns) operand .load
    | .lambda _ args body =>
      (validateArguments used (.expr :: fns) args).and fun _ =>
      validateExpr used (.expr :: fns) body .load
    | .ifExp _ test body orelse =>
      (validateExpr used (.expr :: fns) test .load).and fun _ =>
      (validateExpr used (.expr :: fns) body .load).and fun _ =>
      validateExpr used (.expr :: fns) orelse .load
    | .dict _ keys values =>
      if keys.length ≠ values.length then
        verr "Dict doesn't have the same number of keys as values"
      else
        (validateExprs used (.expr :: fns) keys .load true).and fun _ =>
        validateExprs used (.expr :: fns) values .load false
    | .set _ elts => validateExprs used (.expr :: fns) elts .load false
    | .listComp _ elt generators =>
      (validateComprehension used (.expr :: fns) generators).and fun _ =>
      validateExpr used (.expr :: fns) elt .load
    | .setComp _ elt generators =>
      (validateComprehension used (.expr :: fns) generators).and fun _ =>
      validateExpr used (.expr :: fns) elt .load
    | .generatorExp _ elt generators =>
      (validateComprehension used (.expr :: fns) generators).and fun _ =>
      validateExpr used (.expr :: fns) elt .load
    | .dictComp _ key value generators =>
      (validateComprehension used (.expr :: fns) generators).and fun _ =>
      (validateExpr used (.expr :: fns) key .load).and fun _ =>
      validateOpt used (.expr :: fns) value .load
    | .yield _ value => validateOpt used (.expr :: fns) value .load
    | .yieldFrom _ value => validateExpr used (.expr :: fns) value .load
    | .await _ value => validateExpr used (.expr :: fns) value .load
    | .compare _ left ops comparators =>
      if comparators.length = 0 then verr "Compare with no comparators"
      else if comparators.length ≠ ops.length then
        verr "Compare has a different number of comparators and operands"
      else
        (validateExprs used (.expr :: fns) comparators .load false).and fun _ =>
        validateExpr used (.expr :: fns) left .load
    | .call _ func args keywords =>
      (validateExpr used (.expr :: fns) func .load).and fun _ =>
      (validateExprs used (.expr :: fns) args .load false).and fun _ =>
      validateKeywords used (.expr :: fns) keywords
    | .constant _ value _ => validateConstantRef used (.expr :: fns) value.obj
    | .joinedStr _ values => validateExprs used (.expr :: fns) values .load false
    | .templateStr _ values => validateExprs used (.expr :: fns) values .load false
    | .formattedValue _ value _ formatSpec =>
      (validateExpr used (.expr :: fns) value .load).and fun _ =>
      validateOpt used (.expr :: fns) formatSpec .load
    | .interpolation _ value _ _ formatSpec =>
      (validateExpr used (.expr :: fns) value .load).and fun _ =>
      validateOpt used (.expr :: fns) formatSpec .load
    | .attribute _ value _ _ => validateExpr used (.expr :: fns) value .load
    | .subscript _ value slice _ =>
      (validateExpr used (.expr :: fns) slice .load).and fun _ =>
      validateExpr used (.expr :: fns) value .load
    | .starred _ value _ => validateExpr used (.expr :: fns) value ctx
    | .slice _ lower upper step =>
      (validateOpt used (.expr :: fns) lower .load).and fun _ =>
      (validateOpt used (.expr :: fns) upper .load).and fun _ =>
      validateOpt used (.expr :: fns) step .load
    | .list _ elts _ => validateExprs used (.expr :: fns) elts ctx false
    | .tuple _ elts _ => validateExprs used (.expr :: fns) elts ctx false
    | .namedExpr _ target value =>
      if ¬ target.isName then terr "NamedExpr target must be a Name"
      else validateExpr used (.expr :: fns) value .load
    | .name _ _ _ => ok1
  termination_by 2 * sizeOf exp

  /-- `validate_exprs`, `Python/ast.c:997-1014`. -/
  def validateExprs (used : Stack) (fns : List CFn) : List (Option Expr) → ECtx → Bool → V
    | [], _, _ => ok1
    | some e :: rest, ctx, nullOk =>
      (validateExpr used (.exprs :: fns) e ctx).and fun _ => validateExprs used fns rest ctx nullOk
    | none :: rest, ctx, nullOk =>
      if ¬ nullOk then verr "None disallowed in expression list"
      else validateExprs used fns rest ctx nullOk
  termination_by es _ _ => 2 * sizeOf es
end

/-! ## Patterns -/

/-- `PyFloat_CheckExact(value)` and the like. -/
def isExact (o : CObj) (b : CBase) : Bool := o.type.exact && o.type.base == b

/-- `value == Py_None || PyBool_Check(value)` -/
def isNoneOrBool (o : CObj) : Bool := o.type.base == .none || o.type.base == .bool

/-- `ensure_literal_number`, `Python/ast.c:419-426`. The C function asserts a `Constant`. -/
def ensureLiteralNumber (e : Expr) (allowReal allowImaginary : Bool) : Bool :=
  match e with
  | .constant _ value _ =>
    (allowReal && isExact value.obj .float) || (allowReal && isExact value.obj .int) ||
      (allowImaginary && isExact value.obj .complex)
  | _ => false

/-- `ensure_literal_signed`, `Python/ast.c:429-443`. The C function asserts a `UnaryOp`. -/
def ensureLiteralSigned (e : Expr) (allowReal allowImaginary : Bool) : Bool :=
  match e with
  | .unaryOp _ op operand =>
    if op ≠ .USub ∧ op ≠ .UAdd then false
    else
      match operand with
      | .constant .. => ensureLiteralNumber operand allowReal allowImaginary
      | _ => false
  | _ => false

/-- `ensure_literal_complex`, `Python/ast.c:446-483`. The C function asserts a `BinOp`. -/
def ensureLiteralComplex (e : Expr) : Bool :=
  match e with
  | .binOp _ left op right =>
    if op ≠ .Add ∧ op ≠ .Sub then false
    else
      let leftOk : Bool :=
        match left with
        | .constant .. => ensureLiteralNumber left true false
        | .unaryOp .. => ensureLiteralSigned left true false
        | _ => false
      if !leftOk then false
      else
        match right with
        | .constant .. => ensureLiteralNumber right false true
        | _ => false
  | _ => false

/-- `validate_pattern_match_value`, `Python/ast.c:486-538`. -/
def validateMatchValue (used : Stack) (fns : List CFn) (exp : Expr) : V :=
  (validateExpr used (.matchValue :: fns) exp .load).and fun _ =>
  match exp with
  | .constant _ literal _ =>
    -- :499-501, the same call once more
    (validateExpr used (.matchValue :: fns) exp .load).and fun _ =>
    if isExact literal.obj .int || isExact literal.obj .float || isExact literal.obj .bytes ||
        isExact literal.obj .complex || isExact literal.obj .str then ok1
    else verr "unexpected constant inside of a literal pattern"
  | .attribute .. => ok1
  | .unaryOp .. =>
    if ensureLiteralSigned exp true true then ok1
    else verr "patterns may only match literals and attribute lookups"
  | .binOp .. =>
    if ensureLiteralComplex exp then ok1
    else verr "patterns may only match literals and attribute lookups"
  | .joinedStr .. | .templateStr .. => ok1
  | _ => verr "patterns may only match literals and attribute lookups"

/-- The loop over `keys` in the `MatchMapping` case, `:586-602`. -/
def mappingKeys (used : Stack) (fns : List CFn) : List Expr → V
  | [] => ok1
  | key :: rest =>
    match key with
    | .constant _ literal _ =>
      if isNoneOrBool literal.obj then mappingKeys used fns rest
      else (validateMatchValue used fns key).and fun _ => mappingKeys used fns rest
    | _ => (validateMatchValue used fns key).and fun _ => mappingKeys used fns rest

/-- The `while (1)` over `cls` in the `MatchClass` case, `:621-635`. -/
def classRoot : Expr → V
  | .name .. => ok1
  | .attribute _ value _ _ => classRoot value
  | _ => verr "MatchClass cls field can only contain Name or Attribute nodes."

/-- The loop over `kwd_attrs`, `:640-646`. -/
def classAttrs : List Ident → V
  | [] => ok1
  | n :: rest => (validateName n).and fun _ => classAttrs rest

/-- `x && !validate_capture(x)` for an optional name. -/
def validateOptCapture : Option Ident → V
  | none => ok1
  | some n => validateCapture n

mutual
  /-- `validate_pattern`, `Python/ast.c:552-701`. -/
  def validatePattern (used : Stack) (fns : List CFn) (p : Pattern) (starOk : Bool) : V :=
    (validatePositions p.loc).and fun _ =>
    (enterRecursive used (.pattern :: fns)).and fun _ =>
    match p with
    | .matchValue _ value => validateMatchValue used (.pattern :: fns) value
    | .matchSingleton _ value =>
      if ¬ isNoneOrBool value.obj then verr "MatchSingleton can only contain True, False and None"
      else ok1
    | .matchSequence _ patterns => validatePatterns used (.pattern :: fns) patterns true
    | .matchMapping _ keys patterns rest =>
      if keys.length ≠ patterns.length then
        verr "MatchMapping doesn't have the same number of keys as patterns"
      else
        (validateOptCapture rest).and fun _ =>
        (mappingKeys used (.pattern :: fns) keys).and fun _ =>
        validatePatterns used (.pattern :: fns) patterns false
    | .matchClass _ cls patterns kwdAttrs kwdPatterns =>
      if kwdAttrs.length ≠ kwdPatterns.length then
        verr "MatchClass doesn't have the same number of keyword attributes as patterns"
      else
        (validateExpr used (.pattern :: fns) cls .load).and fun _ =>
        (classRoot cls).and fun _ =>
        (classAttrs kwdAttrs).and fun _ =>
        (validatePatterns used (.pattern :: fns) patterns false).and fun _ =>
        validatePatterns used (.pattern :: fns) kwdPatterns false
    | .matchStar _ name =>
      if ¬ starOk then verr "can't use MatchStar here"
      else validateOptCapture name
    | .matchAs _ none name => (validateOptCapture name).and fun _ => ok1
    | .matchAs _ (some pattern) name =>
      (validateOptCapture name).and fun _ =>
      if name.isNone then verr "MatchAs must specify a target name if a pattern is given"
      else validatePattern used (.pattern :: fns) pattern false
    | .matchOr _ patterns =>
      if patterns.length < 2 then verr "MatchOr requires at least 2 patterns"
      else validatePatterns used (.pattern :: fns) patterns false
  termination_by sizeOf p

  /-- `validate_patterns`, `Python/ast.c:1017-1027`. -/
  def validatePatterns (used : Stack) (fns : List CFn) : List Pattern → Bool → V
    | [], _ => ok1
    | p :: rest, starOk =>
      (validatePattern used (.patterns :: fns) p starOk).and fun _ =>
      validatePatterns used fns rest starOk
  termination_by ps _ => sizeOf ps
end

/-! ## Statements -/

/-- `validate_assignlist`, `Python/ast.c:731-736`. -/
def validateAssignlist (used : Stack) (fns : List CFn) (targets : List (Option Expr))
    (ctx : ECtx) : V :=
  (validateNonemptySeq targets "targets" (if ctx = .del then "Delete" else "Assign")).and fun _ =>
  validateExprs used (.assignlist :: fns) targets ctx false

/-- `validate_typeparam`, `Python/ast.c:1030-1054`. It has no `ENTER_RECURSIVE`. -/
def validateTypeParam (used : Stack) (fns : List CFn) (tp : TypeParam) : V :=
  (validatePositions tp.loc).and fun _ =>
  match tp with
  | .typeVar _ name bound default =>
    (validateName name).and fun _ =>
    (validateOpt used (.typeParam :: fns) bound .load).and fun _ =>
    validateOpt used (.typeParam :: fns) default .load
  | .paramSpec _ name default =>
    (validateName name).and fun _ => validateOpt used (.typeParam :: fns) default .load
  | .typeVarTuple _ name default =>
    (validateName name).and fun _ => validateOpt used (.typeParam :: fns) default .load

/-- `validate_type_params`, `Python/ast.c:1057-1068`: a `NULL` is skipped. -/
def validateTypeParams (used : Stack) (fns : List CFn) : List (Option TypeParam) → V
  | [] => ok1
  | none :: rest => validateTypeParams used fns rest
  | some tp :: rest =>
    (validateTypeParam used (.typeParams :: fns) tp).and fun _ => validateTypeParams used fns rest

/-- The loop over the items of `With` and `AsyncWith`, `:831-836` and `:842-847`. -/
def withItems (used : Stack) (fns : List CFn) : List WithItem → V
  | [] => ok1
  | item :: rest =>
    (validateExpr used fns item.contextExpr .load).and fun _ =>
    (validateOpt used fns item.optionalVars .store).and fun _ =>
    withItems used fns rest

mutual
  /-- `validate_body`, `Python/ast.c:739-743`. -/
  def validateBody (used : Stack) (fns : List CFn) (body : List (Option Stmt))
      (owner : String) : V :=
    (validateNonemptySeq body "body" owner).and fun _ => validateStmts used (.body :: fns) body
  termination_by 2 * sizeOf body + 1

  /-- The loop over the cases of `Match`, `:855-862`. -/
  def matchCases (used : Stack) (fns : List CFn) : List MatchCase → V
    | [] => ok1
    | .mk pattern guard body :: rest =>
      (validatePattern used fns pattern false).and fun _ =>
      (validateOpt used fns guard .load).and fun _ =>
      (validateBody used fns body "match_case").and fun _ =>
      matchCases used fns rest
  termination_by cs => 2 * sizeOf cs

  /-- The loop over the handlers of `Try`, `:890-899`. -/
  def tryHandlers (used : Stack) (fns : List CFn) : List Handler → V
    | [] => ok1
    | .mk loc type name body :: rest =>
      (validatePositions loc).and fun _ =>
      (validateOpt used fns type .load).and fun _ =>
      (match name with
        | none => ok1
        | some n => validateName n).and fun _ =>
      (validateBody used fns body "ExceptHandler").and fun _ =>
      tryHandlers used fns rest
  termination_by hs => 2 * sizeOf hs

  /-- The loop over the handlers of `TryStar`, `:918-924`: neither the position nor the name of a
  handler is checked. -/
  def tryStarHandlers (used : Stack) (fns : List CFn) : List Handler → V
    | [] => ok1
    | .mk _ type _ body :: rest =>
      (validateOpt used fns type .load).and fun _ =>
      (validateBody used fns body "ExceptHandler").and fun _ =>
      tryStarHandlers used fns rest
  termination_by hs => 2 * sizeOf hs

  /-- `validate_stmt`, `Python/ast.c:746-975`. -/
  def validateStmt (used : Stack) (fns : List CFn) (stmt : Stmt) : V :=
    (validatePositions stmt.loc).and fun _ =>
    (enterRecursive used (.stmt :: fns)).and fun _ =>
    match stmt with
    | .functionDef _ name args body decorators returns _ typeParams =>
      (validateBody used (.stmt :: fns) body "FunctionDef").and fun _ =>
      (validateName name).and fun _ =>
      (validateTypeParams used (.stmt :: fns) typeParams).and fun _ =>
      (validateArguments used (.stmt :: fns) args).and fun _ =>
      (validateExprs used (.stmt :: fns) decorators .load false).and fun _ =>
      validateOpt used (.stmt :: fns) returns .load
    | .classDef _ name bases keywords body decorators typeParams =>
      (validateBody used (.stmt :: fns) body "ClassDef").and fun _ =>
      (validateName name).and fun _ =>
      (validateTypeParams used (.stmt :: fns) typeParams).and fun _ =>
      (validateExprs used (.stmt :: fns) bases .load false).and fun _ =>
      (validateKeywords used (.stmt :: fns) keywords).and fun _ =>
      validateExprs used (.stmt :: fns) decorators .load false
    | .return_ _ value => validateOpt used (.stmt :: fns) value .load
    | .delete _ targets => validateAssignlist used (.stmt :: fns) targets .del
    | .assign _ targets value _ =>
      (validateAssignlist used (.stmt :: fns) targets .store).and fun _ =>
      validateExpr used (.stmt :: fns) value .load
    | .augAssign _ target _ value =>
      (validateExpr used (.stmt :: fns) target .store).and fun _ =>
      validateExpr used (.stmt :: fns) value .load
    | .annAssign _ target annotation value simple =>
      if ¬ target.isName ∧ simple ≠ 0 then terr "AnnAssign with simple non-Name target"
      else
        (validateExpr used (.stmt :: fns) target .store).and fun _ =>
        (validateOpt used (.stmt :: fns) value .load).and fun _ =>
        validateExpr used (.stmt :: fns) annotation .load
    | .typeAlias _ name typeParams value =>
      if ¬ name.isName then terr "TypeAlias with non-Name name"
      else
        (validateExpr used (.stmt :: fns) name .store).and fun _ =>
        (validateTypeParams used (.stmt :: fns) typeParams).and fun _ =>
        validateExpr used (.stmt :: fns) value .load
    | .for_ _ target iter body orelse _ =>
      (validateExpr used (.stmt :: fns) target .store).and fun _ =>
      (validateExpr used (.stmt :: fns) iter .load).and fun _ =>
      (validateBody used (.stmt :: fns) body "For").and fun _ =>
      validateStmts used (.stmt :: fns) orelse
    | .asyncFor _ target iter body orelse _ =>
      (validateExpr used (.stmt :: fns) target .store).and fun _ =>
      (validateExpr used (.stmt :: fns) iter .load).and fun _ =>
      (validateBody used (.stmt :: fns) body "AsyncFor").and fun _ =>
      validateStmts used (.stmt :: fns) orelse
    | .while_ _ test body orelse =>
      (validateExpr used (.stmt :: fns) test .load).and fun _ =>
      (validateBody used (.stmt :: fns) body "While").and fun _ =>
      validateStmts used (.stmt :: fns) orelse
    | .if_ _ test body orelse =>
      (validateExpr used (.stmt :: fns) test .load).and fun _ =>
      (validateBody used (.stmt :: fns) body "If").and fun _ =>
      validateStmts used (.stmt :: fns) orelse
    | .with_ _ items body _ =>
      (validateNonemptySeq items "items" "With").and fun _ =>
      (withItems used (.stmt :: fns) items).and fun _ =>
      validateBody used (.stmt :: fns) body "With"
    | .asyncWith _ items body _ =>
      (validateNonemptySeq items "items" "AsyncWith").and fun _ =>
      (withItems used (.stmt :: fns) items).and fun _ =>
      validateBody used (.stmt :: fns) body "AsyncWith"
    | .match_ _ subject cases =>
      (validateExpr used (.stmt :: fns) subject .load).and fun _ =>
      (validateNonemptySeq cases "cases" "Match").and fun _ =>
      matchCases used (.stmt :: fns) cases
    | .raise _ (some exc) cause =>
      (validateExpr used (.stmt :: fns) exc .load).and fun _ =>
      validateOpt used (.stmt :: fns) cause .load
    | .raise _ none cause =>
      if cause.isSome then verr "Raise with cause but no exception"
      else ok1
    | .try_ _ body handlers orelse finalbody =>
      (validateBody used (.stmt :: fns) body "Try").and fun _ =>
      if handlers.length = 0 ∧ finalbody.length = 0 then
        verr "Try has neither except handlers nor finalbody"
      else if handlers.length = 0 ∧ orelse.length ≠ 0 then
        verr "Try has orelse but no except handlers"
      else
        (tryHandlers used (.stmt :: fns) handlers).and fun _ =>
        (if finalbody.length = 0 then ok1
          else validateStmts used (.stmt :: fns) finalbody).and fun _ =>
        if orelse.length = 0 then ok1 else validateStmts used (.stmt :: fns) orelse
    | .tryStar _ body handlers orelse finalbody =>
      (validateBody used (.stmt :: fns) body "TryStar").and fun _ =>
      if handlers.length = 0 ∧ finalbody.length = 0 then
        verr "TryStar has neither except handlers nor finalbody"
      else if handlers.length = 0 ∧ orelse.length ≠ 0 then
        verr "TryStar has orelse but no except handlers"
      else
        (tryStarHandlers used (.stmt :: fns) handlers).and fun _ =>
        (if finalbody.length = 0 then ok1
          else validateStmts used (.stmt :: fns) finalbody).and fun _ =>
        if orelse.length = 0 then ok1 else validateStmts used (.stmt :: fns) orelse
    | .assert _ test msg =>
      (validateExpr used (.stmt :: fns) test .load).and fun _ =>
      validateOpt used (.stmt :: fns) msg .load
    | .import_ _ names _ => validateImportNames names "names" "Import"
    | .importFrom _ _ names level _ =>
      if level < 0 then verr "Negative ImportFrom level"
      else validateImportNames names "names" "ImportFrom"
    | .global _ names => validateNonemptySeq names "names" "Global"
    | .nonlocal _ names => validateNonemptySeq names "names" "Nonlocal"
    | .expr _ value => validateExpr used (.stmt :: fns) value .load
    | .asyncFunctionDef _ name args body decorators returns _ typeParams =>
      (validateBody used (.stmt :: fns) body "AsyncFunctionDef").and fun _ =>
      (validateName name).and fun _ =>
      (validateTypeParams used (.stmt :: fns) typeParams).and fun _ =>
      (validateArguments used (.stmt :: fns) args).and fun _ =>
      (validateExprs used (.stmt :: fns) decorators .load false).and fun _ =>
      validateOpt used (.stmt :: fns) returns .load
    | .pass _ | .break_ _ | .continue_ _ => ok1
  termination_by 2 * sizeOf stmt

  /-- `validate_stmts`, `Python/ast.c:978-994`. -/
  def validateStmts (used : Stack) (fns : List CFn) : List (Option Stmt) → V
    | [] => ok1
    | some s :: rest =>
      (validateStmt used (.stmts :: fns) s).and fun _ => validateStmts used fns rest
    | none :: _ => verr "None disallowed in statement list"
  termination_by ss => 2 * sizeOf ss
end

/-- `_PyAST_Validate`, `Python/ast.c:1071-1098`. -/
def validate (used : Stack) (fns : List CFn) : Module → V
  | .module body => validateStmts used (.validate :: fns) body
  | .interactive body => validateStmts used (.validate :: fns) body
  | .expression body => validateExpr used (.validate :: fns) body .load
  | .functionType argtypes returns =>
    (validateExprs used (.validate :: fns) argtypes .load false).and fun _ =>
    validateExpr used (.validate :: fns) returns .load

end PyLean.PyGrammar.Check.Tree
