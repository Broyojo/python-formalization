import PyLean.PyGrammar.Check.Constant

/-!
The C syntax tree that `Python/ast.c` reads, with one Lean type per type of
`Parser/Python.asdl` (`Include/internal/pycore_ast.h`).

The generic `Ast` of `PyGrammar/Ast.lean` can hold trees that no caller of `_PyAST_Validate` can
build, and its constants are of the accepted types only. Here the types are the ones the C code
has, so what `obj2ast_*` (`Python/Python-ast.c`) guarantees is a type invariant and not a
hypothesis:

* Every node has the fields of its constructor. A required field is present: the constructor
  functions `_PyAST_*` refuse a `NULL` one with "field '...' is required for ...".
* A list of expressions, statements or type parameters may hold a `None`, which `obj2ast_*` turns
  into `NULL`: these are lists of `Option`, and the validator checks each element.
* A list of patterns, of `MatchMapping.keys`, of `MatchClass.kwd_attrs` and of handlers holds no
  `None`. **This is a restriction of the trees considered here.** The C code reads such an element
  without a check; that is on record as the refutation `pygrammar-check-no-null-deref`, and
  `pygrammar-check-null-sites` lists the fields. Everything stated over these types is about trees
  without such an element.
* A constant is an arbitrary object, `ObjRef`: what `Python/ast.c` reads of an object is its type
  and, for a tuple or frozenset, its items (`CObj`); `id` is its address, which only
  `_PyAST_GetDocString` hands on.
* Positions are C `int`s: `obj2ast_int` has refused what does not fit, so `%d` prints them as they
  are.
-/

namespace PyLean.PyGrammar.Check.Tree

open PyLean

/-- An `identifier`, an exact `str` (`obj2ast_identifier`), as its code points. -/
abbrev Ident := List Nat

/-- A `PyObject *`: its address and what the validator reads of the object. -/
structure ObjRef where
  id : Nat
  obj : CObj
  deriving Repr

/-- `expr_context_ty`. -/
inductive ECtx where
  | load | store | del
  deriving Repr, DecidableEq

mutual
  /-- `expr_ty` -/
  inductive Expr where
    | boolOp (loc : Loc) (op : Ctor) (values : List (Option Expr))
    | namedExpr (loc : Loc) (target value : Expr)
    | binOp (loc : Loc) (left : Expr) (op : Ctor) (right : Expr)
    | unaryOp (loc : Loc) (op : Ctor) (operand : Expr)
    | lambda (loc : Loc) (args : Arguments) (body : Expr)
    | ifExp (loc : Loc) (test body orelse : Expr)
    | dict (loc : Loc) (keys values : List (Option Expr))
    | set (loc : Loc) (elts : List (Option Expr))
    | listComp (loc : Loc) (elt : Expr) (generators : List Comprehension)
    | setComp (loc : Loc) (elt : Expr) (generators : List Comprehension)
    | dictComp (loc : Loc) (key : Expr) (value : Option Expr) (generators : List Comprehension)
    | generatorExp (loc : Loc) (elt : Expr) (generators : List Comprehension)
    | await (loc : Loc) (value : Expr)
    | yield (loc : Loc) (value : Option Expr)
    | yieldFrom (loc : Loc) (value : Expr)
    | compare (loc : Loc) (left : Expr) (ops : List Ctor) (comparators : List (Option Expr))
    | call (loc : Loc) (func : Expr) (args : List (Option Expr)) (keywords : List Keyword)
    | formattedValue (loc : Loc) (value : Expr) (conversion : Int) (formatSpec : Option Expr)
    | interpolation (loc : Loc) (value : Expr) (str : ObjRef) (conversion : Int)
        (formatSpec : Option Expr)
    | joinedStr (loc : Loc) (values : List (Option Expr))
    | templateStr (loc : Loc) (values : List (Option Expr))
    | constant (loc : Loc) (value : ObjRef) (kind : Option (List Nat))
    | attribute (loc : Loc) (value : Expr) (attr : Ident) (ctx : ECtx)
    | subscript (loc : Loc) (value slice : Expr) (ctx : ECtx)
    | starred (loc : Loc) (value : Expr) (ctx : ECtx)
    | name (loc : Loc) (id : Ident) (ctx : ECtx)
    | list (loc : Loc) (elts : List (Option Expr)) (ctx : ECtx)
    | tuple (loc : Loc) (elts : List (Option Expr)) (ctx : ECtx)
    | slice (loc : Loc) (lower upper step : Option Expr)
  /-- `comprehension_ty` -/
  inductive Comprehension where
    | mk (target iter : Expr) (ifs : List (Option Expr)) (isAsync : Int)
  /-- `keyword_ty` -/
  inductive Keyword where
    | mk (loc : Loc) (arg : Option Ident) (value : Expr)
  /-- `arg_ty` -/
  inductive Arg where
    | mk (loc : Loc) (arg : Ident) (annotation : Option Expr) (typeComment : Option (List Nat))
  /-- `arguments_ty` -/
  inductive Arguments where
    | mk (posonlyargs args : List Arg) (vararg : Option Arg) (kwonlyargs : List Arg)
        (kwDefaults : List (Option Expr)) (kwarg : Option Arg) (defaults : List (Option Expr))
end

/-- `pattern_ty` -/
inductive Pattern where
  | matchValue (loc : Loc) (value : Expr)
  | matchSingleton (loc : Loc) (value : ObjRef)
  | matchSequence (loc : Loc) (patterns : List Pattern)
  | matchMapping (loc : Loc) (keys : List Expr) (patterns : List Pattern) (rest : Option Ident)
  | matchClass (loc : Loc) (cls : Expr) (patterns : List Pattern) (kwdAttrs : List Ident)
      (kwdPatterns : List Pattern)
  | matchStar (loc : Loc) (name : Option Ident)
  | matchAs (loc : Loc) (pattern : Option Pattern) (name : Option Ident)
  | matchOr (loc : Loc) (patterns : List Pattern)

/-- `type_param_ty` -/
inductive TypeParam where
  | typeVar (loc : Loc) (name : Ident) (bound default : Option Expr)
  | paramSpec (loc : Loc) (name : Ident) (default : Option Expr)
  | typeVarTuple (loc : Loc) (name : Ident) (default : Option Expr)

/-- `alias_ty` -/
structure Alias where
  loc : Loc
  name : Ident
  asname : Option Ident

/-- `withitem_ty` -/
structure WithItem where
  contextExpr : Expr
  optionalVars : Option Expr

mutual
  /-- `stmt_ty` -/
  inductive Stmt where
    | functionDef (loc : Loc) (name : Ident) (args : Arguments) (body : List (Option Stmt))
        (decorators : List (Option Expr)) (returns : Option Expr) (typeComment : Option (List Nat))
        (typeParams : List (Option TypeParam))
    | asyncFunctionDef (loc : Loc) (name : Ident) (args : Arguments) (body : List (Option Stmt))
        (decorators : List (Option Expr)) (returns : Option Expr) (typeComment : Option (List Nat))
        (typeParams : List (Option TypeParam))
    | classDef (loc : Loc) (name : Ident) (bases : List (Option Expr)) (keywords : List Keyword)
        (body : List (Option Stmt)) (decorators : List (Option Expr))
        (typeParams : List (Option TypeParam))
    | return_ (loc : Loc) (value : Option Expr)
    | delete (loc : Loc) (targets : List (Option Expr))
    | assign (loc : Loc) (targets : List (Option Expr)) (value : Expr)
        (typeComment : Option (List Nat))
    | typeAlias (loc : Loc) (name : Expr) (typeParams : List (Option TypeParam)) (value : Expr)
    | augAssign (loc : Loc) (target : Expr) (op : Ctor) (value : Expr)
    | annAssign (loc : Loc) (target annotation : Expr) (value : Option Expr) (simple : Int)
    | for_ (loc : Loc) (target iter : Expr) (body orelse : List (Option Stmt))
        (typeComment : Option (List Nat))
    | asyncFor (loc : Loc) (target iter : Expr) (body orelse : List (Option Stmt))
        (typeComment : Option (List Nat))
    | while_ (loc : Loc) (test : Expr) (body orelse : List (Option Stmt))
    | if_ (loc : Loc) (test : Expr) (body orelse : List (Option Stmt))
    | with_ (loc : Loc) (items : List WithItem) (body : List (Option Stmt))
        (typeComment : Option (List Nat))
    | asyncWith (loc : Loc) (items : List WithItem) (body : List (Option Stmt))
        (typeComment : Option (List Nat))
    | match_ (loc : Loc) (subject : Expr) (cases : List MatchCase)
    | raise (loc : Loc) (exc cause : Option Expr)
    | try_ (loc : Loc) (body : List (Option Stmt)) (handlers : List Handler)
        (orelse finalbody : List (Option Stmt))
    | tryStar (loc : Loc) (body : List (Option Stmt)) (handlers : List Handler)
        (orelse finalbody : List (Option Stmt))
    | assert (loc : Loc) (test : Expr) (msg : Option Expr)
    | import_ (loc : Loc) (names : List Alias) (isLazy : Int)
    | importFrom (loc : Loc) (module : Option Ident) (names : List Alias) (level isLazy : Int)
    | global (loc : Loc) (names : List (Option Ident))
    | nonlocal (loc : Loc) (names : List (Option Ident))
    | expr (loc : Loc) (value : Expr)
    | pass (loc : Loc)
    | break_ (loc : Loc)
    | continue_ (loc : Loc)
  /-- `match_case_ty` -/
  inductive MatchCase where
    | mk (pattern : Pattern) (guard : Option Expr) (body : List (Option Stmt))
  /-- `excepthandler_ty`: its only kind, `ExceptHandler`. -/
  inductive Handler where
    | mk (loc : Loc) (type : Option Expr) (name : Option Ident) (body : List (Option Stmt))
end

/-- `mod_ty`. The type ignores of a `Module` are not read by the validator. -/
inductive Module where
  | module (body : List (Option Stmt))
  | interactive (body : List (Option Stmt))
  | expression (body : Expr)
  | functionType (argtypes : List (Option Expr)) (returns : Expr)

/-- `exp->lineno`, `exp->col_offset`, `exp->end_lineno`, `exp->end_col_offset`. -/
def Expr.loc : Expr → Loc
  | .boolOp l .. | .namedExpr l .. | .binOp l .. | .unaryOp l .. | .lambda l .. | .ifExp l ..
  | .dict l .. | .set l .. | .listComp l .. | .setComp l .. | .dictComp l .. | .generatorExp l ..
  | .await l .. | .yield l .. | .yieldFrom l .. | .compare l .. | .call l ..
  | .formattedValue l .. | .interpolation l .. | .joinedStr l .. | .templateStr l ..
  | .constant l .. | .attribute l .. | .subscript l .. | .starred l .. | .name l .. | .list l ..
  | .tuple l .. | .slice l .. => l

def Pattern.loc : Pattern → Loc
  | .matchValue l .. | .matchSingleton l .. | .matchSequence l .. | .matchMapping l ..
  | .matchClass l .. | .matchStar l .. | .matchAs l .. | .matchOr l .. => l

def TypeParam.loc : TypeParam → Loc
  | .typeVar l .. | .paramSpec l .. | .typeVarTuple l .. => l

def Stmt.loc : Stmt → Loc
  | .functionDef l .. | .asyncFunctionDef l .. | .classDef l .. | .return_ l .. | .delete l ..
  | .assign l .. | .typeAlias l .. | .augAssign l .. | .annAssign l .. | .for_ l ..
  | .asyncFor l .. | .while_ l .. | .if_ l .. | .with_ l .. | .asyncWith l .. | .match_ l ..
  | .raise l .. | .try_ l .. | .tryStar l .. | .assert l .. | .import_ l .. | .importFrom l ..
  | .global l .. | .nonlocal l .. | .expr l .. | .pass l | .break_ l | .continue_ l => l

end PyLean.PyGrammar.Check.Tree
