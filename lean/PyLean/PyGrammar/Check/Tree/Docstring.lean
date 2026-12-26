import PyLean.PyGrammar.Check.Tree.Validate

/-!
`_PyAST_GetDocString` (`Python/ast.c:1101-1115`) and the two Python functions that do the same:
`ast.get_docstring` (`Lib/ast.py:330-351`) and `get_raw_docstring` of `Lib/_ast_unparse.py`
(`:158-172`, "Logic mirrored from `_PyAST_GetDocString`").

The C function asks `PyUnicode_CheckExact`, the Python functions `isinstance(node.value, str)`, so
they are three models here, and they differ on an instance of a subclass of `str`.

The body is a list of statements without a `None`: the callers run `_PyAST_Validate` first, and
`validate_stmts` refuses one. The Python functions are taken on nodes of the `ast` classes
themselves, with `node` a module, a class or a function.
-/

namespace PyLean.PyGrammar.Check.Tree

open PyLean

/-- `isinstance(value, str)` -/
def isStrInstance (o : CObj) : Bool := o.type.base == .str

/-- `_PyAST_GetDocString`, `Python/ast.c:1101-1115`. -/
def getDocString (body : List Stmt) : Option ObjRef :=
  match body with
  | [] => none
  | st :: _ =>
    match st with
    | .expr _ e =>
      match e with
      | .constant _ value _ => if isExact value.obj .str then some value else none
      | _ => none
    | _ => none

/-- `isinstance(st, Expr)` -/
def Stmt.isExpr : Stmt → Bool
  | .expr .. => true
  | _ => false

/-- `ast.get_docstring(node, clean=False)`, `Lib/ast.py:341-347`, on `node.body`. -/
def pyGetDocstring (body : List Stmt) : Option ObjRef :=
  -- :341-342 `if not(node.body and isinstance(node.body[0], Expr)): return None`
  if !(!body.isEmpty && body.head?.any Stmt.isExpr) then none
  else
    match body with
    | .expr _ (.constant _ value _) :: _ => if isStrInstance value.obj then some value else none
    | _ => none

/-- `get_raw_docstring`, `Lib/_ast_unparse.py:158-172`: it returns the `Constant` node, here its
value. -/
def pyRawDocstring (body : List Stmt) : Option ObjRef :=
  if body.length < 1 then none
  else
    match body with
    | .expr _ node :: _ =>
      match node with
      | .constant _ value _ => if isStrInstance value.obj then some value else none
      | _ => none
    | _ => none

end PyLean.PyGrammar.Check.Tree
