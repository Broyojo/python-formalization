import PyLean.DiffCore
import PyLean.PyGrammar.Check.Tree.Validate

/-!
Decoding of the C tree for the difftest. The encoding is that of `Ast.ofJ`, with fields in ASDL
order, except that a constant is `{"o": object}` or `{"nest": n}`: `n` tuples around `()`.
-/

namespace PyLean.PyGrammar.Check.Tree

open Lean PyLean PyLean.Diff

abbrev R := Except String

def jList {α : Type} (f : Json → R α) (j : Json) : R (List α) := do (← j.getArr?).toList.mapM f

def jOpt {α : Type} (f : Json → R α) (j : Json) : R (Option α) :=
  if j.isNull then return none else return some (← f j)

/-- `_field_types` has `str` for both `identifier` and `string`, so either key may come. -/
def jIdent (j : Json) : R Ident := do
  match j.getObjVal? "id" with
  | .ok v => fromJson? v
  | .error _ => fromJson? (← j.getObjVal? "s")

def jStr (j : Json) : R (List Nat) := do fromJson? (← j.getObjVal? "s")

/-- An ASDL `int?` that is absent is 0 in C. -/
def jInt (j : Json) : R Int := do if j.isNull then return 0 else (← j.getObjVal? "n").getInt?

def jCtor (j : Json) : R Ctor := do
  let name ← (← j.getObjVal? "c").getStr?
  let some c := Ctor.ofName? name | throw s!"unknown ctor {name}"
  return c

def jCtx (j : Json) : R ECtx := do
  match ← (← j.getObjVal? "c").getStr? with
  | "Load" => return .load
  | "Store" => return .store
  | "Del" => return .del
  | s => throw s!"bad ctx {s}"

def jLoc (j : Json) : R Loc := do
  match ← jList (fun x => x.getInt?) (← j.getObjVal? "l") with
  | [a, b, c, d] => return ⟨a, b, c, d⟩
  | _ => throw "bad loc"

/-- The name and the fields of a node. -/
def jNode (j : Json) : R (String × List Json) := do
  return (← (← j.getObjVal? "c").getStr?, (← (← j.getObjVal? "f").getArr?).toList)

partial def jCObj (j : Json) : R CObj := do
  let b ← match ← getStr j "b" with
    | "none" => pure CBase.none | "ellipsis" => pure .ellipsis | "int" => pure .int
    | "float" => pure .float | "complex" => pure .complex | "bool" => pure .bool
    | "str" => pure .str | "bytes" => pure .bytes | "tuple" => pure .tuple
    | "frozenset" => pure .frozenset | "other" => pure .other
    | s => throw s!"bad base {s}"
  return .obj ⟨← getStr j "n", b, ← getBool j "x"⟩ (← jList jCObj (← j.getObjVal? "i"))

def jConst (j : Json) : R ObjRef := do
  match j.getObjVal? "nest" with
  | .ok n =>
    let n ← n.getNat?
    return ⟨0, n.fold (fun _ _ o => .obj ⟨"tuple", .tuple, true⟩ [o])
      (.obj ⟨"tuple", .tuple, true⟩ [])⟩
  | .error _ => return ⟨← (← j.getObjVal? "a").getNat?, ← jCObj (← j.getObjVal? "o")⟩

mutual
  partial def jExprs (j : Json) : R (List (Option Expr)) := jList (jOpt jExpr) j

  partial def jExpr (j : Json) : R Expr := do
    let l ← jLoc j
    match ← jNode j with
    | ("BoolOp", [op, vs]) => return .boolOp l (← jCtor op) (← jExprs vs)
    | ("NamedExpr", [t, v]) => return .namedExpr l (← jExpr t) (← jExpr v)
    | ("BinOp", [a, op, b]) => return .binOp l (← jExpr a) (← jCtor op) (← jExpr b)
    | ("UnaryOp", [op, o]) => return .unaryOp l (← jCtor op) (← jExpr o)
    | ("Lambda", [a, b]) => return .lambda l (← jArguments a) (← jExpr b)
    | ("IfExp", [t, b, o]) => return .ifExp l (← jExpr t) (← jExpr b) (← jExpr o)
    | ("Dict", [ks, vs]) => return .dict l (← jExprs ks) (← jExprs vs)
    | ("Set", [es]) => return .set l (← jExprs es)
    | ("ListComp", [e, g]) => return .listComp l (← jExpr e) (← jList jComp g)
    | ("SetComp", [e, g]) => return .setComp l (← jExpr e) (← jList jComp g)
    | ("DictComp", [k, v, g]) =>
      return .dictComp l (← jExpr k) (← jOpt jExpr v) (← jList jComp g)
    | ("GeneratorExp", [e, g]) => return .generatorExp l (← jExpr e) (← jList jComp g)
    | ("Await", [v]) => return .await l (← jExpr v)
    | ("Yield", [v]) => return .yield l (← jOpt jExpr v)
    | ("YieldFrom", [v]) => return .yieldFrom l (← jExpr v)
    | ("Compare", [a, ops, cs]) =>
      return .compare l (← jExpr a) (← jList jCtor ops) (← jExprs cs)
    | ("Call", [f, as, ks]) => return .call l (← jExpr f) (← jExprs as) (← jList jKeyword ks)
    | ("FormattedValue", [v, c, s]) =>
      return .formattedValue l (← jExpr v) (← jInt c) (← jOpt jExpr s)
    | ("Interpolation", [v, s, c, f]) =>
      return .interpolation l (← jExpr v) (← jConst s) (← jInt c) (← jOpt jExpr f)
    | ("JoinedStr", [vs]) => return .joinedStr l (← jExprs vs)
    | ("TemplateStr", [vs]) => return .templateStr l (← jExprs vs)
    | ("Constant", [v, k]) => return .constant l (← jConst v) (← jOpt jStr k)
    | ("Attribute", [v, a, c]) => return .attribute l (← jExpr v) (← jIdent a) (← jCtx c)
    | ("Subscript", [v, s, c]) => return .subscript l (← jExpr v) (← jExpr s) (← jCtx c)
    | ("Starred", [v, c]) => return .starred l (← jExpr v) (← jCtx c)
    | ("Name", [n, c]) => return .name l (← jIdent n) (← jCtx c)
    | ("List", [es, c]) => return .list l (← jExprs es) (← jCtx c)
    | ("Tuple", [es, c]) => return .tuple l (← jExprs es) (← jCtx c)
    | ("Slice", [a, b, c]) =>
      return .slice l (← jOpt jExpr a) (← jOpt jExpr b) (← jOpt jExpr c)
    | (n, _) => throw s!"bad expr {n}"

  partial def jComp (j : Json) : R Comprehension := do
    match ← jNode j with
    | (_, [t, i, ifs, a]) => return .mk (← jExpr t) (← jExpr i) (← jExprs ifs) (← jInt a)
    | _ => throw "bad comprehension"

  partial def jKeyword (j : Json) : R Keyword := do
    match ← jNode j with
    | (_, [a, v]) => return .mk (← jLoc j) (← jOpt jIdent a) (← jExpr v)
    | _ => throw "bad keyword"

  partial def jArg (j : Json) : R Arg := do
    match ← jNode j with
    | (_, [a, n, t]) => return .mk (← jLoc j) (← jIdent a) (← jOpt jExpr n) (← jOpt jStr t)
    | _ => throw "bad arg"

  partial def jArguments (j : Json) : R Arguments := do
    match ← jNode j with
    | (_, [po, as, va, ko, kd, kw, d]) =>
      return .mk (← jList jArg po) (← jList jArg as) (← jOpt jArg va) (← jList jArg ko)
        (← jExprs kd) (← jOpt jArg kw) (← jExprs d)
    | _ => throw "bad arguments"
end

partial def jPattern (j : Json) : R Pattern := do
  let l ← jLoc j
  match ← jNode j with
  | ("MatchValue", [v]) => return .matchValue l (← jExpr v)
  | ("MatchSingleton", [v]) => return .matchSingleton l (← jConst v)
  | ("MatchSequence", [ps]) => return .matchSequence l (← jList jPattern ps)
  | ("MatchMapping", [ks, ps, r]) =>
    return .matchMapping l (← jList jExpr ks) (← jList jPattern ps) (← jOpt jIdent r)
  | ("MatchClass", [c, ps, as, kps]) =>
    return .matchClass l (← jExpr c) (← jList jPattern ps) (← jList jIdent as)
      (← jList jPattern kps)
  | ("MatchStar", [n]) => return .matchStar l (← jOpt jIdent n)
  | ("MatchAs", [p, n]) => return .matchAs l (← jOpt jPattern p) (← jOpt jIdent n)
  | ("MatchOr", [ps]) => return .matchOr l (← jList jPattern ps)
  | (n, _) => throw s!"bad pattern {n}"

def jTypeParam (j : Json) : R TypeParam := do
  let l ← jLoc j
  match ← jNode j with
  | ("TypeVar", [n, b, d]) => return .typeVar l (← jIdent n) (← jOpt jExpr b) (← jOpt jExpr d)
  | ("ParamSpec", [n, d]) => return .paramSpec l (← jIdent n) (← jOpt jExpr d)
  | ("TypeVarTuple", [n, d]) => return .typeVarTuple l (← jIdent n) (← jOpt jExpr d)
  | (n, _) => throw s!"bad type_param {n}"

def jAlias (j : Json) : R Alias := do
  match ← jNode j with
  | (_, [n, a]) => return ⟨← jLoc j, ← jIdent n, ← jOpt jIdent a⟩
  | _ => throw "bad alias"

def jItem (j : Json) : R WithItem := do
  match ← jNode j with
  | (_, [e, v]) => return ⟨← jExpr e, ← jOpt jExpr v⟩
  | _ => throw "bad withitem"

mutual
  partial def jStmts (j : Json) : R (List (Option Stmt)) := jList (jOpt jStmt) j

  partial def jStmt (j : Json) : R Stmt := do
    let l ← jLoc j
    match ← jNode j with
    | ("FunctionDef", [n, a, b, d, r, c, t]) =>
      return .functionDef l (← jIdent n) (← jArguments a) (← jStmts b) (← jExprs d)
        (← jOpt jExpr r) (← jOpt jStr c) (← jList (jOpt jTypeParam) t)
    | ("AsyncFunctionDef", [n, a, b, d, r, c, t]) =>
      return .asyncFunctionDef l (← jIdent n) (← jArguments a) (← jStmts b) (← jExprs d)
        (← jOpt jExpr r) (← jOpt jStr c) (← jList (jOpt jTypeParam) t)
    | ("ClassDef", [n, bs, ks, b, d, t]) =>
      return .classDef l (← jIdent n) (← jExprs bs) (← jList jKeyword ks) (← jStmts b)
        (← jExprs d) (← jList (jOpt jTypeParam) t)
    | ("Return", [v]) => return .return_ l (← jOpt jExpr v)
    | ("Delete", [ts]) => return .delete l (← jExprs ts)
    | ("Assign", [ts, v, c]) => return .assign l (← jExprs ts) (← jExpr v) (← jOpt jStr c)
    | ("TypeAlias", [n, t, v]) =>
      return .typeAlias l (← jExpr n) (← jList (jOpt jTypeParam) t) (← jExpr v)
    | ("AugAssign", [t, op, v]) => return .augAssign l (← jExpr t) (← jCtor op) (← jExpr v)
    | ("AnnAssign", [t, a, v, s]) =>
      return .annAssign l (← jExpr t) (← jExpr a) (← jOpt jExpr v) (← jInt s)
    | ("For", [t, i, b, o, c]) =>
      return .for_ l (← jExpr t) (← jExpr i) (← jStmts b) (← jStmts o) (← jOpt jStr c)
    | ("AsyncFor", [t, i, b, o, c]) =>
      return .asyncFor l (← jExpr t) (← jExpr i) (← jStmts b) (← jStmts o) (← jOpt jStr c)
    | ("While", [t, b, o]) => return .while_ l (← jExpr t) (← jStmts b) (← jStmts o)
    | ("If", [t, b, o]) => return .if_ l (← jExpr t) (← jStmts b) (← jStmts o)
    | ("With", [is, b, c]) => return .with_ l (← jList jItem is) (← jStmts b) (← jOpt jStr c)
    | ("AsyncWith", [is, b, c]) =>
      return .asyncWith l (← jList jItem is) (← jStmts b) (← jOpt jStr c)
    | ("Match", [s, cs]) => return .match_ l (← jExpr s) (← jList jCase cs)
    | ("Raise", [e, c]) => return .raise l (← jOpt jExpr e) (← jOpt jExpr c)
    | ("Try", [b, h, o, f]) =>
      return .try_ l (← jStmts b) (← jList jHandler h) (← jStmts o) (← jStmts f)
    | ("TryStar", [b, h, o, f]) =>
      return .tryStar l (← jStmts b) (← jList jHandler h) (← jStmts o) (← jStmts f)
    | ("Assert", [t, m]) => return .assert l (← jExpr t) (← jOpt jExpr m)
    | ("Import", [ns, z]) => return .import_ l (← jList jAlias ns) (← jInt z)
    | ("ImportFrom", [m, ns, lv, z]) =>
      return .importFrom l (← jOpt jIdent m) (← jList jAlias ns) (← jInt lv) (← jInt z)
    | ("Global", [ns]) => return .global l (← jList (jOpt jIdent) ns)
    | ("Nonlocal", [ns]) => return .nonlocal l (← jList (jOpt jIdent) ns)
    | ("Expr", [v]) => return .expr l (← jExpr v)
    | ("Pass", []) => return .pass l
    | ("Break", []) => return .break_ l
    | ("Continue", []) => return .continue_ l
    | (n, _) => throw s!"bad stmt {n}"

  partial def jCase (j : Json) : R MatchCase := do
    match ← jNode j with
    | (_, [p, g, b]) => return .mk (← jPattern p) (← jOpt jExpr g) (← jStmts b)
    | _ => throw "bad match_case"

  partial def jHandler (j : Json) : R Handler := do
    match ← jNode j with
    | (_, [t, n, b]) => return .mk (← jLoc j) (← jOpt jExpr t) (← jOpt jIdent n) (← jStmts b)
    | _ => throw "bad handler"
end

def jModule (j : Json) : R Module := do
  match ← jNode j with
  | ("Module", [b, _]) => return .module (← jStmts b)
  | ("Interactive", [b]) => return .interactive (← jStmts b)
  | ("Expression", [b]) => return .expression (← jExpr b)
  | ("FunctionType", [as, r]) => return .functionType (← jExprs as) (← jExpr r)
  | (n, _) => throw s!"bad mod {n}"

end PyLean.PyGrammar.Check.Tree
