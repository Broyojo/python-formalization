import PyLean.PyGrammar.Unparse.Vis.Expr
import PyLean.PyGrammar.Unparse.AnyLaw

/-!
A `World` in which the bodies of Vis/ run: objects are constants, lists, tuples, iterators and nodes with an identity and any
fields, missing and odd ones too, and `self.traverse` goes down a tree by `NodeVisitor.visit` (Lib/ast.py:538-552). The difftest
difftest/pygrammar_unparse_vis.py runs it against `ast.unparse`.
-/

namespace PyLean.PyGrammar.Unparse.Vis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)

inductive V where
  | none | dots
  | bool (b : Bool)
  | int (i : Int)
  | float (bits : Nat)
  | complex (re im : Nat)
  | str (t : PStr)
  | bytes (t : PStr)
  | list (xs : List V)
  | tuple (xs : List V)
  /-- An AST node: its identity, its class, the attributes that can be read, and `_fields`. -/
  | node (id : Nat) (cls : String) (attrs : List (String × V)) (fields : List String)
  /-- An iterator with this number, and a `zip` of two. -/
  | it (n : Nat)
  | zip (strict : Bool) (a b : Nat)
  deriving Inhabited

namespace V

def typeName : V → String
  | none => "NoneType" | dots => "ellipsis" | bool _ => "bool" | int _ => "int" | float _ => "float" | complex _ _ => "complex"
  | str _ => "str" | bytes _ => "bytes" | list _ => "list" | tuple _ => "tuple" | node _ c _ _ => c | it _ => "list_iterator"
  | zip _ _ _ => "zip"

def truth : V → Bool
  | none => false | bool b => b | int i => i != 0 | float b => b &&& 0x7FFFFFFFFFFFFFFF != 0
  | complex r i => (r &&& 0x7FFFFFFFFFFFFFFF != 0) || (i &&& 0x7FFFFFFFFFFFFFFF != 0)
  | str t | bytes t => !t.isEmpty
  | list t | tuple t => !t.isEmpty
  | _ => true

def isClass : V → String → Bool
  | bool _, "int" => true
  | v, c => v.typeName == c

/-- `==` of dict keys. -/
def keyEq : V → V → Bool
  | none, none | dots, dots => true
  | int a, int b => a == b
  | bool a, int b => (if a then 1 else 0) == b
  | int a, bool b => a == (if b then 1 else 0)
  | bool a, bool b => a == b
  | float a, float b => a == b
  | complex a b, complex c d => a == c && b == d
  | str a, str b | bytes a, bytes b => a == b
  | tuple a, tuple b => go a b
  | node a _ _ _, node b _ _ _ => a == b
  | it a, it b => a == b
  | zip _ a b, zip _ c d => a == c && b == d
  | _, _ => false
where
  go : List V → List V → Bool
    | [], [] => true
    | a :: as, b :: bs => keyEq a b && go as bs
    | _, _ => false

/-- The class that has no hash, for a key that has none. -/
def unhashable : V → Option String
  | list _ => some "list"
  | tuple xs => go xs
  | _ => Option.none
where
  go : List V → Option String
    | [] => Option.none
    | a :: as => match unhashable a with
      | some c => some c
      | Option.none => go as

/-- `repr`, but for a node. -/
def repr : V → Option PStr
  | none => some (cs "None") | dots => some (cs "Ellipsis") | bool b => some (cs (if b then "True" else "False"))
  | int i => if intTooLong i then Option.none else some (intRepr i)
  | float b => some (floatRepr b) | complex r i => some (complexRepr r i) | str t => some (strRepr t) | bytes t => some (bytesRepr t)
  | list xs => (go xs).map fun t => cs "[" ++ t ++ cs "]"
  | tuple [x] => (repr x).map fun t => cs "(" ++ t ++ cs ",)"
  | tuple xs => (go xs).map fun t => cs "(" ++ t ++ cs ")"
  | _ => Option.none
where
  go : List V → Option PStr
    | [] => some []
    | [x] => repr x
    | x :: xs => do return (← repr x) ++ cs ", " ++ (← go xs)

/-- What `iter` goes over. -/
def items? : V → Option (List V)
  | list xs | tuple xs => some xs
  | str t => some (t.map fun c => str [c])
  | bytes t => some (t.map fun c => int (c : Nat))
  | _ => Option.none

end V

/-- The iterators, by number. -/
structure Ext where
  its : List (List V) := []

abbrev TM := M Ext V

def typeErr {α : Type} (m : String) : TM α := raise (.py (.typeError m))
def outside {α : Type} : TM α := raise .fuel
def modExt (f : Ext → Ext) : TM Unit := modS fun s => { s with ext := f s.ext }

def newIter (v : V) : TM Nat := do
  match v with
  | .it n => return n
  | _ => match v.items? with
    | some xs => do
      let s ← getS
      modExt fun e => { its := e.its ++ [xs] }
      return s.ext.its.length
    | none => typeErr s!"'{v.typeName}' object is not iterable"

def pop (n : Nat) : TM (Option V) := do
  let s ← getS
  match s.ext.its.getD n [] with
  | [] => return none
  | x :: xs => do
    modExt fun e => { its := e.its.set n xs }
    return some x

/-- `next(it)`; for a zip Python/bltinmodule.c `zip_next`. -/
def nextT : V → TM (Option V)
  | .it n => pop n
  | .zip strict a b => do
    match ← pop a with
    | some x => match ← pop b with
      | some y => return some (.tuple [x, y])
      | none =>
        if strict then raise (.py (.valueError "zip() argument 2 is shorter than argument 1"))
        return none
    | none =>
      if strict then
        match ← pop b with
        | some _ => raise (.py (.valueError "zip() argument 2 is longer than argument 1"))
        | none => return none
      return none
  | v => typeErr s!"'{v.typeName}' object is not an iterator"

def itemT : V → Nat → TM V
  | v, i =>
    let get (xs : List V) : TM V := match xs[i]? with
      | some x => pure x
      | none => raise (.py (.indexError s!"{v.typeName} index out of range"))
    match v with
    | .list xs | .tuple xs => get xs
    | .str t => get (t.map fun c => V.str [c])
    | .bytes t => get (t.map fun c => V.int (c : Nat))
    | _ => typeErr s!"'{v.typeName}' object is not subscriptable"

def addT : V → V → TM V
  | .list a, .list b => pure (.list (a ++ b))
  | .tuple a, .tuple b => pure (.tuple (a ++ b))
  | .str a, .str b => pure (.str (a ++ b))
  | .int a, .int b => pure (.int (a + b))
  | .bool a, .bool b => pure (.int ((if a then 1 else 0) + (if b then 1 else 0)))
  | .int a, .bool b => pure (.int (a + (if b then 1 else 0)))
  | .bool a, .int b => pure (.int ((if a then 1 else 0) + b))
  | a@(.list _), b | a@(.tuple _), b | a@(.str _), b =>
    typeErr s!"can only concatenate {a.typeName} (not \"{b.typeName}\") to {a.typeName}"
  | .bytes a, .bytes b => pure (.bytes (a ++ b))
  | .bytes _, b => typeErr s!"can't concat {b.typeName} to bytes"
  | a, b => typeErr s!"unsupported operand type(s) for +: '{a.typeName}' and '{b.typeName}'"

def intOf : V → Option Int
  | .int i => some i
  | .bool b => some (if b then 1 else 0)
  | _ => none

def keyCheck (k : V) : TM Unit :=
  match k.unhashable with
  | some c => typeErr s!"cannot use '{k.typeName}' as a dict key (unhashable type: '{c}')"
  | none => pure ()

def setKey {α : Type} (k : V) (a : α) : List (V × α) → List (V × α)
  | [] => [(k, a)]
  | (k', a') :: r => if V.keyEq k' k then (k', a) :: r else (k', a') :: setKey k a r

def joinT (parts : List V) : TM PStr :=
  let rec go : Nat → List V → TM PStr
    | _, [] => pure []
    | i, v :: r => match v with
      | .str t => do return t ++ (← go (i + 1) r)
      | _ => typeErr s!"sequence item {i}: expected str instance, {v.typeName} found"
  go 0 parts

def reprT (v : V) : TM PStr :=
  match v.repr with
  | some t => pure t
  | none => match v with
    | .int _ => raise (.py (.valueError intReprLimit))
    | _ => outside

/-- The operations on these objects; the calls that go down a tree are given. -/
def treeOps (fuel : Nat) (tr nv : V → TM Unit) (inn : V → Bool → TM Unit) : World Ext V where
  none := .none
  str := .str
  int := .int
  list := .list
  isNone v := match v with | .none => true | _ => false
  isDots v := match v with | .dots => true | _ => false
  getattr v n := match v with
    | .node _ c as _ => match as.lookup n with
      | some x => pure x
      | none => raise (.py (.named "AttributeError" s!"'{c}' object has no attribute '{n}'"))
    | _ => raise (.py (.named "AttributeError" s!"'{v.typeName}' object has no attribute '{n}'"))
  hasattr v n := match v with
    | .node _ _ as _ => pure (as.lookup n).isSome
    | _ => pure false
  truth v := pure v.truth
  isinst v cs := pure (cs.any v.isClass)
  clsName v := pure v.typeName
  len v := match v with
    | .list xs | .tuple xs => pure xs.length
    | .str t | .bytes t => pure t.length
    | _ => typeErr s!"object of type '{v.typeName}' has no len()"
  item := itemT
  tail v := match v with
    | .list xs => pure (.list (xs.drop 1))
    | .tuple xs => pure (.tuple (xs.drop 1))
    | .str t => pure (.str (t.drop 1))
    | .bytes t => pure (.bytes (t.drop 1))
    | _ => typeErr s!"'{v.typeName}' object is not subscriptable"
  iter v := match v with
    | .zip _ _ _ => pure v
    | _ => do return .it (← newIter v)
  next := nextT
  unpack2 v := match v with
    | .tuple [a, b] => pure (a, b)
    | _ => outside
  zip strict a b := do return .zip strict (← newIter a) (← newIter b)
  star v := match v.items? with
    | some xs => pure xs
    | none => typeErr s!"Value after * must be an iterable, not {v.typeName}"
  add := addT
  cat t o := match o with
    | .str u => pure (t ++ u)
    | _ => typeErr s!"can only concatenate str (not \"{o.typeName}\") to str"
  times t o := match intOf o with
    -- a text of more than 10^8 repetitions is left out: CPython can answer it with a MemoryError or an OverflowError
    | some i => if i > 100000000 then raise .fuel else pure (List.replicate i.toNat t).flatten
    | none => typeErr s!"can't multiply sequence by non-int of type '{o.typeName}'"
  eqStr o t := match o with
    | .str u => pure (u == t)
    | _ => pure false
  neInt o i := match intOf o with
    | some j => pure (i != j)
    | none => pure true
  chr o := match intOf o with
    | some i => if 0 ≤ i ∧ i < 0x110000 then pure [i.toNat] else raise (.py (.valueError "chr() arg not in range(0x110000)"))
    | none => typeErr s!"'{o.typeName}' object cannot be interpreted as an integer"
  format v := match v with
    | .str t => pure t
    | _ => reprT v
  repr v := do return .str (← reprT v)
  replace v a b := match v with
    | .str t => pure (.str (Any.strReplace a b t))
    | _ => outside
  startswith v t := match v with
    | .str u => pure (.bool (t.isPrefixOf u))
    | .bytes _ => typeErr "startswith first arg must be bytes or a tuple of bytes, not str"
    | _ => raise (.py (.named "AttributeError" s!"'{v.typeName}' object has no attribute 'startswith'"))
  strOf v := match v with
    | .str t => pure t
    | _ => outside
  join := joinT
  dget d k := do
    keyCheck k
    return (d.find? fun e => V.keyEq e.1 k).map (·.2)
  dset d k a := do
    keyCheck k
    return setKey k a d
  isStop e := match e with
    | .stop _ | .py .stopIteration => true
    | _ => false
  traverse := tr
  nvisit := nv
  inner := inn
  fuel := fuel

/-- `NodeVisitor.generic_visit(node)`, Lib/ast.py:544-552, with `self.visit` the one of `Unparser`. -/
def genericVisit (W : World Ext V) (v : V) : TM Unit := do
  match v with
  | .node _ _ attrs fields =>
    fields.forM fun f => match attrs.lookup f with
      | some (.list xs) => xs.forM fun x => match x with
        | .node _ _ _ _ => do let _ ← visit W x
        | _ => pure ()
      | some x@(.node _ _ _ _) => do let _ ← visit W x
      | _ => pure ()
  | _ => raise (.py (.named "AttributeError" s!"'{v.typeName}' object has no attribute '_fields'"))

/-- `NodeVisitor.visit(node)`, Lib/ast.py:538-542: the visitor by the name of the class. -/
def dispatch (W : World Ext V) (v : V) : TM Unit :=
  match v.typeName with
  | "Module" => vModule W v | "Interactive" => vInteractive W v | "FunctionType" => vFunctionType W v | "Expr" => vExpr W v
  | "NamedExpr" => vNamedExpr W v | "Import" => vImport W v | "ImportFrom" => vImportFrom W v | "Assign" => vAssign W v
  | "AugAssign" => vAugAssign W v | "AnnAssign" => vAnnAssign W v | "Return" => vReturn W v | "Pass" => vPass W v
  | "Break" => vBreak W v | "Continue" => vContinue W v | "Delete" => vDelete W v | "Assert" => vAssert W v
  | "Global" => vGlobal W v | "Nonlocal" => vNonlocal W v | "Await" => vAwait W v | "Yield" => vYield W v
  | "YieldFrom" => vYieldFrom W v | "Raise" => vRaise W v | "Try" => vTry W v | "TryStar" => vTryStar W v
  | "ExceptHandler" => vExceptHandler W v | "ClassDef" => vClassDef W v | "FunctionDef" => vFunctionDef W v
  | "AsyncFunctionDef" => vAsyncFunctionDef W v | "TypeVar" => vTypeVar W v | "TypeVarTuple" => vTypeVarTuple W v
  | "ParamSpec" => vParamSpec W v | "TypeAlias" => vTypeAlias W v | "For" => vFor W v | "AsyncFor" => vAsyncFor W v
  | "If" => vIf W v | "While" => vWhile W v | "With" => vWith W v | "AsyncWith" => vAsyncWith W v
  | "JoinedStr" => vJoinedStr W v | "TemplateStr" => vTemplateStr W v | "FormattedValue" => vFormattedValue W v
  | "Interpolation" => vInterpolation W v | "Name" => vName W v | "Constant" => vConstant W v | "List" => vList W v
  | "ListComp" => vListComp W v | "GeneratorExp" => vGeneratorExp W v | "SetComp" => vSetComp W v | "DictComp" => vDictComp W v
  | "comprehension" => vComprehension W v | "IfExp" => vIfExp W v | "Set" => vSet W v | "Dict" => vDict W v
  | "Tuple" => vTuple W v | "UnaryOp" => vUnaryOp W v | "BinOp" => vBinOp W v | "Compare" => vCompare W v
  | "BoolOp" => vBoolOp W v | "Attribute" => vAttribute W v | "Call" => vCall W v | "Subscript" => vSubscript W v
  | "Starred" => vStarred W v | "Ellipsis" => vEllipsis W v | "Slice" => vSlice W v | "Match" => vMatch W v
  | "arg" => vArg W v | "arguments" => vArguments W v | "keyword" => vKeyword W v | "Lambda" => vLambda W v
  | "alias" => vAlias W v | "withitem" => vWithitem W v | "match_case" => vMatchCase W v | "MatchValue" => vMatchValue W v
  | "MatchSingleton" => vMatchSingleton W v | "MatchSequence" => vMatchSequence W v | "MatchStar" => vMatchStar W v
  | "MatchMapping" => vMatchMapping W v | "MatchClass" => vMatchClass W v | "MatchAs" => vMatchAs W v | "MatchOr" => vMatchOr W v
  | _ => genericVisit W v

/-- The world in which `self.traverse` goes at most `n` levels down. -/
def tree (fuel : Nat) : Nat → World Ext V
  | 0 => treeOps fuel (fun _ => outside) (fun _ => outside) fun _ _ => outside
  | n + 1 =>
    let W := tree fuel n
    treeOps fuel (traverse W) (dispatch W) (innerBody W)

/-- `Unparser().visit(node)`: the outcome and the unparser that is left. -/
def unparse (fuel depth : Nat) (v : V) : Out (US Ext V) V PStr := visit (tree fuel depth) v (US.fresh {})

end PyLean.PyGrammar.Unparse.Vis
