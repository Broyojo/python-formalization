import PyLean.PyGrammar.Check.Tree.Validate

/-!
What `Python/ast.c` checks, as data.

`row` is a table: for each C function and argument, the list of its steps in the order of the C
code. A step is a condition with the exception it raises when it does not hold (`need`), a stack
check (`stack`), or another function with its argument (`sub`). The table has no control flow: a
row says nothing about what happens after a failure, and a row for a list is the concatenation of
the rows of its elements. `flat` writes a whole tree out as one list of checks, in order, and
`firstFail` is the first check of the list that fails.

The theorems of `Tree/Walk.lean` say that every validator returns exactly this, for every tree and
every stack: it accepts when all the checks hold, and otherwise raises the exception of the first
one that does not.
-/

namespace PyLean.PyGrammar.Check.Tree

open PyLean

/-- A C function with its argument. -/
inductive Item where
  | name (n : Ident)
  | capture (n : Ident)
  | constant (o : CObj)
  | expr (e : Expr) (ctx : ECtx)
  | exprs (es : List (Option Expr)) (ctx : ECtx) (nullOk : Bool)
  | comprehension (gens : List Comprehension)
  | keywords (ks : List Keyword)
  | args (as : List Arg)
  | arguments (a : Arguments)
  | matchValue (e : Expr)
  | pattern (p : Pattern) (starOk : Bool)
  | patterns (ps : List Pattern) (starOk : Bool)
  | importNames (as : List Alias) (what owner : String)
  | assignlist (ts : List (Option Expr)) (ctx : ECtx)
  | typeParam (tp : TypeParam)
  | typeParams (tps : List (Option TypeParam))
  | body (b : List (Option Stmt)) (owner : String)
  | stmt (s : Stmt)
  | stmts (ss : List (Option Stmt))
  | validate (m : Module)

/-- The C function of an item. -/
def Item.fn : Item → CFn
  | .name .. => .name | .capture .. => .capture | .constant .. => .constant | .expr .. => .expr
  | .exprs .. => .exprs | .comprehension .. => .comprehension | .keywords .. => .keywords
  | .args .. => .args | .arguments .. => .arguments | .matchValue .. => .matchValue
  | .pattern .. => .pattern | .patterns .. => .patterns | .importNames .. => .importNames
  | .assignlist .. => .assignlist | .typeParam .. => .typeParam | .typeParams .. => .typeParams
  | .body .. => .body | .stmt .. => .stmt | .stmts .. => .stmts | .validate .. => .validate

/-- One step of a row. -/
inductive Step where
  /-- The condition `ok`, and what is raised when it is false. -/
  | need (ok : Bool) (exc : PyExc)
  /-- `ENTER_RECURSIVE()` -/
  | stack
  /-- A call. -/
  | sub (i : Item)

/-- A condition whose failure is a `ValueError`. -/
abbrev Step.value (ok : Bool) (msg : String) : Step := .need ok (.valueError msg)

/-- A condition whose failure is a `TypeError`. -/
abbrev Step.type (ok : Bool) (msg : String) : Step := .need ok (.typeError msg)

/-- An expression that may be absent. -/
def opt (ctx : ECtx) : Option Expr → List Step
  | none => []
  | some e => [.sub (.expr e ctx)]

/-- Positions: the lines are in order; a negative line or column is allowed only when start and end
are equal; the columns are in order when the lines are equal. -/
def posRow (l : Loc) : List Step :=
  [.value (decide (l.lineno ≤ l.endLineno))
      ("AST node line range (" ++ toString l.lineno ++ ", " ++ toString l.endLineno ++
        ") is not valid"),
   .value (decide ((0 ≤ l.lineno ∨ l.endLineno = l.lineno) ∧
        (0 ≤ l.colOffset ∨ l.colOffset = l.endColOffset)))
      ("AST node column range (" ++ toString l.colOffset ++ ", " ++ toString l.endColOffset ++
        ") for line range (" ++ toString l.lineno ++ ", " ++ toString l.endLineno ++
        ") is not valid"),
   .value (decide (l.lineno = l.endLineno → l.colOffset ≤ l.endColOffset))
      ("line " ++ toString l.lineno ++ ", column " ++ toString l.colOffset ++ "-" ++
        toString l.endColOffset ++ " is not a valid range")]

/-- A name is none of the three constants. -/
def nameRow (n : Ident) : List Step :=
  [.value (decide (n ≠ ascii "None")) "identifier field can't represent 'None' constant",
   .value (decide (n ≠ ascii "True")) "identifier field can't represent 'True' constant",
   .value (decide (n ≠ ascii "False")) "identifier field can't represent 'False' constant"]

/-- The `ctx` field of the six kinds of expression that have one. -/
def Expr.ownCtx : Expr → Option ECtx
  | .attribute _ _ _ c | .subscript _ _ _ c | .starred _ _ c | .name _ _ c | .list _ _ c
  | .tuple _ _ c => some c
  | _ => none

/-- The identifier of a `Name`, checked before its context. -/
def Expr.idRow : Expr → List Step
  | .name _ id _ => [.sub (.name id)]
  | _ => []

/-- The context: an expression with a `ctx` field has the context of its place, and one without can
only be loaded. -/
def ctxRow (e : Expr) (ctx : ECtx) : List Step :=
  match e.ownCtx with
  | none => [.value (decide (ctx = .load))
      ("expression which can't be assigned to in " ++ ctxName ctx ++ " context")]
  | some own => [.value (decide (own = ctx))
      ("expression must have " ++ ctxName ctx ++ " context but has " ++ ctxName own ++ " instead")]

/-- `comprehension`s: the target is stored to, the iterable and the conditions are loaded. -/
def genRow : Comprehension → List Step
  | .mk target iter ifs _ => [.sub (.expr target .store), .sub (.expr iter .load),
      .sub (.exprs ifs .load false)]

/-- What each kind of expression asks of its fields, after its position and context. -/
def exprRow (ctx : ECtx) : Expr → List Step
  | .boolOp _ _ vs =>
    [.value (decide (2 ≤ vs.length)) "BoolOp with less than 2 values", .sub (.exprs vs .load false)]
  | .namedExpr _ target value =>
    [.type target.isName "NamedExpr target must be a Name", .sub (.expr value .load)]
  | .binOp _ l _ r => [.sub (.expr l .load), .sub (.expr r .load)]
  | .unaryOp _ _ o => [.sub (.expr o .load)]
  | .lambda _ a b => [.sub (.arguments a), .sub (.expr b .load)]
  | .ifExp _ t b o => [.sub (.expr t .load), .sub (.expr b .load), .sub (.expr o .load)]
  | .dict _ ks vs =>
    [.value (decide (ks.length = vs.length)) "Dict doesn't have the same number of keys as values",
     .sub (.exprs ks .load true), .sub (.exprs vs .load false)]
  | .set _ es => [.sub (.exprs es .load false)]
  | .listComp _ e g | .setComp _ e g | .generatorExp _ e g =>
    [.sub (.comprehension g), .sub (.expr e .load)]
  | .dictComp _ k v g => [.sub (.comprehension g), .sub (.expr k .load)] ++ opt .load v
  | .await _ v | .yieldFrom _ v => [.sub (.expr v .load)]
  | .yield _ v => opt .load v
  | .compare _ l ops cs =>
    [.value (decide (0 < cs.length)) "Compare with no comparators",
     .value (decide (cs.length = ops.length))
      "Compare has a different number of comparators and operands",
     .sub (.exprs cs .load false), .sub (.expr l .load)]
  | .call _ f as ks => [.sub (.expr f .load), .sub (.exprs as .load false), .sub (.keywords ks)]
  | .formattedValue _ v _ s | .interpolation _ v _ _ s => .sub (.expr v .load) :: opt .load s
  | .joinedStr _ vs | .templateStr _ vs => [.sub (.exprs vs .load false)]
  | .constant _ v _ => [.sub (.constant v.obj)]
  | .attribute _ v _ _ => [.sub (.expr v .load)]
  | .subscript _ v s _ => [.sub (.expr s .load), .sub (.expr v .load)]
  | .starred _ v _ => [.sub (.expr v ctx)]
  | .name .. => []
  | .list _ es _ | .tuple _ es _ => [.sub (.exprs es ctx false)]
  | .slice _ a b s => opt .load a ++ opt .load b ++ opt .load s

/-- One `arg` of a list: its own position, then its annotation. Its name is not checked. -/
def argRow : Arg → List Step
  | .mk loc _ annotation _ => posRow loc ++ opt .load annotation

/-- `*args` and `**kwargs`: only the annotation is checked, not the position. -/
def varargRow : Option Arg → List Step
  | none => []
  | some (.mk _ _ annotation _) => opt .load annotation

def argumentsRow : Arguments → List Step
  | .mk po as va ko kd kw d =>
    [.sub (.args po), .sub (.args as)] ++ varargRow va ++ [.sub (.args ko)] ++ varargRow kw ++
    [.value (decide (d.length ≤ po.length + as.length))
      "more positional defaults than args on arguments",
     .value (decide (kd.length = ko.length))
      "length of kwonlyargs is not the same as kw_defaults on arguments",
     .sub (.exprs d .load false), .sub (.exprs kd .load true)]

/-- A number of exact type `int` or `float`. -/
def isReal (o : CObj) : Bool := isExact o .int || isExact o .float

/-- An exact `complex`. -/
def isImag (o : CObj) : Bool := isExact o .complex

/-- `5`, `-5`, `+5`: a real number constant, signed or not. -/
def signedReal : Expr → Bool
  | .constant _ v _ => isReal v.obj
  | .unaryOp _ .USub (.constant _ v _) | .unaryOp _ .UAdd (.constant _ v _) => isReal v.obj
  | _ => false

/-- What a value pattern may be, constants aside: an attribute, an f-string or t-string (refused
later), a signed number, or `a + bj`, `a - bj` with `a` a signed real and `bj` unsigned. -/
def valueForm : Expr → Bool
  | .attribute .. | .joinedStr .. | .templateStr .. => true
  | .unaryOp _ .USub (.constant _ v _) | .unaryOp _ .UAdd (.constant _ v _) =>
    isReal v.obj || isImag v.obj
  | .binOp _ a .Add (.constant _ v _) | .binOp _ a .Sub (.constant _ v _) =>
    signedReal a && isImag v.obj
  | _ => false

/-- A constant a value pattern may be: an exact number, `str` or `bytes`. -/
def literalConst (o : CObj) : Bool := isReal o || isImag o || isExact o .str || isExact o .bytes

def valueRow : Expr → List Step
  | .constant _ v _ =>
    [.value (literalConst v.obj) "unexpected constant inside of a literal pattern"]
  | e => [.value (valueForm e) "patterns may only match literals and attribute lookups"]

/-- A key of `MatchMapping`: `None`, `True` and `False` pass, before any other check, position
included; everything else is a value pattern. -/
def keyRow (k : Expr) : List Step :=
  match k with
  | .constant _ v _ => if isNoneOrBool v.obj then [] else [.sub (.matchValue k)]
  | _ => [.sub (.matchValue k)]

/-- `a`, `a.b`, `a.b.c`, ... -/
def dotted : Expr → Bool
  | .name .. => true
  | .attribute _ v _ _ => dotted v
  | _ => false

def optCapture : Option Ident → List Step
  | none => []
  | some n => [.sub (.capture n)]

/-- What each kind of pattern asks of its fields, after its position. Only the direct elements of a
`MatchSequence` may be stars. -/
def patternRow (starOk : Bool) : Pattern → List Step
  | .matchValue _ v => [.sub (.matchValue v)]
  | .matchSingleton _ v =>
    [.value (isNoneOrBool v.obj) "MatchSingleton can only contain True, False and None"]
  | .matchSequence _ ps => [.sub (.patterns ps true)]
  | .matchMapping _ ks ps rest =>
    .value (decide (ks.length = ps.length))
      "MatchMapping doesn't have the same number of keys as patterns" ::
    optCapture rest ++ ks.flatMap keyRow ++ [.sub (.patterns ps false)]
  | .matchClass _ cls ps names kps =>
    [.value (decide (names.length = kps.length))
      "MatchClass doesn't have the same number of keyword attributes as patterns",
     .sub (.expr cls .load),
     .value (dotted cls) "MatchClass cls field can only contain Name or Attribute nodes."] ++
    names.map (fun n => .sub (.name n)) ++
    [.sub (.patterns ps false), .sub (.patterns kps false)]
  | .matchStar _ n => .value starOk "can't use MatchStar here" :: optCapture n
  | .matchAs _ p n =>
    optCapture n ++
    match p with
    | none => []
    | some q =>
      [.value n.isSome "MatchAs must specify a target name if a pattern is given",
       .sub (.pattern q false)]
  | .matchOr _ ps =>
    [.value (decide (2 ≤ ps.length)) "MatchOr requires at least 2 patterns",
     .sub (.patterns ps false)]

/-- A sequence that may not be empty. -/
def nonemptyRow {α : Type} (xs : List α) (what owner : String) : Step :=
  .value (!xs.isEmpty) ("empty " ++ what ++ " on " ++ owner)

/-- `import name as asname`. -/
def aliasRow (a : Alias) : List Step :=
  .sub (.name a.name) ::
  match a.asname with
  | none => []
  | some n => [.sub (.name n)]

def typeParamRow : TypeParam → List Step
  | .typeVar _ n b d => .sub (.name n) :: opt .load b ++ opt .load d
  | .paramSpec _ n d | .typeVarTuple _ n d => .sub (.name n) :: opt .load d

def withItemRow (w : WithItem) : List Step :=
  .sub (.expr w.contextExpr .load) :: opt .store w.optionalVars

def caseRow : MatchCase → List Step
  | .mk p g b => .sub (.pattern p false) :: opt .load g ++ [.sub (.body b "match_case")]

/-- A handler of `try: ... except`. -/
def handlerRow : Handler → List Step
  | .mk loc t n b =>
    posRow loc ++ opt .load t ++
    (match n with
      | none => []
      | some m => [.sub (.name m)]) ++
    [.sub (.body b "ExceptHandler")]

/-- A handler of `try: ... except*`: its position and its name are not checked. -/
def starHandlerRow : Handler → List Step
  | .mk _ t _ b => opt .load t ++ [.sub (.body b "ExceptHandler")]

/-- The rules on the parts of `Try` and `TryStar` that may not be empty together. -/
def tryShape (owner : String) (hs : List Handler) (orelse finalbody : List (Option Stmt)) :
    List Step :=
  [.value (!(hs.isEmpty && finalbody.isEmpty))
      (owner ++ " has neither except handlers nor finalbody"),
   .value (!(hs.isEmpty && !orelse.isEmpty)) (owner ++ " has orelse but no except handlers")]

/-- What each kind of statement asks of its fields, after its position. -/
def stmtRow : Stmt → List Step
  | .functionDef _ n a b ds r _ tps =>
    [.sub (.body b "FunctionDef"), .sub (.name n), .sub (.typeParams tps), .sub (.arguments a),
     .sub (.exprs ds .load false)] ++ opt .load r
  | .asyncFunctionDef _ n a b ds r _ tps =>
    [.sub (.body b "AsyncFunctionDef"), .sub (.name n), .sub (.typeParams tps),
     .sub (.arguments a), .sub (.exprs ds .load false)] ++ opt .load r
  | .classDef _ n bs ks b ds tps =>
    [.sub (.body b "ClassDef"), .sub (.name n), .sub (.typeParams tps),
     .sub (.exprs bs .load false), .sub (.keywords ks), .sub (.exprs ds .load false)]
  | .return_ _ v => opt .load v
  | .delete _ ts => [.sub (.assignlist ts .del)]
  | .assign _ ts v _ => [.sub (.assignlist ts .store), .sub (.expr v .load)]
  | .typeAlias _ n tps v =>
    [.type n.isName "TypeAlias with non-Name name", .sub (.expr n .store), .sub (.typeParams tps),
     .sub (.expr v .load)]
  | .augAssign _ t _ v => [.sub (.expr t .store), .sub (.expr v .load)]
  | .annAssign _ t a v simple =>
    [.type (t.isName || decide (simple = 0)) "AnnAssign with simple non-Name target",
     .sub (.expr t .store)] ++ opt .load v ++ [.sub (.expr a .load)]
  | .for_ _ t i b o _ =>
    [.sub (.expr t .store), .sub (.expr i .load), .sub (.body b "For"), .sub (.stmts o)]
  | .asyncFor _ t i b o _ =>
    [.sub (.expr t .store), .sub (.expr i .load), .sub (.body b "AsyncFor"), .sub (.stmts o)]
  | .while_ _ t b o => [.sub (.expr t .load), .sub (.body b "While"), .sub (.stmts o)]
  | .if_ _ t b o => [.sub (.expr t .load), .sub (.body b "If"), .sub (.stmts o)]
  | .with_ _ is b _ =>
    nonemptyRow is "items" "With" :: is.flatMap withItemRow ++ [.sub (.body b "With")]
  | .asyncWith _ is b _ =>
    nonemptyRow is "items" "AsyncWith" :: is.flatMap withItemRow ++ [.sub (.body b "AsyncWith")]
  | .match_ _ s cs => .sub (.expr s .load) :: nonemptyRow cs "cases" "Match" :: cs.flatMap caseRow
  | .raise _ e c =>
    opt .load e ++ .value (e.isSome || c.isNone) "Raise with cause but no exception" :: opt .load c
  | .try_ _ b hs o f =>
    .sub (.body b "Try") :: tryShape "Try" hs o f ++ hs.flatMap handlerRow ++
    [.sub (.stmts f), .sub (.stmts o)]
  | .tryStar _ b hs o f =>
    .sub (.body b "TryStar") :: tryShape "TryStar" hs o f ++ hs.flatMap starHandlerRow ++
    [.sub (.stmts f), .sub (.stmts o)]
  | .assert _ t m => .sub (.expr t .load) :: opt .load m
  | .import_ _ ns _ => [.sub (.importNames ns "names" "Import")]
  | .importFrom _ _ ns level _ =>
    [.value (decide (0 ≤ level)) "Negative ImportFrom level", .sub (.importNames ns "names" "ImportFrom")]
  | .global _ ns => [nonemptyRow ns "names" "Global"]
  | .nonlocal _ ns => [nonemptyRow ns "names" "Nonlocal"]
  | .expr _ v => [.sub (.expr v .load)]
  | .pass _ | .break_ _ | .continue_ _ => []

/-- One element of a list of expressions. -/
def elemRow (ctx : ECtx) (nullOk : Bool) : Option Expr → Step
  | none => .value nullOk "None disallowed in expression list"
  | some e => .sub (.expr e ctx)

/-- One element of a list of statements. -/
def stmtElemRow : Option Stmt → Step
  | none => .value false "None disallowed in statement list"
  | some s => .sub (.stmt s)

/-- One element of a list of type parameters: a `None` is let through. -/
def typeParamElemRow : Option TypeParam → List Step
  | none => []
  | some tp => [.sub (.typeParam tp)]

/-- A constant: a tuple or frozenset (exactly) has a stack check and then its items; anything else
must be of an accepted type. -/
def constRow : CObj → List Step
  | .obj t items =>
    if t.exact && (t.base == .tuple || t.base == .frozenset) then
      .stack :: items.map (fun o => .sub (.constant o))
    else [.type (scalarOk t) ("got an invalid type in Constant: " ++ pyTypeName t.name)]

/-- The table. -/
def row : Item → List Step
  | .name n => nameRow n
  | .capture n =>
    [.value (decide (n ≠ ascii "_")) "can't capture name '_' in patterns", .sub (.name n)]
  | .constant o => constRow o
  | .expr e ctx => posRow e.loc ++ [.stack] ++ e.idRow ++ ctxRow e ctx ++ exprRow ctx e
  | .exprs es ctx nullOk => es.map (elemRow ctx nullOk)
  | .comprehension gens =>
    .value (!gens.isEmpty) "comprehension with no generators" :: gens.flatMap genRow
  | .keywords ks => ks.map fun | .mk _ _ v => .sub (.expr v .load)
  | .args as => as.flatMap argRow
  | .arguments a => argumentsRow a
  | .matchValue e => .sub (.expr e .load) :: valueRow e
  | .pattern p starOk => posRow p.loc ++ [.stack] ++ patternRow starOk p
  | .patterns ps starOk => ps.map fun p => .sub (.pattern p starOk)
  | .importNames as what owner => nonemptyRow as what owner :: as.flatMap aliasRow
  | .assignlist ts ctx =>
    [nonemptyRow ts "targets" (if ctx = .del then "Delete" else "Assign"),
     .sub (.exprs ts ctx false)]
  | .typeParam tp => posRow tp.loc ++ typeParamRow tp
  | .typeParams tps => tps.flatMap typeParamElemRow
  | .body b owner => [nonemptyRow b "body" owner, .sub (.stmts b)]
  | .stmt s => posRow s.loc ++ [.stack] ++ stmtRow s
  | .stmts ss => ss.map stmtElemRow
  | .validate (.module b) | .validate (.interactive b) => [.sub (.stmts b)]
  | .validate (.expression e) => [.sub (.expr e .load)]
  | .validate (.functionType as r) => [.sub (.exprs as .load false), .sub (.expr r .load)]

/-! ## A tree written out -/

/-- A check of a whole tree: a condition, or the stack with these C functions in progress. -/
inductive Check where
  | need (ok : Bool) (exc : PyExc)
  | stack (fns : List CFn)

/-- Size of the argument, and above it the functions that hand their own argument on. -/
noncomputable def Item.size : Item → Nat
  | .name _ => 0
  | .capture _ => 1
  | .constant o => 2 * sizeOf o
  | .expr e _ => 2 * sizeOf e
  | .exprs es _ _ => 2 * sizeOf es
  | .comprehension gens => 2 * sizeOf gens
  | .keywords ks => 2 * sizeOf ks
  | .args as => 2 * sizeOf as
  | .arguments a => 2 * sizeOf a
  | .matchValue e => 2 * sizeOf e + 1
  | .pattern p _ => 2 * sizeOf p
  | .patterns ps _ => 2 * sizeOf ps
  | .importNames _ _ _ => 1
  | .assignlist ts _ => 2 * sizeOf ts + 1
  | .typeParam tp => 2 * sizeOf tp
  | .typeParams tps => 2 * sizeOf tps
  | .body b _ => 2 * sizeOf b + 1
  | .stmt s => 2 * sizeOf s
  | .stmts ss => 2 * sizeOf ss
  | .validate m => 2 * sizeOf m

/-- Every call of a list of steps has a smaller argument than `n`. -/
def Below (n : Nat) (ss : List Step) : Prop := ∀ j, .sub j ∈ ss → j.size < n

theorem below_nil (n : Nat) : Below n [] := by simp [Below]
theorem below_need {n : Nat} {b : Bool} {x : PyExc} {ss : List Step} :
    Below n (.need b x :: ss) ↔ Below n ss := by simp [Below]
theorem below_stack {n : Nat} {ss : List Step} : Below n (.stack :: ss) ↔ Below n ss := by
  simp [Below]
theorem below_sub {n : Nat} {i : Item} {ss : List Step} :
    Below n (.sub i :: ss) ↔ i.size < n ∧ Below n ss := by simp [Below]
theorem below_append {n : Nat} {a b : List Step} :
    Below n (a ++ b) ↔ Below n a ∧ Below n b := by
  simp only [Below, List.mem_append]
  exact ⟨fun h => ⟨fun j hj => h j (.inl hj), fun j hj => h j (.inr hj)⟩,
    fun h j hj => hj.elim (h.1 j) (h.2 j)⟩
theorem below_nonempty {n : Nat} {α : Type} {xs : List α} {w o : String} {ss : List Step} :
    Below n (nonemptyRow xs w o :: ss) ↔ Below n ss := below_need
theorem below_flatMap {α : Type} [SizeOf α] {n : Nat} {f : α → List Step} {xs : List α}
    (h : ∀ x ∈ xs, Below (2 * sizeOf x + 2) (f x)) (hn : 2 * sizeOf xs ≤ n) : Below n (xs.flatMap f) := by
  intro j hj
  obtain ⟨x, hx, hj⟩ := List.mem_flatMap.1 hj
  have := h x hx j hj
  have := List.sizeOf_lt_of_mem hx
  omega
theorem below_map {α : Type} [SizeOf α] {n : Nat} {f : α → Step} {xs : List α}
    (h : ∀ x ∈ xs, Below (2 * sizeOf x + 2) [f x]) (hn : 2 * sizeOf xs ≤ n) : Below n (xs.map f) := by
  rw [List.map_eq_flatMap]
  exact below_flatMap h hn
theorem below_opt {n : Nat} {c : ECtx} {o : Option Expr} (h : 2 * sizeOf o ≤ n) :
    Below n (opt c o) := by
  cases o with
  | none => exact below_nil n
  | some e =>
    simp only [opt, below_sub, Item.size, below_nil, and_true]
    simp at h
    omega
theorem below_name {n : Nat} {m : Ident} {ss : List Step} (h : 0 < n) (hs : Below n ss) :
    Below n (.sub (.name m) :: ss) := below_sub.2 ⟨h, hs⟩
theorem below_pos (n : Nat) (l : Loc) : Below n (posRow l) := by simp [Below, posRow]
theorem below_optCapture {n : Nat} (h : 1 < n) (o : Option Ident) : Below n (optCapture o) := by
  cases o <;> simp [optCapture, Below, Item.size, h]
theorem below_vararg {n : Nat} {a : Option Arg} (h : 2 * sizeOf a ≤ n) : Below n (varargRow a) := by
  cases a with
  | none => exact below_nil n
  | some a =>
    cases a
    refine below_opt ?_
    simp at h
    omega

theorem expr_pos (e : Expr) : 0 < sizeOf e := by cases e <;> simp <;> omega
theorem pattern_pos (p : Pattern) : 0 < sizeOf p := by cases p <;> simp <;> omega

theorem below_gen (g : Comprehension) : Below (2 * sizeOf g + 2) (genRow g) := by
  cases g
  simp only [genRow, below_sub, below_nil, Item.size, and_true, Comprehension.mk.sizeOf_spec]
  omega

theorem below_arg (a : Arg) : Below (2 * sizeOf a + 2) (argRow a) := by
  cases a
  simp only [argRow, below_append, below_pos, true_and]
  refine below_opt ?_
  simp only [Arg.mk.sizeOf_spec]
  omega

theorem below_key (k : Expr) : Below (2 * sizeOf k + 2) (keyRow k) := by
  unfold keyRow
  split
  · split
    · exact below_nil _
    · simp only [below_sub, below_nil, Item.size, and_true]; omega
  · simp only [below_sub, below_nil, Item.size, and_true]; omega

theorem below_item (w : WithItem) : Below (2 * sizeOf w + 2) (withItemRow w) := by
  cases w
  simp only [withItemRow, below_sub, Item.size, WithItem.mk.sizeOf_spec]
  refine ⟨by omega, below_opt ?_⟩
  omega

theorem below_case (c : MatchCase) : Below (2 * sizeOf c + 2) (caseRow c) := by
  cases c
  simp only [caseRow, List.cons_append, below_sub, below_append, Item.size, below_nil, and_true,
    MatchCase.mk.sizeOf_spec]
  refine ⟨by omega, below_opt ?_, ?_⟩ <;> omega

theorem below_handler (h : Handler) : Below (2 * sizeOf h + 2) (handlerRow h) := by
  cases h with
  | mk loc t n b =>
    simp only [handlerRow, below_sub, below_append, Item.size, below_nil, and_true, below_pos,
      true_and, Handler.mk.sizeOf_spec]
    refine ⟨⟨below_opt ?_, ?_⟩, ?_⟩
    · omega
    · cases n
      · exact below_nil _
      · exact below_name (by omega) (below_nil _)
    · omega

theorem below_starHandler (h : Handler) : Below (2 * sizeOf h + 2) (starHandlerRow h) := by
  cases h
  simp only [starHandlerRow, below_sub, below_append, Item.size, below_nil, and_true,
    Handler.mk.sizeOf_spec]
  refine ⟨below_opt ?_, ?_⟩ <;> omega

theorem below_const (o : CObj) : Below (2 * sizeOf o) (constRow o) := by
  cases o
  simp only [constRow]
  split
  · rw [below_stack]
    refine below_map (fun x _ => ?_) ?_
    · simp only [below_sub, below_nil, Item.size, and_true]; omega
    · simp only [CObj.obj.sizeOf_spec]; omega
  · exact below_need.2 (below_nil _)

theorem below_elem (ctx : ECtx) (nullOk : Bool) (e : Option Expr) :
    Below (2 * sizeOf e + 2) [elemRow ctx nullOk e] := by
  cases e
  · exact below_need.2 (below_nil _)
  · simp only [elemRow, below_sub, below_nil, Item.size, and_true, Option.some.sizeOf_spec]; omega

theorem below_stmtElem (s : Option Stmt) : Below (2 * sizeOf s + 2) [stmtElemRow s] := by
  cases s
  · exact below_need.2 (below_nil _)
  · simp only [stmtElemRow, below_sub, below_nil, Item.size, and_true, Option.some.sizeOf_spec]
    omega

theorem below_tpElem (t : Option TypeParam) :
    Below (2 * sizeOf t + 2) (typeParamElemRow t) := by
  cases t
  · exact below_nil _
  · simp only [typeParamElemRow, below_sub, below_nil, Item.size, and_true,
      Option.some.sizeOf_spec]
    omega

theorem below_alias {n : Nat} (h : 0 < n) (a : Alias) : Below n (aliasRow a) := by
  cases a with
  | mk l m o =>
    refine below_name h ?_
    cases o
    · exact below_nil _
    · exact below_name h (below_nil _)

theorem below_expr (ctx : ECtx) (e : Expr) : Below (2 * sizeOf e) (exprRow ctx e) := by
  cases e <;>
    simp only [exprRow, List.cons_append, List.nil_append, below_append, below_need, below_sub,
      below_nil, Item.size, and_true, true_and, Expr.boolOp.sizeOf_spec,
      Expr.namedExpr.sizeOf_spec, Expr.binOp.sizeOf_spec, Expr.unaryOp.sizeOf_spec,
      Expr.lambda.sizeOf_spec, Expr.ifExp.sizeOf_spec, Expr.dict.sizeOf_spec, Expr.set.sizeOf_spec,
      Expr.listComp.sizeOf_spec, Expr.setComp.sizeOf_spec, Expr.dictComp.sizeOf_spec,
      Expr.generatorExp.sizeOf_spec, Expr.await.sizeOf_spec, Expr.yield.sizeOf_spec,
      Expr.yieldFrom.sizeOf_spec, Expr.compare.sizeOf_spec, Expr.call.sizeOf_spec,
      Expr.formattedValue.sizeOf_spec, Expr.interpolation.sizeOf_spec, Expr.joinedStr.sizeOf_spec,
      Expr.templateStr.sizeOf_spec, Expr.constant.sizeOf_spec, Expr.attribute.sizeOf_spec,
      Expr.subscript.sizeOf_spec, Expr.starred.sizeOf_spec, Expr.name.sizeOf_spec,
      Expr.list.sizeOf_spec, Expr.tuple.sizeOf_spec, Expr.slice.sizeOf_spec] <;>
    first
      | (repeat' refine And.intro ?_ ?_) <;> first | omega | (refine below_opt ?_; omega)
      | (cases ‹ObjRef›; simp; omega)

theorem below_arguments (a : Arguments) : Below (2 * sizeOf a) (argumentsRow a) := by
  cases a
  simp only [argumentsRow, below_append, below_need, below_sub, below_nil, Item.size, and_true,
    Arguments.mk.sizeOf_spec]
  repeat' refine And.intro ?_ ?_
  all_goals first | omega | (refine below_vararg ?_; omega)

theorem below_pattern (starOk : Bool) (p : Pattern) :
    Below (2 * sizeOf p) (patternRow starOk p) := by
  cases p with
  | matchAs l p n =>
    simp only [patternRow, below_append, Pattern.matchAs.sizeOf_spec]
    refine ⟨below_optCapture (by omega) n, ?_⟩
    cases p
    · exact below_nil _
    · simp only [below_need, below_sub, below_nil, Item.size, and_true, Option.some.sizeOf_spec]
      omega
  | matchMapping l ks ps rest =>
    simp only [patternRow, List.cons_append, below_append, below_need, below_sub, below_nil,
      Item.size, and_true, Pattern.matchMapping.sizeOf_spec]
    refine ⟨⟨below_optCapture (by omega) _, ?_⟩, by omega⟩
    exact below_flatMap (fun k _ => below_key k) (by omega)
  | matchClass l cls ps names kps =>
    simp only [patternRow, below_append, below_need, below_sub, below_nil,
      Item.size, and_true, Pattern.matchClass.sizeOf_spec]
    refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
    intro j hj
    obtain ⟨n, _, e⟩ := List.mem_map.1 hj
    cases e
    simp only [Item.size]
    omega
  | matchStar l n =>
    simp only [patternRow, below_need, Pattern.matchStar.sizeOf_spec]
    exact below_optCapture (by omega) n
  | _ =>
    simp only [patternRow, below_need, below_sub, below_nil, Item.size, and_true,
      Pattern.matchValue.sizeOf_spec, Pattern.matchSequence.sizeOf_spec,
      Pattern.matchOr.sizeOf_spec] <;> omega

theorem below_typeParam (tp : TypeParam) : Below (2 * sizeOf tp) (typeParamRow tp) := by
  cases tp <;>
    simp only [typeParamRow, List.cons_append, below_append, below_sub, Item.size,
      TypeParam.typeVar.sizeOf_spec, TypeParam.paramSpec.sizeOf_spec,
      TypeParam.typeVarTuple.sizeOf_spec] <;>
    (repeat' refine And.intro ?_ ?_) <;> first | omega | (refine below_opt ?_; omega)

theorem below_stmt (s : Stmt) : Below (2 * sizeOf s) (stmtRow s) := by
  cases s <;>
    simp only [stmtRow, tryShape, List.cons_append, List.nil_append, below_append, below_need,
      below_sub, below_nonempty, below_nil, Item.size, and_true, true_and,
      Stmt.functionDef.sizeOf_spec, Stmt.asyncFunctionDef.sizeOf_spec, Stmt.classDef.sizeOf_spec,
      Stmt.return_.sizeOf_spec, Stmt.delete.sizeOf_spec, Stmt.assign.sizeOf_spec,
      Stmt.typeAlias.sizeOf_spec, Stmt.augAssign.sizeOf_spec, Stmt.annAssign.sizeOf_spec,
      Stmt.for_.sizeOf_spec, Stmt.asyncFor.sizeOf_spec, Stmt.while_.sizeOf_spec,
      Stmt.if_.sizeOf_spec, Stmt.with_.sizeOf_spec, Stmt.asyncWith.sizeOf_spec,
      Stmt.match_.sizeOf_spec, Stmt.raise.sizeOf_spec, Stmt.try_.sizeOf_spec,
      Stmt.tryStar.sizeOf_spec, Stmt.assert.sizeOf_spec, Stmt.import_.sizeOf_spec,
      Stmt.importFrom.sizeOf_spec, Stmt.global.sizeOf_spec, Stmt.nonlocal.sizeOf_spec,
      Stmt.expr.sizeOf_spec] <;>
    (repeat' refine And.intro ?_ ?_) <;>
    first
      | omega
      | (refine below_opt ?_; omega)
      | (refine below_flatMap (fun k _ => below_item k) ?_; omega)
      | (refine below_flatMap (fun k _ => below_case k) ?_; omega)
      | (refine below_flatMap (fun k _ => below_handler k) ?_; omega)
      | (refine below_flatMap (fun k _ => below_starHandler k) ?_; omega)

theorem below_id {n : Nat} (h : 0 < n) (e : Expr) : Below n (e.idRow) := by
  cases e <;> first | exact below_name h (below_nil _) | exact below_nil _

theorem below_ctx (n : Nat) (e : Expr) (c : ECtx) : Below n (ctxRow e c) := by
  unfold ctxRow
  split <;> exact below_need.2 (below_nil _)

theorem below_value (n : Nat) (e : Expr) : Below n (valueRow e) := by
  unfold valueRow
  split <;> exact below_need.2 (below_nil _)

/-- Every row calls functions on smaller arguments only. -/
theorem row_below (i : Item) : Below i.size (row i) := by
  cases i with
  | name n => simp [Below, row, nameRow]
  | capture n => exact below_need.2 (below_sub.2 ⟨by simp [Item.size], below_nil _⟩)
  | constant o => exact below_const o
  | expr e ctx =>
    simp only [row, below_append, below_stack, below_nil, and_true, below_pos, true_and,
      Item.size, below_ctx]
    exact ⟨below_id (by have := expr_pos e; omega) e, below_expr ctx e⟩
  | exprs es ctx nullOk => exact below_map (fun e _ => below_elem ctx nullOk e) (Nat.le_refl _)
  | comprehension gens =>
    exact below_need.2 (below_flatMap (fun g _ => below_gen g) (Nat.le_refl _))
  | keywords ks =>
    refine below_map (fun k _ => ?_) (Nat.le_refl _)
    cases k
    simp only [below_sub, below_nil, Item.size, and_true, Keyword.mk.sizeOf_spec]
    omega
  | args as => exact below_flatMap (fun a _ => below_arg a) (Nat.le_refl _)
  | arguments a => exact below_arguments a
  | matchValue e =>
    exact below_sub.2 ⟨by simp [Item.size], below_value _ e⟩
  | pattern p starOk =>
    simp only [row, below_append, below_stack, below_nil, and_true, below_pos, true_and, Item.size]
    exact below_pattern starOk p
  | patterns ps starOk =>
    refine below_map (fun p _ => ?_) (Nat.le_refl _)
    simp only [below_sub, below_nil, Item.size, and_true]
    omega
  | importNames as what owner =>
    refine below_nonempty.2 ?_
    intro j hj
    obtain ⟨a, _, hj⟩ := List.mem_flatMap.1 hj
    exact below_alias (by simp [Item.size]) a j hj
  | assignlist ts ctx =>
    exact below_nonempty.2 (below_sub.2 ⟨by simp [Item.size], below_nil _⟩)
  | typeParam tp => exact below_append.2 ⟨below_pos _ _, below_typeParam tp⟩
  | typeParams tps => exact below_flatMap (fun t _ => below_tpElem t) (Nat.le_refl _)
  | body b owner => exact below_nonempty.2 (below_sub.2 ⟨by simp [Item.size], below_nil _⟩)
  | stmt s =>
    simp only [row, below_append, below_stack, below_nil, and_true, below_pos, true_and, Item.size]
    exact below_stmt s
  | stmts ss => exact below_map (fun e _ => below_stmtElem e) (Nat.le_refl _)
  | validate m =>
    cases m <;>
      simp only [row, below_sub, below_nil, Item.size, and_true, Module.module.sizeOf_spec,
        Module.interactive.sizeOf_spec, Module.expression.sizeOf_spec,
        Module.functionType.sizeOf_spec] <;> omega

/-- The whole tree under an item, written out: its row, with every call replaced by the checks of
the item called. `fns` are the C functions in progress around it. -/
def flat (fns : List CFn) (i : Item) : List Check :=
  (row i).attach.flatMap fun
    | ⟨.need ok exc, _⟩ => [.need ok exc]
    | ⟨.stack, _⟩ => [.stack (i.fn :: fns)]
    | ⟨.sub j, _⟩ => flat (i.fn :: fns) j
termination_by i.size
decreasing_by exact row_below i j (by assumption)

/-- The result of a list of checks: acceptance when all of them hold, and otherwise the exception
of the first one that does not. -/
def firstFail (used : Stack) : List Check → V
  | [] => .ok ()
  | .need ok exc :: rest => if ok then firstFail used rest else .error exc
  | .stack fns :: rest =>
    match used fns with
    | none => firstFail used rest
    | some kb => .error (.named "RecursionError"
        ("Stack overflow (used " ++ toString kb ++ " kB)" ++ " during compilation"))

/-- What `Python/ast.c` must return for an item. -/
def expected (used : Stack) (fns : List CFn) (i : Item) : V := firstFail used (flat fns i)

end PyLean.PyGrammar.Check.Tree
