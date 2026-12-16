import PyLean.PyGrammar.Check.Validate

/-!
`validate_constant` (`Python/ast.c:157-207`) over arbitrary objects, and `expr_context_name`
(`Python/ast.c:113-125`) through the two messages of `validate_expr` that use it.

The tree model of `Validate.lean` holds constants as `PyConst`, which has only the accepted types,
so there `validateConstant` passes. A hand-built `ast.Constant` can hold any object. Here an object
is what `validate_constant` reads of it: its type (`tp_name`, the builtin it is or derives from,
and whether it is that builtin exactly) and, for an exact `tuple` or `frozenset`, its items in
iteration order. `Py_EnterRecursiveCall` (`ENTER_RECURSIVE`, `:13-16`) checks the C stack; it is an
arbitrary fallible oracle `enter` of the nesting depth. `PyObject_GetIter` and `PyIter_Next` on an
exact tuple or frozenset fail only on `MemoryError`, which is not modelled; `LEAVE_RECURSIVE` is a
no-op in 3.15 (`Include/internal/pycore_ceval.h:256-257`), so the early returns that skip it
(`:176`, `:183`, `:191`) have no effect.
-/

namespace PyLean.PyGrammar.Check

open PyLean

/-- The builtin a type is or derives from, as far as `validate_constant` asks. -/
inductive CBase where
  | none | ellipsis | int | float | complex | bool | str | bytes | tuple | frozenset | other
  deriving Repr, DecidableEq

/-- A type: its `tp_name`, its builtin base, and whether it is that builtin itself. `NoneType`
and `ellipsis` cannot be subclassed, nor can `bool`. -/
structure CType where
  name : String
  base : CBase
  exact : Bool
  deriving Repr, DecidableEq

/-- An object: its type, and the items an iteration yields (read only for an exact tuple or
frozenset). -/
inductive CObj where
  | obj (t : CType) (items : List CObj)
  deriving Repr

def CObj.type : CObj → CType
  | .obj t _ => t

/-- The scan of `strrchr(tp_name, '.')`: what follows the last `.` seen so far. -/
def afterLastDot : List Char → List Char → List Char
  | [], acc => acc
  | c :: cs, acc => if c = '.' then afterLastDot cs [] else afterLastDot cs (acc ++ [c])

/-- `_PyType_Name`, `Objects/typeobject.c:1543-1554`: `tp_name` from after its last `.`, or
whole. -/
def pyTypeName (tpName : String) : String := String.ofList (afterLastDot tpName.toList [])

def invalidConst (t : CType) : V :=
  terr ("got an invalid type in Constant: " ++ pyTypeName t.name)

mutual
  /-- `validate_constant(value)`, `Python/ast.c:157-207`; `depth` is the number of enclosing
  tuples and frozensets. -/
  def validateConst (enter : Nat → Py Unit) (depth : Nat) : CObj → V
    | .obj t items =>
      -- :160-161 `value == Py_None || value == Py_Ellipsis`
      if t.base == .none || t.base == .ellipsis then ok1
      -- :163-169 exact int, float, complex, str or bytes, or any bool
      else if (t.exact && (t.base == .int || t.base == .float || t.base == .complex)) ||
          t.base == .bool || (t.exact && (t.base == .str || t.base == .bytes)) then ok1
      -- :171-198 exact tuple or frozenset
      else if t.exact && (t.base == .tuple || t.base == .frozenset) then
        match enter depth with
        | .error e => .error e
        | .ok () => validateItems enter (depth + 1) items
      -- :201-206 (no exception is set here: the assert at :159 and every path above)
      else invalidConst t

  /-- The `while` loop of `:178-195`. -/
  def validateItems (enter : Nat → Py Unit) (depth : Nat) : List CObj → V
    | [] => ok1
    | x :: xs =>
      match validateConst enter depth x with
      | .error e => .error e
      | .ok () => validateItems enter depth xs
end

/-! ## An independent reading: a pre-order walk -/

/-- A type `validate_constant` accepts without looking inside. -/
def scalarOk (t : CType) : Bool :=
  match t.base with
  | .none | .ellipsis | .bool => true
  | .int | .float | .complex | .str | .bytes => t.exact
  | _ => false

/-- What the walk meets: entering a container at a depth, or a leaf. -/
inductive CStep where
  | enter (d : Nat)
  | leaf (t : CType)

mutual
  /-- The pre-order walk of an object: a container (exact tuple or frozenset) is entered, then
  its items are walked one level deeper; anything else is a leaf. -/
  def cwalk (d : Nat) : CObj → List CStep
    | .obj t items =>
      if t.exact && (t.base == .tuple || t.base == .frozenset) then .enter d :: cwalkAll (d + 1) items
      else [.leaf t]
  def cwalkAll (d : Nat) : List CObj → List CStep
    | [] => []
    | x :: xs => cwalk d x ++ cwalkAll d xs
end

/-- The first step that fails, in walk order: the stack check, or a leaf of a type outside the
accepted ones, reported by the part of its `tp_name` after the last dot. -/
def firstFail (enter : Nat → Py Unit) : List CStep → V
  | [] => .ok ()
  | .enter d :: rest =>
    match enter d with
    | .error e => .error e
    | .ok () => firstFail enter rest
  | .leaf t :: rest =>
    if scalarOk t then firstFail enter rest
    else .error (.typeError ("got an invalid type in Constant: " ++ pyTypeName t.name))

theorem firstFail_append (enter : Nat → Py Unit) (a b : List CStep) :
    firstFail enter (a ++ b) =
      match firstFail enter a with
      | .error e => .error e
      | .ok () => firstFail enter b := by
  induction a with
  | nil => rfl
  | cons s a ih =>
    cases s with
    | enter d =>
      simp only [List.cons_append, firstFail]
      cases enter d with
      | error e => rfl
      | ok u => exact ih
    | leaf t =>
      simp only [List.cons_append, firstFail]
      split
      · exact ih
      · rfl

theorem container_not_scalar (t : CType)
    (h : (t.exact && (t.base == .tuple || t.base == .frozenset)) = true) :
    (t.base == .none || t.base == .ellipsis) = false ∧
    ((t.exact && (t.base == .int || t.base == .float || t.base == .complex)) ||
      t.base == .bool || (t.exact && (t.base == .str || t.base == .bytes))) = false := by
  cases hb : t.base <;> simp_all

theorem leaf_cases (t : CType)
    (h : (t.exact && (t.base == .tuple || t.base == .frozenset)) = false) :
    (if t.base == .none || t.base == .ellipsis then ok1
      else if (t.exact && (t.base == .int || t.base == .float || t.base == .complex)) ||
          t.base == .bool || (t.exact && (t.base == .str || t.base == .bytes)) then ok1
      else invalidConst t) =
    (if scalarOk t then .ok ()
      else .error (.typeError ("got an invalid type in Constant: " ++ pyTypeName t.name))) := by
  cases hb : t.base <;> cases hx : t.exact <;> simp_all [scalarOk, ok1, invalidConst, terr]

mutual
  theorem validateConst_walk (enter : Nat → Py Unit) (d : Nat) :
      ∀ o : CObj, validateConst enter d o = firstFail enter (cwalk d o)
    | .obj t items => by
      unfold validateConst cwalk
      cases hc : (t.exact && (t.base == .tuple || t.base == .frozenset)) with
      | true =>
        obtain ⟨h1, h2⟩ := container_not_scalar t hc
        simp only [h1, h2, Bool.false_eq_true, if_false, if_true, firstFail]
        cases enter d with
        | error e => rfl
        | ok u => exact validateItems_walk enter (d + 1) items
      | false =>
        have e := leaf_cases t hc
        simp only [Bool.false_eq_true, if_false] at e ⊢
        rw [e]
        simp only [firstFail]
  theorem validateItems_walk (enter : Nat → Py Unit) (d : Nat) :
      ∀ xs : List CObj, validateItems enter d xs = firstFail enter (cwalkAll d xs)
    | [] => rfl
    | x :: xs => by
      unfold validateItems cwalkAll
      rw [firstFail_append, ← validateConst_walk enter d x, ← validateItems_walk enter d xs]
end

/-- `validate_constant` for every object and every stack oracle: the first failure of the
pre-order walk, entering each exact tuple or frozenset (the stack check at its depth) before its
items in iteration order, and failing at the first leaf that is not `None`, `...`, a `bool`, or
an object of exact type `int`, `float`, `complex`, `str` or `bytes`, with
`TypeError("got an invalid type in Constant: " + name)`, `name` the part of `tp_name` after its
last `.`. So subclasses (also of tuple and frozenset) are rejected by their own name, a frozenset is
looked into like a tuple, and the first bad item counts, not the last. `_PyType_Name` keeps a name
with no dot whole and drops everything up to the last dot. A constant of the tree model
(`PyConst`) always passes. -/
def ValidateConstantSpec : Prop :=
  (∀ (enter : Nat → Py Unit) (o : CObj), validateConst enter 0 o = firstFail enter (cwalk 0 o)) ∧
  (∀ (p q : String), '.' ∉ q.toList → pyTypeName q = q ∧ pyTypeName (p ++ "." ++ q) = q) ∧
  (∀ (enter : Nat → Py Unit) (n : String) (b : CBase) (items : List CObj),
    b ≠ .bool → b ≠ .none → b ≠ .ellipsis →
    validateConst enter 0 (.obj ⟨n, b, false⟩ items) =
      .error (.typeError ("got an invalid type in Constant: " ++ pyTypeName n)))

theorem afterLastDot_nodot : ∀ (q acc : List Char), '.' ∉ q → afterLastDot q acc = acc ++ q
  | [], acc, _ => by simp [afterLastDot]
  | c :: cs, acc, h => by
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : '.' ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    simp only [afterLastDot, hc, if_false, afterLastDot_nodot cs (acc ++ [c]) hcs]
    simp

theorem afterLastDot_dot : ∀ (p q acc : List Char), afterLastDot (p ++ '.' :: q) acc = afterLastDot q []
  | [], q, acc => by simp [afterLastDot]
  | c :: cs, q, acc => by
    simp only [List.cons_append, afterLastDot]
    split
    · exact afterLastDot_dot cs q []
    · exact afterLastDot_dot cs q _

theorem pyTypeName_spec (p q : String) (h : '.' ∉ q.toList) :
    pyTypeName q = q ∧ pyTypeName (p ++ "." ++ q) = q := by
  constructor
  · simp [pyTypeName, afterLastDot_nodot q.toList [] h, String.ofList_toList]
  · have e : (p ++ "." ++ q).toList = p.toList ++ '.' :: q.toList := by
      simp [String.toList_append]
    simp [pyTypeName, e, afterLastDot_dot, afterLastDot_nodot q.toList [] h, String.ofList_toList]

theorem validateConstantSpec_proven : ValidateConstantSpec := by
  refine ⟨fun enter o => validateConst_walk enter 0 o, pyTypeName_spec, ?_⟩
  intro enter n b items h1 h2 h3
  unfold validateConst
  cases b <;> simp_all [invalidConst, terr, ok1]

/-! ## `expr_context_name` -/

/-- The three `expr_context` constructors (`Parser/Python.asdl`): `obj2ast_expr_context` turns any
other object into a `TypeError` before validation, so `expr_context_name`'s `Py_UNREACHABLE`
(`Python/ast.c:124`) is not reached. -/
def isExprContext (c : Ctor) : Bool := c == .Load || c == .Store || c == .Del

/-- `expr_context_name`, `Python/ast.c:113-125`, as `validate_expr` (`:243-255`) shows it: for
every target context and every node, a `List` whose own context differs gives
`"expression must have <ctx> context but has <actual> instead"`, and a node that cannot be a
target (any constructor but `Attribute`, `Subscript`, `Starred`, `Name`, `List` and `Tuple`) in a
`Store` or `Del` context gives `"expression which can't be assigned to in <ctx> context"`, the
names being those of the `ast` classes `Load`, `Store` and `Del` (`Ctor.name`, generated from
`Parser/Python.asdl`), which differ from each other. -/
def ExprContextNameSpec : Prop :=
  (∀ c, isExprContext c = true → ctxName c = c.name) ∧
  (∀ c d, isExprContext c = true → isExprContext d = true → ctxName c = ctxName d → c = d) ∧
  (∀ (f : Nat) (elts : Ast) (ctx x : Ctor), isExprContext ctx = true → isExprContext x = true →
    x ≠ ctx →
    validateExpr (f + 1) (.node .List [elts, .node x [] none] none) ctx =
      verr s!"expression must have {ctx.name} context but has {x.name} instead") ∧
  (∀ (f : Nat) (c : Ctor) (fs : List Ast) (ctx : Ctor), (ctx = .Store ∨ ctx = .Del) →
    c ≠ .Attribute → c ≠ .Subscript → c ≠ .Starred → c ≠ .Name → c ≠ .List → c ≠ .Tuple →
    validateExpr (f + 1) (.node c fs none) ctx =
      verr s!"expression which can't be assigned to in {ctx.name} context")

theorem ctxName_name (c : Ctor) (h : isExprContext c = true) : ctxName c = c.name := by
  simp only [isExprContext, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h <;> subst h <;> rfl

theorem exprCtx_other (c : Ctor) (fs : List Ast) (ctx : Ctor) (hs : ctx ≠ .Load)
    (h1 : c ≠ .Attribute) (h2 : c ≠ .Subscript) (h3 : c ≠ .Starred) (h4 : c ≠ .Name)
    (h5 : c ≠ .List) (h6 : c ≠ .Tuple) :
    exprCtx c fs ctx = .error (verr s!"expression which can't be assigned to in {ctxName ctx} context") := by
  unfold exprCtx
  split <;> simp_all

theorem exprContextNameSpec_proven : ExprContextNameSpec := by
  refine ⟨ctxName_name, ?_, ?_, ?_⟩
  · intro c d hc hd e
    rw [ctxName_name c hc, ctxName_name d hd] at e
    simp only [isExprContext, Bool.or_eq_true, beq_iff_eq] at hc hd
    rcases hc with (hc | hc) | hc <;> rcases hd with (hd | hd) | hd <;> subst hc <;> subst hd <;>
      first | rfl | exact absurd e (by decide)
  · intro f elts ctx x hctx hx hne
    have hne' : (x != ctx) = true := by simpa using hne
    simp only [validateExpr, validatePositions, V.and, ok1, exprCtx, ctxOfAst, hne', if_true,
      ctxName_name ctx hctx, ctxName_name x hx]
  · intro f c fs ctx hctx h1 h2 h3 h4 h5 h6
    have hs : ctx ≠ .Load := by rcases hctx with h | h <;> subst h <;> decide
    have hn : ctxName ctx = ctx.name := by rcases hctx with h | h <;> subst h <;> rfl
    simp only [validateExpr, validatePositions, V.and, ok1, exprCtx_other c fs ctx hs h1 h2 h3 h4 h5 h6,
      hn]

/-! ## The tree model's constants -/

mutual
  /-- A `PyConst` as an object. -/
  def constToC : PyConst → CObj
    | .none => .obj ⟨"NoneType", .none, true⟩ []
    | .true_ | .false_ => .obj ⟨"bool", .bool, true⟩ []
    | .ellipsis => .obj ⟨"ellipsis", .ellipsis, true⟩ []
    | .int _ => .obj ⟨"int", .int, true⟩ []
    | .float _ => .obj ⟨"float", .float, true⟩ []
    | .complex _ _ => .obj ⟨"complex", .complex, true⟩ []
    | .str _ => .obj ⟨"str", .str, true⟩ []
    | .bytes _ => .obj ⟨"bytes", .bytes, true⟩ []
    | .tuple xs => .obj ⟨"tuple", .tuple, true⟩ (constsToC xs)
    | .frozenset xs => .obj ⟨"frozenset", .frozenset, true⟩ (constsToC xs)
  def constsToC : List PyConst → List CObj
    | [] => []
    | x :: xs => constToC x :: constsToC xs
end

mutual
  theorem pyConst_ok (enter : Nat → Py Unit) (he : ∀ d, enter d = .ok ()) :
      ∀ (d : Nat) (c : PyConst), validateConst enter d (constToC c) = .ok ()
    | d, .none | d, .true_ | d, .false_ | d, .ellipsis | d, .int _ | d, .float _
    | d, .complex _ _ | d, .str _ | d, .bytes _ => by
      simp [constToC, validateConst, ok1]
    | d, .tuple xs | d, .frozenset xs => by
      simp [constToC, validateConst, he, pyConsts_ok enter he (d + 1) xs]
  theorem pyConsts_ok (enter : Nat → Py Unit) (he : ∀ d, enter d = .ok ()) :
      ∀ (d : Nat) (xs : List PyConst), validateItems enter d (constsToC xs) = .ok ()
    | d, [] => rfl
    | d, x :: xs => by
      simp [constsToC, validateItems, ok1, pyConst_ok enter he d x, pyConsts_ok enter he d xs]
end

/-- With the stack check passing, every constant of the tree model passes `validate_constant`:
the `ok1` of `validateConstant` is this. -/
theorem validateConstant_pyConst (enter : Nat → Py Unit) (he : ∀ d, enter d = .ok ()) (c : PyConst) :
    validateConst enter 0 (constToC c) = validateConstant c := pyConst_ok enter he 0 c

end PyLean.PyGrammar.Check
