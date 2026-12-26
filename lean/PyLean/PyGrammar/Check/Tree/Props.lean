import PyLean.PyGrammar.Check.Tree.Walk
import PyLean.PyGrammar.Check.Tree.Docstring

/-!
The statements about the validator of `Python/ast.c`, over the C tree.

They are quantified over the tree, over the C functions already in progress (`fns`) and over what
the stack check finds (`used`). The only restriction on trees is the type invariant written out in
`Tree/Syntax.lean`: what `obj2ast_*` builds, without a `None` in a list of patterns, mapping keys,
keyword attributes or handlers.
-/

namespace PyLean.PyGrammar.Check.Tree

open PyLean

/-- What a check raises when it fails, and `none` when it holds. -/
def Check.failure (used : Stack) : Check → Option PyExc
  | .need ok exc => if ok then none else some exc
  | .stack fns => (used fns).map fun kb => .named "RecursionError"
      ("Stack overflow (used " ++ toString kb ++ " kB)" ++ " during compilation")

/-- `r` is the outcome of the checks in their order: acceptance, and then all of them hold; or the
exception of a check that fails, and then all checks before it hold. -/
def FirstFailure (used : Stack) (checks : List Check) (r : V) : Prop :=
  (r = ok1 ∧ ∀ c ∈ checks, c.failure used = none) ∨
  ∃ before c after exc, checks = before ++ c :: after ∧
    (∀ b ∈ before, b.failure used = none) ∧ c.failure used = some exc ∧ r = .error exc

theorem firstFail_cons (used : Stack) (c : Check) (cs : List Check) :
    firstFail used (c :: cs) =
      match c.failure used with
      | none => firstFail used cs
      | some e => .error e := by
  cases c with
  | need ok exc => cases ok <;> rfl
  | stack fns =>
    simp only [firstFail, Check.failure]
    cases used fns <;> rfl

/-- The outcome is unique, and `firstFail` computes it. -/
theorem firstFailure_iff (used : Stack) (cs : List Check) (r : V) :
    FirstFailure used cs r ↔ r = firstFail used cs := by
  constructor
  · rintro (⟨rfl, h⟩ | ⟨before, c, after, exc, rfl, hb, hc, rfl⟩)
    · induction cs with
      | nil => rfl
      | cons c cs ih =>
        rw [firstFail_cons, h c List.mem_cons_self]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    · induction before with
      | nil => rw [List.nil_append, firstFail_cons, hc]
      | cons b bs ih =>
        rw [List.cons_append, firstFail_cons, hb b List.mem_cons_self]
        exact ih fun x hx => hb x (List.mem_cons_of_mem _ hx)
  · rintro rfl
    induction cs with
    | nil => exact .inl ⟨rfl, by simp⟩
    | cons c cs ih =>
      rw [firstFail_cons]
      cases hc : c.failure used with
      | some e => exact .inr ⟨[], c, cs, e, rfl, by simp, hc, rfl⟩
      | none =>
        rcases ih with ⟨h1, h2⟩ | ⟨before, d, after, exc, rfl, hb, hd, h⟩
        · refine .inl ⟨h1, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hc
          · exact h2 x hx
        · refine .inr ⟨c :: before, d, after, exc, rfl, fun x hx => ?_, hd, h⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hc
          · exact hb x hx

/-- `r` is what the table of `Tree/Spec.lean` gives for an item: the outcome of its checks and those
of everything below it, in order. -/
def Outcome (used : Stack) (fns : List CFn) (i : Item) (r : V) : Prop :=
  FirstFailure used (flat fns i) r

theorem outcome_of {used : Stack} {fns : List CFn} {i : Item} {r : V}
    (h : r = expected used fns i) : Outcome used fns i r := (firstFailure_iff _ _ _).2 h

/-! ## Names and sequences -/

/-- The three names `validate_name` refuses. -/
def constantNames : List String := ["None", "True", "False"]

/-- `validate_name`, `validate_capture`, `_validate_nonempty_seq` and `validate_import_names`, in
full: which arguments are refused, with which text, and that all others are accepted. -/
def ValidateNamesSpec : Prop :=
  (∀ s ∈ constantNames, validateName (ascii s) =
    .error (.valueError ("identifier field can't represent '" ++ s ++ "' constant"))) ∧
  (∀ n : Ident, (∀ s ∈ constantNames, n ≠ ascii s) → validateName n = .ok ()) ∧
  (validateCapture (ascii "_") = .error (.valueError "can't capture name '_' in patterns")) ∧
  (∀ n : Ident, n ≠ ascii "_" → validateCapture n = validateName n) ∧
  (∀ (α : Type) (what owner : String), validateNonemptySeq ([] : List α) what owner =
    .error (.valueError ("empty " ++ what ++ " on " ++ owner))) ∧
  (∀ (α : Type) (x : α) (xs : List α) (what owner : String),
    validateNonemptySeq (x :: xs) what owner = .ok ()) ∧
  (∀ (used : Stack) (fns : List CFn) (names : List Alias) (what owner : String),
    Outcome used fns (.importNames names what owner) (validateImportNames names what owner))

theorem validateNamesSpec_proven : ValidateNamesSpec := by
  refine ⟨by decide, ?_, by decide, ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  · intro n h
    simp only [constantNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [validateName, validateNameLoop, h.1, h.2.1, h.2.2, ok1]
  · intro n h
    simp [validateCapture, h]
  · exact fun used fns names what owner => outcome_of (importNames_walk used fns names what owner)

/-! ## Expressions -/

/-- `validate_expr` and the validators it calls: each returns the first failure of the table, or
accepts when there is none. -/
def ValidateExprSpec : Prop :=
  ∀ (used : Stack) (fns : List CFn),
    (∀ e ctx, Outcome used fns (.expr e ctx) (validateExpr used fns e ctx)) ∧
    (∀ es ctx nullOk,
      Outcome used fns (.exprs es ctx nullOk) (validateExprs used fns es ctx nullOk)) ∧
    (∀ gens, Outcome used fns (.comprehension gens) (validateComprehension used fns gens)) ∧
    (∀ ks, Outcome used fns (.keywords ks) (validateKeywords used fns ks)) ∧
    (∀ as, Outcome used fns (.args as) (validateArgs used fns as)) ∧
    (∀ a, Outcome used fns (.arguments a) (validateArguments used fns a))

theorem validateExprSpec_proven : ValidateExprSpec := fun used fns =>
  ⟨fun e ctx => outcome_of (expr_walk used fns e ctx),
   fun es ctx b => outcome_of (exprs_walk used fns es ctx b),
   fun g => outcome_of (compr_walk used fns g), fun k => outcome_of (keywords_walk used fns k),
   fun a => outcome_of (args_walk used fns a), fun a => outcome_of (arguments_walk used fns a)⟩

/-! ## Patterns -/

/-- An object of exactly one of these types. -/
def OfType (bs : List CBase) (o : CObj) : Prop := o.type.exact = true ∧ o.type.base ∈ bs

/-- The types a number may have, given what is allowed. -/
def numberTypes (allowReal allowImaginary : Bool) : List CBase :=
  (if allowReal then [.int, .float] else []) ++ (if allowImaginary then [.complex] else [])

/-- A constant of an allowed number type. -/
def IsNumber (allowReal allowImaginary : Bool) (e : Expr) : Prop :=
  ∃ l v k, e = .constant l v k ∧ OfType (numberTypes allowReal allowImaginary) v.obj

/-- `-n` or `+n` for such a constant. -/
def IsSigned (allowReal allowImaginary : Bool) (e : Expr) : Prop :=
  ∃ l op n, e = .unaryOp l op n ∧ (op = .USub ∨ op = .UAdd) ∧ IsNumber allowReal allowImaginary n

/-- `ensure_literal_number`, `ensure_literal_signed` and `ensure_literal_complex` hold exactly for: a
constant of exact type `int` or `float` (when reals are allowed) or `complex` (when imaginary numbers
are); one unary minus or plus on such a constant; and a sum or difference of a real constant, signed
or not, and an unsigned `complex` constant. A `bool` is not a number here. (The C functions assert the
kind of their argument; the model answers no for another kind.) -/
def EnsureLiteralSpec : Prop :=
  (∀ e r i, ensureLiteralNumber e r i = true ↔ IsNumber r i e) ∧
  (∀ e r i, ensureLiteralSigned e r i = true ↔ IsSigned r i e) ∧
  (∀ e, ensureLiteralComplex e = true ↔
    ∃ l a op b, e = .binOp l a op b ∧ (op = .Add ∨ op = .Sub) ∧
      (IsNumber true false a ∨ IsSigned true false a) ∧ IsNumber false true b)

theorem number_iff (e : Expr) (r i : Bool) : ensureLiteralNumber e r i = true ↔ IsNumber r i e := by
  cases e with
  | constant l v k =>
    simp only [ensureLiteralNumber, IsNumber, Expr.constant.injEq, OfType, numberTypes, isExact]
    constructor
    · intro h
      refine ⟨l, v, k, ⟨rfl, rfl, rfl⟩, ?_⟩
      cases r <;> cases i <;> cases hx : v.obj.type.exact <;> cases hb : v.obj.type.base <;>
        simp_all
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩
      cases r <;> cases i <;> simp_all
      all_goals first
        | (rcases h2 with h2 | h2 | h2 <;> simp [h2]; done)
        | (rcases h2 with h2 | h2 <;> simp [h2]; done)
  | _ => simp [ensureLiteralNumber, IsNumber]

theorem signed_iff (e : Expr) (r i : Bool) : ensureLiteralSigned e r i = true ↔ IsSigned r i e := by
  cases e with
  | unaryOp l op n =>
    have h1 : ensureLiteralSigned (.unaryOp l op n) r i = true ↔
        (op = .USub ∨ op = .UAdd) ∧ ensureLiteralNumber n r i = true := by
      by_cases a : op = .USub <;> by_cases b : op = .UAdd <;> cases n <;>
        simp_all [ensureLiteralSigned, ensureLiteralNumber]
    rw [h1, number_iff]
    simp only [IsSigned, Expr.unaryOp.injEq]
    exact ⟨fun h => ⟨l, op, n, ⟨rfl, rfl, rfl⟩, h.1, h.2⟩,
      fun ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩ => h⟩
  | _ => simp [ensureLiteralSigned, IsSigned]

theorem complex_iff (e : Expr) : ensureLiteralComplex e = true ↔
    ∃ l a op b, e = .binOp l a op b ∧ (op = .Add ∨ op = .Sub) ∧
      (IsNumber true false a ∨ IsSigned true false a) ∧ IsNumber false true b := by
  cases e with
  | binOp l a op b =>
    have h1 : ensureLiteralComplex (.binOp l a op b) = true ↔
        (op = .Add ∨ op = .Sub) ∧
          (ensureLiteralNumber a true false = true ∨ ensureLiteralSigned a true false = true) ∧
          ensureLiteralNumber b false true = true := by
      by_cases h : op = .Add ∨ op = .Sub
      · have h' : ¬(op ≠ .Add ∧ op ≠ .Sub) := by
          rintro ⟨x, y⟩
          exact h.elim x y
        simp only [ensureLiteralComplex, h', ite_false, h, true_and]
        cases b with
        | constant => cases a <;> simp [ensureLiteralNumber, ensureLiteralSigned]
        | _ => simp [ensureLiteralNumber]
      · have h' : op ≠ .Add ∧ op ≠ .Sub := ⟨fun x => h (.inl x), fun x => h (.inr x)⟩
        simp [ensureLiteralComplex, h']
    rw [h1, number_iff, number_iff, signed_iff]
    simp only [Expr.binOp.injEq]
    exact ⟨fun h => ⟨l, a, op, b, ⟨rfl, rfl, rfl, rfl⟩, h⟩,
      fun ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h⟩ => h⟩
  | _ => simp [ensureLiteralComplex]

theorem ensureLiteralSpec_proven : EnsureLiteralSpec := ⟨number_iff, signed_iff, complex_iff⟩

/-- `validate_pattern_match_value`, `validate_pattern` and `validate_patterns` return the first
failure of the table, or accept when there is none. -/
def ValidatePatternSpec : Prop :=
  ∀ (used : Stack) (fns : List CFn),
    (∀ e, Outcome used fns (.matchValue e) (validateMatchValue used fns e)) ∧
    (∀ p starOk, Outcome used fns (.pattern p starOk) (validatePattern used fns p starOk)) ∧
    (∀ ps starOk, Outcome used fns (.patterns ps starOk) (validatePatterns used fns ps starOk))

theorem validatePatternSpec_proven : ValidatePatternSpec := fun used fns =>
  ⟨fun e => outcome_of (value_walk used fns e), fun p b => outcome_of (pattern_walk used fns p b),
   fun ps b => outcome_of (patterns_walk used fns ps b)⟩

/-! ## Statements and modules -/

/-- `validate_stmt` and the validators it calls return the first failure of the table, or accept
when there is none. -/
def ValidateStmtSpec : Prop :=
  ∀ (used : Stack) (fns : List CFn),
    (∀ s, Outcome used fns (.stmt s) (validateStmt used fns s)) ∧
    (∀ ss, Outcome used fns (.stmts ss) (validateStmts used fns ss)) ∧
    (∀ b owner, Outcome used fns (.body b owner) (validateBody used fns b owner)) ∧
    (∀ ts ctx, Outcome used fns (.assignlist ts ctx) (validateAssignlist used fns ts ctx)) ∧
    (∀ tp, Outcome used fns (.typeParam tp) (validateTypeParam used fns tp)) ∧
    (∀ tps, Outcome used fns (.typeParams tps) (validateTypeParams used fns tps))

theorem validateStmtSpec_proven : ValidateStmtSpec := fun used fns =>
  ⟨fun s => outcome_of (stmt_walk used fns s), fun ss => outcome_of (stmts_walk used fns ss),
   fun b o => outcome_of (body_walk used fns b o),
   fun ts c => outcome_of (assignlist_walk used fns ts c),
   fun tp => outcome_of (typeParam_walk used fns tp),
   fun tps => outcome_of (typeParams_walk used fns tps)⟩

/-- `_PyAST_Validate` returns the first failure of the table for its module, or accepts when there
is none. -/
def ValidateModuleSpec : Prop :=
  ∀ (used : Stack) (fns : List CFn) (m : Module),
    Outcome used fns (.validate m) (validate used fns m)

theorem validateModuleSpec_proven : ValidateModuleSpec := fun used fns m =>
  outcome_of (validate_walk used fns m)

/-! ## `_PyAST_GetDocString` -/

/-- The first statement of the body is an expression statement of a constant `r`. -/
def StartsWithConstant (body : List Stmt) (r : ObjRef) : Prop :=
  ∃ l l' k rest, body = .expr l (.constant l' r k) :: rest

/-- `_PyAST_GetDocString` gives an object exactly when it is the constant of the first statement and
an exact `str`, and `NULL` otherwise. `ast.get_docstring` and `get_raw_docstring` of `_ast_unparse`
give it exactly when it is an instance of `str`. So they differ exactly when the first statement is a
constant of a subclass of `str`: Python finds a docstring and C gives `NULL`. On a body that
`_PyAST_Validate` accepts there is no such constant and all three agree. -/
def DocStringSpec : Prop :=
  (∀ body r, getDocString body = some r ↔
    StartsWithConstant body r ∧ r.obj.type.base = .str ∧ r.obj.type.exact = true) ∧
  (∀ body r, pyGetDocstring body = some r ↔
    StartsWithConstant body r ∧ r.obj.type.base = .str) ∧
  (∀ body, pyRawDocstring body = pyGetDocstring body) ∧
  (∀ body, getDocString body ≠ pyGetDocstring body ↔
    ∃ r, StartsWithConstant body r ∧ r.obj.type.base = .str ∧ r.obj.type.exact = false) ∧
  (∀ (used : Stack) (fns : List CFn) (body : List Stmt),
    validate used fns (.module (body.map some)) = .ok () →
      getDocString body = pyGetDocstring body)

theorem getDocString_iff (body : List Stmt) (r : ObjRef) : getDocString body = some r ↔
    StartsWithConstant body r ∧ r.obj.type.base = .str ∧ r.obj.type.exact = true := by
  unfold getDocString StartsWithConstant
  split
  · simp
  · split
    · split
      · next l _ l' v k =>
        simp only [isExact, List.cons.injEq, Stmt.expr.injEq, Expr.constant.injEq]
        constructor
        · intro h
          simp at h
          obtain ⟨h1, rfl⟩ := h
          simp_all
        · rintro ⟨⟨_, _, _, _, ⟨_, _, rfl, _⟩, _⟩, h1, h2⟩
          simp [h1, h2]
      · next h =>
        simp only [reduceCtorEq, List.cons.injEq, Stmt.expr.injEq, false_iff, not_and]
        rintro ⟨_, _, _, _, ⟨_, rfl⟩, _⟩
        exact (h _ _ _ rfl).elim
    · next h =>
      simp only [reduceCtorEq, List.cons.injEq, false_iff, not_and]
      rintro ⟨_, _, _, _, rfl, _⟩
      exact (h _ _ rfl).elim

theorem pyDocstring_iff (body : List Stmt) (r : ObjRef) : pyGetDocstring body = some r ↔
    StartsWithConstant body r ∧ r.obj.type.base = .str := by
  unfold pyGetDocstring StartsWithConstant
  split
  · next h =>
    simp only [reduceCtorEq, false_iff, not_and]
    rintro ⟨_, _, _, _, rfl⟩
    simp [Stmt.isExpr] at h
  · split
    · next l l' v k rest _ =>
      simp only [isStrInstance, List.cons.injEq, Stmt.expr.injEq, Expr.constant.injEq]
      constructor
      · intro h
        simp at h
        obtain ⟨h1, rfl⟩ := h
        simp_all
      · rintro ⟨⟨_, _, _, _, ⟨_, _, rfl, _⟩, _⟩, h1⟩
        simp [h1]
    · next h =>
      simp only [reduceCtorEq, false_iff, not_and]
      rintro ⟨_, _, _, _, rfl⟩
      exact (h _ _ _ _ _ rfl).elim

theorem raw_eq (body : List Stmt) : pyRawDocstring body = pyGetDocstring body := by
  cases body with
  | nil => rfl
  | cons s rest =>
    cases s <;> try rfl
    next l e => cases e <;> rfl

theorem docstring_differs (body : List Stmt) : getDocString body ≠ pyGetDocstring body ↔
    ∃ r, StartsWithConstant body r ∧ r.obj.type.base = .str ∧ r.obj.type.exact = false := by
  constructor
  · intro h
    cases hp : pyGetDocstring body with
    | none =>
      cases hc : getDocString body with
      | none => exact (h (hc.trans hp.symm)).elim
      | some r =>
        have := (getDocString_iff body r).1 hc
        rw [(pyDocstring_iff body r).2 ⟨this.1, this.2.1⟩] at hp
        cases hp
    | some r =>
      have hr := (pyDocstring_iff body r).1 hp
      refine ⟨r, hr.1, hr.2, ?_⟩
      cases hx : r.obj.type.exact with
      | false => rfl
      | true => exact (h (((getDocString_iff body r).2 ⟨hr.1, hr.2, hx⟩).trans hp.symm)).elim
  · rintro ⟨r, h1, h2, h3⟩ h
    rw [(pyDocstring_iff body r).2 ⟨h1, h2⟩] at h
    have := (getDocString_iff body r).1 h
    simp [h3] at this

theorem and_eq_ok {a : V} {b : Unit → V} (h : a.and b = .ok ()) : a = .ok () ∧ b () = .ok () := by
  cases a with
  | ok u => exact ⟨rfl, h⟩
  | error e => cases h

theorem docStringSpec_proven : DocStringSpec := by
  refine ⟨getDocString_iff, pyDocstring_iff, raw_eq, docstring_differs, ?_⟩
  intro used fns body h
  refine Classical.byContradiction fun hd => ?_
  obtain ⟨r, ⟨l, l', k, rest, rfl⟩, hb, hx⟩ := (docstring_differs body).1 hd
  rw [validate, List.map_cons, validateStmts] at h
  have h1 := (and_eq_ok h).1
  rw [validateStmt.eq_def] at h1
  have h2 := (and_eq_ok (and_eq_ok h1).2).2
  simp only [] at h2
  rw [validateExpr.eq_def] at h2
  have h3 := (and_eq_ok (and_eq_ok (and_eq_ok h2).2).2).2
  obtain ⟨id, t, items⟩ := r
  simp only [CObj.type] at hb hx
  simp [validateConstantRef, validateConst, hb, hx, invalidConst, terr] at h3

end PyLean.PyGrammar.Check.Tree
