import PyLean.PyGrammar.Check.Tree.Spec

/-!
Every validator of `Tree/Validate.lean` returns the first failure of the checks that the table of
`Tree/Spec.lean` lists for its argument, in the order of the table.
-/

namespace PyLean.PyGrammar.Check.Tree

open PyLean

/-- The checks of one step, with `fns` in progress (the function whose row it is included). -/
def expand (fns : List CFn) : Step → List Check
  | .need ok exc => [.need ok exc]
  | .stack => [.stack fns]
  | .sub j => flat fns j

theorem flat_eq (fns : List CFn) (i : Item) :
    flat fns i = (row i).flatMap (expand (i.fn :: fns)) := by
  rw [flat]
  conv => rhs; rw [← List.attach_map_subtype_val (row i), List.flatMap_map]
  congr 1
  funext ⟨s, hs⟩
  cases s <;> rfl

/-- The first failure of a list of steps. -/
def run (used : Stack) (fns : List CFn) (ss : List Step) : V :=
  firstFail used (ss.flatMap (expand fns))

theorem expected_eq (used : Stack) (fns : List CFn) (i : Item) :
    expected used fns i = run used (i.fn :: fns) (row i) := by
  rw [expected, flat_eq, run]

theorem and_ok (b : Unit → V) : V.and ok1 b = b () := rfl
theorem and_ok' (b : Unit → V) : V.and (.ok ()) b = b () := rfl
theorem and_error (e : PyExc) (b : Unit → V) : V.and (.error e) b = .error e := rfl
theorem and_verr (e : String) (b : Unit → V) : V.and (verr e) b = verr e := rfl
theorem and_ok1 (a : V) : V.and a (fun _ => ok1) = a := by
  cases a <;> rfl
theorem and_assoc' (a : V) (b c : Unit → V) :
    V.and (V.and a b) c = V.and a fun _ => V.and (b ()) c := by
  cases a <;> rfl
theorem and_ite (p : Prop) [Decidable p] (a b : V) (c : Unit → V) :
    V.and (if p then a else b) c = if p then V.and a c else V.and b c := by
  split <;> rfl

theorem firstFail_append (used : Stack) (a b : List Check) :
    firstFail used (a ++ b) = (firstFail used a).and fun _ => firstFail used b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    cases c with
    | need ok exc =>
      simp only [List.cons_append, firstFail]
      split
      · exact ih
      · rfl
    | stack fns =>
      simp only [List.cons_append, firstFail]
      split
      · exact ih
      · rfl

theorem run_append (used : Stack) (fns : List CFn) (a b : List Step) :
    run used fns (a ++ b) = (run used fns a).and fun _ => run used fns b := by
  simp only [run, List.flatMap_append, firstFail_append]

theorem run_nil (used : Stack) (fns : List CFn) : run used fns [] = ok1 := rfl

theorem run_need (used : Stack) (fns : List CFn) (ok : Bool) (exc : PyExc) (ss : List Step) :
    run used fns (.need ok exc :: ss) = if ok then run used fns ss else .error exc := rfl

theorem run_stack (used : Stack) (fns : List CFn) (ss : List Step) :
    run used fns (.stack :: ss) = (enterRecursive used fns).and fun _ => run used fns ss := by
  simp only [run, List.flatMap_cons, expand, List.cons_append, List.nil_append, firstFail,
    enterRecursive]
  split <;> simp_all [V.and, ok1]

theorem run_sub (used : Stack) (fns : List CFn) (i : Item) (ss : List Step) :
    run used fns (.sub i :: ss) = (expected used fns i).and fun _ => run used fns ss := by
  simp only [run, List.flatMap_cons, expand, firstFail_append, expected]

theorem run_sub1 (used : Stack) (fns : List CFn) (i : Item) :
    run used fns [.sub i] = expected used fns i := by
  rw [run_sub, run_nil, and_ok1]

/-! ## Helpers and names -/

theorem positions_run (used : Stack) (fns : List CFn) (l : Loc) :
    validatePositions l = run used fns (posRow l) := by
  simp only [validatePositions, posRow, run_need, run_nil, decide_eq_true_eq]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem name_walk (used : Stack) (fns : List CFn) (n : Ident) :
    validateName n = expected used fns (.name n) := by
  rw [expected_eq]
  simp only [validateName, validateNameLoop, row, nameRow, run_need, run_nil, decide_eq_true_eq]
  repeat' split
  all_goals first | rfl | contradiction | simp_all

theorem capture_walk (used : Stack) (fns : List CFn) (n : Ident) :
    validateCapture n = expected used fns (.capture n) := by
  rw [expected_eq]
  simp only [validateCapture, row, run_need, run_sub1, decide_eq_true_eq, ← name_walk]
  split <;> simp_all [verr]

theorem nonempty_run {α : Type} (used : Stack) (fns : List CFn) (xs : List α) (w o : String)
    (ss : List Step) : run used fns (nonemptyRow xs w o :: ss) =
      (validateNonemptySeq xs w o).and fun _ => run used fns ss := by
  cases xs <;> rfl

theorem aliases_run (used : Stack) (fns : List CFn) (as : List Alias) :
    validateAliases as = run used fns (as.flatMap aliasRow) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [validateAliases, List.flatMap_cons, run_append, ih, aliasRow, run_sub, and_assoc',
      ← name_walk]
    cases a.asname with
    | none => rfl
    | some n => simp only [run_sub1, ← name_walk]

theorem importNames_walk (used : Stack) (fns : List CFn) (as : List Alias)
    (what owner : String) :
    validateImportNames as what owner = expected used fns (.importNames as what owner) := by
  rw [expected_eq, row, nonempty_run, ← aliases_run]
  rfl

/-! ## Constants -/

mutual
  theorem const_walk (used : Stack) (fns : List CFn) (d : Nat) : ∀ o : CObj,
      validateConst (fun d => enterRecursive used (List.replicate (d + 1) .constant ++ fns)) d o =
        expected used (List.replicate d .constant ++ fns) (.constant o)
    | .obj t items => by
      rw [expected_eq, row, constRow]
      unfold validateConst
      cases hc : (t.exact && (t.base == .tuple || t.base == .frozenset)) with
      | true =>
        obtain ⟨h1, h2⟩ := container_not_scalar t hc
        simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, run_stack, Item.fn]
        have e : CFn.constant :: (List.replicate d CFn.constant ++ fns) =
            List.replicate (d + 1) .constant ++ fns := rfl
        rw [e, ← items_walk used fns (d + 1) items]
        cases enterRecursive used (List.replicate (d + 1) CFn.constant ++ fns) <;> rfl
      | false =>
        have e := leaf_cases t hc
        simp only [Bool.false_eq_true, ite_false] at e ⊢
        rw [e, run_need, run_nil]
        rfl
  theorem items_walk (used : Stack) (fns : List CFn) (d : Nat) : ∀ xs : List CObj,
      validateItems (fun d => enterRecursive used (List.replicate (d + 1) .constant ++ fns)) d xs =
        run used (List.replicate d .constant ++ fns) (xs.map fun o => .sub (.constant o))
    | [] => by unfold validateItems; rfl
    | x :: xs => by
      unfold validateItems
      rw [List.map_cons, run_sub, ← const_walk used fns d x, ← items_walk used fns d xs]
      cases validateConst _ d x <;> rfl
end

theorem constant_walk (used : Stack) (fns : List CFn) (o : CObj) :
    validateConstantRef used fns o = expected used fns (.constant o) :=
  const_walk used fns 0 o

/-! ## Expressions -/

theorem context_run (used : Stack) (fns : List CFn) (e : Expr) (ctx : ECtx) :
    checkContext e ctx = run used fns (e.idRow ++ ctxRow e ctx) := by
  rw [run_append]
  cases e <;>
    simp only [checkContext, Expr.idRow, ctxRow, Expr.ownCtx, run_sub1, run_need, run_nil,
      decide_eq_true_eq, ← name_walk, and_ok]
  case name l id c =>
    cases validateName id with
    | error x => rfl
    | ok u => by_cases h : c = ctx <;> simp [h, V.and, verr]
  case' «attribute» l v a c => by_cases h : c = ctx
  case' subscript l v s c => by_cases h : c = ctx
  case' starred l v c => by_cases h : c = ctx
  case' list l es c => by_cases h : c = ctx
  case' tuple l es c => by_cases h : c = ctx
  all_goals first
    | (simp [*, verr]; done)
    | (by_cases h : ctx = .load <;> simp [h])

theorem exprHead_run (used : Stack) (fns : List CFn) (e : Expr) (ctx : ECtx) (ss : List Step) :
    run used fns (posRow e.loc ++ [.stack] ++ e.idRow ++ ctxRow e ctx ++ ss) =
      (validatePositions e.loc).and fun _ => (enterRecursive used fns).and fun _ =>
        (checkContext e ctx).and fun _ => run used fns ss := by
  rw [context_run used fns e ctx, positions_run used fns e.loc]
  simp only [run_append, run_stack, run_nil, and_ok1, and_assoc']

/-- The rewriting shared by all cases: rows written as nested calls, conditions as
propositions. -/
macro "rows" : tactic => `(tactic|
  simp only [run_append, run_need, run_stack, run_sub, run_nil, nonempty_run, and_ok1, and_assoc',
    List.cons_append, List.nil_append, decide_eq_true_eq, Item.fn])

/-- A condition of the C code against the condition of the table. -/
macro "conds" : tactic => `(tactic|
  (repeat' split) <;> first | rfl | (exfalso; omega) | simp_all [verr, terr])

mutual
  theorem expr_walk (used : Stack) (fns : List CFn) (e : Expr) (ctx : ECtx) :
      validateExpr used fns e ctx = expected used fns (.expr e ctx) := by
    have h1 : ∀ used fns x c, sizeOf x < sizeOf e →
        validateExpr used fns x c = expected used fns (.expr x c) :=
      fun used fns x c _ => expr_walk used fns x c
    have h2 : ∀ used fns x c b, sizeOf x < sizeOf e →
        validateExprs used fns x c b = expected used fns (.exprs x c b) :=
      fun used fns x c b _ => exprs_walk used fns x c b
    have h3 : ∀ used fns x, sizeOf x < sizeOf e →
        validateComprehension used fns x = expected used fns (.comprehension x) :=
      fun used fns x _ => compr_walk used fns x
    have h4 : ∀ used fns x, sizeOf x < sizeOf e →
        validateKeywords used fns x = expected used fns (.keywords x) :=
      fun used fns x _ => keywords_walk used fns x
    have h5 : ∀ used fns x, sizeOf x < sizeOf e →
        validateArguments used fns x = expected used fns (.arguments x) :=
      fun used fns x _ => arguments_walk used fns x
    have h6 : ∀ used fns x c, sizeOf x < sizeOf e →
        validateOpt used fns x c = run used fns (opt c x) :=
      fun used fns x c _ => optE_run used fns x c
    rw [expected_eq, row, exprHead_run, validateExpr.eq_def]
    simp only [Item.fn]
    congr 1; funext _; congr 1; funext _; congr 1; funext _
    cases e <;> simp only [exprRow] <;> (try rows) <;>
      (try simp (discharger := (simp; try omega)) only [h1, h2, h3, h4, h5, h6, constant_walk]) <;>
      (try rows)
    all_goals conds
  termination_by 2 * sizeOf e

  theorem optE_run (used : Stack) (fns : List CFn) (o : Option Expr) (ctx : ECtx) :
      validateOpt used fns o ctx = run used fns (opt ctx o) := by
    cases o with
    | none => rw [validateOpt]; rfl
    | some e => rw [validateOpt, opt, run_sub1, expr_walk used fns e ctx]
  termination_by 2 * sizeOf o

  theorem exprs_walk (used : Stack) (fns : List CFn) (es : List (Option Expr)) (ctx : ECtx)
      (nullOk : Bool) :
      validateExprs used fns es ctx nullOk = expected used fns (.exprs es ctx nullOk) := by
    rw [expected_eq, row]
    match es with
    | [] => rw [validateExprs]; rfl
    | some e :: rest =>
      have h := exprs_walk used fns rest ctx nullOk
      rw [expected_eq, row] at h
      rw [validateExprs, List.map_cons, elemRow, run_sub, h, expr_walk _ _ e ctx]; rfl
    | none :: rest =>
      have h := exprs_walk used fns rest ctx nullOk
      rw [expected_eq, row] at h
      rw [validateExprs, List.map_cons, elemRow, run_need, h]
      cases nullOk <;> rfl
  termination_by 2 * sizeOf es

  theorem compr_walk (used : Stack) (fns : List CFn) (gens : List Comprehension) :
      validateComprehension used fns gens = expected used fns (.comprehension gens) := by
    rw [expected_eq, row, validateComprehension, run_need, comprehensionLoop_run used fns gens]
    cases gens <;> rfl
  termination_by 2 * sizeOf gens + 1

  theorem comprehensionLoop_run (used : Stack) (fns : List CFn) (gens : List Comprehension) :
      comprehensionLoop used fns gens =
        run used (.comprehension :: fns) (gens.flatMap genRow) := by
    match gens with
    | [] => rw [comprehensionLoop]; rfl
    | .mk target iter ifs a :: rest =>
      rw [comprehensionLoop, List.flatMap_cons, genRow, comprehensionLoop_run used fns rest,
        expr_walk _ _ target, expr_walk _ _ iter, exprs_walk _ _ ifs]
      rows
  termination_by 2 * sizeOf gens

  theorem keywords_walk (used : Stack) (fns : List CFn) (ks : List Keyword) :
      validateKeywords used fns ks = expected used fns (.keywords ks) := by
    rw [expected_eq, row]
    match ks with
    | [] => rw [validateKeywords]; rfl
    | .mk l a value :: rest =>
      have h := keywords_walk used fns rest
      rw [expected_eq, row] at h
      rw [validateKeywords, h, List.map_cons, run_sub, expr_walk _ _ value]; rfl
  termination_by 2 * sizeOf ks

  theorem args_walk (used : Stack) (fns : List CFn) (as : List Arg) :
      validateArgs used fns as = expected used fns (.args as) := by
    rw [expected_eq, row]
    match as with
    | [] => rw [validateArgs]; rfl
    | .mk l a annotation c :: rest =>
      have h := args_walk used fns rest
      rw [expected_eq, row] at h
      rw [validateArgs, h, List.flatMap_cons, argRow, optE_run _ _ annotation,
        positions_run used (.args :: fns)]
      rows
  termination_by 2 * sizeOf as

  theorem vararg_run (used : Stack) (fns : List CFn) (a : Option Arg) :
      validateVararg used fns a = run used fns (varargRow a) := by
    match a with
    | none => rw [validateVararg]; rfl
    | some (.mk l a annotation c) => rw [validateVararg, varargRow, optE_run _ _ annotation]
  termination_by 2 * sizeOf a

  theorem arguments_walk (used : Stack) (fns : List CFn) (a : Arguments) :
      validateArguments used fns a = expected used fns (.arguments a) := by
    rw [expected_eq, row]
    match a with
    | .mk po as va ko kd kw d =>
      rw [validateArguments, argumentsRow, args_walk _ _ po, args_walk _ _ as, args_walk _ _ ko,
        vararg_run _ _ va, vararg_run _ _ kw, exprs_walk _ _ d, exprs_walk _ _ kd]
      rows
      congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1
      funext _
      conds
  termination_by 2 * sizeOf a
end

/-! ## Patterns -/

/-- Exactly when a value is a number the flags allow. -/
def numberOk (real imag : Bool) (o : CObj) : Bool := (real && isReal o) || (imag && isImag o)

theorem number_constant (l : Loc) (v : ObjRef) (k : Option (List Nat)) (r i : Bool) :
    ensureLiteralNumber (.constant l v k) r i = numberOk r i v.obj := by
  simp only [ensureLiteralNumber, numberOk, isReal, isImag]
  cases r <;> cases i <;> simp [Bool.or_comm]

theorem signed_unary (l : Loc) (op : Ctor) (o : Expr) :
    ensureLiteralSigned (.unaryOp l op o) true true = valueForm (.unaryOp l op o) := by
  simp only [ensureLiteralSigned]
  split
  · next h =>
    unfold valueForm
    split <;> simp_all
  · next h =>
    have h' : op = .USub ∨ op = .UAdd := by
      by_cases a : op = .USub <;> by_cases b : op = .UAdd <;> simp_all
    cases o <;> rcases h' with rfl | rfl <;> first
      | rfl
      | simp [number_constant, numberOk, valueForm]

theorem signed_real (l : Loc) (op : Ctor) (o : Expr) :
    ensureLiteralSigned (.unaryOp l op o) true false = signedReal (.unaryOp l op o) := by
  simp only [ensureLiteralSigned]
  split
  · next h =>
    unfold signedReal
    split <;> simp_all
  · next h =>
    have h' : op = .USub ∨ op = .UAdd := by
      by_cases a : op = .USub <;> by_cases b : op = .UAdd <;> simp_all
    cases o <;> rcases h' with rfl | rfl <;> first
      | rfl
      | simp [number_constant, numberOk, signedReal]

theorem complex_binOp (l : Loc) (a : Expr) (op : Ctor) (b : Expr) :
    ensureLiteralComplex (.binOp l a op b) = valueForm (.binOp l a op b) := by
  simp only [ensureLiteralComplex]
  split
  · next h =>
    unfold valueForm
    split <;> simp_all
  · next h =>
    have h' : op = .Add ∨ op = .Sub := by
      by_cases a : op = .Add <;> by_cases b : op = .Sub <;> simp_all
    cases b with
    | constant l' v k =>
      rcases h' with rfl | rfl <;> cases a <;>
        simp [number_constant, numberOk, valueForm, signedReal, signed_real]
    | _ => rcases h' with rfl | rfl <;> simp [valueForm]

theorem literalConst_eq (o : CObj) :
    (isExact o .int || isExact o .float || isExact o .bytes || isExact o .complex ||
      isExact o .str) = literalConst o := by
  simp only [literalConst, isReal, isImag]
  cases isExact o .int <;> cases isExact o .float <;> cases isExact o .bytes <;>
    cases isExact o .complex <;> cases isExact o .str <;> rfl

theorem value_walk (used : Stack) (fns : List CFn) (e : Expr) :
    validateMatchValue used fns e = expected used fns (.matchValue e) := by
  rw [expected_eq, row, run_sub, ← expr_walk]
  cases e with
  | constant l v k =>
    simp only [validateMatchValue, valueRow, run_need, run_nil, literalConst_eq, Item.fn]
    cases validateExpr used (.matchValue :: fns) (.constant l v k) .load <;> rfl
  | unaryOp l op o =>
    simp only [validateMatchValue, valueRow, run_need, run_nil, signed_unary, Item.fn]
    rfl
  | binOp l a op b =>
    simp only [validateMatchValue, valueRow, run_need, run_nil, complex_binOp, Item.fn]
    rfl
  | _ => simp only [validateMatchValue, valueRow, run_need, run_nil, valueForm, Item.fn] <;> rfl

theorem keys_run (used : Stack) (fns : List CFn) (ks : List Expr) :
    mappingKeys used fns ks = run used fns (ks.flatMap keyRow) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons, run_append, ← ih]
    cases k with
    | constant l v x =>
      simp only [mappingKeys, keyRow]
      split
      · rfl
      · rw [run_sub1, value_walk]
    | _ => simp only [mappingKeys, keyRow, run_sub1, value_walk]

theorem classRoot_eq (e : Expr) : classRoot e =
    if dotted e then ok1
    else verr "MatchClass cls field can only contain Name or Attribute nodes." := by
  fun_induction classRoot e with
  | case1 => rfl
  | case2 l v a c ih => rw [ih]; rfl
  | case3 e h1 h2 =>
    cases e with
    | name l i c => exact (h1 l i c rfl).elim
    | «attribute» l v a c => exact (h2 l v a c rfl).elim
    | _ => rfl

theorem classAttrs_run (used : Stack) (fns : List CFn) (ns : List Ident) :
    classAttrs ns = run used fns (ns.map fun n => .sub (.name n)) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [classAttrs, List.map_cons, run_sub, ← ih, name_walk used fns]

theorem optCapture_run (used : Stack) (fns : List CFn) (o : Option Ident) :
    validateOptCapture o = run used fns (optCapture o) := by
  cases o with
  | none => rfl
  | some n => rw [validateOptCapture, optCapture, run_sub1, capture_walk used fns]

theorem patternHead_run (used : Stack) (fns : List CFn) (l : Loc) (ss : List Step) :
    run used fns (posRow l ++ [.stack] ++ ss) =
      (validatePositions l).and fun _ => (enterRecursive used fns).and fun _ =>
        run used fns ss := by
  rw [positions_run used fns l]
  simp only [run_append, run_stack, run_nil, and_ok1, and_assoc']

mutual
  theorem pattern_walk (used : Stack) (fns : List CFn) (p : Pattern) (starOk : Bool) :
      validatePattern used fns p starOk = expected used fns (.pattern p starOk) := by
    have h1 : ∀ used fns x b, sizeOf x < sizeOf p →
        validatePattern used fns x b = expected used fns (.pattern x b) :=
      fun used fns x b _ => pattern_walk used fns x b
    have h2 : ∀ used fns x b, sizeOf x < sizeOf p →
        validatePatterns used fns x b = expected used fns (.patterns x b) :=
      fun used fns x b _ => patterns_walk used fns x b
    rw [expected_eq, row, patternHead_run, validatePattern.eq_def]
    simp only [Item.fn]
    congr 1; funext _; congr 1; funext _
    cases p with
    | matchAs l q n =>
      cases q with
      | none => simp only [patternRow, List.append_nil, and_ok1, optCapture_run used (.pattern :: fns)]
      | some q =>
        simp only [patternRow]
        rows
        simp (discharger := (simp; try omega)) only [h1, optCapture_run used (.pattern :: fns)]
        congr 1; funext _
        cases n <;> rfl
    | _ =>
      simp only [patternRow]
      try rows
      try simp (discharger := (simp; try omega)) only [h1, h2, optCapture_run used (.pattern :: fns),
        classAttrs_run used (.pattern :: fns), classRoot_eq, keys_run, expr_walk, value_walk,
        and_ite, and_ok, and_verr]
      try rows
      all_goals conds
  termination_by sizeOf p

  theorem patterns_walk (used : Stack) (fns : List CFn) (ps : List Pattern) (starOk : Bool) :
      validatePatterns used fns ps starOk = expected used fns (.patterns ps starOk) := by
    rw [expected_eq, row]
    match ps with
    | [] => rw [validatePatterns]; rfl
    | p :: rest =>
      have h := patterns_walk used fns rest starOk
      rw [expected_eq, row] at h
      rw [validatePatterns, h, List.map_cons, run_sub, pattern_walk _ _ p]; rfl
  termination_by sizeOf ps
end

/-! ## Statements -/

theorem assignlist_walk (used : Stack) (fns : List CFn) (ts : List (Option Expr)) (ctx : ECtx) :
    validateAssignlist used fns ts ctx = expected used fns (.assignlist ts ctx) := by
  rw [expected_eq, row, nonempty_run, run_sub1, validateAssignlist, exprs_walk]
  rfl

theorem typeParam_walk (used : Stack) (fns : List CFn) (tp : TypeParam) :
    validateTypeParam used fns tp = expected used fns (.typeParam tp) := by
  rw [expected_eq, row, run_append, validateTypeParam.eq_def, positions_run used (.typeParam :: fns)]
  cases tp <;>
    simp only [typeParamRow, List.cons_append, run_append, run_sub, optE_run, Item.fn,
      name_walk used (.typeParam :: fns)]

theorem typeParams_walk (used : Stack) (fns : List CFn) (tps : List (Option TypeParam)) :
    validateTypeParams used fns tps = expected used fns (.typeParams tps) := by
  rw [expected_eq, row]
  induction tps with
  | nil => rfl
  | cons tp tps ih =>
    cases tp with
    | none => rw [validateTypeParams, ih]; rfl
    | some tp =>
      rw [validateTypeParams, ih, List.flatMap_cons, run_append, typeParamElemRow, run_sub1,
        typeParam_walk]
      rfl

theorem withItems_run (used : Stack) (fns : List CFn) (is : List WithItem) :
    withItems used fns is = run used fns (is.flatMap withItemRow) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [withItems, List.flatMap_cons, withItemRow, ih, expr_walk, optE_run]
    rows

/-- `!asdl_seq_LEN(x) || validate_stmts(x)`: an empty list passes either way. -/
theorem stmts_if (used : Stack) (fns : List CFn) (ss : List (Option Stmt)) :
    (if ss.length = 0 then ok1 else validateStmts used fns ss) = validateStmts used fns ss := by
  cases ss with
  | nil => rw [validateStmts]; rfl
  | cons s ss => rfl

mutual
  theorem body_walk (used : Stack) (fns : List CFn) (b : List (Option Stmt)) (owner : String) :
      validateBody used fns b owner = expected used fns (.body b owner) := by
    rw [expected_eq, row, nonempty_run, run_sub1, validateBody, stmts_walk _ _ b]
    rfl
  termination_by 2 * sizeOf b + 1

  theorem cases_run (used : Stack) (fns : List CFn) (cs : List MatchCase) :
      matchCases used fns cs = run used fns (cs.flatMap caseRow) := by
    match cs with
    | [] => rw [matchCases]; rfl
    | .mk p g b :: rest =>
      rw [matchCases, cases_run used fns rest, body_walk _ _ b, List.flatMap_cons, caseRow,
        optE_run, pattern_walk]
      rows
  termination_by 2 * sizeOf cs

  theorem handlers_run (used : Stack) (fns : List CFn) (hs : List Handler) :
      tryHandlers used fns hs = run used fns (hs.flatMap handlerRow) := by
    match hs with
    | [] => rw [tryHandlers]; rfl
    | .mk l t n b :: rest =>
      rw [tryHandlers.eq_def]
      simp only []
      rw [handlers_run used fns rest, body_walk _ _ b, List.flatMap_cons, optE_run,
        positions_run used fns]
      cases n with
      | none => simp only [handlerRow]; rows; rfl
      | some n => simp only [handlerRow]; rows; rw [name_walk used fns]
  termination_by 2 * sizeOf hs

  theorem starHandlers_run (used : Stack) (fns : List CFn) (hs : List Handler) :
      tryStarHandlers used fns hs = run used fns (hs.flatMap starHandlerRow) := by
    match hs with
    | [] => rw [tryStarHandlers]; rfl
    | .mk l t n b :: rest =>
      rw [tryStarHandlers, starHandlers_run used fns rest, body_walk _ _ b, List.flatMap_cons,
        starHandlerRow, optE_run]
      rows
  termination_by 2 * sizeOf hs

  theorem stmt_walk (used : Stack) (fns : List CFn) (s : Stmt) :
      validateStmt used fns s = expected used fns (.stmt s) := by
    have h1 : ∀ used fns x o, sizeOf x < sizeOf s →
        validateBody used fns x o = expected used fns (.body x o) :=
      fun used fns x o _ => body_walk used fns x o
    have h2 : ∀ used fns x, sizeOf x < sizeOf s →
        validateStmts used fns x = expected used fns (.stmts x) :=
      fun used fns x _ => stmts_walk used fns x
    have h3 : ∀ used fns x, sizeOf x < sizeOf s →
        matchCases used fns x = run used fns (x.flatMap caseRow) :=
      fun used fns x _ => cases_run used fns x
    have h4 : ∀ used fns x, sizeOf x < sizeOf s →
        tryHandlers used fns x = run used fns (x.flatMap handlerRow) :=
      fun used fns x _ => handlers_run used fns x
    have h5 : ∀ used fns x, sizeOf x < sizeOf s →
        tryStarHandlers used fns x = run used fns (x.flatMap starHandlerRow) :=
      fun used fns x _ => starHandlers_run used fns x
    rw [expected_eq, row, patternHead_run, validateStmt.eq_def]
    simp only [Item.fn]
    congr 1; funext _; congr 1; funext _
    cases s
    case raise l e c =>
      cases e with
      | none => cases c <;> rfl
      | some e =>
        simp only [stmtRow, opt]
        rows
        simp only [expr_walk, optE_run]
        rfl
    all_goals simp only [stmtRow, tryShape, stmts_if] <;> (try rows) <;>
      (try simp (discharger := (simp; try omega)) only [h1, h2, h3, h4, h5, expr_walk, exprs_walk,
        optE_run, keywords_walk, arguments_walk, typeParams_walk, assignlist_walk, withItems_run,
        importNames_walk used (.stmt :: fns), name_walk used (.stmt :: fns)]) <;>
      (try rows)
    all_goals conds
  termination_by 2 * sizeOf s

  theorem stmts_walk (used : Stack) (fns : List CFn) (ss : List (Option Stmt)) :
      validateStmts used fns ss = expected used fns (.stmts ss) := by
    rw [expected_eq, row]
    match ss with
    | [] => rw [validateStmts]; rfl
    | none :: rest => rw [validateStmts, List.map_cons, stmtElemRow, run_need]; rfl
    | some s :: rest =>
      have h := stmts_walk used fns rest
      rw [expected_eq, row] at h
      rw [validateStmts, h, List.map_cons, stmtElemRow, run_sub, stmt_walk _ _ s]; rfl
  termination_by 2 * sizeOf ss
end

theorem validate_walk (used : Stack) (fns : List CFn) (m : Module) :
    validate used fns m = expected used fns (.validate m) := by
  rw [expected_eq]
  cases m <;> simp only [validate, row, run_sub1, run_sub, run_nil, and_ok1, stmts_walk, expr_walk,
    exprs_walk, Item.fn]

end PyLean.PyGrammar.Check.Tree
