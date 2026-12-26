import PyLean.PyGrammar.Check.Validate

/-!
The fuel of `validate` (`Check/Validate.lean`), the validator over the generic `Ast`, is enough for
every tree: `modelFuel` is never its result, so what is proved about it is about Python results.
Each validator needs at most 8 units per node of its argument.
-/

namespace PyLean.PyGrammar.Check

open PyLean

/-- The fuel did not run out. -/
def Nf (r : V) : Prop := r ≠ .error .modelFuel

theorem Nf.and {a : V} {b : Unit → V} (ha : Nf a) (hb : Nf (b ())) : Nf (a.and b) := by
  cases a with
  | ok u => exact hb
  | error e => exact ha

theorem Nf.ok' : Nf ok1 := fun h => by cases h
theorem Nf.verr (m : String) : Nf (verr m) := fun h => by cases h
theorem Nf.terr (m : String) : Nf (terr m) := fun h => by cases h
theorem Nf.null : Nf nullDeref := fun h => by cases h
theorem Nf.ite {c : Prop} [Decidable c] {x y : V} (hx : Nf x) (hy : Nf y) :
    Nf (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem nf_positions (l : Option Loc) : Nf (validatePositions l) := by
  unfold validatePositions
  repeat' split
  all_goals (intro h; cases h)

theorem nf_name (n : Ast) : Nf (validateName n) := by
  unfold validateName
  split <;> (intro h; cases h)

theorem nf_capture (n : Ast) : Nf (validateCapture n) := by
  unfold validateCapture
  split
  · exact Nf.verr _
  · exact nf_name _

theorem nf_nonempty (s : Ast) (a b : String) : Nf (validateNonemptySeq s a b) := by
  unfold validateNonemptySeq
  exact Nf.ite Nf.ok' (Nf.verr _)

theorem nf_aliases (xs : List Ast) : Nf (validateAliases xs) := by
  fun_induction validateAliases xs with
  | case1 => exact Nf.ok'
  | case2 _ _ _ _ ih => exact Nf.and (nf_name _) (Nf.and (Nf.ite Nf.ok' (nf_name _)) ih)
  | case3 _ _ _ ih => exact ih

theorem nf_import (s : Ast) (a b : String) : Nf (validateImportNames s a b) :=
  Nf.and (nf_nonempty _ _ _) (nf_aliases _)

theorem nf_names (xs : List Ast) (acc : V) (h : Nf acc) :
    Nf (xs.foldl (fun acc n => acc.and fun _ => validateName n) acc) := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih => exact ih _ (Nf.and h (nf_name x))

theorem nf_ctx {c : Ctor} {fs : List Ast} {ctx : Ctor} {e : V}
    (h : exprCtx c fs ctx = .error e) : Nf e := by
  unfold exprCtx at h
  split at h
  any_goals cases h
  · split at h
    · cases h
    · cases h
      exact nf_name _
  · split at h
    · cases h
      exact Nf.verr _
    · cases h

theorem astSize_pos (a : Ast) : 1 ≤ astSize a := by
  cases a <;> simp only [astSize] <;> omega

theorem seqL_size (v : Ast) : astSize.sizeList (seqL v) + 1 ≤ astSize v := by
  cases v <;> simp only [seqL, astSize, astSize.sizeList] <;> omega

/-- The validators together, each with the fuel it needs. -/
structure NF (f : Nat) : Prop where
  comprehension : ∀ g, 8 * astSize g ≤ f + 6 → Nf (validateComprehension f g)
  comps : ∀ xs, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateComps f xs)
  keywords : ∀ xs, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateKeywords f xs)
  args : ∀ xs, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateArgs f xs)
  optArg : ∀ a, 8 * astSize a ≤ f → Nf (validateOptArgAnnotation f a)
  arguments : ∀ a, 8 * astSize a ≤ f → Nf (validateArguments f a)
  expr : ∀ e c, 8 * astSize e ≤ f → Nf (validateExpr f e c)
  body : ∀ c fs ctx, 8 * astSize.sizeList fs + 7 ≤ f → Nf (validateExprBody f c fs ctx)
  exprs : ∀ xs c b, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateExprs f xs c b)
  matchValue : ∀ e, 8 * astSize e + 1 ≤ f → Nf (validateMatchValue f e)
  keys : ∀ xs, 8 * astSize.sizeList xs + 2 ≤ f → Nf (validateMappingKeys f xs)
  pattern : ∀ p b, 8 * astSize p ≤ f → Nf (validatePattern f p b)
  classRoot : ∀ c, 8 * astSize c ≤ f → Nf (classRoot f c)
  patterns : ∀ xs b, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validatePatterns f xs b)
  assign : ∀ t c, 8 * astSize t ≤ f + 6 → Nf (validateAssignlist f t c)
  bodyS : ∀ b n, 8 * astSize b ≤ f + 6 → Nf (validateBody f b n)
  withItems : ∀ xs, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateWithItems f xs)
  cases : ∀ xs, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateCases f xs)
  handlers : ∀ xs p, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateHandlers f xs p)
  try_ : ∀ n b h o fb p, 8 * astSize.sizeList [b, h, o, fb] ≤ f → Nf (validateTry f n b h o fb p)
  typeParam : ∀ t, 8 * astSize t ≤ f → Nf (validateTypeParam f t)
  typeParams : ∀ xs, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateTypeParams f xs)
  stmt : ∀ s, 8 * astSize s ≤ f → Nf (validateStmt f s)
  stmts : ∀ xs, 8 * astSize.sizeList xs + 1 ≤ f → Nf (validateStmts f xs)

/-- The elements of a sequence field, when there is fuel for the field. -/
theorem seqL_fuel {f : Nat} (v : Ast) (h : 8 * astSize v ≤ f + 6) :
    8 * astSize.sizeList (seqL v) + 2 ≤ f := by
  have := seqL_size v
  omega

theorem seqL_fuel1 {f : Nat} (v : Ast) (h : 8 * astSize v ≤ f + 6) :
    8 * astSize.sizeList (seqL v) + 1 ≤ f := by
  have := seqL_size v
  omega

theorem nf_zero : NF 0 := by
  constructor
  all_goals
    intros
    have := astSize_pos
    first
      | (exfalso; omega)
      | (rename_i a h; have := astSize_pos a; exfalso; omega)
      | (rename_i a _ h; have := astSize_pos a; exfalso; omega)
      | (rename_i a _ _ _ _ h; have := astSize_pos a; simp only [astSize.sizeList] at h
         exfalso; omega)

set_option hygiene false in
macro "sz" : tactic => `(tactic|
  first
    | (simp only [astSize, astSize.sizeList] at hf ⊢; omega)
    | (have := hp _ _ rfl; simp only [astSize.sizeList] at hf ⊢; omega))

set_option hygiene false in
macro "nf" : tactic => `(tactic| repeat' (first
  | with_reducible exact Nf.ok'
  | with_reducible exact Nf.verr _
  | with_reducible exact Nf.terr _
  | with_reducible exact Nf.null
  | with_reducible exact nf_positions _
  | with_reducible exact nf_nonempty _ _ _
  | with_reducible exact nf_name _
  | with_reducible exact nf_capture _
  | with_reducible exact nf_import _ _ _
  | with_reducible exact nf_names _ _ Nf.ok'
  | ((with_reducible refine h.exprs _ _ _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.comps _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.keywords _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.args _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.keys _ (seqL_fuel _ ?_)); sz)
  | ((with_reducible refine h.patterns _ _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.withItems _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.cases _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.handlers _ _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.typeParams _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.stmts _ (seqL_fuel1 _ ?_)); sz)
  | ((with_reducible refine h.exprs _ _ _ ?_); sz)
  | ((with_reducible refine h.comps _ ?_); sz)
  | ((with_reducible refine h.keywords _ ?_); sz)
  | ((with_reducible refine h.args _ ?_); sz)
  | ((with_reducible refine h.keys _ ?_); sz)
  | ((with_reducible refine h.patterns _ _ ?_); sz)
  | ((with_reducible refine h.withItems _ ?_); sz)
  | ((with_reducible refine h.cases _ ?_); sz)
  | ((with_reducible refine h.handlers _ _ ?_); sz)
  | ((with_reducible refine h.typeParams _ ?_); sz)
  | ((with_reducible refine h.stmts _ ?_); sz)
  | ((with_reducible refine h.comprehension _ ?_); sz)
  | ((with_reducible refine h.optArg _ ?_); sz)
  | ((with_reducible refine h.arguments _ ?_); sz)
  | ((with_reducible refine h.expr _ _ ?_); sz)
  | ((with_reducible refine h.body _ _ _ ?_); sz)
  | ((with_reducible refine h.matchValue _ ?_); sz)
  | ((with_reducible refine h.pattern _ _ ?_); sz)
  | ((with_reducible refine h.classRoot _ ?_); sz)
  | ((with_reducible refine h.assign _ _ ?_); sz)
  | ((with_reducible refine h.bodyS _ _ ?_); sz)
  | ((with_reducible refine h.try_ _ _ _ _ _ _ ?_); sz)
  | ((with_reducible refine h.typeParam _ ?_); sz)
  | ((with_reducible refine h.stmt _ ?_); sz)
  | with_reducible refine Nf.and ?_ ?_
  | with_reducible refine Nf.ite ?_ ?_
  | dsimp only
  | split))

set_option hygiene false in
/-- A validator over a list: the first element is not empty. -/
macro "nf_list" x:term : tactic => `(tactic|
  (have hp : ∀ y ys, $x = y :: ys → 1 ≤ astSize y := fun y _ _ => astSize_pos y
   simp only []
   nf))

theorem nf_succ {f : Nat} (h : NF f) : NF (f + 1) := by
  constructor
  · intro g hf
    rw [validateComprehension.eq_def]
    simp only []
    exact Nf.ite (Nf.verr _) (h.comps _ (by have := seqL_size g; omega))
  · intro xs hf
    rw [validateComps.eq_def]
    nf_list xs
  · intro xs hf
    rw [validateKeywords.eq_def]
    nf_list xs
  · intro xs hf
    rw [validateArgs.eq_def]
    nf_list xs
  · intro a hf
    rw [validateOptArgAnnotation.eq_def]
    simp only []
    nf
  · intro a hf
    rw [validateArguments.eq_def]
    simp only []
    nf
  · intro e c hf
    rw [validateExpr.eq_def]
    simp only []
    split
    · refine Nf.and (nf_positions _) ?_
      try dsimp only
      split
      · rename_i hc
        exact nf_ctx hc
      · nf
    · exact Nf.ok'
  · intro c fs ctx hf
    rw [validateExprBody.eq_def]
    simp only []
    nf
  · intro xs c b hf
    rw [validateExprs.eq_def]
    nf_list xs
  · intro e hf
    rw [validateMatchValue.eq_def]
    simp only []
    refine Nf.and (h.expr _ _ (by omega)) ?_
    nf
  · intro xs hf
    rw [validateMappingKeys.eq_def]
    nf_list xs
  · intro p b hf
    rw [validatePattern.eq_def]
    simp only []
    nf
  · intro c hf
    rw [classRoot.eq_def]
    simp only []
    nf
  · intro xs b hf
    rw [validatePatterns.eq_def]
    nf_list xs
  · intro t c hf
    rw [validateAssignlist.eq_def]
    simp only []
    exact Nf.and (nf_nonempty _ _ _) (h.exprs _ _ _ (by have := seqL_size t; omega))
  · intro b n hf
    rw [validateBody.eq_def]
    simp only []
    exact Nf.and (nf_nonempty _ _ _) (h.stmts _ (by have := seqL_size b; omega))
  · intro xs hf
    rw [validateWithItems.eq_def]
    nf_list xs
  · intro xs hf
    rw [validateCases.eq_def]
    nf_list xs
  · intro xs p hf
    rw [validateHandlers.eq_def]
    nf_list xs
  · intro n b hd o fb p hf
    rw [validateTry.eq_def]
    simp only []
    have := astSize_pos b
    have := astSize_pos hd
    have := astSize_pos o
    have := astSize_pos fb
    nf
  · intro t hf
    rw [validateTypeParam.eq_def]
    simp only []
    nf
  · intro xs hf
    rw [validateTypeParams.eq_def]
    nf_list xs
  · intro s hf
    rw [validateStmt.eq_def]
    simp only []
    nf
  · intro xs hf
    rw [validateStmts.eq_def]
    nf_list xs

theorem nf_all (f : Nat) : NF f := by
  induction f with
  | zero => exact nf_zero
  | succ f ih => exact nf_succ ih

/-- `validate` never runs out of fuel, on any tree: `8 * astSize m + 64` units are enough. -/
def ValidateFuel : Prop := ∀ m : Ast, validate m ≠ .error .modelFuel

theorem validateFuel_proven : ValidateFuel := by
  intro m
  change Nf (validate m)
  unfold validate
  dsimp only
  split
  · rename_i b fs l
    exact (nf_all _).stmts _ (seqL_fuel1 _ (by simp only [astSize, astSize.sizeList]; omega))
  · rename_i b fs l
    exact (nf_all _).stmts _ (seqL_fuel1 _ (by simp only [astSize, astSize.sizeList]; omega))
  · exact (nf_all _).expr _ _ (by simp only [astSize, astSize.sizeList]; omega)
  · exact Nf.and
      ((nf_all _).exprs _ _ _ (seqL_fuel1 _ (by simp only [astSize, astSize.sizeList]; omega)))
      ((nf_all _).expr _ _ (by simp only [astSize, astSize.sizeList]; omega))
  · intro e
    cases e

end PyLean.PyGrammar.Check
