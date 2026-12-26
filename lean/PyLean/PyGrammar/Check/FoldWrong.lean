import PyLean.PyGrammar.Check.WalkProof

/-!
Wrong functions for the rows of `Python/ast_preprocess.c`, refuted: none satisfies the statement its
row has in `FoldHelpers.lean` or `WalkProof.lean`. Each is wrong in one way.

A wrong walker is `walkV w`: the walker of `Preprocess.lean` with one of its parts replaced
(`walkV_std`: with none replaced it is that walker). It is run on one small tree, where the tree, the
warnings or the exception differ from the walker's; by uniqueness in `WalksAs` that refutes it.
-/

namespace PyLean.PyGrammar.Check.FoldWrong

open PyLean PyLean.PyGrammar.Check

/-- The parts of a walker. -/
structure Parts where
  /-- What is walked, in order. -/
  vis : Ctor → List Step := visits
  /-- What the node's own `case` does after its children. -/
  post : PState → Nat → Ctor → List Ast → Option Loc → Ast :=
    fun st f c fs l => postFold st c (mappingKeys st f c fs) l
  /-- `astfold_body`: the statements walked, and the body made of the walked ones. -/
  bin : Int → List Ast → List Ast := bodyIn
  bout : Int → List Ast → List Ast → List Ast := bodyOut

mutual
  def walkV (w : Parts) : Nat → Ast → FM Ast
    | 0, e => fun s => (e, { s with fuelOut := true })
    | f + 1, e =>
      match e with
      | .node c fs l => fun s =>
        let p := nodeEnter c l s
        if !p.2 then (.node c fs l, { p.1 with path := s.path }) else
        let r := stepsV w f (w.vis c) fs p.1
        (w.post r.2 f c r.1 l, { r.2 with path := s.path })
      | .seq xs => fun s =>
        let r := listV w f xs s
        (.seq r.1, r.2)
      | a => fun s => (a, s)

  def listV (w : Parts) : Nat → List Ast → FM (List Ast)
    | 0, xs => fun s => (xs, { s with fuelOut := true })
    | _ + 1, [] => fun s => ([], s)
    | f + 1, x :: xs => fun s =>
      let r1 := walkV w f x s
      let r2 := listV w f xs r1.2
      (r1.1 :: r2.1, r2.2)

  def bodyV (w : Parts) : Nat → List Ast → FM (List Ast)
    | 0, xs => fun s => (xs, { s with fuelOut := true })
    | f + 1, stmts => fun st =>
      let r := listV w f (w.bin st.optimize stmts) st
      (w.bout st.optimize stmts r.1, r.2)

  def stepsV (w : Parts) : Nat → List Step → List Ast → FM (List Ast)
    | 0, _, fs => fun s => (fs, { s with fuelOut := true })
    | _ + 1, [], fs => fun s => (fs, s)
    | f + 1, s :: rest, fs => fun st =>
      match s with
      | .fld i =>
        let r := walkV w f (fs.getD i .null) st
        stepsV w f rest (fs.set i r.1) r.2
      | .body i =>
        match fs.getD i .null with
        | .seq xs =>
          let r := bodyV w f xs st
          stepsV w f rest (fs.set i (.seq r.1)) r.2
        | x =>
          let r := walkV w f x st
          stepsV w f rest (fs.set i r.1) r.2
      | .ann i =>
        if st.futureAnnotations then stepsV w f rest fs st
        else
          let r := walkV w f (fs.getD i .null) st
          stepsV w f rest (fs.set i r.1) r.2
      | .push a b c => stepsV w f rest fs (pushCfContext st a b c)
      | .pop => stepsV w f rest fs (popCfContext st)
end

theorem foldBody_eq (f : Nat) (xs : List Ast) (st : PState) :
    foldBody (f + 1) xs st = (bodyOut st.optimize xs (foldList f (bodyIn st.optimize xs) st).1,
      (foldList f (bodyIn st.optimize xs) st).2) := by
  apply Prod.ext
  · rw [foldBody_fst, bodyIn_eq]
    dsimp only
    rw [bodyOut_eq]
  · rw [foldBody_snd, bodyIn_eq]

/-- With no part replaced, `walkV` is the walker. -/
theorem walkV_std : ∀ f, (∀ e st, walkV {} f e st = fold f e st) ∧
    (∀ xs st, listV {} f xs st = foldList f xs st) ∧ (∀ xs st, bodyV {} f xs st = foldBody f xs st) ∧
    (∀ ss fs st, stepsV {} f ss fs st = runSteps f ss fs st)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | f + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := walkV_std f
    refine ⟨fun e st => ?_, fun xs st => ?_, fun xs st => ?_, fun ss fs st => ?_⟩
    · cases e <;> simp only [walkV, fold, h2, h4]
    · cases xs <;> simp only [listV, foldList, h1, h2]
    · rw [foldBody_eq]
      simp only [bodyV, h2]
    · cases ss with
      | nil => rfl
      | cons s ss =>
        cases s with
        | body i =>
          simp only [stepsV, runSteps, h1, h3, h4]
          generalize fs.getD i .null = y
          cases y <;> rfl
        | _ => simp only [stepsV, runSteps, h1, h4]

/-- What a caller sees of a walk: the tree unless it returned 0, the warnings, the exception. -/
def seen (r : Ast × PState) : Option Ast × List Warn × Option PreErr :=
  (if r.2.stop then none else some r.1, r.2.warnings, r.2.err)

/-- The start of a run. -/
def st0 (opt : Int) (fut syn en : Bool) (rec : List Ctor → Option PyExc := fun _ => none) : PState :=
  preprocessInit opt fut syn en (fun _ _ => .ok) rec

theorem seen_of {F G : Nat → Ast → FM Ast} {b : FieldBase} (h : WalksAs F b) (k : WalksAs G b) (e : Ast)
    (he : okOne b e = true) (opt : Int) (fut syn en : Bool) (rec : List Ctor → Option PyExc) :
    seen (F (8 * astSize e) e (st0 opt fut syn en rec)) =
      seen (G (8 * astSize e) e (st0 opt fut syn en rec)) := by
  have hr : Rep (st0 opt fut syn en rec) [] := ⟨rfl, fun k hk => by simp at hk⟩
  obtain ⟨o1, v1, p1, _, w1, s1, t1, _⟩ := h e _ [] _ he (Nat.le_refl _) hr rfl rfl rfl
  obtain ⟨o2, v2, _, u2, w2, s2, t2, _⟩ := k e _ [] _ he (Nat.le_refl _) hr rfl rfl rfl
  obtain ⟨rfl, rfl⟩ := u2 _ _ p1
  rw [← w1] at w2
  simp only [Prod.mk.injEq] at w2
  unfold seen
  rw [w2.1, w2.2, s1, s2, w2.2]
  cases he : (F (8 * astSize e) e (st0 opt fut syn en rec)).2.err with
  | some x => rfl
  | none =>
    rw [t1 (by rw [s1, he]; rfl), t2 (by rw [s2, w2.2, he]; rfl)]

/-- `seen`, compared. -/
def same (a b : Option Ast × List Warn × Option PreErr) : Bool :=
  (match a.1, b.1 with
    | some x, some y => x == y
    | none, none => true
    | _, _ => false) && a.2.1 == b.2.1 && decide (a.2.2 = b.2.2)

/-- On `e` the wrong walker and the walker are seen to differ. -/
def Differ (F : Nat → Ast → FM Ast) (e : Ast) (opt : Int) (fut syn en : Bool)
    (rec : List Ctor → Option PyExc) : Prop :=
  same (seen (F (8 * astSize e) e (st0 opt fut syn en rec)))
      (seen (fold (8 * astSize e) e (st0 opt fut syn en rec))) = false ∧
    same (seen (fold (8 * astSize e) e (st0 opt fut syn en rec)))
      (seen (fold (8 * astSize e) e (st0 opt fut syn en rec))) = true

instance (F : Nat → Ast → FM Ast) (e : Ast) (opt : Int) (fut syn en : Bool)
    (rec : List Ctor → Option PyExc) : Decidable (Differ F e opt fut syn en rec) := by
  unfold Differ; infer_instance

theorem refute {F : Nat → Ast → FM Ast} {b : FieldBase} (hb : walked b = true) (e : Ast)
    (he : okOne b e = true) (opt : Int) (fut syn en : Bool) (rec : List Ctor → Option PyExc)
    (h : Differ F e opt fut syn en rec) : ¬WalksAs F b := by
  intro k
  have := seen_of k (walkersExact_proven b hb) e he opt fut syn en rec
  have h1 := h.1
  rw [this, h.2] at h1
  cases h1

/-! ### Trees -/

def loc : Option Loc := some ⟨1, 0, 1, 9⟩
def nm (s : List Nat) (c : Ctor := .Load) : Ast := .node .Name [.ident s, .node c [] none] loc
/-- `__debug__`. -/
def dbg : Ast := nm debugId
/-- `x`. -/
def x : Ast := nm [120]
def num (n : Int) : Ast := .node .Constant [.const (.int n), .null] loc
def strE (s : List Nat) : Ast := .node .Constant [.const (.str s), .null] loc
/-- The statement of a string `d`. -/
def docS : Ast := .node .Expr [strE [100]] loc
def exprS (e : Ast) : Ast := .node .Expr [e] loc
def passS : Ast := .node .Pass [] loc
def retS : Ast := .node .Return [.null] loc
def noArgs : Ast := .node .arguments_ [.seq [], .seq [], .null, .seq [], .seq [], .null, .seq []] none
def argD : Ast := .node .arg_ [.ident [97], dbg, .null] loc

/-- A C stack that ends at the first `Name` or `Constant`, and says which: it tells the order in which
two children are walked. -/
def tell : List Ctor → Option PyExc
  | .Name :: _ => some (.named "RecursionError" "Name")
  | .Constant :: _ => some (.named "RecursionError" "Constant")
  | _ => none

/-! ### Walkers wrong in one way -/

/-- Another list of steps for one kind. -/
def steps (c : Ctor) (ss : List Step) : Nat → Ast → FM Ast :=
  walkV { vis := fun k => if k = c then ss else visits k }

/-- Another last act for one kind. -/
def after (c : Ctor) (g : PState → List Ast → Option Loc → Ast) : Nat → Ast → FM Ast :=
  walkV { post := fun st f k fs l =>
    if k = c then g st fs l else postFold st k (mappingKeys st f k fs) l }

/-- One field dropped (set to `NULL`) after the walk. -/
def nulled (c : Ctor) (i : Nat) : Nat → Ast → FM Ast :=
  after c fun _ fs l => .node c (fs.set i .null) l

/-- Nothing is ever changed. -/
def idle : Nat → Ast → FM Ast := fun _ e st => (e, st)

/-- Every name becomes `Constant(True)`: folding too much. -/
def always : Nat → Ast → FM Ast :=
  after .Name fun _ _ l => .node .Constant [.const .true_, .null] l

/-- `astfold_expr`: the identity; every name folded; `True` and `False` exchanged; always `False`;
folding in syntax-check mode; the operands of a comparison skipped; the `NamedExpr` target walked;
`fold_binop` left out; the right operand first; the result at another place. -/
theorem expr_wrong :
    ¬WalksAs idle .expr_ ∧ ¬WalksAs always .expr_ ∧
    ¬WalksAs (after .Name fun st fs l => match fs with
      | [.ident id, _] => if id = debugId then
          .node .Constant [.const (if st.optimize = 0 then .false_ else .true_), .null] l
        else .node .Name fs l
      | _ => .node .Name fs l) .expr_ ∧
    ¬WalksAs (after .Name fun _ fs l => match fs with
      | [.ident id, _] => if id = debugId then .node .Constant [.const .false_, .null] l
        else .node .Name fs l
      | _ => .node .Name fs l) .expr_ ∧
    ¬WalksAs (after .Name fun st fs l => postFold { st with syntaxCheckOnly := false } .Name fs l) .expr_ ∧
    ¬WalksAs (steps .Compare [.fld 0]) .expr_ ∧
    ¬WalksAs (steps .NamedExpr [.fld 0, .fld 1]) .expr_ ∧
    ¬WalksAs (after .BinOp fun _ fs l => .node .BinOp fs l) .expr_ ∧
    ¬WalksAs (steps .BinOp [.fld 2, .fld 0]) .expr_ ∧
    ¬WalksAs (after .Name fun st fs l => match postFold st .Name fs l with
      | .node .Constant fs' _ => .node .Constant fs' (some ⟨-1, -1, -1, -1⟩)
      | a => a) .expr_ :=
  ⟨refute rfl dbg (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl x (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl dbg (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl dbg (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl dbg (by decide) 0 false true false (fun _ => none) (by decide),
   refute rfl (.node .Compare [x, .seq [.node .Eq [] none], .seq [dbg]] loc) (by decide) 0 false false
     false (fun _ => none) (by decide),
   refute rfl (.node .NamedExpr [dbg, x] loc) (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl (.node .BinOp [strE [37, 115], .node .Mod [] none,
     .node .Tuple [.seq [x], .node .Load [] none] loc] loc) (by decide) 0 false false false
     (fun _ => none) (by decide),
   refute rfl (.node .BinOp [x, .node .Add [] none, num 1] loc) (by decide) 0 false false false tell
     (by decide),
   refute rfl dbg (by decide) 0 false false false (fun _ => none) (by decide)⟩

/-- `astfold_keyword`: the value skipped; the value dropped; every name in it folded. -/
theorem keyword_wrong :
    ¬WalksAs (steps .keyword_ []) .keyword_ ∧ ¬WalksAs (nulled .keyword_ 1) .keyword_ ∧
    ¬WalksAs always .keyword_ :=
  ⟨refute rfl (.node .keyword_ [.ident [97], dbg] loc) (by decide) 0 false false false (fun _ => none)
     (by decide),
   refute rfl (.node .keyword_ [.ident [97], x] loc) (by decide) 0 false false false (fun _ => none)
     (by decide),
   refute rfl (.node .keyword_ [.ident [97], x] loc) (by decide) 0 false false false (fun _ => none)
     (by decide)⟩

/-- `astfold_comprehension`: the conditions skipped; the iterable first; the target dropped. -/
theorem comprehension_wrong :
    ¬WalksAs (steps .comprehension_ [.fld 0, .fld 1]) .comprehension_ ∧
    ¬WalksAs (steps .comprehension_ [.fld 1, .fld 0, .fld 2]) .comprehension_ ∧
    ¬WalksAs (nulled .comprehension_ 0) .comprehension_ :=
  ⟨refute rfl (.node .comprehension_ [x, x, .seq [dbg], .int 0] none) (by decide) 0 false false false
     (fun _ => none) (by decide),
   refute rfl (.node .comprehension_ [x, num 1, .seq [], .int 0] none) (by decide) 0 false false false
     tell (by decide),
   refute rfl (.node .comprehension_ [x, x, .seq [], .int 0] none) (by decide) 0 false false false
     (fun _ => none) (by decide)⟩

/-- `astfold_arguments`: the keyword defaults skipped; the defaults before the keyword defaults;
`**kwargs` dropped. -/
theorem arguments_wrong :
    ¬WalksAs (steps .arguments_ [.fld 0, .fld 1, .fld 2, .fld 3, .fld 5, .fld 6]) .arguments_ ∧
    ¬WalksAs (steps .arguments_ [.fld 0, .fld 1, .fld 2, .fld 3, .fld 6, .fld 5, .fld 4]) .arguments_ ∧
    ¬WalksAs (nulled .arguments_ 5) .arguments_ :=
  ⟨refute rfl (.node .arguments_ [.seq [], .seq [], .null, .seq [], .seq [.null, dbg], .null, .seq []]
     none) (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl (.node .arguments_ [.seq [], .seq [], .null, .seq [], .seq [x], .null, .seq [num 1]] none)
     (by decide) 0 false false false tell (by decide),
   refute rfl (.node .arguments_ [.seq [], .seq [], .null, .seq [], .seq [], argD, .seq []] none)
     (by decide) 0 false false false (fun _ => none) (by decide)⟩

/-- `astfold_arg`: the annotation walked under `from __future__ import annotations` too, or never;
dropped. -/
theorem arg_wrong :
    ¬WalksAs (steps .arg_ [.fld 1]) .arg_ ∧ ¬WalksAs (steps .arg_ []) .arg_ ∧
    ¬WalksAs (nulled .arg_ 1) .arg_ :=
  ⟨refute rfl argD (by decide) 0 true false false (fun _ => none) (by decide),
   refute rfl argD (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl argD (by decide) 0 false false false (fun _ => none) (by decide)⟩

/-- `astfold_stmt`: the `finally` context opened before `orelse`; the loop context still open in
`orelse`; `finalbody` first; an annotation walked under the future import; the return annotation the
same; the decorators skipped; the class body walked as plain statements; no function context. -/
theorem stmt_wrong :
    ¬WalksAs (steps .Try [.fld 0, .fld 1, .push true false false, .fld 2, .fld 3, .pop]) .stmt_ ∧
    ¬WalksAs (steps .For [.fld 0, .fld 1, .push false false true, .fld 2, .fld 3, .pop]) .stmt_ ∧
    ¬WalksAs (steps .Try [.push true false false, .fld 3, .pop, .fld 0, .fld 1, .fld 2]) .stmt_ ∧
    ¬WalksAs (steps .AnnAssign [.fld 0, .fld 1, .fld 2]) .stmt_ ∧
    ¬WalksAs (steps .FunctionDef
      [.fld 6, .fld 1, .push false true false, .body 2, .pop, .fld 3, .fld 4]) .stmt_ ∧
    ¬WalksAs (steps .FunctionDef [.fld 6, .fld 1, .push false true false, .body 2, .pop, .ann 4]) .stmt_ ∧
    ¬WalksAs (steps .ClassDef [.fld 5, .fld 1, .fld 2, .fld 3, .fld 4]) .stmt_ ∧
    ¬WalksAs (steps .FunctionDef [.fld 6, .fld 1, .body 2, .fld 3, .ann 4]) .stmt_ :=
  ⟨refute rfl (.node .Try [.seq [passS], .seq [], .seq [retS], .seq [passS]] loc) (by decide) 0 false
     false true (fun _ => none) (by decide),
   refute rfl (.node .Try [.seq [passS], .seq [], .seq [], .seq [.node .For [x, x, .seq [passS],
     .seq [.node .Break [] loc], .null] loc]] loc) (by decide) 0 false false true (fun _ => none)
     (by decide),
   refute rfl (.node .Try [.seq [exprS x], .seq [], .seq [], .seq [exprS (num 1)]] loc) (by decide) 0
     false false true tell (by decide),
   refute rfl (.node .AnnAssign [x, dbg, .null, .int 1] loc) (by decide) 0 true false false
     (fun _ => none) (by decide),
   refute rfl (.node .FunctionDef [.ident [102], noArgs, .seq [passS], .seq [], dbg, .null, .seq []] loc)
     (by decide) 0 true false false (fun _ => none) (by decide),
   refute rfl (.node .FunctionDef [.ident [102], noArgs, .seq [passS], .seq [dbg], .null, .null, .seq []]
     loc) (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl (.node .ClassDef [.ident [67], .seq [], .seq [], .seq [docS], .seq [], .seq []] loc)
     (by decide) 2 false false false (fun _ => none) (by decide),
   refute rfl (.node .Try [.seq [passS], .seq [], .seq [], .seq [.node .FunctionDef [.ident [102],
     noArgs, .seq [retS], .seq [], .null, .null, .seq []] loc]] loc) (by decide) 0 false false true
     (fun _ => none) (by decide)⟩

/-- `astfold_excepthandler`: the type skipped; the body first; the body dropped. -/
theorem excepthandler_wrong :
    ¬WalksAs (steps .ExceptHandler [.fld 2]) .excepthandler_ ∧
    ¬WalksAs (steps .ExceptHandler [.fld 2, .fld 0]) .excepthandler_ ∧
    ¬WalksAs (nulled .ExceptHandler 2) .excepthandler_ :=
  ⟨refute rfl (.node .ExceptHandler [dbg, .null, .seq [passS]] loc) (by decide) 0 false false false
     (fun _ => none) (by decide),
   refute rfl (.node .ExceptHandler [x, .null, .seq [exprS (num 1)]] loc) (by decide) 0 false false false
     tell (by decide),
   refute rfl (.node .ExceptHandler [x, .null, .seq [passS]] loc) (by decide) 0 false false false
     (fun _ => none) (by decide)⟩

/-- `astfold_withitem`: the target skipped; the target first; the target dropped. -/
theorem withitem_wrong :
    ¬WalksAs (steps .withitem_ [.fld 0]) .withitem_ ∧
    ¬WalksAs (steps .withitem_ [.fld 1, .fld 0]) .withitem_ ∧
    ¬WalksAs (nulled .withitem_ 1) .withitem_ :=
  ⟨refute rfl (.node .withitem_ [x, dbg] none) (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl (.node .withitem_ [num 1, x] none) (by decide) 0 false false false tell (by decide),
   refute rfl (.node .withitem_ [x, x] none) (by decide) 0 false false false (fun _ => none) (by decide)⟩

/-- The value of `case __debug__.y` (`Attribute(Name('__debug__'), 'y')`). -/
def attr : Ast := .node .Attribute [dbg, .ident [121], .node .Load [] none] loc
/-- `-1`, unfolded. -/
def neg1 : Ast := .node .UnaryOp [.node .USub [] none, num 1] loc

/-- `astfold_pattern`: a value walked by `astfold_expr` instead of folded; values and keys never
folded; the class skipped; the sub-patterns of a mapping skipped; the pattern under `as` dropped. -/
theorem pattern_wrong :
    ¬WalksAs (steps .MatchValue [.fld 0]) .pattern_ ∧
    ¬WalksAs (walkV { post := fun st _ c fs l => postFold st c fs l }) .pattern_ ∧
    ¬WalksAs (after .MatchMapping fun _ fs l => .node .MatchMapping fs l) .pattern_ ∧
    ¬WalksAs (steps .MatchClass [.fld 1, .fld 3]) .pattern_ ∧
    ¬WalksAs (steps .MatchMapping []) .pattern_ ∧
    ¬WalksAs (nulled .MatchAs 0) .pattern_ :=
  ⟨refute rfl (.node .MatchValue [attr] loc) (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl (.node .MatchValue [neg1] loc) (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl (.node .MatchMapping [.seq [neg1], .seq [.node .MatchAs [.null, .null] loc], .null] loc)
     (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl (.node .MatchClass [dbg, .seq [], .seq [], .seq []] loc) (by decide) 0 false false false
     (fun _ => none) (by decide),
   refute rfl (.node .MatchMapping [.seq [num 1], .seq [.node .MatchValue [neg1] loc], .null] loc)
     (by decide) 0 false false false (fun _ => none) (by decide),
   refute rfl (.node .MatchAs [.node .MatchValue [x] loc, .null] loc) (by decide) 0 false false false
     (fun _ => none) (by decide)⟩

/-- `astfold_match_case`: the guard skipped; the guard before the pattern; the guard dropped. -/
theorem matchCase_wrong :
    ¬WalksAs (steps .match_case_ [.fld 0, .fld 2]) .match_case_ ∧
    ¬WalksAs (steps .match_case_ [.fld 1, .fld 0, .fld 2]) .match_case_ ∧
    ¬WalksAs (nulled .match_case_ 1) .match_case_ :=
  ⟨refute rfl (.node .match_case_ [.node .MatchAs [.null, .null] loc, dbg, .seq [passS]] none) (by decide)
     0 false false false (fun _ => none) (by decide),
   refute rfl (.node .match_case_ [.node .MatchClass [x, .seq [], .seq [], .seq []] loc, num 1,
     .seq [passS]] none) (by decide) 0 false false false tell (by decide),
   refute rfl (.node .match_case_ [.node .MatchAs [.null, .null] loc, x, .seq [passS]] none) (by decide)
     0 false false false (fun _ => none) (by decide)⟩

/-- `astfold_type_param`: the default of a `TypeVar` skipped; the default before the bound; the
default of a `ParamSpec` skipped; that of a `TypeVarTuple` dropped. -/
theorem typeParam_wrong :
    ¬WalksAs (steps .TypeVar [.fld 1]) .type_param_ ∧
    ¬WalksAs (steps .TypeVar [.fld 2, .fld 1]) .type_param_ ∧
    ¬WalksAs (steps .ParamSpec []) .type_param_ ∧
    ¬WalksAs (nulled .TypeVarTuple 1) .type_param_ :=
  ⟨refute rfl (.node .TypeVar [.ident [84], .null, dbg] loc) (by decide) 0 false false false
     (fun _ => none) (by decide),
   refute rfl (.node .TypeVar [.ident [84], x, num 1] loc) (by decide) 0 false false false tell
     (by decide),
   refute rfl (.node .ParamSpec [.ident [80], dbg] loc) (by decide) 0 false false false
     (fun _ => none) (by decide),
   refute rfl (.node .TypeVarTuple [.ident [84], x] loc) (by decide) 0 false false false
     (fun _ => none) (by decide)⟩

/-- A class with this body. -/
def cls (body : List Ast) : Ast :=
  .node .ClassDef [.ident [67], .seq [], .seq [], .seq body, .seq [], .seq []] loc

/-- `astfold_body`, as the body of a class: a docstring never removed; removed at every level; the
whole body removed with it; hidden in a `JoinedStr` and not removed; a string left first not hidden;
the docstring below level 2 hidden too; the statements after it dropped. -/
theorem body_wrong :
    ¬WalksAs (walkV { bin := fun _ xs => xs, bout := fun _ _ ys => ys }) .stmt_ ∧
    ¬WalksAs (walkV { bin := fun _ xs => bodyIn 2 xs }) .stmt_ ∧
    ¬WalksAs (walkV { bin := fun o xs => if startsWithDoc xs ∧ 2 ≤ o then [] else xs }) .stmt_ ∧
    ¬WalksAs (walkV { bin := fun _ xs => xs }) .stmt_ ∧
    ¬WalksAs (walkV { bout := fun _ _ ys => ys }) .stmt_ ∧
    ¬WalksAs (walkV { bout := fun _ _ ys => if startsWithDoc ys then asJoined ys else ys }) .stmt_ ∧
    ¬WalksAs (walkV { bout := fun _ _ ys => ys.take 1 }) .stmt_ :=
  ⟨refute rfl (cls [docS, passS]) (by decide) 2 false false false (fun _ => none) (by decide),
   refute rfl (cls [docS, passS]) (by decide) 1 false false false (fun _ => none) (by decide),
   refute rfl (cls [docS, passS]) (by decide) 2 false false false (fun _ => none) (by decide),
   refute rfl (cls [docS, passS]) (by decide) 2 false false false (fun _ => none) (by decide),
   refute rfl (cls [docS, docS]) (by decide) 2 false false false (fun _ => none) (by decide),
   refute rfl (cls [docS, passS]) (by decide) 1 false false false (fun _ => none) (by decide),
   refute rfl (cls [passS, passS]) (by decide) 0 false false false (fun _ => none) (by decide)⟩

/-! ### Modules -/

/-- A stand-in for `_PyAST_Preprocess`. -/
abbrev ModFn := Ast → Int → Bool → Bool → Bool → (List Warn → Warn → WarnRes) →
  (List Ctor → Option PyExc) → Except PreErr Ast × List Warn

theorem refuteMod {F : ModFn} (m : Ast) (hm : okOne .mod_ m = true) (opt : Int)
    (p : Except PreErr Ast × List Warn → Bool)
    (h1 : p (F m opt false false false (fun _ _ => .ok) (fun _ => none)) = false)
    (h2 : p (pyASTPreprocess m opt false false false (fun _ _ => .ok) (fun _ => none)) = true) :
    ¬ModuleAs F := by
  intro h
  obtain ⟨o1, v1, p1, _, e1⟩ := h m opt false false false (fun _ _ => .ok) (fun _ => none) hm
  obtain ⟨o2, v2, _, u2, e2⟩ := moduleExact_proven m opt false false false (fun _ _ => .ok) (fun _ => none) hm
  obtain ⟨rfl, rfl⟩ := u2 _ _ p1
  rw [e1, ← e2, h2] at h1
  cases h1

/-- The outcome is this tree. -/
def is (t : Ast) (r : Except PreErr Ast × List Warn) : Bool :=
  match r.1 with
  | .ok a => a == t
  | .error _ => false

/-- `astfold_mod`: the identity; `Interactive` walked as a body; the `type_ignores` dropped;
`FunctionType` walked; `Expression` not walked; `Module` walked as plain statements. -/
theorem mod_wrong :
    ¬ModuleAs (fun m _ _ _ _ _ _ => (.ok m, [])) ∧
    ¬ModuleAs (fun m o a b c d e => match m with
      | .node .Interactive [body] l =>
        match pyASTPreprocess (.node .Module [body, .seq []] l) o a b c d e with
        | (.ok (.node _ [body', _] l), w) => (.ok (.node .Interactive [body'] l), w)
        | r => r
      | m => pyASTPreprocess m o a b c d e) ∧
    ¬ModuleAs (fun m o a b c d e => match pyASTPreprocess m o a b c d e with
      | (.ok (.node .Module [body, _] l), w) => (.ok (.node .Module [body, .seq []] l), w)
      | r => r) ∧
    ¬ModuleAs (fun m o a b c d e => match m with
      | .node .FunctionType [args, r] l =>
        match pyASTPreprocess (.node .Expression [r] l) o a b c d e with
        | (.ok (.node _ [r'] l), w) => (.ok (.node .FunctionType [args, r'] l), w)
        | r => r
      | m => pyASTPreprocess m o a b c d e) ∧
    ¬ModuleAs (fun m o a b c d e => match m with
      | .node .Expression fs l => (.ok (.node .Expression fs l), [])
      | m => pyASTPreprocess m o a b c d e) ∧
    ¬ModuleAs (fun m o a b c d e => match m with
      | .node .Module [body, i] l =>
        match pyASTPreprocess (.node .Interactive [body] l) o a b c d e with
        | (.ok (.node _ [body'] l), w) => (.ok (.node .Module [body', i] l), w)
        | r => r
      | m => pyASTPreprocess m o a b c d e) := by
  refine ⟨refuteMod (.node .Expression [dbg] none) (by decide) 0
      (is (.node .Expression [.node .Constant [.const .true_, .null] loc] none)) (by decide) (by decide),
    refuteMod (.node .Interactive [.seq [docS, passS]] none) (by decide) 2
      (is (.node .Interactive [.seq [docS, passS]] none)) (by decide) (by decide),
    refuteMod (.node .Module [.seq [], .seq [.node .TypeIgnore [.int 1, .str []] none]] none) (by decide) 0
      (is (.node .Module [.seq [], .seq [.node .TypeIgnore [.int 1, .str []] none]] none))
      (by decide) (by decide),
    refuteMod (.node .FunctionType [.seq [], dbg] none) (by decide) 0
      (is (.node .FunctionType [.seq [], dbg] none)) (by decide) (by decide),
    refuteMod (.node .Expression [dbg] none) (by decide) 0
      (is (.node .Expression [.node .Constant [.const .true_, .null] loc] none)) (by decide) (by decide),
    refuteMod (.node .Module [.seq [docS, passS], .seq []] none) (by decide) 2
      (is (.node .Module [.seq [passS], .seq []] none)) (by decide) (by decide)⟩

/-! ### Helpers -/

/-- `make_const`: every exception let through; every exception cleared; `Constant(None)` for a failed
computation; the location lost; the node never replaced. -/
theorem makeConst_wrong :
    ¬MakesConst (fun n v => match v with | .error e => .error e | .ok _ => makeConst n v) ∧
    ¬MakesConst (fun n v => match v with | .error _ => .ok n | .ok _ => makeConst n v) ∧
    ¬MakesConst (fun n v => match v with
      | .error (.overflowError _) => makeConst n (.ok .none) | v => makeConst n v) ∧
    ¬MakesConst (fun n v => match makeConst n v with
      | .ok (.node c fs _) => .ok (.node c fs none) | r => r) ∧
    ¬MakesConst (fun n v => match v with | .error _ => makeConst n v | .ok _ => .ok n) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.2.2 x (.overflowError "") (by decide); cases this
  · have := h.2.1 x (.named "KeyboardInterrupt" "") (by decide); cases this
  · have := h.2.2 x (.overflowError "") (by decide)
    simp [makeConst, x, nm] at this
  · have := h.1 .Name [] loc .true_
    simp [makeConst, loc] at this
  · have := h.1 .Name [] loc .true_
    simp at this

/-- `remove_docstring`: the identity; one `Pass` whatever follows; the last statement removed; an empty
body; the `Pass` as long as the docstring was. -/
theorem removeDocstring_wrong :
    ¬RemovesDocstring id ∧
    ¬RemovesDocstring (fun xs => removeDocstring (xs.take 1)) ∧
    ¬RemovesDocstring (fun xs => if xs.length = 1 then removeDocstring xs else xs.dropLast) ∧
    ¬RemovesDocstring List.tail ∧
    ¬RemovesDocstring (fun xs => match xs with
      | [.node _ _ l] => [.node .Pass [] l] | xs => removeDocstring xs) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.2 docS passS []; simp at this
  · have := h.2 (.node .Expr [] none) (.seq []) []; simp [removeDocstring] at this
  · have := h.2 docS passS []; simp [docS, passS] at this
  · have := h.1 .Expr [] ⟨1, 0, 1, 9⟩; simp at this
  · have := h.1 .Expr [] ⟨1, 0, 1, 9⟩; simp at this

/-- `%5s` as `simple_format_arg_parse` reads it after the `%`, and `%s`. -/
theorem parse_5s : simpleFormatArgParse [53, 115] = some (115, false, 5, -1, []) := by decide
theorem parse_s : simpleFormatArgParse [115] = some (115, false, -1, -1, []) := by decide

/-- `parse_format`: never folding; the `FormattedValue` without the item's location; an empty
`Constant` for an absent spec; the spec at the item's location; `%r` made `%s`; the item lost. -/
theorem parseFormat_wrong :
    ¬ParsesFormat (fun _ _ => none) ∧
    ¬ParsesFormat (fun s a => (parseFormat s a).map fun r => match r with
      | (.node c fs _, t) => (.node c fs (some ⟨-1, -1, -1, -1⟩), t) | r => r) ∧
    ¬ParsesFormat (fun s a => (parseFormat s a).map fun r => match r with
      | (.node c [v, k, .null] l, t) => (.node c [v, k, constAtM1 []] l, t) | r => r) ∧
    ¬ParsesFormat (fun s a => (parseFormat s a).map fun r => match r with
      | (.node c [v, k, .node .Constant fs _] l, t) => (.node c [v, k, .node .Constant fs l] l, t)
      | r => r) ∧
    ¬ParsesFormat (fun s a => (parseFormat s a).map fun r => match r with
      | (.node c [v, _, sp] l, t) => (.node c [v, .int 114, sp] l, t) | r => r) ∧
    ¬ParsesFormat (fun s a => (parseFormat s a).map fun r => match r with
      | (.node c [_, k, sp] l, t) => (.node c [.null, k, sp] l, t) | r => r) := by
  have hs : ∀ {pf}, ParsesFormat pf → pf [115] (.node .Name [] (some ⟨1, 0, 1, 9⟩)) =
      some (.node .FormattedValue [.node .Name [] (some ⟨1, 0, 1, 9⟩), .int 115, .null]
        (some ⟨1, 0, 1, 9⟩), []) := fun h =>
    ((h [115] .Name [] ⟨1, 0, 1, 9⟩).2 _ _ _ _ _ parse_s).2 (.inl rfl) |>.1 rfl rfl
  have h5 : ∀ {pf}, ParsesFormat pf → pf [53, 115] (.node .Name [] (some ⟨1, 0, 1, 9⟩)) =
      some (.node .FormattedValue [.node .Name [] (some ⟨1, 0, 1, 9⟩), .int 115,
        .node .Constant [.const (.str (specChars false 5 (-1))), .null] (some ⟨-1, -1, -1, -1⟩)]
        (some ⟨1, 0, 1, 9⟩), []) := fun h =>
    ((h [53, 115] .Name [] ⟨1, 0, 1, 9⟩).2 _ _ _ _ _ parse_5s).2 (.inl rfl) |>.2 (.inl (by decide))
  have r := hs parseFormatSpec_proven
  have r5 := h5 parseFormatSpec_proven
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := hs h; simp at this
  · have := hs h; simp [r] at this
  · have := hs h; simp [r, constAtM1] at this
  · have := h5 h; simp [r5] at this
  · have := hs h; simp [r] at this
  · have := hs h; simp [r] at this

/-- `1 + (3+4j)`: a complex whose real part is not zero. -/
def onePlus : Ast := .node .BinOp [num 1, .node .Add [] none,
  .node .Constant [.const (.complex 0x4008000000000000 0x4010000000000000), .null] loc] loc
/-- `-1 + "s"` stands for an operation that raises: `-1` is folded, the sum is not. -/
def raising : Ast := .node .BinOp [neg1, .node .Add [] none, strE [115]] loc
/-- `~1`. -/
def inv1 : Ast := .node .UnaryOp [.node .Invert [] none, num 1] loc

/-- One wrong function, by its result on one expression. -/
theorem refuteLit {F : PState → Ast → Py Ast} (st : PState) (e : Ast) (p : Py Ast → Bool)
    (h1 : p (F st e) = false) (h2 : p (foldConst st (astSize e) e) = true) : ¬FoldsLiterals F := by
  intro h
  obtain ⟨o1, e1, l1, _⟩ := h st e
  obtain ⟨o2, e2, _, u2⟩ := matchLiteralFold_proven.2 0 st e
  have := u2 _ l1
  subst this
  have e3 : foldConst st (astSize e) e = .ok o1 := e2
  rw [e1, ← e3, h2] at h1
  cases h1

/-- The result is a constant; is this tree. -/
def isC : Py Ast → Bool
  | .ok a => isConstant a
  | .error _ => false
def isT (t : Ast) : Py Ast → Bool
  | .ok a => a == t
  | .error _ => false

/-- The function on an expression, with fuel to spare. -/
def lit (st : PState) (e : Ast) : Py Ast := foldConst st (astSize e) e

/-- `fold_const_match_patterns`: the identity; `1 + (3+4j)` kept; a signed left operand not folded;
`~1` folded; folding in syntax-check mode; the unfolded left operand put back when the sum raises; that
exception let out; the wrong sign. -/
theorem lit_wrong :
    ¬FoldsLiterals (fun _ e => .ok e) ∧
    ¬FoldsLiterals (fun st e => match e with
      | .node .BinOp [_, _, .node .Constant (.const (.complex (_ + 1) _) :: _) _] _ => .ok e
      | e => lit st e) ∧
    ¬FoldsLiterals (fun st e => match e with
      | .node .BinOp (.node .UnaryOp _ _ :: _) _ => .ok e
      | e => lit st e) ∧
    ¬FoldsLiterals (fun st e => match e with
      | .node .UnaryOp [_, .node .Constant (.const v :: _) _] l => .ok (.node .Constant [.const v, .null] l)
      | e => lit st e) ∧
    ¬FoldsLiterals (fun st e => lit { st with syntaxCheckOnly := false } e) ∧
    ¬FoldsLiterals (fun st e => match lit st e with
      | .ok (.node .BinOp _ _) => .ok e
      | r => r) ∧
    ¬FoldsLiterals (fun st e => match lit st e with
      | .ok (.node .BinOp _ _) => .error (.typeError "")
      | r => r) := by
  refine ⟨refuteLit {} neg1 isC (by decide) (by decide),
    refuteLit {} onePlus isC (by decide) (by decide),
    refuteLit {} (.node .BinOp [neg1, .node .Add [] none, num 2] loc) isC (by decide) (by decide),
    refuteLit {} inv1 (isT inv1) (by decide) (by decide),
    refuteLit { syntaxCheckOnly := true } neg1 (isT neg1) (by decide) (by decide),
    refuteLit {} raising (isT (.node .BinOp [num (-1), .node .Add [] none, strE [115]] loc)) (by decide)
      (by decide),
    refuteLit {} raising (isT (.node .BinOp [num (-1), .node .Add [] none, strE [115]] loc)) (by decide)
      (by decide)⟩

end PyLean.PyGrammar.Check.FoldWrong
