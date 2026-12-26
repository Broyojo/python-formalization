import PyLean.PyGrammar.Check.Tree.Props

/-!
Wrong functions for each row of `Python/ast.c`, refuted: none of them satisfies the statement its
row has in `Tree/Props.lean`. Every row has one that always accepts, one that always raises the
same exception (for any exception), and at least one that is wrong in a single way: a check left
out, two steps exchanged, an argument ignored, another text.

A function is compared with the table on one argument, with nothing else in progress. `eval`
computes the table with a bound on the depth, which `decide` can run; `eval_sound` says a result it
gives is the real one.
-/

namespace PyLean.PyGrammar.Check.Tree.Wrong

open PyLean

/-- `flat` with a bound on the depth. -/
def flatN : Nat → List CFn → Item → List Check
  | 0, _, _ => [.need false .modelFuel]
  | n + 1, fns, i => (row i).flatMap fun
    | .need ok exc => [.need ok exc]
    | .stack => [.stack (i.fn :: fns)]
    | .sub j => flatN n (i.fn :: fns) j

theorem flatN_sound (used : Stack) (n : Nat) : ∀ (fns : List CFn) (i : Item),
    firstFail used (flatN n fns i) ≠ .error .modelFuel →
      firstFail used (flat fns i) = firstFail used (flatN n fns i) := by
  induction n with
  | zero => intro fns i h; exact (h rfl).elim
  | succ n ih =>
    intro fns i h
    rw [flat_eq]
    rw [flatN] at h ⊢
    generalize row i = ss at h ⊢
    induction ss with
    | nil => rfl
    | cons s ss ih' =>
      rw [List.flatMap_cons, firstFail_append] at h ⊢
      rw [List.flatMap_cons, firstFail_append]
      cases s with
      | need ok exc =>
        cases ok with
        | true => exact ih' h
        | false => rfl
      | stack =>
        simp only [expand, firstFail] at h ⊢
        split at h
        · exact ih' h
        · rfl
      | sub j =>
        simp only [expand] at h ⊢
        cases hc : firstFail used (flatN n (i.fn :: fns) j) with
        | error e =>
          rw [hc] at h
          rw [ih _ _ (by rw [hc]; exact h), hc]
          rfl
        | ok u =>
          rw [hc] at h
          rw [ih _ _ (by rw [hc]; simp), hc]
          exact ih' h

/-- The stack always has room. -/
def roomy : Stack := fun _ => none

/-- The stack has run out. -/
def full : Stack := fun _ => some 8000

/-- The table's result for an item. -/
def eval (used : Stack) (i : Item) : V := firstFail used (flatN 40 [] i)

theorem not_outcome {used : Stack} {i : Item} {r : V} (h1 : eval used i ≠ .error .modelFuel)
    (h2 : r ≠ eval used i) : ¬ Outcome used [] i r := fun h =>
  h2 (((firstFailure_iff _ _ _).1 h).trans (flatN_sound used 40 [] i h1))

/-- Decide that `r` is not the outcome of `i`. -/
macro "wrong" : tactic => `(tactic| exact not_outcome (by decide +kernel) (by decide +kernel))

/-- Neither "always accept" nor "always raise `e`", for any exception `e`, is right for the
items `mk a`. -/
def NotConstant {α : Type} (mk : α → Item) : Prop :=
  (¬ ∀ a, Outcome roomy [] (mk a) ok1) ∧
    ∀ e : PyExc, ¬ ∀ a, Outcome roomy [] (mk a) (.error e)

/-- An item the table accepts and one it refuses are enough. -/
theorem constant_functions {α : Type} (mk : α → Item) (good bad : α)
    (hg : eval roomy (mk good) = ok1)
    (hb : eval roomy (mk bad) ≠ ok1 ∧ eval roomy (mk bad) ≠ .error .modelFuel) :
    NotConstant mk := by
  refine ⟨fun h => not_outcome hb.2 (fun e => hb.1 e.symm) (h bad), fun e h => ?_⟩
  refine not_outcome (i := mk good) ?_ ?_ (h good)
  · rw [hg]; simp [ok1]
  · rw [hg]; simp [ok1]

/-! ## Small trees -/

def p1 : Loc := ⟨1, 0, 1, 1⟩
/-- The line range is wrong. -/
def pBad : Loc := ⟨5, 0, 1, 0⟩
def nm (s : String) (c : ECtx := .load) : Expr := .name p1 (ascii s) c
/-- Refused for its name. -/
def none' : Expr := nm "None"
def true' : Expr := nm "True"
def cst (b : CBase) (exact := true) : ObjRef := ⟨0, .obj ⟨"T", b, exact⟩ []⟩
def con (b : CBase) (exact := true) : Expr := .constant p1 (cst b exact) none
def pass : Option Stmt := some (.pass p1)
def noArgs : Arguments := .mk [] [] none [] [] none []
def cap (s : String) : Pattern := .matchAs p1 none (some (ascii s))
def star : Pattern := .matchStar p1 none
def names (s : String) : List Alias := [⟨p1, ascii s, none⟩]
def gen (target : Expr) : Comprehension := .mk target (nm "x") [] 0

/-! ## Names -/

theorem name_constant : NotConstant .name :=
  constant_functions _ (ascii "x") (ascii "None")
  (by decide +kernel) (by decide +kernel)

/-- One text for all three names. -/
theorem name_one_text : ¬ ∀ n, Outcome roomy [] (.name n)
    (if n ∈ [ascii "None", ascii "True", ascii "False"] then
      verr "identifier field can't represent 'None' constant" else ok1) := fun h => by
  exact absurd (h (ascii "True")) (by wrong)

/-- A `TypeError`. -/
theorem name_typeError : ¬ ∀ n, Outcome roomy [] (.name n)
    (if n = ascii "None" then terr "identifier field can't represent 'None' constant"
      else eval roomy (.name n)) := fun h => absurd (h (ascii "None")) (by wrong)

theorem capture_constant : NotConstant .capture :=
  constant_functions _ (ascii "x") (ascii "_")
  (by decide +kernel) (by decide +kernel)

/-- `_` let through. -/
theorem capture_underscore : ¬ ∀ n, Outcome roomy [] (.capture n) (eval roomy (.name n)) :=
  fun h => absurd (h (ascii "_")) (by wrong)

/-- The names of constants let through. -/
theorem capture_constants : ¬ ∀ n, Outcome roomy [] (.capture n)
    (if n = ascii "_" then verr "can't capture name '_' in patterns" else ok1) :=
  fun h => absurd (h (ascii "None")) (by wrong)

/-- `_validate_nonempty_seq`: always accept, always reject, and the two words exchanged. -/
theorem nonempty_wrong :
    (¬ ∀ (xs : List Nat) (w o : String), ok1 = validateNonemptySeq xs w o) ∧
    (∀ e : PyExc, ¬ ∀ (xs : List Nat) (w o : String), .error e = validateNonemptySeq xs w o) ∧
    (¬ ∀ (xs : List Nat) (w o : String), validateNonemptySeq xs o w = validateNonemptySeq xs w o) ∧
    (¬ ∀ (xs : List Nat) (w o : String), (if xs.length ≠ 0 then ok1 else terr ("empty " ++ w ++
      " on " ++ o)) = validateNonemptySeq xs w o) :=
  ⟨fun h => absurd (h [] "a" "b") (by decide +kernel),
   fun e h => by have := h [1] "a" "b"; simp [validateNonemptySeq, ok1] at this,
   fun h => absurd (h [] "a" "b") (by decide +kernel),
   fun h => absurd (h [] "a" "b") (by decide +kernel)⟩

theorem importNames_constant : NotConstant (fun a => .importNames a "names" "Import") :=
  constant_functions _
  (names "x") [] (by decide +kernel) (by decide +kernel)

/-- `asname` not checked, as before 3.15. -/
theorem importNames_asname : ¬ ∀ a w o, Outcome roomy [] (.importNames a w o)
    (eval roomy (.importNames (a.map fun x => { x with asname := none }) w o)) :=
  fun h => absurd (h [⟨p1, ascii "a", some (ascii "None")⟩] "names" "Import") (by wrong)

/-- All `name`s before any `asname`. -/
theorem importNames_order : ¬ ∀ a w o, Outcome roomy [] (.importNames a w o)
    (eval roomy (.importNames ((a.map fun x => { x with asname := none }) ++ a) w o)) :=
  fun h => absurd (h [⟨p1, ascii "a", some (ascii "None")⟩, ⟨p1, ascii "True", none⟩]
    "names" "Import") (by wrong)

/-! ## Expressions -/

theorem expr_constant : NotConstant (fun e => .expr e .load) :=
  constant_functions _ (nm "x") none'
  (by decide +kernel) (by decide +kernel)

/-- No stack check. -/
theorem expr_stack : ¬ ∀ used e c, Outcome used [] (.expr e c) (eval roomy (.expr e c)) :=
  fun h => absurd (h full (nm "x") .load) (by wrong)

/-- The stack check before the position. -/
theorem expr_stack_first : ¬ ∀ used e c, Outcome used [] (.expr e c)
    ((enterRecursive used [.expr]).and fun _ => eval used (.expr e c)) :=
  fun h => absurd (h full (.name pBad (ascii "x") .load) .load) (by wrong)

/-- The context before the name. -/
theorem expr_ctx_first : ¬ ∀ e c, Outcome roomy [] (.expr e c)
    (match e.ownCtx with
      | some own => if own ≠ c ∧ e.isName then
          verr ("expression must have " ++ ctxName c ++ " context but has " ++ ctxName own ++
            " instead") else eval roomy (.expr e c)
      | none => eval roomy (.expr e c)) :=
  fun h => absurd (h none' .store) (by wrong)

/-- `Compare`: the left operand before the comparators. -/
theorem expr_compare_order : ¬ ∀ e c, Outcome roomy [] (.expr e c)
    (match e with
      | .compare _ l _ _ => (eval roomy (.expr l .load)).and fun _ => eval roomy (.expr e c)
      | _ => eval roomy (.expr e c)) :=
  fun h => absurd (h (.compare p1 none' [.Lt] [some true']) .load) (by wrong)

/-- A constant of any type accepted. -/
theorem expr_any_constant : ¬ ∀ e c, Outcome roomy [] (.expr e c)
    (match e with
      | .constant .. => ok1
      | _ => eval roomy (.expr e c)) :=
  fun h => absurd (h (con .other) .load) (by wrong)

/-- `Starred` in a target: its value checked in `Load`. -/
theorem expr_starred_ctx : ¬ ∀ e c, Outcome roomy [] (.expr e c)
    (match e with
      | .starred _ v _ => eval roomy (.expr v .load)
      | _ => eval roomy (.expr e c)) :=
  fun h => absurd (h (.starred p1 (nm "x" .store) .store) .store) (by wrong)

theorem exprs_constant : NotConstant (fun es => .exprs es .load false) :=
  constant_functions _ [] [none]
  (by decide +kernel) (by decide +kernel)

/-- `null_ok` taken for 0, taken for 1, and `ctx` taken for `Load`. -/
theorem exprs_arguments :
    (¬ ∀ es c b, Outcome roomy [] (.exprs es c b) (eval roomy (.exprs es c false))) ∧
    (¬ ∀ es c b, Outcome roomy [] (.exprs es c b) (eval roomy (.exprs es c true))) ∧
    (¬ ∀ es c b, Outcome roomy [] (.exprs es c b) (eval roomy (.exprs es .load b))) :=
  ⟨fun h => absurd (h [none] .load true) (by wrong),
   fun h => absurd (h [none] .load false) (by wrong),
   fun h => absurd (h [some (nm "x" .store)] .store false) (by wrong)⟩

/-- The last failure, not the first. -/
theorem exprs_last : ¬ ∀ es c b, Outcome roomy [] (.exprs es c b)
    (eval roomy (.exprs es.reverse c b)) :=
  fun h => absurd (h [some none', none] .load false) (by wrong)

theorem comprehension_constant : NotConstant .comprehension :=
  constant_functions _ [gen (nm "x" .store)] []
  (by decide +kernel) (by decide +kernel)

/-- The target checked in `Load`. -/
theorem comprehension_target : ¬ ∀ gs, Outcome roomy [] (.comprehension gs)
    (match gs with
      | [.mk t _ _ _] => eval roomy (.expr t .load)
      | _ => eval roomy (.comprehension gs)) :=
  fun h => absurd (h [gen (nm "x")]) (by wrong)

/-- The iterable before the target. -/
theorem comprehension_order : ¬ ∀ gs, Outcome roomy [] (.comprehension gs)
    (match gs with
      | .mk _ i _ _ :: _ => (eval roomy (.expr i .load)).and fun _ => eval roomy (.comprehension gs)
      | [] => eval roomy (.comprehension gs)) :=
  fun h => absurd (h [.mk (nm "None" .store) true' [] 0]) (by wrong)

theorem keywords_constant : NotConstant .keywords :=
  constant_functions _ [] [.mk p1 none none']
  (by decide +kernel) (by decide +kernel)

/-- The name of a keyword checked. -/
theorem keywords_name : ¬ ∀ ks, Outcome roomy [] (.keywords ks)
    (match ks with
      | .mk _ (some n) _ :: _ => (eval roomy (.name n)).and fun _ => eval roomy (.keywords ks)
      | _ => eval roomy (.keywords ks)) :=
  fun h => absurd (h [.mk p1 (some (ascii "None")) (nm "x")]) (by wrong)

/-- The position of a keyword checked. -/
theorem keywords_position : ¬ ∀ ks, Outcome roomy [] (.keywords ks)
    (match ks with
      | .mk l _ _ :: _ => (validatePositions l).and fun _ => eval roomy (.keywords ks)
      | _ => eval roomy (.keywords ks)) :=
  fun h => absurd (h [.mk pBad none (nm "x")]) (by wrong)

theorem args_constant : NotConstant .args :=
  constant_functions _ [] [.mk pBad (ascii "x") none none]
  (by decide +kernel) (by decide +kernel)

/-- The annotation before the position, and the name checked. -/
theorem args_order :
    (¬ ∀ as, Outcome roomy [] (.args as)
      (match as with
        | .mk _ _ (some a) _ :: _ => (eval roomy (.expr a .load)).and fun _ =>
            eval roomy (.args as)
        | _ => eval roomy (.args as))) ∧
    (¬ ∀ as, Outcome roomy [] (.args as)
      (match as with
        | .mk _ n _ _ :: _ => (eval roomy (.name n)).and fun _ => eval roomy (.args as)
        | _ => eval roomy (.args as))) :=
  ⟨fun h => absurd (h [.mk pBad (ascii "x") (some none') none]) (by wrong),
   fun h => absurd (h [.mk p1 (ascii "None") none none]) (by wrong)⟩

theorem arguments_constant : NotConstant .arguments :=
  constant_functions _ noArgs
  (.mk [] [] none [] [] none [some (nm "x")]) (by decide +kernel) (by decide +kernel)

/-- The number of defaults before the arguments, and the position of `*args` checked. -/
theorem arguments_order :
    (¬ ∀ a, Outcome roomy [] (.arguments a)
      (match a with
        | .mk po as _ _ _ _ d => if d.length > po.length + as.length then
            verr "more positional defaults than args on arguments"
            else eval roomy (.arguments a))) ∧
    (¬ ∀ a, Outcome roomy [] (.arguments a)
      (match a with
        | .mk _ _ (some (.mk l _ _ _)) _ _ _ _ => (validatePositions l).and fun _ =>
            eval roomy (.arguments a)
        | _ => eval roomy (.arguments a))) :=
  ⟨fun h => absurd (h (.mk [] [] none [.mk pBad (ascii "x") none none] [] none [some (nm "x")]))
      (by wrong),
   fun h => absurd (h (.mk [] [] (some (.mk pBad (ascii "x") none none)) [] [] none []))
      (by wrong)⟩

/-- A `None` among `kw_defaults` refused. -/
theorem arguments_kw_none : ¬ ∀ a, Outcome roomy [] (.arguments a)
    (match a with
      | .mk _ _ _ _ kd _ _ => (eval roomy (.arguments a)).and fun _ =>
          eval roomy (.exprs kd .load false)) :=
  fun h => absurd (h (.mk [] [] none [.mk p1 (ascii "x") none none] [none] none [])) (by wrong)

/-! ## Patterns -/

/-- `ensure_literal_number`: constant functions, a `bool` or a subclass taken for a number, `float`
left out, and the flags ignored. -/
theorem literalNumber_wrong :
    (∀ b, ¬ ∀ e r i, b = ensureLiteralNumber e r i) ∧
    (¬ ∀ e r i, (match e with
      | .constant _ v _ => v.obj.type.base == .bool || ensureLiteralNumber e r i
      | _ => false) = ensureLiteralNumber e r i) ∧
    (¬ ∀ e r i, (match e with
      | .constant _ v _ => v.obj.type.base == .int || ensureLiteralNumber e r i
      | _ => false) = ensureLiteralNumber e r i) ∧
    (¬ ∀ e r i, (match e with
      | .constant _ v _ => isExact v.obj .int && ensureLiteralNumber e r i
      | _ => false) = ensureLiteralNumber e r i) ∧
    (¬ ∀ e r i, ensureLiteralNumber e true true = ensureLiteralNumber e r i) :=
  ⟨fun b h => by
      have h1 := h (con .int) true true
      have h2 := h (con .str) true true
      exact absurd (h1.symm.trans h2) (by decide +kernel),
   fun h => absurd (h (con .bool) true true) (by decide +kernel),
   fun h => absurd (h (con .int false) true true) (by decide +kernel),
   fun h => absurd (h (con .float) true true) (by decide +kernel),
   fun h => absurd (h (con .complex) true false) (by decide +kernel)⟩

/-- `ensure_literal_signed`: constant functions, unary plus refused (as before 3.15), any unary
operator, and the flags ignored. -/
theorem literalSigned_wrong :
    (∀ b, ¬ ∀ e r i, b = ensureLiteralSigned e r i) ∧
    (¬ ∀ e r i, (match e with
      | .unaryOp _ .UAdd _ => false
      | _ => ensureLiteralSigned e r i) = ensureLiteralSigned e r i) ∧
    (¬ ∀ e r i, (match e with
      | .unaryOp _ _ o => ensureLiteralNumber o r i
      | _ => false) = ensureLiteralSigned e r i) ∧
    (¬ ∀ e r i, ensureLiteralSigned e true true = ensureLiteralSigned e r i) :=
  ⟨fun b h => by
      have h1 := h (.unaryOp p1 .USub (con .int)) true true
      have h2 := h (con .str) true true
      exact absurd (h1.symm.trans h2) (by decide +kernel),
   fun h => absurd (h (.unaryOp p1 .UAdd (con .int)) true true) (by decide +kernel),
   fun h => absurd (h (.unaryOp p1 .Not (con .int)) true true) (by decide +kernel),
   fun h => absurd (h (.unaryOp p1 .USub (con .complex)) true false) (by decide +kernel)⟩

/-- `ensure_literal_complex`: constant functions, `Sub` refused, a signed real on the left refused, a
complex left operand accepted. -/
theorem literalComplex_wrong :
    (∀ b, ¬ ∀ e, b = ensureLiteralComplex e) ∧
    (¬ ∀ e, (match e with
      | .binOp _ _ .Sub _ => false
      | _ => ensureLiteralComplex e) = ensureLiteralComplex e) ∧
    (¬ ∀ e, (match e with
      | .binOp _ (.unaryOp ..) _ _ => false
      | _ => ensureLiteralComplex e) = ensureLiteralComplex e) ∧
    (¬ ∀ e, (match e with
      | .binOp _ a _ b => ensureLiteralNumber a true true && ensureLiteralNumber b false true
      | _ => false) = ensureLiteralComplex e) :=
  ⟨fun b h => by
      have h1 := h (.binOp p1 (con .int) .Add (con .complex))
      have h2 := h (con .str)
      exact absurd (h1.symm.trans h2) (by decide +kernel),
   fun h => absurd (h (.binOp p1 (con .int) .Sub (con .complex))) (by decide +kernel),
   fun h => absurd (h (.binOp p1 (.unaryOp p1 .USub (con .int)) .Add (con .complex)))
     (by decide +kernel),
   fun h => absurd (h (.binOp p1 (con .complex) .Add (con .complex))) (by decide +kernel)⟩

theorem matchValue_constant : NotConstant .matchValue :=
  constant_functions _ (con .int) (con .none)
  (by decide +kernel) (by decide +kernel)

/-- The type of the constant not checked first, one text for all refusals, f-strings refused. -/
theorem matchValue_wrong :
    (¬ ∀ e, Outcome roomy [] (.matchValue e)
      (match e with
        | .constant _ v _ => if literalConst v.obj then ok1 else
            verr "unexpected constant inside of a literal pattern"
        | _ => eval roomy (.matchValue e))) ∧
    (¬ ∀ e, Outcome roomy [] (.matchValue e)
      (if eval roomy (.matchValue e) = ok1 then ok1
        else verr "patterns may only match literals and attribute lookups")) ∧
    (¬ ∀ e, Outcome roomy [] (.matchValue e)
      (match e with
        | .joinedStr .. => verr "patterns may only match literals and attribute lookups"
        | _ => eval roomy (.matchValue e))) :=
  ⟨fun h => absurd (h (con .int false)) (by wrong), fun h => absurd (h (con .none)) (by wrong),
   fun h => absurd (h (.joinedStr p1 [])) (by wrong)⟩

theorem pattern_constant : NotConstant (fun p => .pattern p false) :=
  constant_functions _ (cap "x") star
  (by decide +kernel) (by decide +kernel)

/-- No stack check, `star_ok` ignored. -/
theorem pattern_flags :
    (¬ ∀ used p b, Outcome used [] (.pattern p b) (eval roomy (.pattern p b))) ∧
    (¬ ∀ p b, Outcome roomy [] (.pattern p b) (eval roomy (.pattern p true))) ∧
    (¬ ∀ p b, Outcome roomy [] (.pattern p b) (eval roomy (.pattern p false))) :=
  ⟨fun h => absurd (h full (cap "x") false) (by wrong), fun h => absurd (h star false) (by wrong),
   fun h => absurd (h star true) (by wrong)⟩

/-- `MatchMapping`: the keys before `rest`, a `None` key refused; `MatchAs`: the missing name found
after the pattern; `MatchClass`: the root not checked. -/
theorem pattern_wrong :
    (¬ ∀ p b, Outcome roomy [] (.pattern p b)
      (match p with
        | .matchMapping _ [k] [_] _ => (eval roomy (.matchValue k)).and fun _ =>
            eval roomy (.pattern p b)
        | _ => eval roomy (.pattern p b))) ∧
    (¬ ∀ p b, Outcome roomy [] (.pattern p b)
      (match p with
        | .matchAs _ (some q) none => (eval roomy (.pattern q false)).and fun _ =>
            eval roomy (.pattern p b)
        | _ => eval roomy (.pattern p b))) ∧
    (¬ ∀ p b, Outcome roomy [] (.pattern p b)
      (match p with
        | .matchClass _ c [] [] [] => eval roomy (.expr c .load)
        | _ => eval roomy (.pattern p b))) :=
  ⟨fun h => absurd (h (.matchMapping p1 [con .none] [cap "x"] none) false) (by wrong),
   fun h => absurd (h (.matchAs p1 (some star) none) false) (by wrong),
   fun h => absurd (h (.matchClass p1 (con .int) [] [] []) false) (by wrong)⟩

theorem patterns_constant : NotConstant (fun ps => .patterns ps false) :=
  constant_functions _ [] [star]
  (by decide +kernel) (by decide +kernel)

/-- `star_ok` ignored either way, and the last failure for the first. -/
theorem patterns_wrong :
    (¬ ∀ ps b, Outcome roomy [] (.patterns ps b) (eval roomy (.patterns ps false))) ∧
    (¬ ∀ ps b, Outcome roomy [] (.patterns ps b) (eval roomy (.patterns ps true))) ∧
    (¬ ∀ ps b, Outcome roomy [] (.patterns ps b) (eval roomy (.patterns ps.reverse b))) :=
  ⟨fun h => absurd (h [star] true) (by wrong), fun h => absurd (h [star] false) (by wrong),
   fun h => absurd (h [star, cap "_"] false) (by wrong)⟩

/-! ## Statements -/

theorem assignlist_constant : NotConstant (fun ts => .assignlist ts .store) :=
  constant_functions _
  [some (nm "x" .store)] [] (by decide +kernel) (by decide +kernel)

/-- `Delete` and `Assign` exchanged in the text, the targets in `Load`, an empty list accepted. -/
theorem assignlist_wrong :
    (¬ ∀ ts c, Outcome roomy [] (.assignlist ts c)
      (if ts.isEmpty then verr ("empty targets on " ++ if c = .del then "Assign" else "Delete")
        else eval roomy (.assignlist ts c))) ∧
    (¬ ∀ ts c, Outcome roomy [] (.assignlist ts c) (eval roomy (.assignlist ts .load))) ∧
    (¬ ∀ ts c, Outcome roomy [] (.assignlist ts c) (eval roomy (.exprs ts c false))) :=
  ⟨fun h => absurd (h [] .del) (by wrong), fun h => absurd (h [some (nm "x")] .store) (by wrong),
   fun h => absurd (h [] .store) (by wrong)⟩

theorem body_constant : NotConstant (fun b => .body b "If") :=
  constant_functions _ [pass] []
  (by decide +kernel) (by decide +kernel)

/-- An empty body accepted, the owner ignored, only the first statement checked. -/
theorem body_wrong :
    (¬ ∀ b o, Outcome roomy [] (.body b o) (eval roomy (.stmts b))) ∧
    (¬ ∀ b o, Outcome roomy [] (.body b o) (eval roomy (.body b "If"))) ∧
    (¬ ∀ b o, Outcome roomy [] (.body b o) (eval roomy (.body (b.take 1) o))) :=
  ⟨fun h => absurd (h [] "If") (by wrong), fun h => absurd (h [] "For") (by wrong),
   fun h => absurd (h [pass, none] "If") (by wrong)⟩

theorem stmts_constant : NotConstant .stmts :=
  constant_functions _ [] [none]
  (by decide +kernel) (by decide +kernel)

/-- A `None` skipped, the text of expressions, the last failure for the first. -/
theorem stmts_wrong :
    (¬ ∀ ss, Outcome roomy [] (.stmts ss) (eval roomy (.stmts (ss.filter (·.isSome))))) ∧
    (¬ ∀ ss, Outcome roomy [] (.stmts ss)
      (if ss.any (·.isNone) then verr "None disallowed in expression list"
        else eval roomy (.stmts ss))) ∧
    (¬ ∀ ss, Outcome roomy [] (.stmts ss) (eval roomy (.stmts ss.reverse))) :=
  ⟨fun h => absurd (h [none]) (by wrong), fun h => absurd (h [none]) (by wrong),
   fun h => absurd (h [none, some (.expr p1 none')]) (by wrong)⟩

theorem stmt_constant : NotConstant .stmt :=
  constant_functions _ (.pass p1) (.pass pBad)
  (by decide +kernel) (by decide +kernel)

/-- No stack check. -/
theorem stmt_stack : ¬ ∀ used s, Outcome used [] (.stmt s) (eval roomy (.stmt s)) :=
  fun h => absurd (h full (.pass p1)) (by wrong)

/-- `FunctionDef`: the name before the body; `Try`: `orelse` before `finalbody`; `AnnAssign`: the
annotation before the value; `TryStar` treated as `Try`. -/
theorem stmt_wrong :
    (¬ ∀ s, Outcome roomy [] (.stmt s)
      (match s with
        | .functionDef _ n .. => (eval roomy (.name n)).and fun _ => eval roomy (.stmt s)
        | _ => eval roomy (.stmt s))) ∧
    (¬ ∀ s, Outcome roomy [] (.stmt s)
      (match s with
        | .try_ l b hs o f => eval roomy (.stmt (.try_ l b hs f o))
        | _ => eval roomy (.stmt s))) ∧
    (¬ ∀ s, Outcome roomy [] (.stmt s)
      (match s with
        | .annAssign _ _ a _ _ => (eval roomy (.expr a .load)).and fun _ => eval roomy (.stmt s)
        | _ => eval roomy (.stmt s))) ∧
    (¬ ∀ s, Outcome roomy [] (.stmt s)
      (match s with
        | .tryStar l b hs o f => eval roomy (.stmt (.try_ l b hs o f))
        | _ => eval roomy (.stmt s))) :=
  ⟨fun h => absurd (h (.functionDef p1 (ascii "None") noArgs [] [] none none [])) (by wrong),
   fun h => absurd (h (.try_ p1 [pass] [.mk p1 none none [pass]] [some (.expr p1 none')]
     [some (.expr p1 true')])) (by wrong),
   fun h => absurd (h (.annAssign p1 (nm "x" .store) none' (some true') 1)) (by wrong),
   fun h => absurd (h (.tryStar p1 [pass] [.mk pBad (some (nm "E")) none [pass]] [] []))
     (by wrong)⟩

theorem typeParam_constant : NotConstant .typeParam :=
  constant_functions _ (.paramSpec p1 (ascii "P") none)
  (.paramSpec pBad (ascii "P") none) (by decide +kernel) (by decide +kernel)

/-- The name not checked, the default before the bound, a stack check added. -/
theorem typeParam_wrong :
    (¬ ∀ tp, Outcome roomy [] (.typeParam tp)
      (match tp with
        | .paramSpec l _ d => eval roomy (.typeParam (.paramSpec l (ascii "P") d))
        | _ => eval roomy (.typeParam tp))) ∧
    (¬ ∀ tp, Outcome roomy [] (.typeParam tp)
      (match tp with
        | .typeVar l n b d => eval roomy (.typeParam (.typeVar l n d b))
        | _ => eval roomy (.typeParam tp))) ∧
    (¬ ∀ used tp, Outcome used [] (.typeParam tp)
      ((eval used (.typeParam tp)).and fun _ => enterRecursive used [.typeParam])) :=
  ⟨fun h => absurd (h (.paramSpec p1 (ascii "None") none)) (by wrong),
   fun h => absurd (h (.typeVar p1 (ascii "T") (some none') (some true'))) (by wrong),
   fun h => absurd (h full (.paramSpec p1 (ascii "P") none)) (by wrong)⟩

theorem typeParams_constant : NotConstant .typeParams :=
  constant_functions _ []
  [some (.paramSpec pBad (ascii "P") none)] (by decide +kernel) (by decide +kernel)

/-- A `None` refused, a `None` ending the loop, the last failure for the first. -/
theorem typeParams_wrong :
    (¬ ∀ tps, Outcome roomy [] (.typeParams tps)
      (if tps.any (·.isNone) then verr "None disallowed in type parameter list"
        else eval roomy (.typeParams tps))) ∧
    (¬ ∀ tps, Outcome roomy [] (.typeParams tps)
      (eval roomy (.typeParams (tps.takeWhile (·.isSome))))) ∧
    (¬ ∀ tps, Outcome roomy [] (.typeParams tps) (eval roomy (.typeParams tps.reverse))) :=
  ⟨fun h => absurd (h [none]) (by wrong),
   fun h => absurd (h [none, some (.paramSpec pBad (ascii "P") none)]) (by wrong),
   fun h => absurd (h [some (.paramSpec pBad (ascii "P") none),
     some (.paramSpec p1 (ascii "None") none)]) (by wrong)⟩

/-! ## Modules and docstrings -/

theorem validate_constant : NotConstant .validate :=
  constant_functions _ (.module []) (.module [none])
  (by decide +kernel) (by decide +kernel)

/-- `Expression` in `Store`, `returns` before `argtypes`, a `None` among `argtypes` accepted, an empty
module refused. -/
theorem validate_wrong :
    (¬ ∀ m, Outcome roomy [] (.validate m)
      (match m with
        | .expression e => eval roomy (.expr e .store)
        | _ => eval roomy (.validate m))) ∧
    (¬ ∀ m, Outcome roomy [] (.validate m)
      (match m with
        | .functionType _ r => (eval roomy (.expr r .load)).and fun _ => eval roomy (.validate m)
        | _ => eval roomy (.validate m))) ∧
    (¬ ∀ m, Outcome roomy [] (.validate m)
      (match m with
        | .functionType as r => (eval roomy (.exprs as .load true)).and fun _ =>
            eval roomy (.expr r .load)
        | _ => eval roomy (.validate m))) ∧
    (¬ ∀ m, Outcome roomy [] (.validate m)
      (match m with
        | .module b => eval roomy (.body b "Module")
        | _ => eval roomy (.validate m))) :=
  ⟨fun h => absurd (h (.expression (nm "x"))) (by wrong),
   fun h => absurd (h (.functionType [some none'] true')) (by wrong),
   fun h => absurd (h (.functionType [none] (nm "x"))) (by wrong),
   fun h => absurd (h (.module [])) (by wrong)⟩

/-- What the first conjunct of `DocStringSpec` asks of a function. -/
def IsDocString (f : List Stmt → Option ObjRef) : Prop :=
  ∀ body r, f body = some r ↔
    StartsWithConstant body r ∧ r.obj.type.base = .str ∧ r.obj.type.exact = true

/-- `_PyAST_GetDocString`: always `NULL`, always an object, an instance of a subclass of `str` or a
`bytes` object accepted, the last statement read for the first. -/
theorem docString_wrong :
    (¬ IsDocString fun _ => none) ∧ (∀ r, ¬ IsDocString fun _ => some r) ∧
    (¬ IsDocString pyGetDocstring) ∧
    (¬ IsDocString fun
      | .expr _ (.constant _ v _) :: _ =>
        if isExact v.obj .str || isExact v.obj .bytes then some v else none
      | _ => none) ∧
    (¬ IsDocString fun body => getDocString body.reverse) := by
  refine ⟨fun h => ?_, fun r h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h [.expr p1 (con .str)] (cst .str)).2 ⟨⟨_, _, _, _, rfl⟩, rfl, rfl⟩
    cases this
  · obtain ⟨⟨_, _, _, _, e⟩, _⟩ := (h [] r).1 rfl
    cases e
  · have := (h [.expr p1 (con .str false)] (cst .str false)).1 rfl
    exact absurd this.2.2 (by decide)
  · have := (h [.expr p1 (con .bytes)] (cst .bytes)).1 rfl
    exact absurd this.2.1 (by decide)
  · obtain ⟨⟨_, _, _, _, e⟩, _⟩ := (h [.pass p1, .expr p1 (con .str)] (cst .str)).1 rfl
    cases e

end PyLean.PyGrammar.Check.Tree.Wrong
