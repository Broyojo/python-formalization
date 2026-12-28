import PyLean.PyGrammar.Peg.Rules.WholeRules1
import PyLean.PyGrammar.Peg.Rules.WholeRules2
import PyLean.PyGrammar.Peg.Rules.WholeRules3
import PyLean.PyGrammar.Peg.Rules.WholeRules4

/-!
Wrong rule functions, written by hand, one group for each shape of statement in `Whole.lean`, each
proven not to satisfy the statement of its rule: a required part that is optional, an alternative
too many, a mark that is not put back, a stored value that is not looked up, a left-recursive rule
that never grows, a loop that stops after one round, another separator.
-/

namespace PyLean.PyGrammar.Peg.WholeWrong

open Lexer PyLean.PyGrammar.Peg

/-- A token of type `k`, one column wide, at column `i` of line 1. -/
def tk (k i : Nat) : Token :=
  { (default : Token) with type := k, lineno := 1, colOffset := i, endLineno := 1, endColOffset := i + 1 }

/-- A parser at token 0 of tokens of these types, all read already. -/
def st (ks : List Nat) : PS :=
  { (default : PS) with tokens := (ks.zipIdx.map fun x => tk x.1 x.2).toArray, memo := (ks.map fun _ => []).toArray }

theorem st_entered (k : Nat) (ks : List Nat) : Entered (st (k :: ks)) (st (k :: ks)).enter :=
  ⟨rfl, (by decide : (0 : Nat) ≠ MAXSTACK), Nat.zero_le _, rfl⟩

/-- What the statements fix of a result: whether there is a value, and the mark. -/
def shape (r : Ast × PS) : Bool × Nat := (nonNull r.1, r.2.mark)
def nItems (r : Ast × PS) : Nat := (seqOf r.1).length

/-! ### `PlainOf`: `annotation: ':' expression` (51) -/

/-- `annotation: ':' [expression]`: `x:` is accepted. -/
def anOpt : CallT := fun f _ p => finish (specAlts (f - 2) [
  ⟨[.call (.tok 11), .opt (.rule 109)], false, oVar0⟩] p.mark (0, 0) p.enter)
/-- The mark stays after the `:` when the expression is missing. -/
def anMark : CallT := fun f id p =>
  let r := callRule f id p
  if nonNull r.1 then r else (r.1, { r.2 with mark := p.mark + 1 })
/-- Never an annotation. -/
def anNever : CallT := fun _ _ p => (.null, p)
/-- The `:` is not required. -/
def anNoColon : CallT := fun f _ p => finish (specAlts (f - 2) [
  ⟨[.opt (.tok 11), .call (.rule 109)], false, oVar 1⟩] p.mark (0, 0) p.enter)

theorem anOpt_wrong : ¬ PlainOf anOpt 51 SAnnotation := fun h =>
  absurd (congrArg shape (h 400 (st [11, 4]) rfl (by decide)).1) (by decide +kernel)
theorem anMark_wrong : ¬ PlainOf anMark 51 SAnnotation := fun h =>
  absurd (congrArg shape (h 400 (st [11, 4]) rfl (by decide)).1) (by decide +kernel)
/-- `: x` with `x` a name. -/
theorem anNever_wrong : ¬ PlainOf anNever 51 SAnnotation := fun h =>
  absurd (congrArg shape (h 400 (st [11, 1, 4]) rfl (by decide)).1) (by decide +kernel)
theorem anNoColon_wrong : ¬ PlainOf anNoColon 51 SAnnotation := fun h =>
  absurd (congrArg shape (h 400 (st [1, 4]) rfl (by decide)).1) (by decide +kernel)

/-! ### `ExtraOf`: `global_stmt: 'global' ','.NAME+` (19) -/

/-- `global` alone is a statement. -/
def glOpt : CallT := fun f _ p => finish (specAlts (f - 2) [
  ⟨[.call (.tok 530), .opt (.rule 291)], false, oPureX (fun _ l => mkAt .Pass [] l)⟩] p.mark (0, 0) p.enter)
/-- `nonlocal` taken for `global`. -/
def glNonlocal : CallT := fun f _ p => callRule f 20 p
/-- One name only. -/
def glOne : CallT := fun f _ p => finish (specAlts (f - 2) [
  ⟨[.call (.tok 530), .call .name], false, oPureX (fun _ l => mkAt .Pass [] l)⟩] p.mark (0, 0) p.enter)

theorem glOpt_wrong : ¬ ExtraOf glOpt 19 SGlobalStmt := fun h =>
  absurd (congrArg shape (h 60 _ _ (st_entered 530 [4])).1) (by decide +kernel)
theorem glNonlocal_wrong : ¬ ExtraOf glNonlocal 19 SGlobalStmt := fun h =>
  absurd (congrArg shape (h 60 _ _ (st_entered 531 [1, 4])).1) (by decide +kernel)
theorem glOne_wrong : ¬ ExtraOf glOne 19 SGlobalStmt := fun h =>
  absurd (congrArg shape (h 60 _ _ (st_entered 530 [1, 12, 1, 4])).1) (by decide +kernel)

/-! ### `MemoOf`: `import_stmt: invalid_import | import_name | import_from` (24) -/

/-- `pass` is accepted where both imports fail. -/
def imMore : CallT := fun f id p =>
  let r := callRule f id p
  if nonNull r.1 then r else callRule f 16 p
/-- `from` imports are left out. -/
def imName : CallT := fun f id p => memoDone p.mark id (specAlts (f - 2) [
  ⟨[.call (.rule 25)], false, oVar0⟩] p.mark (0, 0) p.enter)
/-- The stored value is not looked up. -/
def imNoMemo : CallT := fun f id p => memoDone p.mark id (specAlts (f - 2) SImportStmt p.mark (0, 0) p.enter)

theorem imMore_wrong : ¬ MemoOf false imMore 24 SImportStmt := fun h =>
  absurd (congrArg shape ((h 100 _ _ (st_entered 527 [4])).2 rfl).1) (by decide +kernel)
/-- `from . import *`. -/
theorem imName_wrong : ¬ MemoOf false imName 24 SImportStmt := fun h =>
  absurd (congrArg shape ((h 100 _ _ (st_entered 650 [23, 651, 16, 4])).2 rfl).1) (by decide +kernel)
theorem imNoMemo_wrong : ¬ MemoOf false imNoMemo 24 SImportStmt := fun h => by
  let p : PS := { st [527, 4] with memo := #[[(1024, .int 7, 1)], []] }
  have e : Entered p p.enter := ⟨rfl, by decide, Nat.zero_le _, rfl⟩
  exact absurd (congrArg shape ((h 100 p p.enter e).1 (.int 7) 1 rfl)) (by decide +kernel)

/-! ### `LeftOf`: `term` (140) -/

/-- `a *` is a term. -/
def teOpt : CallT := fun f _ p => finish (specAlts (f - 1) (
  ⟨[.call (.rule 140), .call (.tok 16), .opt (.rule 141)], false, oVar0⟩ :: STerm.drop 1)
  p.mark (0, 0) p.enter)
/-- The loop ends with the first seed: `a * b` is read as `a`. -/
def teOnce : GrowT := fun f id mark _ _ p => rawRule f id { p with mark := mark }
/-- The last round is kept although it does not end further on. -/
def teShorter : GrowT := fun f id mark resmark res p =>
  let b := rawRule (f - 1) id { (updateMemo mark (1000 + id) res p).2 with mark := mark }
  if nonNull b.1 && b.2.mark ≤ resmark then (b.1, b.2.leave) else growRule f id mark resmark res p
/-- The recursive call is parsed again instead of being looked up. -/
def teNoSeed : CallT := fun f id p => growRule (f - 1) id p.mark p.mark .null p.enter

/-- A term `NAME` stored at the start, then `*` and no factor. -/
def teSt (ks : List Nat) : PS :=
  { st (1 :: ks) with memo := #[[(1140, .tok (tk 1 0), 1)]] ++ (st ks).memo }
theorem teSt_entered (ks : List Nat) : Entered (teSt ks) (teSt ks).enter :=
  ⟨rfl, (by decide : (0 : Nat) ≠ MAXSTACK), Nat.zero_le _, rfl⟩

theorem teOpt_wrong : ¬ LeftOf callRule teOpt growRule 140 STerm := fun h =>
  absurd (congrArg shape (h.1 100 _ _ (teSt_entered [16, 4])).1) (by decide +kernel)
theorem teOnce_wrong : ¬ LeftOf callRule rawRule teOnce 140 STerm := fun h =>
  absurd (congrArg shape (h.2.2 100 0 1 (.tok (tk 1 0)) { st [1, 16, 1, 4] with mark := 1, level := 1 }))
    (by decide +kernel)
theorem teShorter_wrong : ¬ LeftOf callRule rawRule teShorter 140 STerm := fun h =>
  absurd (congrArg shape (h.2.2 100 0 2 (.int 7) { st [1, 4, 4] with mark := 2, level := 1 }))
    (by decide +kernel)
theorem teNoSeed_wrong : ¬ LeftOf teNoSeed rawRule growRule 140 STerm := fun h => by
  let p : PS := { st [1, 4] with memo := #[[(1140, .int 7, 0)], []] }
  have e : Entered p p.enter := ⟨rfl, by decide, Nat.zero_le _, rfl⟩
  exact absurd (congrArg shape ((h.2.1 100 p p.enter e).1 (.int 7) 0 rfl)) (by decide +kernel)

/-! ### `LoopOf`: `NEWLINE*` (278) and `('.' | '...')+` (295) -/

/-- The loop stops after one round. -/
def loOnce : CallT := fun f id p =>
  match runCall (f - 2) (.tok 4) p.enter with
  | (.null, _) => callRule f id p
  | (x, s) => (.seq [x], s.leave)
/-- Any token is passed over. -/
def loAny : CallT := fun _ _ p => (.seq [], { p with mark := p.fill - 1 })
/-- No round is no value. -/
def loNull : CallT := fun f id p =>
  let r := callRule f id p
  if nItems r = 0 then (.null, r.2) else r
/-- `+` that is satisfied with no round. -/
def loZero : CallT := fun f id p =>
  let r := callRule f id p
  if nonNull r.1 then r else (.seq [], r.2)

theorem tok_stop (f k : Nat) (p : PS) (h : expectToken k p = (.null, p)) (vf : Array Ast → Ast) :
    Rounds [.call (.tok k)] vf (f + 3) p [] p :=
  .stop (f := f + 2) (.call (by simpa [runCall] using h)) (by simp)

theorem tok_round (f k : Nat) (p q : PS) (t : Token) (h : expectToken k p = (.tok t, q)) :
    runItems (f + 3) [.call (.tok k)] #[] false p = ((some #[.tok t], false), q) := by
  simp [runItems, runCall, h, nonNull]

theorem tmp160_none : callRule 17 437 (st [1, 0]).enter = (.null, (st [1, 0]).enter) := by
  have h := (hTmp160_proven 15 (st [1, 0]).enter rfl (by decide)).2 (st [1, 0]).enter.enter
    (.next (by simp) rfl (by simp) (.call (f := 13) (by rw [show 13 = 12 + 1 from rfl, call_tok]; rfl))
      (.next (by simp) rfl (by simp) (.call (f := 12) (by rw [show 12 = 11 + 1 from rfl, call_tok]; rfl)) .nil))
  exact h.1

theorem dots_none : runCall 18 (.rule 437) (st [1, 0]).enter = (.null, (st [1, 0]).enter) := by
  rw [show 18 = 17 + 1 from rfl, call_rule]
  have h := tmp160_none
  exact h

/-- Two `NEWLINE`, then `ENDMARKER`. -/
theorem two_rounds : Rounds [.call (.tok 4)] (fun env => v env 0) 12 (st [4, 4, 0]).enter
    [.tok (tk 4 0), .tok (tk 4 1)] { (st [4, 4, 0]).enter with mark := 2 } :=
  .more (env := #[.tok (tk 4 0)]) (q := { (st [4, 4, 0]).enter with mark := 1 }) (tok_round 8 4 _ _ _ rfl) (by simp) rfl
    (.more (env := #[.tok (tk 4 1)]) (q := { (st [4, 4, 0]).enter with mark := 2 }) (tok_round 7 4 _ _ _ rfl) (by simp) rfl
      (tok_stop 7 4 _ rfl _))

theorem loOnce_wrong : ¬ LoopOf false loOnce 278 [.call (.tok 4)] (fun env => v env 0) := fun h =>
  absurd (congrArg shape (h 12 (st [4, 4, 0]) rfl (by decide) _ _ two_rounds)) (by decide +kernel)
/-- `NAME ENDMARKER`: the note's rule that skips other tokens before `ENDMARKER`. -/
theorem loAny_wrong : ¬ LoopOf false loAny 278 [.call (.tok 4)] (fun env => v env 0) := fun h =>
  absurd (congrArg shape (h 3 (st [1, 0]) rfl (by decide) _ _ (tok_stop 0 4 _ rfl _))) (by decide +kernel)
theorem loNull_wrong : ¬ LoopOf false loNull 278 [.call (.tok 4)] (fun env => v env 0) := fun h =>
  absurd (congrArg shape (h 3 (st [1, 0]) rfl (by decide) _ _ (tok_stop 0 4 _ rfl _))) (by decide +kernel)
theorem loZero_wrong : ¬ LoopOf true loZero 295 [.call (.rule 437)] (fun env => v env 0) := fun h =>
  absurd (congrArg shape (h 20 (st [1, 0]) rfl (by decide) [] (st [1, 0]).enter
    (.stop (f := 19) (.call (f := 18) dots_none) (by simp)))) (by decide +kernel)

/-! ### `GatherOf`: `','.NAME+` (291) -/

/-- One name only: the loop is not run. -/
def gaOne : CallT := fun f id p =>
  if id = 291 then match runCall (f - 4) .name p.enter with
    | (.null, _) => callRule f id p
    | (x, s) => (.seq [x], s.leave)
  else callRule f id p
/-- Names separated by `;`. -/
def gaSemi : CallT := fun f id p =>
  if id = 291 then match runCall (f - 4) .name p.enter with
    | (.null, _) => callRule f id p
    | (x, s) => match expectToken 13 s with
      | (.null, _) => (.seq [x], s.leave)
      | (_, s2) => (.seq [x, x], { s2 with mark := s2.mark + 1 }.leave)
  else callRule f id p
/-- The first name is dropped. -/
def gaRest : CallT := fun f id p =>
  let r := callRule f id p
  if id = 291 then (.seq (seqOf r.1).tail, r.2) else r
/-- The mark is not put back when the first name is missing. -/
def gaMark : CallT := fun f id p =>
  let r := callRule f id p
  if id = 291 ∧ nonNull r.1 = false then (r.1, { r.2 with mark := p.mark + 1 }) else r

def gaShape (r : Ast × PS) : Bool × Nat × Nat := (nonNull r.1, nItems r, r.2.mark)

theorem gaOne_wrong : ¬ GatherOf gaOne 291 .name 290 := fun h =>
  absurd (congrArg gaShape (h 40 (st [1, 12, 1, 4]) rfl (by decide))) (by decide +kernel)
theorem gaSemi_wrong : ¬ GatherOf gaSemi 291 .name 290 := fun h =>
  absurd (congrArg gaShape (h 40 (st [1, 13, 1, 4]) rfl (by decide))) (by decide +kernel)
theorem gaRest_wrong : ¬ GatherOf gaRest 291 .name 290 := fun h =>
  absurd (congrArg gaShape (h 40 (st [1, 12, 1, 4]) rfl (by decide))) (by decide +kernel)
theorem gaMark_wrong : ¬ GatherOf gaMark 291 .name 290 := fun h =>
  absurd (congrArg gaShape (h 40 (st [13, 4]) rfl (by decide))) (by decide +kernel)

end PyLean.PyGrammar.Peg.WholeWrong
