import PyLean.PyGrammar.Check.FoldProps

/-!
PEP 765 in `Python/ast_preprocess.c`: the `SyntaxWarning` for `return`, `break` and `continue` in
a `finally` block, made while folding when `enable_warnings` is set (`compiler_setup`,
`Python/compile.c:143-144`).

`PUSH_CONTEXT` is given exactly one flag each time (`visits_oneHot`), so a context is a `finally`
body, a function body or a loop body (`Encl`). The walk's warnings are stated without the C array:
`wMod` walks the same fields as the folder, carrying the enclosing contexts as a list, innermost
first, and emits the warning for a `return` when `rr` says so, and for a `break` or `continue`
when the innermost context is a `finally` body. `emitAll` hands those warnings to the warnings
machinery in order and stops at the first one it raises.

`CfWarnings retImpl` (the innermost context decides `return` too) is proven of `pyASTPreprocess`,
the mirror of `_PyAST_Preprocess` and its array stack.

`CfWarnings retPep` is PEP 765's reading for `return`: it leaves a `finally` block unless a
function body comes first, so a loop in between does not matter. It is false:
`def f(): try: pass / finally: for x in y: return 1` makes no warning
(`bugs/pygrammar-check-pep765-return-in-loop.yaml`).
-/

namespace PyLean.PyGrammar.Check

open PyLean

/-- What a `PUSH_CONTEXT` opens: a `finally` body (`BEFORE_FINALLY`), a function body
(`BEFORE_FUNC_BODY`) or a loop body (`BEFORE_LOOP_BODY`), `Python/ast_preprocess.c:116-121`. -/
inductive Encl where
  | fin
  | func
  | loop
  deriving DecidableEq, Repr, Inhabited

/-- The context a push with these flags opens. -/
def enclOf (a b c : Bool) : Encl := if a then .fin else if b then .func else .loop

/-- The flags of each context. -/
def ctxOf : Encl → CfCtx
  | .fin => ⟨true, false, false⟩
  | .func => ⟨false, true, false⟩
  | .loop => ⟨false, false, true⟩

/-- A step that pushes sets exactly one flag. -/
def oneHot : Step → Bool
  | .push a b c => (a && !b && !c) || (!a && b && !c) || (!a && !b && c)
  | _ => true

theorem visits_oneHot (c : Ctor) : ∀ s ∈ visits c, oneHot s = true := by
  cases c <;> decide

/-- The fields a row of `visits` reads. -/
def allIdx : List Step → List Nat
  | [] => []
  | .fld i :: r => i :: allIdx r
  | .body i :: r => i :: allIdx r
  | .ann i :: r => i :: allIdx r
  | _ :: r => allIdx r

theorem visits_nodup (c : Ctor) : (allIdx (visits c)).Nodup := by
  cases c <;> decide

/-- The contexts after a run of steps. -/
def stackAfter : List Step → List Encl → List Encl
  | [], S => S
  | .push a b c :: r, S => stackAfter r (enclOf a b c :: S)
  | .pop :: r, S => stackAfter r S.tail
  | _ :: r, S => stackAfter r S

theorem visits_balanced (c : Ctor) (S : List Encl) : stackAfter (visits c) S = S := by
  cases c <;> rfl

/-- When a `return` warns, given the contexts around it, innermost first. -/
abbrev RetRule := List Encl → Bool

/-- The implementation's rule: the innermost context is a `finally` body. -/
def retImpl : RetRule := fun S => S.head? == some .fin

/-- PEP 765's: the innermost context that is not a loop body is a `finally` body, since a loop
does not stop a `return` from leaving the `finally` block around it. -/
def retPep : RetRule := fun S => S.find? (· != .loop) == some .fin

/-- When a `break` or `continue` warns: the innermost context is a `finally` body (a loop body
catches it, and a function body cannot be left by it). -/
def exitRule (S : List Encl) : Bool := S.head? == some .fin

/-- The warning, if any, a node makes before its children. -/
def preW (rr : RetRule) (en : Bool) (c : Ctor) (l : Option Loc) (S : List Encl) : List Warn :=
  if en then
    match c, l with
    | .Return, some loc => if rr S then [cfWarnOf "return" loc] else []
    | .Break, some loc => if exitRule S then [cfWarnOf "break" loc] else []
    | .Continue, some loc => if exitRule S then [cfWarnOf "continue" loc] else []
    | _, _ => []
  else []

mutual
  /-- The warnings of a walk, in order, with the enclosing contexts `S`. -/
  def wFold (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) :
      List Encl → Nat → Ast → List Warn
    | _, 0, _ => []
    | S, f + 1, .node c fs l => preW rr en c l S ++ wSteps rr en opt fut S f (visits c) fs
    | S, f + 1, .seq xs => wList rr en opt fut S f xs
    | _, _ + 1, _ => []

  def wList (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) :
      List Encl → Nat → List Ast → List Warn
    | _, 0, _ => []
    | _, _ + 1, [] => []
    | S, f + 1, x :: xs => wFold rr en opt fut S f x ++ wList rr en opt fut S f xs

  def wBody (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) :
      List Encl → Nat → List Ast → List Warn
    | _, 0, _ => []
    | S, f + 1, stmts =>
      wList rr en opt fut S f
        (if (getDocString stmts).isSome && decide (opt ≥ 2) then removeDocstring stmts else stmts)

  def wSteps (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) :
      List Encl → Nat → List Step → List Ast → List Warn
    | _, 0, _, _ => []
    | _, _ + 1, [], _ => []
    | S, f + 1, s :: rest, fs =>
      match s with
      | .fld i => wFold rr en opt fut S f (fs.getD i .null) ++ wSteps rr en opt fut S f rest fs
      | .body i =>
        (match fs.getD i .null with
         | .seq xs => wBody rr en opt fut S f xs
         | x => wFold rr en opt fut S f x) ++ wSteps rr en opt fut S f rest fs
      | .ann i =>
        if fut then wSteps rr en opt fut S f rest fs
        else wFold rr en opt fut S f (fs.getD i .null) ++ wSteps rr en opt fut S f rest fs
      | .push a b c => wSteps rr en opt fut (enclOf a b c :: S) f rest fs
      | .pop => wSteps rr en opt fut S.tail f rest fs
end

/-- The warnings of a module, as `astfold_mod` walks it. -/
def wMod (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) (fuel : Nat) : Ast → List Warn
  | .node .Module (b :: _) _ => wBody rr en opt fut [] fuel (seqL b)
  | .node .Interactive [b] _ => wList rr en opt fut [] fuel (seqL b)
  | .node .Expression [b] _ => wFold rr en opt fut [] fuel b
  | _ => []

/-- One warning handed to the warnings machinery, unless an exception is already set: the
warnings so far (newest first) and the exception. -/
def emitStep (hook : List Warn → Warn → WarnRes) :
    List Warn × Option PreErr → Warn → List Warn × Option PreErr
  | (ws, some e), _ => (ws, some e)
  | (ws, none), w =>
    match hook ws w with
    | .ok => (w :: ws, none)
    | .syntaxWarning => (w :: ws, some (.syntaxError w))
    | .raises e => (w :: ws, some (.other e))

/-- The warnings handed over in order, stopping at the first that raises. -/
def emitAll (hook : List Warn → Warn → WarnRes) (acc : List Warn × Option PreErr)
    (ws : List Warn) : List Warn × Option PreErr :=
  ws.foldl (emitStep hook) acc

/-- `_PyAST_Preprocess` warns, for every tree, optimization level, future flag, mode, warning
switch and warnings machinery, exactly as `wMod rr` says, in walk order: each warning is
`"'<kw>' in a 'finally' block"` at the statement's `lineno`, `col_offset + 1`, `end_lineno`,
`end_col_offset + 1`; the first warning the machinery raises stops it, a `SyntaxWarning` coming
out as a `SyntaxError` at the same place and anything else as itself; with no raise the folded
tree comes back. Hypothesis: the model did not run out of fuel (never a Python outcome). -/
def CfWarnings (rr : RetRule) : Prop :=
  ∀ (m : Ast) (opt : Int) (fut syn en : Bool) (hook : List Warn → Warn → WarnRes),
    (pyASTPreprocess m opt fut syn en hook).1 ≠ .error .modelFuel →
    (pyASTPreprocess m opt fut syn en hook).2 =
        (emitAll hook ([], none) (wMod rr en opt fut (8 * astSize m + 64) m)).1.reverse ∧
      ∀ x, (pyASTPreprocess m opt fut syn en hook).1 = .error x ↔
        (emitAll hook ([], none) (wMod rr en opt fut (8 * astSize m + 64) m)).2 = some x

/-! ### The proof -/

structure Same (a b : PState) : Prop where
  en : b.enableWarnings = a.enableWarnings
  hk : b.warnHook = a.warnHook
  op : b.optimize = a.optimize
  fa : b.futureAnnotations = a.futureAnnotations
  fu : a.fuelOut = true → b.fuelOut = true

theorem Same.refl (a : PState) : Same a a := ⟨rfl, rfl, rfl, rfl, id⟩

theorem Same.trans {a b c : PState} (x : Same a b) (y : Same b c) : Same a c :=
  ⟨y.en.trans x.en, y.hk.trans x.hk, y.op.trans x.op, y.fa.trans x.fa, fun h => y.fu (x.fu h)⟩

theorem Same.false_of {a b : PState} (x : Same a b) (h : b.fuelOut = false) : a.fuelOut = false := by
  cases ha : a.fuelOut with
  | false => rfl
  | true => rw [x.fu ha] at h; exact h

/-- The array holds the contexts `S`: `cf_finally_used` is their number and slot `used - k` holds
the `k`-th innermost. -/
def Rep (st : PState) (S : List Encl) : Prop :=
  st.cfUsed = S.length ∧ ∀ k, k < S.length → st.cfArr (S.length - k) = ctxOf (S.getD k .fin)

def Out (a b : PState) (ws : List Warn) : Prop :=
  (b.warnings, b.err) = emitAll a.warnHook (a.warnings, a.err) ws

theorem Out.nil (a : PState) : Out a a [] := rfl

theorem Out.trans {a b c : PState} {ws1 ws2 : List Warn} (h1 : Out a b ws1) (h2 : Out b c ws2)
    (hk : b.warnHook = a.warnHook) : Out a c (ws1 ++ ws2) := by
  unfold Out emitAll at *
  rw [List.foldl_append, ← h1]
  rw [hk] at h2
  exact h2

theorem emitAll_some (hook : List Warn → Warn → WarnRes) (w0 : List Warn) (e : PreErr) :
    ∀ ws, emitAll hook (w0, some e) ws = (w0, some e)
  | [] => rfl
  | _ :: ws => emitAll_some hook w0 e ws

theorem cfw_out (kw : String) (loc : Loc) (st : PState) (h : st.err = none) :
    Out st (controlFlowInFinallyWarning kw loc st).1 [cfWarnOf kw loc] := by
  unfold Out emitAll controlFlowInFinallyWarning
  rw [h]
  simp only [List.foldl, emitStep]
  cases st.warnHook st.warnings (cfWarnOf kw loc) <;> rfl

theorem shape_rep {st : PState} {S : List Encl} (h : Rep st S) (w : List Warn) (e : Option PreErr) :
    Rep { st with warnings := w, err := e } S := h

theorem shape_same (st : PState) (w : List Warn) (e : Option PreErr) :
    Same st { st with warnings := w, err := e } := ⟨rfl, rfl, rfl, rfl, id⟩

theorem top_of_rep {st : PState} {e : Encl} {S : List Encl} (h : Rep st (e :: S)) :
    getCfFinallyTop st = ctxOf e ∧ st.cfUsed > 0 := by
  obtain ⟨h1, h2⟩ := h
  have := h2 0 (by simp)
  simp only [Nat.sub_zero, List.getD_cons_zero] at this
  refine ⟨?_, by rw [h1]; simp⟩
  unfold getCfFinallyTop
  rw [h1]
  exact this

theorem used_of_rep_nil {st : PState} (h : Rep st []) : st.cfUsed = 0 := h.1

theorem preVisit_out (c : Ctor) (l : Option Loc) (st : PState) (S : List Encl) (h : Rep st S) :
    Out st (preVisit c l st).2 (preW retImpl st.enableWarnings c l S) := by
  unfold preVisit
  cases herr : st.err with
  | some e =>
    simp only [Option.isSome_some, ↓reduceIte]
    unfold Out
    rw [herr, emitAll_some]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    -- the three statements that check
    have key : ∀ (kw : String) (loc : Loc) (bit : CfCtx → Bool) (rule : Bool),
        (∀ e S', S = e :: S' → (bit (ctxOf e) = rule)) → (S = [] → rule = false) →
        Out st (if st.enableWarnings && decide (st.cfUsed > 0) then
            (if bit (getCfFinallyTop st) then
              (if !(controlFlowInFinallyWarning kw loc st).2 then
                ((controlFlowInFinallyWarning kw loc st).1, false)
               else ((controlFlowInFinallyWarning kw loc st).1, true))
             else (st, true))
          else (st, true)).1
          (if st.enableWarnings then (if rule then [cfWarnOf kw loc] else []) else []) := by
      intro kw loc bit rule hb hn
      cases hen : st.enableWarnings with
      | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact Out.nil st
      | true =>
        cases S with
        | nil =>
          rw [used_of_rep_nil h, hn rfl]
          simp only [Bool.true_and, gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          exact Out.nil st
        | cons e S' =>
          obtain ⟨ht, hu⟩ := top_of_rep h
          rw [ht, hb e S' rfl]
          simp only [Bool.true_and, hu, decide_true, ↓reduceIte]
          cases rule with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Out.nil st
          | true =>
            simp only [↓reduceIte]
            split
            · exact cfw_out kw loc st herr
            · exact cfw_out kw loc st herr
    split
    · rename_i loc
      unfold beforeReturn
      simp only [preW]
      exact key "return" loc (fun x => x.inFinally && !x.inFuncdef) (retImpl S)
        (by intro e S' hS; subst hS; cases e <;> rfl) (by intro hS; subst hS; rfl)
    · rename_i loc
      unfold beforeLoopExit
      simp only [preW]
      exact key "break" loc (fun x => x.inFinally && !x.inLoop) (exitRule S)
        (by intro e S' hS; subst hS; cases e <;> rfl) (by intro hS; subst hS; rfl)
    · rename_i loc
      unfold beforeLoopExit
      simp only [preW]
      exact key "continue" loc (fun x => x.inFinally && !x.inLoop) (exitRule S)
        (by intro e S' hS; subst hS; cases e <;> rfl) (by intro hS; subst hS; rfl)
    · rename_i h1 h2 h3
      have : preW retImpl st.enableWarnings c l S = [] := by
        unfold preW
        split
        · split
          · exact (h1 _ rfl rfl).elim
          · exact (h2 _ rfl rfl).elim
          · exact (h3 _ rfl rfl).elim
          · rfl
        · rfl
      rw [this]
      exact Out.nil st

theorem wSteps_set (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) (i : Nat) (v : Ast) :
    ∀ (f : Nat) (S : List Encl) (rest : List Step) (fs : List Ast), i ∉ allIdx rest →
      wSteps rr en opt fut S f rest (fs.set i v) = wSteps rr en opt fut S f rest fs
  | 0, _, _, _, _ => by simp [wSteps]
  | _ + 1, _, [], _, _ => by simp [wSteps]
  | f + 1, S, s :: rest, fs, h => by
    cases s with
    | fld j =>
      simp only [allIdx, List.mem_cons, not_or] at h
      simp only [wSteps, getD_set_ne fs i j v (Ne.symm h.1), wSteps_set rr en opt fut i v f S rest fs h.2]
    | body j =>
      simp only [allIdx, List.mem_cons, not_or] at h
      simp only [wSteps, getD_set_ne fs i j v (Ne.symm h.1), wSteps_set rr en opt fut i v f S rest fs h.2]
    | ann j =>
      simp only [allIdx, List.mem_cons, not_or] at h
      simp only [wSteps, getD_set_ne fs i j v (Ne.symm h.1), wSteps_set rr en opt fut i v f S rest fs h.2]
    | push a b c =>
      simp only [allIdx] at h
      simp only [wSteps, wSteps_set rr en opt fut i v f _ rest fs h]
    | pop =>
      simp only [allIdx] at h
      simp only [wSteps, wSteps_set rr en opt fut i v f _ rest fs h]

theorem foldBody_snd (f : Nat) (xs : List Ast) (st : PState) :
    (foldBody (f + 1) xs st).2 =
      (foldList f (if (getDocString xs).isSome && decide (st.optimize ≥ 2) then removeDocstring xs
        else xs) st).2 := by
  rw [foldBody]
  dsimp only
  split <;> (split <;> rfl)

/-- Every step keeps the fixed fields, and fuel once out stays out. -/
theorem same_all : ∀ f : Nat,
    (∀ e st, Same st (fold f e st).2) ∧ (∀ xs st, Same st (foldList f xs st).2) ∧
    (∀ xs st, Same st (foldBody f xs st).2) ∧ (∀ ss fs st, Same st (runSteps f ss fs st).2)
  | 0 => by
    have k : ∀ st : PState, Same st { st with fuelOut := true } :=
      fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e st; simp only [fold]; exact k st
    · intro xs st; simp only [foldList]; exact k st
    · intro xs st; simp only [foldBody]; exact k st
    · intro ss fs st; simp only [runSteps]; exact k st
  | f + 1 => by
    obtain ⟨hF, hL, hB, hS⟩ := same_all f
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e st
      cases e with
      | node c fs l =>
        rw [fold_node_eq]
        obtain ⟨w, er, h⟩ := preVisit_shape c l st
        have k1 : Same st (preVisit c l st).2 := by rw [h]; exact ⟨rfl, rfl, rfl, rfl, id⟩
        exact k1.trans (hS _ _ _)
      | seq xs => exact hL xs st
      | null => exact Same.refl st
      | ident _ => exact Same.refl st
      | str _ => exact Same.refl st
      | int _ => exact Same.refl st
      | const _ => exact Same.refl st
      | tok _ => exact Same.refl st
    · intro xs st
      cases xs with
      | nil => exact Same.refl st
      | cons x xs => exact (hF x st).trans (hL xs _)
    · intro xs st
      rw [foldBody_snd]
      exact hL _ st
    · intro ss fs st
      cases ss with
      | nil => exact Same.refl st
      | cons s rest =>
        rw [runSteps]
        cases s with
        | fld i => exact (hF _ st).trans (hS _ _ _)
        | body i =>
          dsimp only
          split
          · exact (hB _ st).trans (hS _ _ _)
          · exact (hF _ st).trans (hS _ _ _)
        | ann i =>
          dsimp only
          split
          · exact hS _ _ _
          · exact (hF _ st).trans (hS _ _ _)
        | push a b c =>
          exact (⟨rfl, rfl, rfl, rfl, id⟩ : Same st (pushCfContext st a b c)).trans (hS _ _ _)
        | pop =>
          exact (⟨rfl, rfl, rfl, rfl, id⟩ : Same st (popCfContext st)).trans (hS _ _ _)

/-- The four mutually recursive functions, together. -/
def PF (f : Nat) : Prop := ∀ (e : Ast) (st : PState) (S : List Encl), Rep st S →
  (fold f e st).2.fuelOut = false → Rep (fold f e st).2 S ∧
    Out st (fold f e st).2 (wFold retImpl st.enableWarnings st.optimize st.futureAnnotations S f e)

def PL (f : Nat) : Prop := ∀ (xs : List Ast) (st : PState) (S : List Encl), Rep st S →
  (foldList f xs st).2.fuelOut = false → Rep (foldList f xs st).2 S ∧
    Out st (foldList f xs st).2 (wList retImpl st.enableWarnings st.optimize st.futureAnnotations S f xs)

def PB (f : Nat) : Prop := ∀ (xs : List Ast) (st : PState) (S : List Encl), Rep st S →
  (foldBody f xs st).2.fuelOut = false → Rep (foldBody f xs st).2 S ∧
    Out st (foldBody f xs st).2 (wBody retImpl st.enableWarnings st.optimize st.futureAnnotations S f xs)

def PS (f : Nat) : Prop := ∀ (ss : List Step) (fs : List Ast) (st : PState) (S : List Encl),
  Rep st S → (allIdx ss).Nodup → (∀ s ∈ ss, oneHot s = true) →
  (runSteps f ss fs st).2.fuelOut = false →
    Rep (runSteps f ss fs st).2 (stackAfter ss S) ∧
    Out st (runSteps f ss fs st).2
      (wSteps retImpl st.enableWarnings st.optimize st.futureAnnotations S f ss fs)

theorem cf_zero : PF 0 ∧ PL 0 ∧ PB 0 ∧ PS 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e st _ _ h
    have e1 : (fold 0 e st).2.fuelOut = true := rfl
    rw [e1] at h; cases h
  · intro xs st _ _ h
    have e1 : (foldList 0 xs st).2.fuelOut = true := rfl
    rw [e1] at h; cases h
  · intro xs st _ _ h
    have e1 : (foldBody 0 xs st).2.fuelOut = true := rfl
    rw [e1] at h; cases h
  · intro ss fs st _ _ _ _ h
    have e1 : (runSteps 0 ss fs st).2.fuelOut = true := rfl
    rw [e1] at h; cases h

theorem rep_push {st : PState} {S : List Encl} (h : Rep st S) (a b c : Bool)
    (ho : oneHot (.push a b c) = true) : Rep (pushCfContext st a b c) (enclOf a b c :: S) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [pushCfContext, h1], ?_⟩
  intro k hk
  simp only [pushCfContext, List.length_cons]
  cases k with
  | zero =>
    simp only [Nat.sub_zero, h1, ↓reduceIte, List.getD_cons_zero]
    revert ho
    cases a <;> cases b <;> cases c <;> decide
  | succ k =>
    simp only [List.length_cons] at hk
    have hne : S.length + 1 - (k + 1) ≠ st.cfUsed + 1 := by omega
    simp only [hne, ↓reduceIte, List.getD_cons_succ]
    have := h2 k (by omega)
    have e : S.length + 1 - (k + 1) = S.length - k := by omega
    rw [e]
    exact this

theorem rep_pop {st : PState} {S : List Encl} (h : Rep st S) : Rep (popCfContext st) S.tail := by
  obtain ⟨h1, h2⟩ := h
  cases S with
  | nil => exact ⟨by simp [popCfContext, h1], fun k hk => by simp at hk⟩
  | cons e S' =>
    refine ⟨by simp [popCfContext, h1], ?_⟩
    intro k hk
    simp only [List.tail_cons] at hk ⊢
    have := h2 (k + 1) (by simp; omega)
    simp only [List.length_cons, List.getD_cons_succ] at this
    have e : S'.length + 1 - (k + 1) = S'.length - k := by omega
    rw [e] at this
    exact this

theorem cf_succ {f : Nat} (hF : PF f) (hL : PL f) (hB : PB f) (hS : PS f) :
    PF (f + 1) ∧ PL (f + 1) ∧ PB (f + 1) ∧ PS (f + 1) := by
  obtain ⟨sF, sL, sB, sS⟩ := same_all f
  -- the continuation shared by `fld`, `ann` and a `body` that is not a sequence
  have cont : ∀ (x : Ast) (i : Nat) (rest : List Step) (fs : List Ast) (st : PState) (S : List Encl),
      Rep st S → (i :: allIdx rest).Nodup → (∀ s ∈ rest, oneHot s = true) →
      (runSteps f rest (fs.set i (fold f x st).1) (fold f x st).2).2.fuelOut = false →
        Rep (runSteps f rest (fs.set i (fold f x st).1) (fold f x st).2).2 (stackAfter rest S) ∧
        Out st (runSteps f rest (fs.set i (fold f x st).1) (fold f x st).2).2
          (wFold retImpl st.enableWarnings st.optimize st.futureAnnotations S f x ++
           wSteps retImpl st.enableWarnings st.optimize st.futureAnnotations S f rest fs) := by
    intro x i rest fs st S hr hn ho hfu
    have hn' := List.nodup_cons.mp hn
    have k2 := sS rest (fs.set i (fold f x st).1) (fold f x st).2
    obtain ⟨r1, o1⟩ := hF x st S hr (k2.false_of hfu)
    have k1 := sF x st
    obtain ⟨r2, o2⟩ := hS rest (fs.set i (fold f x st).1) (fold f x st).2 S r1 hn'.2 ho hfu
    rw [k1.en, k1.op, k1.fa, wSteps_set _ _ _ _ i _ f S rest fs hn'.1] at o2
    exact ⟨r2, Out.trans o1 o2 k1.hk⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e st S hr hfu
    cases e with
    | node c fs l =>
      rw [fold_node_eq] at hfu ⊢
      obtain ⟨w, er, hsh⟩ := preVisit_shape c l st
      have hr1 : Rep (preVisit c l st).2 S := by rw [hsh]; exact hr
      have k1 : Same st (preVisit c l st).2 := by rw [hsh]; exact ⟨rfl, rfl, rfl, rfl, id⟩
      have o1 := preVisit_out c l st S hr
      obtain ⟨r2, o2⟩ := hS (visits c) fs _ S hr1 (visits_nodup c) (visits_oneHot c) hfu
      rw [visits_balanced] at r2
      rw [k1.en, k1.op, k1.fa] at o2
      refine ⟨r2, ?_⟩
      simp only [wFold]
      exact Out.trans o1 o2 k1.hk
    | seq xs => exact hL xs st S hr hfu
    | null => exact ⟨hr, Out.nil st⟩
    | ident _ => exact ⟨hr, Out.nil st⟩
    | str _ => exact ⟨hr, Out.nil st⟩
    | int _ => exact ⟨hr, Out.nil st⟩
    | const _ => exact ⟨hr, Out.nil st⟩
    | tok _ => exact ⟨hr, Out.nil st⟩
  · intro xs st S hr hfu
    cases xs with
    | nil => exact ⟨hr, Out.nil st⟩
    | cons x xs =>
      have k2 := sL xs (fold f x st).2
      obtain ⟨r1, o1⟩ := hF x st S hr (k2.false_of hfu)
      have k1 := sF x st
      obtain ⟨r2, o2⟩ := hL xs _ S r1 hfu
      rw [k1.en, k1.op, k1.fa] at o2
      exact ⟨r2, Out.trans o1 o2 k1.hk⟩
  · intro xs st S hr hfu
    rw [foldBody_snd] at hfu ⊢
    exact hL _ st S hr hfu
  · intro ss fs st S hr hn ho hfu
    cases ss with
    | nil => exact ⟨hr, Out.nil st⟩
    | cons s rest =>
      have ho' : ∀ s ∈ rest, oneHot s = true := fun s hs => ho s (List.mem_cons_of_mem _ hs)
      cases s with
      | fld i => exact cont (fs.getD i .null) i rest fs st S hr hn ho' hfu
      | body i =>
        have hn' := List.nodup_cons.mp hn
        revert hfu
        rw [runSteps]
        dsimp only
        simp only [wSteps]
        cases hx : fs.getD i .null with
        | seq xs =>
          intro hfu
          have k2 := sS rest (fs.set i (.seq (foldBody f xs st).1)) (foldBody f xs st).2
          obtain ⟨r1, o1⟩ := hB xs st S hr (k2.false_of hfu)
          have k1 := sB xs st
          obtain ⟨r2, o2⟩ := hS rest _ _ S r1 hn'.2 ho' hfu
          rw [k1.en, k1.op, k1.fa, wSteps_set _ _ _ _ i _ f S rest fs hn'.1] at o2
          exact ⟨r2, Out.trans o1 o2 k1.hk⟩
        | node c fs' l => exact cont _ i rest fs st S hr hn ho'
        | null => exact cont _ i rest fs st S hr hn ho'
        | ident _ => exact cont _ i rest fs st S hr hn ho'
        | str _ => exact cont _ i rest fs st S hr hn ho'
        | int _ => exact cont _ i rest fs st S hr hn ho'
        | const _ => exact cont _ i rest fs st S hr hn ho'
        | tok _ => exact cont _ i rest fs st S hr hn ho'
      | ann i =>
        have hn' := List.nodup_cons.mp hn
        revert hfu
        rw [runSteps]
        dsimp only
        simp only [wSteps]
        by_cases hfa : st.futureAnnotations = true
        · simp only [if_pos hfa]
          intro hfu
          exact hS rest fs st S hr hn'.2 ho' hfu
        · simp only [if_neg hfa]
          exact cont _ i rest fs st S hr hn ho'
      | push a b c =>
        exact hS rest fs (pushCfContext st a b c) (enclOf a b c :: S)
          (rep_push hr a b c (ho _ (List.mem_cons_self ..))) hn ho' hfu
      | pop => exact hS rest fs (popCfContext st) S.tail (rep_pop hr) hn ho' hfu

theorem cf_all (f : Nat) : PF f ∧ PL f ∧ PB f ∧ PS f := by
  induction f with
  | zero => exact cf_zero
  | succ f ih => exact cf_succ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

theorem mod_out (fuel : Nat) (m : Ast) (st : PState) (hr : Rep st [])
    (hfu : (foldMod fuel m st).2.fuelOut = false) :
    Out st (foldMod fuel m st).2
      (wMod retImpl st.enableWarnings st.optimize st.futureAnnotations fuel m) := by
  revert hfu
  unfold foldMod wMod
  split
  · intro hfu; exact ((cf_all fuel).2.2.1 _ st [] hr hfu).2
  · intro hfu; exact ((cf_all fuel).2.1 _ st [] hr hfu).2
  · intro hfu; exact ((cf_all fuel).1 _ st [] hr hfu).2
  · rename_i h1 h2 h3
    intro _
    split
    · exact absurd rfl (h1 _ _ _)
    · exact absurd rfl (h2 _ _)
    · exact absurd rfl (h3 _ _)
    · exact Out.nil st

theorem cfWarnings_proven : CfWarnings retImpl := by
  intro m opt fut syn en hook hne
  have hr : Rep (preprocessInit opt fut syn en hook) [] := ⟨rfl, fun k hk => by simp at hk⟩
  unfold pyASTPreprocess at hne ⊢
  dsimp only at hne ⊢
  cases hf : (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook)).2.fuelOut with
  | true => simp [hf] at hne
  | false =>
    have o : ((foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook)).2.warnings,
        (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook)).2.err) =
        emitAll hook ([], none) (wMod retImpl en opt fut (8 * astSize m + 64) m) :=
      mod_out _ m _ hr hf
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← o]
    refine ⟨rfl, ?_⟩
    intro x
    cases (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook)).2.err <;> simp

/-! ### PEP 765's reading is false for `return` -/

/-- `def f():\n try: pass\n finally:\n  for x in y:\n   return 1\n`, as `ast.parse` gives it. -/
def returnInLoopInFinally : Ast :=
  let loc (a b c d : Int) : Option Loc := some ⟨a, b, c, d⟩
  let name (s : String) (ctx : Ctor) (l : Option Loc) : Ast :=
    .node .Name [.ident (s.toList.map Char.toNat), .node ctx [] none] l
  let ret := Ast.node .Return [.node .Constant [.const (.int 1), .null] (loc 5 10 5 11)] (loc 5 3 5 11)
  let forS := Ast.node .For [name "x" .Store (loc 4 6 4 7), name "y" .Load (loc 4 11 4 12),
    .seq [ret], .seq [], .null] (loc 4 2 5 11)
  let tryS := Ast.node .Try [.seq [.node .Pass [] (loc 2 6 2 10)], .seq [], .seq [], .seq [forS]]
    (loc 2 1 5 11)
  let args := Ast.node .arguments_ [.seq [], .seq [], .null, .seq [], .seq [], .null, .seq []] none
  let fdef := Ast.node .FunctionDef [.ident [102], args, .seq [tryS], .seq [], .null, .null, .seq []]
    (loc 1 0 5 11)
  .node .Module [.seq [fdef], .seq []] none

/-- Is the result the model's fuel error? -/
def isFuelErr : Except PreErr Ast → Bool
  | .error .modelFuel => true
  | _ => false

set_option maxRecDepth 100000 in
/-- The `return` leaves the `finally` block, as PEP 765 and the reference ("a `return`, `break` or
`continue` in a `finally` block") describe, yet `_PyAST_Preprocess` makes no warning: the loop's
context, pushed on top of the `finally` one, has `in_finally` false, and `before_return` reads only
the top (`Python/ast_preprocess.c:81-93`). Run on 3.15.2: no warning for this source, one for the
same `return` without the loop. -/
theorem cfWarningsPep_refuted : ¬ CfWarnings retPep := fun h => by
  have hb : isFuelErr (pyASTPreprocess returnInLoopInFinally 0 false false true
      (fun _ _ => .ok)).1 = false := by decide +kernel
  have hne : (pyASTPreprocess returnInLoopInFinally 0 false false true (fun _ _ => .ok)).1 ≠
      .error .modelFuel := by
    intro he
    rw [he] at hb
    cases hb
  have h1 := (h returnInLoopInFinally 0 false false true (fun _ _ => .ok) hne).1
  have h2 : (pyASTPreprocess returnInLoopInFinally 0 false false true (fun _ _ => .ok)).2.length
      = 0 := by decide +kernel
  have h3 : (emitAll (fun _ _ => .ok) ([], none)
      (wMod retPep true 0 false (8 * astSize returnInLoopInFinally + 64)
        returnInLoopInFinally)).1.reverse.length = 1 := by decide +kernel
  rw [h1, h3] at h2
  cases h2

/-- `CfWarnings` with `before_return`'s rule as implemented: warn when the innermost context is a
`finally` block (and not a function body, which pushes its own context). -/
def CfWarningsImpl : Prop := CfWarnings retImpl

theorem cfWarningsImpl_proven : CfWarningsImpl := cfWarnings_proven

/-- `CfWarnings` with PEP 765's rule for `return`: warn when the nearest enclosing context that is
not a loop is a `finally` block. -/
def CfWarningsPep : Prop := CfWarnings retPep

theorem cfWarningsPep_refuted' : ¬ CfWarningsPep := cfWarningsPep_refuted

end PyLean.PyGrammar.Check
