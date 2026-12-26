import PyLean.PyGrammar.Check.FoldProps

/-!
PEP 765 in `Python/ast_preprocess.c`: the `SyntaxWarning` for `return`, `break` and `continue` in
a `finally` block, made while folding when `enable_warnings` is set (`compiler_setup`,
`Python/compile.c:143-147`), together with the `RecursionError` of `ENTER_RECURSIVE` and what both
do to the run: a 0 from `before_return`, `before_loop_exit` or `Py_EnterRecursiveCall` is
returned through every `CALL` (`:408-424`, `:719-722`, `:818-823`, `:29-32`), so
`_PyAST_Preprocess` fails (`:991-995`).

`PUSH_CONTEXT` is given exactly one flag each time (`visits_oneHot`), so a context is a `finally`
body, a function body or a loop body (`Encl`). The walk's events are stated without the C array:
`wMod` walks the same fields as the folder, carrying the enclosing contexts as a list, innermost
first, and the enclosing node kinds; it emits an `enter` event for each `stmt`, `expr` or `pattern`
node, and the warning for a `return` when `rr` says so, and for a `break` or `continue` when the
innermost context is a `finally` body. `emitAll` hands those events to the warnings machinery and
the stack check in order and stops at the first one that raises.

`CfWarnings retImpl` (the innermost context decides `return` too) is proven of `pyASTPreprocess`,
the mirror of `_PyAST_Preprocess` and its array stack: the warnings, the exception, and the tree it
returns (the quiet fold's, with no `__debug__` load left).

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

/-- One step of the walk that reaches the outside world: a warning handed to the warnings
machinery, or a call of `Py_EnterRecursiveCall` inside the nodes `p`, innermost first. -/
inductive Ev where
  | warn (w : Warn)
  | enter (p : List Ctor)

/-- The `ENTER_RECURSIVE()` a node's walk function starts with, if it has one. -/
def enterPart (c : Ctor) (P : List Ctor) : List Ev :=
  if entersRec c then [Ev.enter (c :: P)] else []

/-- What a node does before its children: `ENTER_RECURSIVE()`, then its warning, if any. -/
def preE (rr : RetRule) (en : Bool) (c : Ctor) (l : Option Loc) (S : List Encl) (P : List Ctor) :
    List Ev :=
  enterPart c P ++ (preW rr en c l S).map Ev.warn

mutual
  /-- The steps of a walk, in order, with the enclosing contexts `S` and nodes `P`. -/
  def wFold (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) :
      List Encl → List Ctor → Nat → Ast → List Ev
    | _, _, 0, _ => []
    | S, P, f + 1, .node c fs l => preE rr en c l S P ++ wSteps rr en opt fut S (c :: P) f (visits c) fs
    | S, P, f + 1, .seq xs => wList rr en opt fut S P f xs
    | _, _, _ + 1, _ => []

  def wList (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) :
      List Encl → List Ctor → Nat → List Ast → List Ev
    | _, _, 0, _ => []
    | _, _, _ + 1, [] => []
    | S, P, f + 1, x :: xs => wFold rr en opt fut S P f x ++ wList rr en opt fut S P f xs

  def wBody (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) :
      List Encl → List Ctor → Nat → List Ast → List Ev
    | _, _, 0, _ => []
    | S, P, f + 1, stmts =>
      wList rr en opt fut S P f
        (if (getDocString stmts).isSome && decide (opt ≥ 2) then removeDocstring stmts else stmts)

  def wSteps (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) :
      List Encl → List Ctor → Nat → List Step → List Ast → List Ev
    | _, _, 0, _, _ => []
    | _, _, _ + 1, [], _ => []
    | S, P, f + 1, s :: rest, fs =>
      match s with
      | .fld i => wFold rr en opt fut S P f (fs.getD i .null) ++ wSteps rr en opt fut S P f rest fs
      | .body i =>
        (match fs.getD i .null with
         | .seq xs => wBody rr en opt fut S P f xs
         | x => wFold rr en opt fut S P f x) ++ wSteps rr en opt fut S P f rest fs
      | .ann i =>
        if fut then wSteps rr en opt fut S P f rest fs
        else wFold rr en opt fut S P f (fs.getD i .null) ++ wSteps rr en opt fut S P f rest fs
      | .push a b c => wSteps rr en opt fut (enclOf a b c :: S) P f rest fs
      | .pop => wSteps rr en opt fut S.tail P f rest fs
end

/-- The steps of a module, as `astfold_mod` walks it. -/
def wMod (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) (fuel : Nat) : Ast → List Ev
  | .node .Module (b :: _) _ => wBody rr en opt fut [] [] fuel (seqL b)
  | .node .Interactive [b] _ => wList rr en opt fut [] [] fuel (seqL b)
  | .node .Expression [b] _ => wFold rr en opt fut [] [] fuel b
  | _ => []

/-- One step handed to the outside world, unless an exception is already set: the warnings so far
(newest first) and the exception. -/
def emitStep (hook : List Warn → Warn → WarnRes) (rec : List Ctor → Option PyExc) :
    List Warn × Option PreErr → Ev → List Warn × Option PreErr
  | (ws, some e), _ => (ws, some e)
  | (ws, none), .warn w =>
    match hook ws w with
    | .ok => (w :: ws, none)
    | .syntaxWarning => (w :: ws, some (.syntaxError w))
    | .raises e => (w :: ws, some (.other e))
  | (ws, none), .enter p =>
    match rec p with
    | none => (ws, none)
    | some e => (ws, some (.other e))

/-- The steps handed over in order, stopping at the first that raises. -/
def emitAll (hook : List Warn → Warn → WarnRes) (rec : List Ctor → Option PyExc)
    (acc : List Warn × Option PreErr) (ws : List Ev) : List Warn × Option PreErr :=
  ws.foldl (emitStep hook rec) acc

/-- `_PyAST_Preprocess`, for every tree, optimization level, future flag, mode, warning switch,
warnings machinery `hook` and C stack `rec`:

* it warns exactly as `wMod rr` says, in walk order: each warning is
  `"'<kw>' in a 'finally' block"` at the statement's `lineno`, `col_offset + 1`, `end_lineno`,
  `end_col_offset + 1`;
* it fails exactly when one of those steps raises, with that exception, and stops there (no later
  warning or `Py_EnterRecursiveCall`): a warning the machinery raises as `SyntaxWarning` comes out
  as a `SyntaxError` at the same place, anything else as itself, and the `RecursionError` of
  `ENTER_RECURSIVE` as itself;
* otherwise the tree it returns is the tree the fold makes with warnings off and the stack limit
  never reached: warnings and the recursion check change nothing in it; and with folding on no
  `__debug__` load is left in it outside the fields `FoldReachesWalked` sets aside.

Hypothesis: the model did not run out of fuel (never a Python outcome). -/
def CfWarnings (rr : RetRule) : Prop :=
  ∀ (m : Ast) (opt : Int) (fut syn en : Bool) (hook : List Warn → Warn → WarnRes)
    (rec : List Ctor → Option PyExc),
    (pyASTPreprocess m opt fut syn en hook rec).1 ≠ .error .modelFuel →
    (pyASTPreprocess m opt fut syn en hook rec).2 =
        (emitAll hook rec ([], none) (wMod rr en opt fut (8 * astSize m + 64) m)).1.reverse ∧
      (∀ x, (pyASTPreprocess m opt fut syn en hook rec).1 = .error x ↔
        (emitAll hook rec ([], none) (wMod rr en opt fut (8 * astSize m + 64) m)).2 = some x) ∧
      (∀ t, (pyASTPreprocess m opt fut syn en hook rec).1 = .ok t →
        t = (foldMod (8 * astSize m + 64) m
              (preprocessInit opt fut syn false (fun _ _ => .ok) (fun _ => none))).1 ∧
        (syn = false → Clean (skipWalked fut) (modBody t)))

/-! ### The proof -/

structure Same (a b : PState) : Prop where
  en : b.enableWarnings = a.enableWarnings
  hk : b.warnHook = a.warnHook
  rk : b.recHook = a.recHook
  op : b.optimize = a.optimize
  fa : b.futureAnnotations = a.futureAnnotations
  sc : b.syntaxCheckOnly = a.syntaxCheckOnly
  fu : a.fuelOut = true → b.fuelOut = true
  so : a.stop = true → b.stop = true

theorem Same.refl (a : PState) : Same a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩

theorem Same.trans {a b c : PState} (x : Same a b) (y : Same b c) : Same a c :=
  ⟨y.en.trans x.en, y.hk.trans x.hk, y.rk.trans x.rk, y.op.trans x.op, y.fa.trans x.fa,
   y.sc.trans x.sc, fun h => y.fu (x.fu h), fun h => y.so (x.so h)⟩

theorem Same.false_of {a b : PState} (x : Same a b) (h : b.fuelOut = false) : a.fuelOut = false := by
  cases ha : a.fuelOut with
  | false => rfl
  | true => rw [x.fu ha] at h; exact h

theorem Same.stop_of {a b : PState} (x : Same a b) (h : b.stop = false) : a.stop = false := by
  cases ha : a.stop with
  | false => rfl
  | true => rw [x.so ha] at h; exact h

/-- The array holds the contexts `S`: `cf_finally_used` is their number and slot `used - k` holds
the `k`-th innermost. -/
def Rep (st : PState) (S : List Encl) : Prop :=
  st.cfUsed = S.length ∧ ∀ k, k < S.length → st.cfArr (S.length - k) = ctxOf (S.getD k .fin)

/-- A 0 is on its way up exactly when an exception is set. -/
def Inv (st : PState) : Prop := st.stop = st.err.isSome

def Out (a b : PState) (ws : List Ev) : Prop :=
  (b.warnings, b.err) = emitAll a.warnHook a.recHook (a.warnings, a.err) ws

theorem Out.nil (a : PState) : Out a a [] := rfl

theorem Out.trans {a b c : PState} {ws1 ws2 : List Ev} (h1 : Out a b ws1) (h2 : Out b c ws2)
    (hk : b.warnHook = a.warnHook) (rk : b.recHook = a.recHook) : Out a c (ws1 ++ ws2) := by
  unfold Out emitAll at *
  rw [List.foldl_append, ← h1]
  rw [hk, rk] at h2
  exact h2

theorem emitAll_some (hook : List Warn → Warn → WarnRes) (rec : List Ctor → Option PyExc)
    (w0 : List Warn) (e : PreErr) : ∀ ws, emitAll hook rec (w0, some e) ws = (w0, some e)
  | [] => rfl
  | _ :: ws => emitAll_some hook rec w0 e ws

theorem Out.self_of_err {b : PState} {e : PreErr} (h : b.err = some e) (ws : List Ev) :
    Out b b ws := by
  unfold Out
  rw [h, emitAll_some]

theorem err_of_inv {b : PState} (hi : Inv b) (hs : b.stop = true) : ∃ e, b.err = some e := by
  unfold Inv at hi
  cases he : b.err with
  | none => rw [hs, he] at hi; cases hi
  | some e => exact ⟨e, rfl⟩

theorem none_of_inv {b : PState} (hi : Inv b) (hs : b.stop = false) : b.err = none := by
  unfold Inv at hi
  cases he : b.err with
  | none => rfl
  | some e => rw [hs, he] at hi; cases hi

theorem cfw_out (kw : String) (loc : Loc) (st : PState) (h : st.err = none) :
    Out st (controlFlowInFinallyWarning kw loc st).1 [.warn (cfWarnOf kw loc)] := by
  unfold Out emitAll controlFlowInFinallyWarning
  rw [h]
  simp only [List.foldl, emitStep]
  cases st.warnHook st.warnings (cfWarnOf kw loc) <;> rfl

/-- `control_flow_in_finally_warning` returns 0 exactly when it leaves an exception set. -/
theorem cfw_err (kw : String) (loc : Loc) (st : PState) (h : st.err = none) :
    (controlFlowInFinallyWarning kw loc st).1.err.isSome = !(controlFlowInFinallyWarning kw loc st).2 := by
  unfold controlFlowInFinallyWarning
  dsimp only
  split <;> simp [h]

theorem beforeReturn_err (loc : Loc) (st : PState) (h : st.err = none) :
    (beforeReturn loc st).1.err.isSome = !(beforeReturn loc st).2 := by
  unfold beforeReturn
  split
  · dsimp only
    split
    · have := cfw_err "return" loc st h
      cases hr : (controlFlowInFinallyWarning "return" loc st).2 <;> simp_all
    · simp [h]
  · simp [h]

theorem beforeLoopExit_err (loc : Loc) (kw : String) (st : PState) (h : st.err = none) :
    (beforeLoopExit loc kw st).1.err.isSome = !(beforeLoopExit loc kw st).2 := by
  unfold beforeLoopExit
  split
  · dsimp only
    split
    · have := cfw_err kw loc st h
      cases hr : (controlFlowInFinallyWarning kw loc st).2 <;> simp_all
    · simp [h]
  · simp [h]

theorem preVisit_err (c : Ctor) (l : Option Loc) (st : PState) (h : st.err = none) :
    (preVisit c l st).2.err.isSome = !(preVisit c l st).1 := by
  unfold preVisit
  split
  · exact beforeReturn_err _ _ h
  · exact beforeLoopExit_err _ _ _ h
  · exact beforeLoopExit_err _ _ _ h
  · simp [h]

theorem shape_rep {st : PState} {S : List Encl} (h : Rep st S) (w : List Warn) (e : Option PreErr) :
    Rep { st with warnings := w, err := e } S := h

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

theorem preVisit_out (c : Ctor) (l : Option Loc) (st : PState) (S : List Encl) (h : Rep st S)
    (herr : st.err = none) :
    Out st (preVisit c l st).2 ((preW retImpl st.enableWarnings c l S).map Ev.warn) := by
  unfold preVisit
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
        ((if st.enableWarnings then (if rule then [cfWarnOf kw loc] else []) else []).map Ev.warn) := by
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
          simp only [↓reduceIte, List.map_cons, List.map_nil]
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

/-- `ENTER_RECURSIVE()` hands its step to the outside world, and returns 0 exactly when it leaves
an exception set. -/
theorem enter_out (c : Ctor) (st : PState) (herr : st.err = none) :
    Out st (enterRecursive c st).1 (enterPart c st.path) ∧
    (enterRecursive c st).1.err.isSome = !(enterRecursive c st).2 ∧
    (enterRecursive c st).1 = { st with err := (enterRecursive c st).1.err } := by
  unfold enterRecursive enterPart
  split
  · cases hr : st.recHook (c :: st.path) with
    | none =>
      refine ⟨?_, by simp [herr], rfl⟩
      unfold Out emitAll
      simp only [List.foldl, emitStep, herr, hr]
    | some e =>
      refine ⟨?_, rfl, rfl⟩
      unfold Out emitAll
      simp only [List.foldl, emitStep, herr, hr]
  · exact ⟨Out.nil st, by simp [herr], rfl⟩

theorem same_nodeEnter (c : Ctor) (l : Option Loc) (st : PState) : Same st (nodeEnter c l st).1 := by
  have hs : st.stop = true → (nodeEnter c l st).1.stop = true := fun h => by
    rw [nodeEnter_stop_mono c l st h]; exact h
  obtain ⟨w, e, b, p, h⟩ := nodeEnter_shape c l st
  rw [h] at hs ⊢
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, hs⟩

theorem rep_nodeEnter {st : PState} {S : List Encl} (h : Rep st S) (c : Ctor) (l : Option Loc) :
    Rep (nodeEnter c l st).1 S := by
  obtain ⟨w, e, b, p, he⟩ := nodeEnter_shape c l st
  rw [he]
  exact h

/-- What a node does before its children: its steps, the invariant, and the nodes it is in. -/
theorem nodeEnter_out (c : Ctor) (l : Option Loc) (st : PState) (S : List Encl) (hr : Rep st S)
    (hi : Inv st) :
    Out st (nodeEnter c l st).1 (preE retImpl st.enableWarnings c l S st.path) ∧
    Inv (nodeEnter c l st).1 ∧
    ((nodeEnter c l st).2 = true → (nodeEnter c l st).1.path = c :: st.path) := by
  by_cases hs : st.stop = true
  · rw [nodeEnter_stop_mono c l st hs]
    obtain ⟨e, he⟩ := err_of_inv hi hs
    exact ⟨Out.self_of_err he _, hi, fun h => by cases h⟩
  · have hs' : st.stop = false := by simpa using hs
    have herr := none_of_inv hi hs'
    obtain ⟨o1, e1, s1⟩ := enter_out c st herr
    unfold nodeEnter
    simp only [hs', Bool.false_eq_true, ↓reduceIte]
    cases he : (enterRecursive c st).2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [he] at e1
      refine ⟨?_, ?_, fun h => by cases h⟩
      · unfold preE
        obtain ⟨x, hx⟩ : ∃ x, (enterRecursive c st).1.err = some x := by
          cases h : (enterRecursive c st).1.err with
          | none => rw [h] at e1; cases e1
          | some x => exact ⟨x, rfl⟩
        exact Out.trans o1 (Out.self_of_err hx _) (by rw [s1]) (by rw [s1])
      · show true = _
        rw [e1]; rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [he] at e1
      have herr1 : (enterRecursive c st).1.err = none := by
        cases h : (enterRecursive c st).1.err with
        | none => rfl
        | some x => rw [h] at e1; cases e1
      have hst1 : { (enterRecursive c st).1 with path := c :: st.path } =
          { st with err := none, path := c :: st.path } := by
        rw [s1, herr1]
      have hrep : Rep { st with err := none, path := c :: st.path } S := hr
      have o2 := preVisit_out c l { st with err := none, path := c :: st.path } S hrep rfl
      have e2 := preVisit_err c l { st with err := none, path := c :: st.path } rfl
      obtain ⟨w2, er2, h2⟩ := preVisit_shape c l { st with err := none, path := c :: st.path }
      rw [hst1]
      have o12 : Out st (preVisit c l { st with err := none, path := c :: st.path }).2
          (preE retImpl st.enableWarnings c l S st.path) := by
        unfold preE
        have o1' : Out st { st with err := none, path := c :: st.path } (enterPart c st.path) := by
          unfold Out at o1 ⊢
          rw [s1, herr1] at o1
          exact o1
        exact Out.trans o1' o2 rfl rfl
      cases hp : (preVisit c l { st with err := none, path := c :: st.path }).1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [hp] at e2
        refine ⟨o12, ?_, fun h => by cases h⟩
        show true = _
        rw [e2]; rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hp] at e2
        refine ⟨o12, ?_, fun _ => by rw [h2]⟩
        show _ = _
        rw [e2, h2]
        exact hs'

theorem wSteps_set (rr : RetRule) (en : Bool) (opt : Int) (fut : Bool) (i : Nat) (v : Ast) :
    ∀ (f : Nat) (S : List Encl) (P : List Ctor) (rest : List Step) (fs : List Ast), i ∉ allIdx rest →
      wSteps rr en opt fut S P f rest (fs.set i v) = wSteps rr en opt fut S P f rest fs
  | 0, _, _, _, _, _ => by simp [wSteps]
  | _ + 1, _, _, [], _, _ => by simp [wSteps]
  | f + 1, S, P, s :: rest, fs, h => by
    cases s with
    | fld j =>
      simp only [allIdx, List.mem_cons, not_or] at h
      simp only [wSteps, getD_set_ne fs i j v (Ne.symm h.1),
        wSteps_set rr en opt fut i v f S P rest fs h.2]
    | body j =>
      simp only [allIdx, List.mem_cons, not_or] at h
      simp only [wSteps, getD_set_ne fs i j v (Ne.symm h.1),
        wSteps_set rr en opt fut i v f S P rest fs h.2]
    | ann j =>
      simp only [allIdx, List.mem_cons, not_or] at h
      simp only [wSteps, getD_set_ne fs i j v (Ne.symm h.1),
        wSteps_set rr en opt fut i v f S P rest fs h.2]
    | push a b c =>
      simp only [allIdx] at h
      simp only [wSteps, wSteps_set rr en opt fut i v f _ P rest fs h]
    | pop =>
      simp only [allIdx] at h
      simp only [wSteps, wSteps_set rr en opt fut i v f _ P rest fs h]

theorem foldBody_snd (f : Nat) (xs : List Ast) (st : PState) :
    (foldBody (f + 1) xs st).2 =
      (foldList f (if (getDocString xs).isSome && decide (st.optimize ≥ 2) then removeDocstring xs
        else xs) st).2 := by
  rw [foldBody]
  dsimp only
  split <;> (split <;> rfl)

theorem foldBody_fst (f : Nat) (xs : List Ast) (st : PState) :
    (foldBody (f + 1) xs st).1 =
      (let r := foldList f (if (getDocString xs).isSome && decide (st.optimize ≥ 2)
          then removeDocstring xs else xs) st
       if (!(if ((getDocString xs).isSome && decide (st.optimize ≥ 2)) = true then false
            else (getDocString xs).isSome) && (getDocString r.1).isSome) = true
       then hideDocstring r.1 else r.1) := by
  rw [foldBody]
  dsimp only
  split <;> split <;> rfl

/-- Every step keeps the fixed fields, and fuel once out stays out, a 0 once returned stays. -/
theorem same_all : ∀ f : Nat,
    (∀ e st, Same st (fold f e st).2) ∧ (∀ xs st, Same st (foldList f xs st).2) ∧
    (∀ xs st, Same st (foldBody f xs st).2) ∧ (∀ ss fs st, Same st (runSteps f ss fs st).2)
  | 0 => by
    have k : ∀ st : PState, Same st { st with fuelOut := true } :=
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id⟩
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
        have k1 := same_nodeEnter c l st
        split
        · exact ⟨k1.en, k1.hk, k1.rk, k1.op, k1.fa, k1.sc, k1.fu, k1.so⟩
        · have k := k1.trans (hS (visits c) fs (nodeEnter c l st).1)
          exact ⟨k.en, k.hk, k.rk, k.op, k.fa, k.sc, k.fu, k.so⟩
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
          exact (⟨rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩ : Same st (pushCfContext st a b c)).trans
            (hS _ _ _)
        | pop =>
          exact (⟨rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩ : Same st (popCfContext st)).trans (hS _ _ _)

/-- The four mutually recursive functions, together. -/
def PF (f : Nat) : Prop := ∀ (e : Ast) (st : PState) (S : List Encl), Rep st S → Inv st →
  (fold f e st).2.fuelOut = false →
    Rep (fold f e st).2 S ∧ Inv (fold f e st).2 ∧ (fold f e st).2.path = st.path ∧
    Out st (fold f e st).2
      (wFold retImpl st.enableWarnings st.optimize st.futureAnnotations S st.path f e)

def PL (f : Nat) : Prop := ∀ (xs : List Ast) (st : PState) (S : List Encl), Rep st S → Inv st →
  (foldList f xs st).2.fuelOut = false →
    Rep (foldList f xs st).2 S ∧ Inv (foldList f xs st).2 ∧ (foldList f xs st).2.path = st.path ∧
    Out st (foldList f xs st).2
      (wList retImpl st.enableWarnings st.optimize st.futureAnnotations S st.path f xs)

def PB (f : Nat) : Prop := ∀ (xs : List Ast) (st : PState) (S : List Encl), Rep st S → Inv st →
  (foldBody f xs st).2.fuelOut = false →
    Rep (foldBody f xs st).2 S ∧ Inv (foldBody f xs st).2 ∧ (foldBody f xs st).2.path = st.path ∧
    Out st (foldBody f xs st).2
      (wBody retImpl st.enableWarnings st.optimize st.futureAnnotations S st.path f xs)

def PS (f : Nat) : Prop := ∀ (ss : List Step) (fs : List Ast) (st : PState) (S : List Encl),
  Rep st S → Inv st → (allIdx ss).Nodup → (∀ s ∈ ss, oneHot s = true) →
  (runSteps f ss fs st).2.fuelOut = false →
    Rep (runSteps f ss fs st).2 (stackAfter ss S) ∧ Inv (runSteps f ss fs st).2 ∧
    (runSteps f ss fs st).2.path = st.path ∧
    Out st (runSteps f ss fs st).2
      (wSteps retImpl st.enableWarnings st.optimize st.futureAnnotations S st.path f ss fs)

theorem cf_zero : PF 0 ∧ PL 0 ∧ PB 0 ∧ PS 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e st _ _ _ h
    have e1 : (fold 0 e st).2.fuelOut = true := rfl
    rw [e1] at h; cases h
  · intro xs st _ _ _ h
    have e1 : (foldList 0 xs st).2.fuelOut = true := rfl
    rw [e1] at h; cases h
  · intro xs st _ _ _ h
    have e1 : (foldBody 0 xs st).2.fuelOut = true := rfl
    rw [e1] at h; cases h
  · intro ss fs st _ _ _ _ _ h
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
      Rep st S → Inv st → (i :: allIdx rest).Nodup → (∀ s ∈ rest, oneHot s = true) →
      (runSteps f rest (fs.set i (fold f x st).1) (fold f x st).2).2.fuelOut = false →
        Rep (runSteps f rest (fs.set i (fold f x st).1) (fold f x st).2).2 (stackAfter rest S) ∧
        Inv (runSteps f rest (fs.set i (fold f x st).1) (fold f x st).2).2 ∧
        (runSteps f rest (fs.set i (fold f x st).1) (fold f x st).2).2.path = st.path ∧
        Out st (runSteps f rest (fs.set i (fold f x st).1) (fold f x st).2).2
          (wFold retImpl st.enableWarnings st.optimize st.futureAnnotations S st.path f x ++
           wSteps retImpl st.enableWarnings st.optimize st.futureAnnotations S st.path f rest fs) := by
    intro x i rest fs st S hr hi hn ho hfu
    have hn' := List.nodup_cons.mp hn
    have k2 := sS rest (fs.set i (fold f x st).1) (fold f x st).2
    obtain ⟨r1, i1, p1, o1⟩ := hF x st S hr hi (k2.false_of hfu)
    have k1 := sF x st
    obtain ⟨r2, i2, p2, o2⟩ := hS rest (fs.set i (fold f x st).1) (fold f x st).2 S r1 i1 hn'.2 ho hfu
    rw [k1.en, k1.op, k1.fa, p1, wSteps_set _ _ _ _ i _ f S st.path rest fs hn'.1] at o2
    exact ⟨r2, i2, p2.trans p1, Out.trans o1 o2 k1.hk k1.rk⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e st S hr hi hfu
    cases e with
    | node c fs l =>
      rw [fold_node_eq] at hfu ⊢
      obtain ⟨o1, i1, p1⟩ := nodeEnter_out c l st S hr hi
      have r1 := rep_nodeEnter hr c l
      have k1 := same_nodeEnter c l st
      split
      · rename_i hn
        have hst := nodeEnter_stop c l st (by simpa using hn)
        obtain ⟨x, hx⟩ := err_of_inv i1 hst
        refine ⟨r1, i1, rfl, ?_⟩
        simp only [wFold]
        exact Out.trans o1 (Out.self_of_err hx _) k1.hk k1.rk
      · rename_i hn
        have hN : (nodeEnter c l st).2 = true := by simpa using hn
        split at hfu
        · exact absurd hN (by simpa using (by assumption : (!(nodeEnter c l st).2) = true))
        have hfu' : (runSteps f (visits c) fs (nodeEnter c l st).1).2.fuelOut = false := hfu
        obtain ⟨r2, i2, p2, o2⟩ := hS (visits c) fs (nodeEnter c l st).1 S r1 i1 (visits_nodup c)
          (visits_oneHot c) hfu'
        rw [visits_balanced] at r2
        rw [k1.en, k1.op, k1.fa, p1 hN] at o2
        refine ⟨r2, i2, rfl, ?_⟩
        simp only [wFold]
        exact Out.trans o1 o2 k1.hk k1.rk
    | seq xs => exact hL xs st S hr hi hfu
    | null => exact ⟨hr, hi, rfl, Out.nil st⟩
    | ident _ => exact ⟨hr, hi, rfl, Out.nil st⟩
    | str _ => exact ⟨hr, hi, rfl, Out.nil st⟩
    | int _ => exact ⟨hr, hi, rfl, Out.nil st⟩
    | const _ => exact ⟨hr, hi, rfl, Out.nil st⟩
    | tok _ => exact ⟨hr, hi, rfl, Out.nil st⟩
  · intro xs st S hr hi hfu
    cases xs with
    | nil => exact ⟨hr, hi, rfl, Out.nil st⟩
    | cons x xs =>
      have k2 := sL xs (fold f x st).2
      obtain ⟨r1, i1, p1, o1⟩ := hF x st S hr hi (k2.false_of hfu)
      have k1 := sF x st
      obtain ⟨r2, i2, p2, o2⟩ := hL xs _ S r1 i1 hfu
      rw [k1.en, k1.op, k1.fa, p1] at o2
      exact ⟨r2, i2, p2.trans p1, Out.trans o1 o2 k1.hk k1.rk⟩
  · intro xs st S hr hi hfu
    rw [foldBody_snd] at hfu ⊢
    exact hL _ st S hr hi hfu
  · intro ss fs st S hr hi hn ho hfu
    cases ss with
    | nil => exact ⟨hr, hi, rfl, Out.nil st⟩
    | cons s rest =>
      have ho' : ∀ s ∈ rest, oneHot s = true := fun s hs => ho s (List.mem_cons_of_mem _ hs)
      cases s with
      | fld i => exact cont (fs.getD i .null) i rest fs st S hr hi hn ho' hfu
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
          obtain ⟨r1, i1, p1, o1⟩ := hB xs st S hr hi (k2.false_of hfu)
          have k1 := sB xs st
          obtain ⟨r2, i2, p2, o2⟩ := hS rest _ _ S r1 i1 hn'.2 ho' hfu
          rw [k1.en, k1.op, k1.fa, p1, wSteps_set _ _ _ _ i _ f S st.path rest fs hn'.1] at o2
          exact ⟨r2, i2, p2.trans p1, Out.trans o1 o2 k1.hk k1.rk⟩
        | node c fs' l => exact cont _ i rest fs st S hr hi hn ho'
        | null => exact cont _ i rest fs st S hr hi hn ho'
        | ident _ => exact cont _ i rest fs st S hr hi hn ho'
        | str _ => exact cont _ i rest fs st S hr hi hn ho'
        | int _ => exact cont _ i rest fs st S hr hi hn ho'
        | const _ => exact cont _ i rest fs st S hr hi hn ho'
        | tok _ => exact cont _ i rest fs st S hr hi hn ho'
      | ann i =>
        have hn' := List.nodup_cons.mp hn
        revert hfu
        rw [runSteps]
        dsimp only
        simp only [wSteps]
        by_cases hfa : st.futureAnnotations = true
        · simp only [if_pos hfa]
          intro hfu
          exact hS rest fs st S hr hi hn'.2 ho' hfu
        · simp only [if_neg hfa]
          exact cont _ i rest fs st S hr hi hn ho'
      | push a b c =>
        exact hS rest fs (pushCfContext st a b c) (enclOf a b c :: S)
          (rep_push hr a b c (ho _ (List.mem_cons_self ..))) hi hn ho' hfu
      | pop => exact hS rest fs (popCfContext st) S.tail (rep_pop hr) hi hn ho' hfu

theorem cf_all (f : Nat) : PF f ∧ PL f ∧ PB f ∧ PS f := by
  induction f with
  | zero => exact cf_zero
  | succ f ih => exact cf_succ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

theorem mod_out (fuel : Nat) (m : Ast) (st : PState) (hr : Rep st []) (hi : Inv st)
    (hp : st.path = []) (hfu : (foldMod fuel m st).2.fuelOut = false) :
    Inv (foldMod fuel m st).2 ∧ Out st (foldMod fuel m st).2
      (wMod retImpl st.enableWarnings st.optimize st.futureAnnotations fuel m) := by
  revert hfu
  unfold foldMod wMod
  split
  · intro hfu
    obtain ⟨_, i, _, o⟩ := (cf_all fuel).2.2.1 _ st [] hr hi hfu
    rw [hp] at o
    exact ⟨i, o⟩
  · intro hfu
    obtain ⟨_, i, _, o⟩ := (cf_all fuel).2.1 _ st [] hr hi hfu
    rw [hp] at o
    exact ⟨i, o⟩
  · intro hfu
    obtain ⟨_, i, _, o⟩ := (cf_all fuel).1 _ st [] hr hi hfu
    rw [hp] at o
    exact ⟨i, o⟩
  · rename_i h1 h2 h3
    intro _
    refine ⟨hi, ?_⟩
    split
    · exact absurd rfl (h1 _ _ _)
    · exact absurd rfl (h2 _ _)
    · exact absurd rfl (h3 _ _)
    · exact Out.nil st

/-! ### The tree: warnings and the recursion check change nothing in it -/

/-- A run `a` beside the run `b` with warnings off and the stack limit never reached. -/
structure QRel (a b : PState) : Prop where
  op : b.optimize = a.optimize
  fa : b.futureAnnotations = a.futureAnnotations
  sc : b.syntaxCheckOnly = a.syntaxCheckOnly
  fu : b.fuelOut = a.fuelOut
  en : b.enableWarnings = false
  rk : ∀ p, b.recHook p = none
  bs : b.stop = false

theorem foldConst_congr {a b : PState} (h : b.syntaxCheckOnly = a.syntaxCheckOnly) :
    ∀ f e, foldConst b f e = foldConst a f e := by
  intro f
  induction f with
  | zero => intro e; rfl
  | succ f ih =>
    intro e
    simp only [foldConst, h, ih]

theorem foldMatchValue_congr {a b : PState} (h : b.syntaxCheckOnly = a.syntaxCheckOnly) (f : Nat)
    (e : Ast) : foldMatchValue b f e = foldMatchValue a f e := by
  unfold foldMatchValue
  rw [foldConst_congr h]

theorem postFold_congr {a b : PState} (h1 : b.syntaxCheckOnly = a.syntaxCheckOnly)
    (h2 : b.optimize = a.optimize) (f : Nat) (c : Ctor) (fs : List Ast) (l : Option Loc) :
    postFold b c (mappingKeys b f c fs) l = postFold a c (mappingKeys a f c fs) l := by
  have hfun : foldMatchValue b = foldMatchValue a :=
    funext fun f => funext fun e => foldMatchValue_congr h1 f e
  have hm : mappingKeys b f c fs = mappingKeys a f c fs := by
    unfold mappingKeys
    rw [hfun]
  rw [hm]
  unfold postFold foldBinop
  simp only [h1, h2]

theorem enterRecursive_q {b : PState} (h : ∀ p, b.recHook p = none) (c : Ctor) :
    enterRecursive c b = (b, true) := by
  unfold enterRecursive
  split
  · simp only [h]
  · rfl

theorem preVisit_q {b : PState} (h : b.enableWarnings = false) (c : Ctor) (l : Option Loc) :
    preVisit c l b = (true, b) := by
  unfold preVisit
  split <;> simp [beforeReturn, beforeLoopExit, h]

theorem nodeEnter_q {b : PState} (q : ∀ p, b.recHook p = none) (he : b.enableWarnings = false)
    (hs : b.stop = false) (c : Ctor) (l : Option Loc) :
    nodeEnter c l b = ({ b with path := c :: b.path }, true) := by
  have h1 : enterRecursive c b = (b, true) := enterRecursive_q q c
  have h2 : preVisit c l { b with path := c :: b.path } = (true, { b with path := c :: b.path }) :=
    preVisit_q (b := { b with path := c :: b.path }) he c l
  unfold nodeEnter
  rw [h1]
  dsimp only
  rw [h2]
  simp [hs]

def QF (f : Nat) : Prop := ∀ (e : Ast) (a b : PState), QRel a b → (fold f e a).2.stop = false →
  (fold f e b).1 = (fold f e a).1 ∧ QRel (fold f e a).2 (fold f e b).2

def QL (f : Nat) : Prop := ∀ (xs : List Ast) (a b : PState), QRel a b →
  (foldList f xs a).2.stop = false →
  (foldList f xs b).1 = (foldList f xs a).1 ∧ QRel (foldList f xs a).2 (foldList f xs b).2

def QB (f : Nat) : Prop := ∀ (xs : List Ast) (a b : PState), QRel a b →
  (foldBody f xs a).2.stop = false →
  (foldBody f xs b).1 = (foldBody f xs a).1 ∧ QRel (foldBody f xs a).2 (foldBody f xs b).2

def QS (f : Nat) : Prop := ∀ (ss : List Step) (fs : List Ast) (a b : PState), QRel a b →
  (runSteps f ss fs a).2.stop = false →
  (runSteps f ss fs b).1 = (runSteps f ss fs a).1 ∧
    QRel (runSteps f ss fs a).2 (runSteps f ss fs b).2

theorem q_zero : QF 0 ∧ QL 0 ∧ QB 0 ∧ QS 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e a b q _
    exact ⟨rfl, ⟨q.op, q.fa, q.sc, rfl, q.en, q.rk, q.bs⟩⟩
  · intro xs a b q _
    exact ⟨rfl, ⟨q.op, q.fa, q.sc, rfl, q.en, q.rk, q.bs⟩⟩
  · intro xs a b q _
    exact ⟨rfl, ⟨q.op, q.fa, q.sc, rfl, q.en, q.rk, q.bs⟩⟩
  · intro ss fs a b q _
    exact ⟨rfl, ⟨q.op, q.fa, q.sc, rfl, q.en, q.rk, q.bs⟩⟩

theorem q_succ {f : Nat} (hF : QF f) (hL : QL f) (hB : QB f) (hS : QS f) :
    QF (f + 1) ∧ QL (f + 1) ∧ QB (f + 1) ∧ QS (f + 1) := by
  obtain ⟨sF, sL, sB, sS⟩ := same_all f
  have qL : QL (f + 1) := by
    intro xs a b q hst
    cases xs with
    | nil => exact ⟨rfl, q⟩
    | cons x xs =>
      have k2 := sL xs (fold f x a).2
      obtain ⟨t1, q1⟩ := hF x a b q (k2.stop_of hst)
      obtain ⟨t2, q2⟩ := hL xs _ _ q1 hst
      show (fold f x b).1 :: (foldList f xs (fold f x b).2).1 =
        (fold f x a).1 :: (foldList f xs (fold f x a).2).1 ∧ _
      rw [t1, t2]
      exact ⟨rfl, q2⟩
  refine ⟨?_, qL, ?_, ?_⟩
  · intro e a b q hst
    cases e with
    | node c fs l =>
      have ea := fold_node_eq f c fs l a
      have eb := fold_node_eq f c fs l b
      rw [ea] at hst
      rw [ea, eb, nodeEnter_q q.rk q.en q.bs c l]
      by_cases hn : (nodeEnter c l a).2 = true
      · simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst ⊢
        obtain ⟨w, er, bb, pp, hsh⟩ := nodeEnter_shape c l a
        have q1 : QRel (nodeEnter c l a).1 { b with path := c :: b.path } := by
          rw [hsh]
          exact ⟨q.op, q.fa, q.sc, q.fu, q.en, q.rk, q.bs⟩
        obtain ⟨t, q2⟩ := hS (visits c) fs _ _ q1 hst
        rw [t, postFold_congr q2.sc q2.op]
        exact ⟨rfl, ⟨q2.op, q2.fa, q2.sc, q2.fu, q2.en, q2.rk, q2.bs⟩⟩
      · have hn' : (nodeEnter c l a).2 = false := by simpa using hn
        simp only [hn', Bool.not_false, ↓reduceIte] at hst
        rw [nodeEnter_stop c l a hn'] at hst
        cases hst
    | seq xs =>
      obtain ⟨t, q1⟩ := hL xs a b q hst
      show Ast.seq (foldList f xs b).1 = Ast.seq (foldList f xs a).1 ∧ _
      rw [t]
      exact ⟨rfl, q1⟩
    | null => exact ⟨rfl, q⟩
    | ident _ => exact ⟨rfl, q⟩
    | str _ => exact ⟨rfl, q⟩
    | int _ => exact ⟨rfl, q⟩
    | const _ => exact ⟨rfl, q⟩
    | tok _ => exact ⟨rfl, q⟩
  · intro xs a b q hst
    have hsn : (foldList f (if (getDocString xs).isSome && decide (a.optimize ≥ 2)
        then removeDocstring xs else xs) a).2.stop = false := by
      rw [← foldBody_snd]; exact hst
    obtain ⟨t, q1⟩ := hL _ a b q hsn
    refine ⟨?_, ?_⟩
    · rw [foldBody_fst, foldBody_fst, q.op]
      dsimp only
      rw [t]
    · rw [foldBody_snd, foldBody_snd, q.op]
      exact q1
  · intro ss fs a b q hst
    cases ss with
    | nil => exact ⟨rfl, q⟩
    | cons s rest =>
      revert hst
      rw [runSteps]
      cases s with
      | fld i =>
        dsimp only
        intro hst
        have k2 := sS rest (fs.set i (fold f (fs.getD i .null) a).1) (fold f (fs.getD i .null) a).2
        obtain ⟨t1, q1⟩ := hF (fs.getD i .null) a b q (k2.stop_of hst)
        rw [t1]
        exact hS rest _ _ _ q1 hst
      | body i =>
        dsimp only
        split
        · rename_i xs _
          intro hst
          have k2 := sS rest (fs.set i (.seq (foldBody f xs a).1)) (foldBody f xs a).2
          obtain ⟨t1, q1⟩ := hB xs a b q (k2.stop_of hst)
          rw [t1]
          exact hS rest _ _ _ q1 hst
        · intro hst
          have k2 := sS rest (fs.set i (fold f (fs.getD i .null) a).1) (fold f (fs.getD i .null) a).2
          obtain ⟨t1, q1⟩ := hF (fs.getD i .null) a b q (k2.stop_of hst)
          rw [t1]
          exact hS rest _ _ _ q1 hst
      | ann i =>
        dsimp only
        rw [q.fa]
        split
        · exact hS rest fs a b q
        · intro hst
          have k2 := sS rest (fs.set i (fold f (fs.getD i .null) a).1) (fold f (fs.getD i .null) a).2
          obtain ⟨t1, q1⟩ := hF (fs.getD i .null) a b q (k2.stop_of hst)
          rw [t1]
          exact hS rest _ _ _ q1 hst
      | push x y z =>
        exact hS rest fs _ _ ⟨q.op, q.fa, q.sc, q.fu, q.en, q.rk, q.bs⟩
      | pop =>
        exact hS rest fs _ _ ⟨q.op, q.fa, q.sc, q.fu, q.en, q.rk, q.bs⟩

theorem q_all (f : Nat) : QF f ∧ QL f ∧ QB f ∧ QS f := by
  induction f with
  | zero => exact q_zero
  | succ f ih => exact q_succ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

theorem mod_q (fuel : Nat) (m : Ast) (a b : PState) (q : QRel a b)
    (hst : (foldMod fuel m a).2.stop = false) :
    (foldMod fuel m b).1 = (foldMod fuel m a).1 ∧ QRel (foldMod fuel m a).2 (foldMod fuel m b).2 := by
  revert hst
  unfold foldMod
  split
  · intro hst
    obtain ⟨t, q1⟩ := (q_all fuel).2.2.1 _ a b q hst
    dsimp only
    rw [t]; exact ⟨rfl, q1⟩
  · intro hst
    obtain ⟨t, q1⟩ := (q_all fuel).2.1 _ a b q hst
    dsimp only
    rw [t]; exact ⟨rfl, q1⟩
  · intro hst
    obtain ⟨t, q1⟩ := (q_all fuel).1 _ a b q hst
    dsimp only
    rw [t]; exact ⟨rfl, q1⟩
  · intro _
    exact ⟨rfl, q⟩

theorem cfWarnings_proven : CfWarnings retImpl := by
  intro m opt fut syn en hook rec hne
  have hr : Rep (preprocessInit opt fut syn en hook rec) [] := ⟨rfl, fun k hk => by simp at hk⟩
  have hi : Inv (preprocessInit opt fut syn en hook rec) := rfl
  unfold pyASTPreprocess at hne ⊢
  dsimp only at hne ⊢
  cases hf : (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.fuelOut with
  | true => simp [hf] at hne
  | false =>
    obtain ⟨iF, o⟩ := mod_out (8 * astSize m + 64) m _ hr hi rfl hf
    have o' : ((foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.warnings,
        (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.err) =
        emitAll hook rec ([], none) (wMod retImpl en opt fut (8 * astSize m + 64) m) := o
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← o']
    refine ⟨rfl, ?_, ?_⟩
    · intro x
      unfold Inv at iF
      rw [iF]
      cases (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.err <;> simp
    · intro t ht
      cases hs : (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.stop with
      | true => simp [hs] at ht
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ht
        subst ht
        obtain ⟨t1, q1⟩ := mod_q (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)
          (preprocessInit opt fut syn false (fun _ _ => .ok) (fun _ => none))
          ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩ hs
        refine ⟨t1.symm, fun hsyn => ?_⟩
        rw [← t1]
        exact foldReachesWalked_proven _ _ m hsyn (q1.fu.trans hf) q1.bs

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
      (fun _ _ => .ok) (fun _ => none)).1 = false := by decide +kernel
  have hne : (pyASTPreprocess returnInLoopInFinally 0 false false true (fun _ _ => .ok)
      (fun _ => none)).1 ≠ .error .modelFuel := by
    intro he
    rw [he] at hb
    cases hb
  have h1 := (h returnInLoopInFinally 0 false false true (fun _ _ => .ok) (fun _ => none) hne).1
  have h2 : (pyASTPreprocess returnInLoopInFinally 0 false false true (fun _ _ => .ok)
      (fun _ => none)).2.length = 0 := by decide +kernel
  have h3 : (emitAll (fun _ _ => .ok) (fun _ => none) ([], none)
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
