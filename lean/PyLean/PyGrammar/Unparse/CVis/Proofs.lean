import PyLean.PyGrammar.Unparse.CVis.Spec

/-! Each body of Python/ast_unparse.c does the actions given for it. -/

namespace PyLean.PyGrammar.Unparse.CVis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise bind_run pure_run raise_run)

section
variable {σ R E S α β : Type} (W : World σ R E S) (w : R)

/-- Primitive calls to `run`, and everything into one. -/
local macro "acts" "[" fs:ident,* "]" : tactic =>
  `(tactic| simp only [$[$fs:ident],*, wchar_run, wutf8_run, wstr_run, expr_run, elem_run, const_run, sysError_run, strIf_run,
    ← run_nil (W := W) (w := w), run_bind, run_bind', jm_assoc, jm_pure_bind])

local macro "acts0" : tactic =>
  `(tactic| simp only [wchar_run, wutf8_run, wstr_run, expr_run, elem_run, const_run, sysError_run, strIf_run,
    ← run_nil (W := W) (w := w), run_bind, run_bind', jm_assoc, jm_pure_bind])

theorem paren_eq (c : Prop) [Decidable c] (as : List (Act E S)) :
    (if decide c = true then [Act.text "("] else []) ++ (as ++ (if decide c = true then [Act.text ")"] else [])) = paren c as := by
  by_cases h : c <;> simp [paren, h]

theorem boolop_run (op : Int) (vs : List E) (l : Int) : aBoolop W w op vs l = run W w (boolopActs op vs l) := by
  have h (t : String) (pr : Int) : (cfor vs.length fun i => do
      strIf W w (decide (i > 0)) t
      W.expr w (← get vs i) pr) = run W w (sepBy t (vs.map fun e => [.expr e pr])) :=
    cfor_sep W w t vs (fun i => do W.expr w (← get vs i) pr) _ fun i hi => by rw [get_eq _ _ hi, jm_pure_bind, expr_run]
  unfold aBoolop boolopActs
  by_cases h1 : op = 1
  · subst h1
    simp only [beq_self_eq_true, ite_true, h]; simp only [strIf_run, run_bind, ← paren_eq]; rfl
  · simp only [beq_eq_false_iff_ne.2 h1, Bool.false_eq_true, ite_false, h1, h]; simp only [strIf_run, run_bind, ← paren_eq]; rfl

theorem binop_run (a : E) (op : Int) (b : E) (l : Int) : aBinop W w a op b l = run W w (binopActs a op b l) := by
  unfold aBinop binopActs
  rcases Classical.em (op ∈ binTable.map (·.1)) with h | h
  · simp only [binTable, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [binSwitch, binTable, List.lookup, strIf_run, wutf8_run, expr_run, run_bind, ← paren_eq]; rfl
  · have h2 : binSwitch op = none := by
      unfold binSwitch; split <;> first | rfl | (exact absurd (by decide) h)
    have h3 : binTable.lookup op = none := by
      rw [List.lookup_eq_none_iff]; intro p hp
      simp only [beq_eq_false_iff_ne, ne_eq, bne_iff_ne]; intro e; exact h (e ▸ List.mem_map_of_mem hp)
    rw [h2, h3]; exact sysError_run W w _
theorem unaryop_run (op : Int) (a : E) (l : Int) : aUnaryop W w op a l = run W w (unaryopActs op a l) := by
  unfold aUnaryop unaryopActs
  rcases Classical.em (op ∈ unTable.map (·.1)) with h | h
  · simp only [unTable, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
    · simp only [unTable, List.lookup, strIf_run, wutf8_run, expr_run, run_bind, ← paren_eq]; rfl
  · have h3 : unTable.lookup op = none := by
      rw [List.lookup_eq_none_iff]; intro p hp
      simp only [beq_eq_false_iff_ne, ne_eq, bne_iff_ne]; intro e; exact h (e ▸ List.mem_map_of_mem hp)
    rw [h3]
    split <;> first | exact sysError_run W w _ | (exact absurd (by decide) h)

theorem arg_run (a : Arg E S) : aArg W w a = run W w (argActs a) := by
  unfold aArg argActs
  cases a.annotation <;> acts [optActs] <;> rfl

theorem isEmpty_append' (a b : List α) : (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by cases a <;> simp
theorem isEmpty_zipIdx' (a : List α) (i : Nat) : (a.zipIdx i).isEmpty = a.isEmpty := by cases a <;> rfl

theorem posPass_run (a : Args E S) (i : Nat) (hi : i < (a.posonlyargs ++ a.args).length) : posPass W w a i =
    run W w (argActs (a.posonlyargs ++ a.args)[i] ++ dfltActs (dflt a.defaults (a.posonlyargs ++ a.args).length i) ++
      if i + 1 = a.posonlyargs.length then [.text ", /"] else []) := by
  have h1 : posArg W w a i = run W w (argActs (a.posonlyargs ++ a.args)[i]) := by
    unfold posArg
    by_cases h : i < a.posonlyargs.length
    · simp only [h, ite_true, get_eq _ _ h, jm_pure_bind, arg_run, List.getElem_append_left h]
    · have h2 : i - a.posonlyargs.length < a.args.length := by rw [List.length_append] at hi; omega
      simp only [h, ite_false, get_eq _ _ h2, jm_pure_bind, arg_run, List.getElem_append_right (Nat.le_of_not_lt h)]
  have h2 : posDefault W w a i = run W w (dfltActs (dflt a.defaults (a.posonlyargs ++ a.args).length i)) := by
    rw [List.length_append] at hi ⊢
    unfold posDefault dflt
    by_cases h : a.posonlyargs.length + a.args.length ≤ i + a.defaults.length
    · have h3 : ((i : Int) - a.posonlyargs.length - a.args.length + a.defaults.length).toNat =
        i + a.defaults.length - (a.posonlyargs.length + a.args.length) := by omega
      have h4 : i + a.defaults.length - (a.posonlyargs.length + a.args.length) < a.defaults.length := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, h3, get_eq _ _ h4, List.getElem?_eq_getElem h4]
      acts [dfltActs, optActs]; try rfl
    · rw [ite_eq_right (by omega), ite_eq_right h]; rfl
  unfold posPass
  rw [h1, h2]
  acts0
  by_cases h : i + 1 = a.posonlyargs.length
  · have : a.posonlyargs.length ≠ 0 := by omega
    simp [h, this]
  · simp [h]
theorem kwPass_run (a : Args E S) (i : Nat) (hi : i < a.kwonlyargs.length) : kwPass W w a i =
    run W w (argActs a.kwonlyargs[i] ++ dfltActs (dflt a.kwDefaults a.kwonlyargs.length i).join) := by
  have h2 : kwDefault W w a i = run W w (dfltActs (dflt a.kwDefaults a.kwonlyargs.length i).join) := by
    unfold kwDefault dflt
    by_cases h : a.kwonlyargs.length ≤ i + a.kwDefaults.length
    · have h3 : ((i : Int) - a.kwonlyargs.length + a.kwDefaults.length).toNat = i + a.kwDefaults.length - a.kwonlyargs.length := by omega
      have h4 : i + a.kwDefaults.length - a.kwonlyargs.length < a.kwDefaults.length := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, h3, get_eq _ _ h4, List.getElem?_eq_getElem h4]
      cases a.kwDefaults[i + a.kwDefaults.length - a.kwonlyargs.length]
      · rfl
      · acts [dfltActs, optActs, Option.join]; try rfl
    · rw [ite_eq_right (by omega), ite_eq_right h]; rfl
  unfold kwPass
  rw [h2, get_eq _ _ hi, jm_pure_bind, arg_run, run_bind]

theorem args_run (a : Args E S) : aArgs W w a = run W w (argsActs a) := by
  unfold aArgs argsActs argParts
  rw [← List.length_append, cforB_items W w ", " (a.posonlyargs ++ a.args) _ (fun i x => argActs x ++
    dfltActs (dflt a.defaults (a.posonlyargs ++ a.args).length i) ++ if i + 1 = a.posonlyargs.length then [.text ", /"] else []) true
    (posPass_run W w a), ← commas_sepBy]
  simp only [jm_assoc, jm_pure_bind, commas_append, run_append, Bool.true_and]
  congr 1; funext _
  have hs (b : Bool) : starPart W w a b = (run W w (commas ", " b (starActs a)) >>= fun _ => pure (b && (starActs a).isEmpty)) := by
    unfold starPart starActs
    rcases a with ⟨po, ar, va, kw, kd, ka, ds⟩
    cases va <;> cases kw <;> cases b <;> simp [arg_run, strIf_run, wutf8_run, commas, run_nil, run_bind', jm_assoc, run_bind, jm_pure_bind]
  rw [hs]
  simp only [jm_assoc, jm_pure_bind]
  rw [cforB_items W w ", " a.kwonlyargs _ (fun i x => argActs x ++ dfltActs (dflt a.kwDefaults a.kwonlyargs.length i).join) _ (kwPass_run W w a)]
  simp only [jm_assoc, jm_pure_bind, isEmpty_append', List.isEmpty_map, isEmpty_zipIdx', Bool.and_assoc, Bool.true_and]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
  cases a.kwarg with
  | none => rfl
  | some k =>
    simp only [arg_run, strIf_run, wutf8_run, run_bind, commas, List.append_nil, List.singleton_append]
    congr 2
    cases a.posonlyargs.isEmpty <;> cases a.args.isEmpty <;> cases (starActs a).isEmpty <;> cases a.kwonlyargs.isEmpty <;> rfl

theorem lambda_run (a : Args E S) (b : E) (l : Int) : aLambda W w a b l = run W w (lambdaActs a b l) := by
  have h : (a.args.length + a.posonlyargs.length != 0) = !decide (a.args = [] ∧ a.posonlyargs = []) := by
    cases a.args <;> cases a.posonlyargs <;> simp
  unfold aLambda lambdaActs
  rw [args_run, h, ← paren_eq]
  acts0
  by_cases h2 : a.args = [] ∧ a.posonlyargs = [] <;> simp [h2]
theorem ifexp_run (t b o : E) (l : Int) : aIfexp W w t b o l = run W w (ifexpActs t b o l) := by
  unfold aIfexp ifexpActs
  rw [← paren_eq]; acts0; rfl

theorem dict_run (ks : List (Option E)) (vs : List E) (h : ks.length = vs.length) : aDict W w ks vs = run W w (dictActs ks vs) := by
  have hl : vs.length = (ks.zip vs).length := by simp [h]
  unfold aDict dictActs
  rw [hl, cfor_sep W w ", " (ks.zip vs) (dictPass W w ks vs) dictItem]
  · acts0; simp
  · intro i hi
    have h1 : i < ks.length := by simp at hi; omega
    have h2 : i < vs.length := by omega
    rw [dictPass, get_eq _ _ h1, get_eq _ _ h2, List.getElem_zip, jm_pure_bind]
    cases ks[i] <;> simp only [dictItem] <;> acts0 <;> rfl
theorem elts_run (xs : List E) : elts W w xs = run W w (eltsActs xs) :=
  cfor_sep W w ", " xs (fun i => do W.expr w (← get xs i) prTest) _ fun i hi => by rw [get_eq _ _ hi, jm_pure_bind, expr_run]
theorem set_run (xs : List E) : aSet W w xs = run W w (.chr 123 :: eltsActs xs ++ [.chr 125]) := by
  unfold aSet; rw [elts_run]; acts0; simp
theorem list_run (xs : List E) : aList W w xs = run W w (.chr 91 :: eltsActs xs ++ [.chr 93]) := by
  unfold aList; rw [elts_run]; acts0; simp
theorem tuple_run (xs : List E) (l : Int) : aTuple W w xs l = run W w (tupleActs xs l) := by
  unfold aTuple tupleActs
  rw [elts_run]
  match xs with
  | [] => exact wutf8_run W w _
  | [x] =>
    show (do
      strIf W w (decide (l > prTuple)) "("
      run W w (eltsActs [x])
      strIf W w true ","
      strIf W w (decide (l > prTuple)) ")" : JM σ S Unit) = run W w (paren (l > prTuple) _)
    rw [← paren_eq]; acts0; simp [eltsActs, sepBy, List.intercalate]
  | x :: y :: xs =>
    show (do
      strIf W w (decide (l > prTuple)) "("
      run W w (eltsActs (x :: y :: xs))
      strIf W w false ","
      strIf W w (decide (l > prTuple)) ")" : JM σ S Unit) = run W w (paren (l > prTuple) (eltsActs (x :: y :: xs)))
    rw [← paren_eq]; acts0; simp

theorem comp_run (g : Comp E) : aComprehension W w g = run W w (compActs g) := by
  unfold aComprehension compActs
  rw [cfor_flat W w g.ifs _ (fun e => [.text " if ", .expr e prOr])]
  · acts0; rfl
  · intro i hi; rw [get_eq _ _ hi, jm_pure_bind]; acts0; rfl
theorem comps_run (gs : List (Comp E)) : aComprehensions W w gs = run W w (gs.flatMap compActs) :=
  cfor_flat W w gs _ compActs fun i hi => by rw [get_eq _ _ hi, jm_pure_bind, comp_run]
theorem genexp_run (x : E) (gs : List (Comp E)) : aGenexp W w x gs = run W w (genActs 40 41 x gs) := by
  unfold aGenexp genActs; rw [comps_run]; acts0; simp
theorem listcomp_run (x : E) (gs : List (Comp E)) : aListcomp W w x gs = run W w (genActs 91 93 x gs) := by
  unfold aListcomp genActs; rw [comps_run]; acts0; simp
theorem setcomp_run (x : E) (gs : List (Comp E)) : aSetcomp W w x gs = run W w (genActs 123 125 x gs) := by
  unfold aSetcomp genActs; rw [comps_run]; acts0; simp
theorem dictcomp_run (k : E) (v : Option E) (gs : List (Comp E)) : aDictcomp W w k v gs = run W w (dictcompActs k v gs) := by
  unfold aDictcomp dictcompActs; rw [comps_run]; cases v <;> simp only [] <;> acts0 <;> simp

theorem cmpSwitch_eq (op : Int) : cmpSwitch op = CVis.cmpTable.lookup op := by
  rcases Classical.em (op ∈ CVis.cmpTable.map (·.1)) with h | h
  · simp only [CVis.cmpTable, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have h3 : CVis.cmpTable.lookup op = none := by
      rw [List.lookup_eq_none_iff]; intro p hp
      simp only [beq_eq_false_iff_ne, ne_eq, bne_iff_ne]; intro e; exact h (e ▸ List.mem_map_of_mem hp)
    rw [h3]; unfold cmpSwitch; split <;> first | rfl | (exact absurd (by decide) h)
theorem compare_run (a : E) (ops : List Int) (cs : List E) (l : Int) (h : ops.length = cs.length) :
    aCompare W w a ops cs l = run W w (compareActs a ops cs l) := by
  have hl : cs.length = (ops.zip cs).length := by simp [h]
  unfold aCompare compareActs
  rw [hl, cfor_flat W w (ops.zip cs) _ cmpItem]
  · rw [← paren_eq]; acts0; rfl
  · intro i hi
    have h1 : i < ops.length := by simp at hi; omega
    have h2 : i < cs.length := by omega
    rw [get_eq _ _ h1, get_eq _ _ h2, List.getElem_zip, jm_pure_bind, cmpSwitch_eq, cmpItem]
    cases CVis.cmpTable.lookup ops[i] with
    | none => exact sysError_run W w _
    | some t => acts0; rfl

theorem keyword_run (k : Kw E S) : aKeyword W w k = run W w (kwActs k) := by
  unfold aKeyword kwActs; cases k.arg <;> acts0 <;> rfl
theorem call_run (f : E) (as : List E) (ks : List (Kw E S)) : aCall W w f as ks = run W w (callActs W f as ks) := by
  have hg : (do
      W.wchar w 40
      let first ← cforB as.length true fun i first => do
        strIf W w (!first) ", "
        W.expr w (← get as i) prTest
        return false
      let _ ← cforB ks.length first fun i first => do
        strIf W w (!first) ", "
        aKeyword W w (← get ks i)
        return false
      W.wchar w 41 : JM σ S Unit) = run W w (callGeneral as ks) := by
    have e1 := cforB_flat W w ", " as (fun i => do W.expr w (← get as i) prTest) (fun e => [.expr e prTest]) true
      fun i hi => by rw [get_eq _ _ hi, jm_pure_bind, expr_run]
    have e2 (b : Bool) := cforB_flat W w ", " ks (fun i => do aKeyword W w (← get ks i)) kwActs b
      fun i hi => by rw [get_eq _ _ hi, jm_pure_bind, keyword_run]
    simp only [jm_assoc] at e1 e2
    rw [e1]
    simp only [jm_assoc, jm_pure_bind, e2, callGeneral, ← commas_sepBy, commas_append, List.isEmpty_map]
    acts0; simp
  unfold aCall callActs
  simp only [hg]
  rw [run_cons, ← run_one W w (.expr f prAtom), ← expr_run]
  congr 1; funext _
  match as, ks with
  | [], ks => rfl
  | x :: y :: as, ks => rfl
  | [x], k :: ks => rfl
  | [x], [] =>
    show (get [x] 0 >>= _) = _
    rw [get_eq _ _ (by simp), jm_pure_bind]
    simp only [List.getElem_cons_zero]
    cases h : W.node x <;> simp only [genexp_run]

theorem conv_run (c : Int) : interpConversion W w c = run W w (convActs c) := by
  unfold interpConversion convActs
  by_cases h : c < 0
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]
    by_cases h1 : c = 97
    · subst h1; exact wutf8_run W w _
    by_cases h2 : c = 114
    · subst h2; exact wutf8_run W w _
    by_cases h3 : c = 115
    · subst h3; exact wutf8_run W w _
    simp only [h1, h2, h3, ite_false]
    exact sysError_run W w _
theorem spec_run (e : Option E) : interpSpec W w e = run W w (specActs e) := by
  unfold interpSpec specActs; cases e <;> simp only [] <;> acts0 <;> rfl
theorem attribute_run (v : E) (a : S) : aAttribute W w v a = run W w (attributeActs W v a) := by
  unfold aAttribute attributeActs; acts0; rfl
theorem slice_run (a b c : Option E) : aSlice W w a b c = run W w (sliceActs a b c) := by
  unfold aSlice sliceActs; cases a <;> cases b <;> cases c <;> simp only [optActs] <;> acts0 <;> rfl
theorem subscript_run (v s : E) : aSubscript W w v s = run W w [.expr v prAtom, .chr 91, .expr s prTuple, .chr 93] := by
  unfold aSubscript; acts0; rfl
theorem starred_run (v : E) : aStarred W w v = run W w [.chr 42, .expr v prExpr] := by unfold aStarred; acts0; rfl
theorem yield_run (v : Option E) : aYield W w v = run W w (yieldActs v) := by
  unfold aYield yieldActs; cases v <;> simp only [] <;> acts0 <;> rfl
theorem yieldFrom_run (v : E) : aYieldFrom W w v = run W w [.text "(yield from ", .expr v prTest, .chr 41] := by
  unfold aYieldFrom; acts0; rfl
theorem await_run (v : E) (l : Int) : aAwait W w v l = run W w (paren (l > prAwait) [.text "await ", .expr v prAtom]) := by
  unfold aAwait; rw [← paren_eq]; acts0; rfl
theorem namedExpr_run (t v : E) (l : Int) : aNamedExpr W w t v l =
    run W w (paren (l > prTuple) [.expr t prAtom, .text " := ", .expr v prAtom]) := by
  unfold aNamedExpr; rw [← paren_eq]; acts0; rfl

end
end PyLean.PyGrammar.Unparse.CVis
