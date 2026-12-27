import PyLean.PyGrammar.Unparse.CVis.Proofs

/-! `append_repr`, the f-string and t-string functions, constants and `append_ast_expr` of Python/ast_unparse.c. -/

namespace PyLean.PyGrammar.Unparse.CVis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise bind_run pure_run raise_run)

section
variable {σ R E S α β : Type}

/-! ### The outcomes, step by step -/

/-- `repr(o)`, for an exact float that is infinite and for an exact complex with `1e309` for each `inf`, is written. A NaN stays
`nan`, and a subclass of float or complex keeps its `inf`. -/
def SRepr (W : World σ R E S) (w : R) (o : S) (s : σ) (r : Out σ S Unit) : Prop :=
  Then (W.repr o s) r fun t s =>
  if W.isInfFloat o = true ∨ W.isComplex o = true then Then (W.replace t "inf" "1e309" s) r fun t s => r = W.wstr w t s
  else r = W.wstr w t s
/-- `{` doubled, and then `}`. -/
def SEscape (W : World σ R E S) (o : S) (s : σ) (r : Out σ S S) : Prop :=
  Then (W.replace o "{" "{{" s) r fun t s => r = W.replace t "}" "}}" s
def SUnicode (W : World σ R E S) (w : R) (o : S) (s : σ) (r : Out σ S Unit) : Prop :=
  Then (W.replace o "{" "{{" s) r fun t s => Then (W.replace t "}" "}}" s) r fun t s => r = W.wstr w t s
/-- The text of a new writer after the actions; if one of them fails the writer is discarded, once, and the exception goes out. -/
def Fresh (W : World σ R E S) (as : List (Act E S)) (s : σ) (r : Out σ S β) (k : S → σ → Prop) : Prop :=
  Then (W.create s) r fun b s => match run W b as s with
    | (.ok _, s) => Then (W.finish b s) r k
    | (.error e, s) => r = (.error e, W.discard b s)
/-- The elements in turn, each by `append_fstring_element` with the same `is_format_spec`. -/
def bodyActs (vs : List E) (spec : Bool) : List (Act E S) := vs.map fun e => .elem e spec
def STemplate (W : World σ R E S) (w : R) (vs : List E) (s : σ) (r : Out σ S Unit) : Prop :=
  Fresh W (bodyActs vs false) s r fun t s => Then (W.wutf8 w "t" s) r fun _ s => SRepr W w t s r
def SJoined (W : World σ R E S) (w : R) (vs : List E) (spec : Bool) (s : σ) (r : Out σ S Unit) : Prop :=
  Fresh W (bodyActs vs spec) s r fun t s =>
  if spec = true then r = W.wstr w t s else Then (W.wutf8 w "f" s) r fun _ s => SRepr W w t s r
/-- `{`, with a space after it if `PyUnicode_Find` finds a `{` at 0, and the text; an error of the search is not looked at. -/
def braceActs (W : World σ R E S) (o : S) (s : σ) : List (Act E S) := [.text (if (W.findBrace o s).1 = 0 then "{ " else "{"), .str o]
def SFormatted (W : World σ R E S) (w : R) (v : E) (c : Int) (f : Option E) (s : σ) (r : Out σ S Unit) : Prop :=
  Fresh W [.expr v prOr] s r fun t s =>
  r = run W w (braceActs W t s ++ convActs c ++ specActs f ++ [.chr 125]) (W.findBrace t s).2
def interpolationRun (W : World σ R E S) (w : R) (o : S) (c : Int) (f : Option E) (s : σ) : Out σ S Unit :=
  run W w (braceActs W o s ++ convActs c ++ specActs f ++ [.text "}"]) (W.findBrace o s).2

/-! ### The bodies -/

variable (W : World σ R E S) (w : R)

theorem then_self (m : JM σ S α) (s : σ) (r : Out σ S α) : Then (m s) r (fun a s => r = (.ok a, s)) ↔ r = m s := then_last _ _
theorem eq_bind_c (m : JM σ S α) (f : α → JM σ S β) (s : σ) (r : Out σ S β) :
    r = (m >>= f) s ↔ Then (m s) r fun a s => r = f a s := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · simp only [then_error]
  · simp only [then_ok]

theorem repr_iff (o : S) (s : σ) (r : Out σ S Unit) : SRepr W w o s r ↔ r = appendRepr W w o s := by
  unfold SRepr appendRepr
  rw [eq_bind_c]
  refine then_congr fun t s => ?_
  by_cases h : W.isInfFloat o = true ∨ W.isComplex o = true
  · rw [ite_eq_left h, ite_eq_left (by simpa using h), eq_bind_c]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]
theorem escape_iff (o : S) (s : σ) (r : Out σ S S) : SEscape W o s r ↔ r = escapeBraces W o s := (eq_bind_c _ _ s r).symm
theorem unicode_iff (o : S) (s : σ) (r : Out σ S Unit) : SUnicode W w o s r ↔ r = fstringUnicode W w o s := by
  unfold fstringUnicode escapeBraces
  rw [jm_assoc, eq_bind_c]
  exact then_congr fun t s => (eq_bind_c _ _ s r).symm

theorem orDiscard_bind (b : R) (m n : JM σ S Unit) :
    (orDiscard W b m >>= fun _ => orDiscard W b n) = orDiscard W b (m >>= fun _ => n) := by
  funext s
  simp only [bind_run, orDiscard]
  rcases m s with ⟨e | a, s⟩ <;> rfl
theorem orDiscard_loop (b : R) (f : Nat → JM σ S Unit) : ∀ (n i : Nat),
    loopFrom (fun i _ => orDiscard W b (f i)) i n () = orDiscard W b (loopFrom (fun i _ => f i) i n ())
  | 0, _ => rfl
  | n + 1, i => by
    have ih := orDiscard_loop b f n (i + 1)
    rw [loopFrom, loopFrom]
    exact (congrArg (orDiscard W b (f i) >>= ·) (funext fun _ => ih)).trans (orDiscard_bind W b _ _)
theorem fresh_iff (as : List (Act E S)) (f : S → JM σ S β) (s : σ) (r : Out σ S β) :
    Fresh W as s r (fun t s => r = f t s) ↔ r = (do
      let b ← W.create
      orDiscard W b (run W b as)
      f (← W.finish b) : JM σ S β) s := by
  unfold Fresh
  rw [eq_bind_c]
  refine then_congr fun b s => ?_
  rw [eq_bind_c]
  unfold orDiscard
  rcases run W b as s with ⟨e | a, s1⟩
  · exact (then_error ..).symm
  · rw [then_ok, eq_bind_c]
theorem buildBody_eq (vs : List E) (spec : Bool) : buildBody W vs spec = (do
      let b ← W.create
      orDiscard W b (run W b (bodyActs vs spec))
      W.finish b : JM σ S S) := by
  unfold buildBody
  congr 1; funext b
  congr 1
  unfold cfor
  rw [orDiscard_loop]
  congr 1
  rw [show bodyActs vs spec = vs.flatMap fun e => [(.elem e spec : Act E S)] by
    unfold bodyActs; induction vs with
    | nil => rfl
    | cons v vs ih => rw [List.map_cons, List.flatMap_cons, ← ih]; rfl]
  exact cfor_flat W b vs (fun i => do W.elem b (← get vs i) spec) _ fun i hi => by rw [get_eq _ _ hi, jm_pure_bind, elem_run]
theorem buildBody_iff (vs : List E) (spec : Bool) (s : σ) (r : Out σ S S) :
    Fresh W (bodyActs vs spec) s r (fun t s => r = (.ok t, s)) ↔ r = buildBody W vs spec s := by
  rw [buildBody_eq, show (fun (t : S) (s : σ) => r = (.ok t, s)) = fun t s => r = (pure t : JM σ S S) s from rfl, fresh_iff]
  simp only [jm_bind_pure]

theorem template_iff (vs : List E) (s : σ) (r : Out σ S Unit) : STemplate W w vs s r ↔ r = templateStr W w vs s := by
  unfold STemplate templateStr
  have h (t : S) (s : σ) : Then (W.wutf8 w "t" s) r (fun _ s => SRepr W w t s r) ↔ r = (do W.wutf8 w "t"; appendRepr W w t) s := by
    rw [eq_bind_c]; exact then_congr fun _ s => repr_iff W w t s r
  simp only [h, fresh_iff, buildBody_eq, jm_assoc]
theorem joined_iff (vs : List E) (b : Bool) (s : σ) (r : Out σ S Unit) : SJoined W w vs b s r ↔ r = joinedStr W w vs b s := by
  unfold SJoined joinedStr
  have h (t : S) (s : σ) : (if b = true then r = W.wstr w t s else Then (W.wutf8 w "f" s) r fun _ s => SRepr W w t s r) ↔
      r = (if (!b) = true then do W.wutf8 w "f"; appendRepr W w t else W.wstr w t : JM σ S Unit) s := by
    cases b
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, eq_bind_c]
      exact then_congr fun _ s => repr_iff W w t s r
    · rfl
  simp only [h, fresh_iff, buildBody_eq, jm_assoc]

theorem interpStr_eq (o : S) (s : σ) : interpStr W w o s = run W w (braceActs W o s) (W.findBrace o s).2 := by
  unfold interpStr braceActs
  rw [bind_run]
  simp only [find, wutf8_run, wstr_run, run_bind, beq_iff_eq]; rfl
theorem exprAsUnicode_iff (e : E) (l : Int) (s : σ) (r : Out σ S S) :
    Fresh W [.expr e l] s r (fun t s => r = (.ok t, s)) ↔ r = exprAsUnicode W e l s := by
  rw [show (fun (t : S) (s : σ) => r = (.ok t, s)) = fun t s => r = (pure t : JM σ S S) s from rfl, fresh_iff]
  simp only [jm_bind_pure, ← expr_run]; rfl
theorem interpValue_iff (e : E) (s : σ) (r : Out σ S Unit) :
    Fresh W [.expr e prOr] s r (fun t s => r = run W w (braceActs W t s) (W.findBrace t s).2) ↔ r = interpValue W w e s := by
  simp only [← interpStr_eq, fresh_iff, ← expr_run]
  unfold interpValue exprAsUnicode
  simp only [jm_assoc]; rfl
theorem tail_eq (o : S) (c : Int) (f : Option E) (last : Act E S) (s : σ) :
    (do interpStr W w o; interpConversion W w c; interpSpec W w f; run W w [last] : JM σ S Unit) s =
      run W w (braceActs W o s ++ convActs c ++ specActs f ++ [last]) (W.findBrace o s).2 := by
  rw [bind_run, interpStr_eq]
  simp only [conv_run, spec_run, run_bind, List.append_assoc]
  conv => rhs; rw [run_append, bind_run]
theorem interpolation_eq (o : S) (c : Int) (f : Option E) (s : σ) : interpolation W w o c f s = interpolationRun W w o c f s := by
  unfold interpolation interpolationRun
  rw [wutf8_run]; exact tail_eq W w o c f _ s
theorem formatted_iff (v : E) (c : Int) (f : Option E) (s : σ) (r : Out σ S Unit) :
    SFormatted W w v c f s r ↔ r = formattedValue W w v c f s := by
  unfold SFormatted
  simp only [← tail_eq, fresh_iff, ← expr_run, ← wchar_run]
  unfold formattedValue interpValue exprAsUnicode
  simp only [jm_assoc]; rfl

/-- The items of an exact tuple in parentheses, with a comma after a single one, each by `append_ast_constant` again; anything else
by `append_repr`. -/
def SConst (o : S) (s : σ) (r : Out σ S Unit) : Prop :=
  match W.items o with
  | some xs => r = run W w (.chr 40 :: sepBy ", " (xs.map fun x => [.const x]) ++ (if xs.length = 1 then [.text ","] else []) ++ [.chr 41]) s
  | none => SRepr W w o s r
theorem constant_iff (o : S) (s : σ) (r : Out σ S Unit) : SConst W w o s r ↔ r = aConstant W w o s := by
  unfold SConst aConstant
  cases W.items o with
  | none => exact repr_iff W w o s r
  | some xs =>
    simp only []
    rw [cfor_sep W w ", " xs (fun i => do W.const w (← get xs i)) (fun x => [.const x])
      fun i hi => by rw [get_eq _ _ hi, jm_pure_bind, const_run]]
    simp only [wchar_run, strIf_run, run_bind, beq_iff_eq, List.append_assoc]; rfl

/-- `append_fstring_element` by the kind of the element: the text of a `Constant` with its braces doubled, a `JoinedStr` with
`is_format_spec` handed on, the three others without it, and a `SystemError` for any other kind. -/
def SElement (e : E) (spec : Bool) (s : σ) (r : Out σ S Unit) : Prop :=
  match W.node e with
  | .constant v _ => SUnicode W w v s r
  | .joinedStr vs => SJoined W w vs spec s r
  | .templateStr vs => STemplate W w vs s r
  | .formattedValue v c f => SFormatted W w v c f s r
  | .interpolation _ o c f => r = interpolationRun W w o c f s
  | _ => r = (.error (.py (.named "SystemError" "unknown expression kind inside f-string or t-string")), s)
theorem element_iff (e : E) (b : Bool) (s : σ) (r : Out σ S Unit) : SElement W w e b s r ↔ r = fstringElement W w e b s := by
  unfold SElement fstringElement
  cases W.node e <;> simp only [unicode_iff, joined_iff, template_iff, formatted_iff, interpolation_eq] <;> rfl

/-- `append_ast_expr(writer, e, level)` for every kind of expression. -/
def SExpr (e : E) (level : Int) (s : σ) (r : Out σ S Unit) : Prop :=
  match W.node e with
  | .boolOp op vs => r = run W w (boolopActs op vs level) s
  | .binOp a op b => r = run W w (binopActs a op b level) s
  | .unaryOp op a => r = run W w (unaryopActs op a level) s
  | .lambda a b => r = run W w (lambdaActs a b level) s
  | .ifExp t b o => r = run W w (ifexpActs t b o level) s
  | .dict ks vs => ks.length = vs.length → r = run W w (dictActs ks vs) s
  | .set xs => r = run W w (.chr 123 :: eltsActs xs ++ [.chr 125]) s
  | .generatorExp x gs => r = run W w (genActs 40 41 x gs) s
  | .listComp x gs => r = run W w (genActs 91 93 x gs) s
  | .setComp x gs => r = run W w (genActs 123 125 x gs) s
  | .dictComp k v gs => r = run W w (dictcompActs k v gs) s
  | .yield v => r = run W w (yieldActs v) s
  | .yieldFrom v => r = run W w [.text "(yield from ", .expr v prTest, .chr 41] s
  | .await v => r = run W w (paren (level > prAwait) [.text "await ", .expr v prAtom]) s
  | .compare a ops cs => ops.length = cs.length → r = run W w (compareActs a ops cs level) s
  | .call f as ks => r = run W w (callActs W f as ks) s
  | .constant v kind =>
    if W.isEllipsis v then r = W.wutf8 w "..." s
    else match kind with
      | some k => Then (W.wstr w k s) r fun _ s => SConst W w v s r
      | none => SConst W w v s r
  | .joinedStr vs => SJoined W w vs false s r
  | .templateStr vs => STemplate W w vs s r
  | .formattedValue v c f => SFormatted W w v c f s r
  | .interpolation _ o c f => r = interpolationRun W w o c f s
  | .attribute v a => r = run W w (attributeActs W v a) s
  | .subscript v x => r = run W w [.expr v prAtom, .chr 91, .expr x prTuple, .chr 93] s
  | .starred v => r = run W w [.chr 42, .expr v prExpr] s
  | .slice a b c => r = run W w (sliceActs a b c) s
  | .name id => r = W.wstr w id s
  | .list xs => r = run W w (.chr 91 :: eltsActs xs ++ [.chr 93]) s
  | .tuple xs => r = run W w (tupleActs xs level) s
  | .namedExpr t v => r = run W w (paren (level > prTuple) [.expr t prAtom, .text " := ", .expr v prAtom]) s
  | .other _ => r = (.error (.py (.named "SystemError" "unknown expression kind")), s)
/-- The sequences that go in pairs have one length, as the validator of Python/ast.c asks. -/
def Paired (n : Node E S) : Prop := match n with
  | .dict ks vs => ks.length = vs.length
  | .compare _ ops cs => ops.length = cs.length
  | _ => True
theorem expr_iff (e : E) (l : Int) (h : Paired (W.node e)) (s : σ) (r : Out σ S Unit) : SExpr W w e l s r ↔ r = aExpr W w e l s := by
  unfold SExpr aExpr
  cases hn : W.node e <;> rw [hn] at h <;> simp only [Paired] at h
  case dict ks vs => simp only [h, forall_const, dict_run W w ks vs h]
  case compare a ops cs => simp only [h, forall_const, compare_run W w a ops cs l h]
  case constant v kind =>
    simp only []
    by_cases h2 : W.isEllipsis v = true
    · simp only [h2, ite_true]
    · simp only [h2, ite_false, Bool.false_eq_true]
      cases kind with
      | none => exact constant_iff W w v s r
      | some k => simp only [eq_bind_c]; exact then_congr fun _ s => constant_iff W w v s r
  all_goals simp only [boolop_run, binop_run, unaryop_run, lambda_run, ifexp_run, set_run, genexp_run, listcomp_run, setcomp_run,
    dictcomp_run, yield_run, yieldFrom_run, await_run, call_run, joined_iff, template_iff, formatted_iff, interpolation_eq, attribute_run,
    subscript_run, starred_run, slice_run, list_run, tuple_run, namedExpr_run]
  all_goals rfl

end
end PyLean.PyGrammar.Unparse.CVis
