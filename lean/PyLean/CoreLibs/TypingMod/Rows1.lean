import PyLean.CoreLibs.TypingMod.Subst

/-! What the registry names for Lib/typing.py, first part: the questions, the conversion, the check, and the arguments of a type parameter. `OnlyP S f`: the statement `S` holds of the outcome of `f` and of no other. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

/-- An exception of `m` is that of the whole; and `k` holds of its value. -/
def After {α β : Type} (m : R α) (r : R β) (k : α → Prop) : Prop := (∀ e, m = .error e → r = .error e) ∧ ∀ a, m = .ok a → k a
theorem after_iff {α β : Type} (m : R α) (r : R β) (f : α → R β) : After m r (fun a => r = f a) ↔ r = (do let a ← m; f a) := by
  unfold After; cases m with
  | error e => simp [Bind.bind, Except.bind]
  | ok a => simp [Bind.bind, Except.bind]
/-- A question: the answer is true exactly if `P`. -/
theorem boolE {ι : Type} {P : ι → Prop} {f : ι → Bool} (h : ∀ i, f i = true ↔ P i) : OnlyP (fun i r => r = true ↔ P i) f := fun i r => by
  show (r = true ↔ P i) ↔ _; rw [← h i]; cases r <;> cases f i <;> simp
/-- A statement about the outcome of a helper is one about the helper's model. -/
theorem viaE {ι α : Type} {S : ι → α → Prop} {f : ι → α} (h : OnlyP S f) (i : ι) (P : α → Prop) : (∀ m, S i m → P m) ↔ P (f i) :=
  ⟨fun k => k _ ((h i _).2 rfl), fun k m hm => (h i m).1 hm ▸ k⟩
/-- An outside for the wrong functions. The text "(" does not compile, and "T" compiles with another exception. -/
def E0 : Env where
  cRep n := .ok (cs "<class " ++ [65 + n] ++ cs ">")
  cName n := [65 + n]
  vRep v _ := .ok (cs "v" ++ [48 + v])
  vStr v _ := .ok (cs "s" ++ [48 + v])
  vTr v _ := .ok (cs "f" ++ [48 + v])
  vCr v _ := .ok (cs "g" ++ [48 + v])
  sRep s := cs "'" ++ s ++ cs "'"
  pRep n := cs "~" ++ [65 + n]
  oRep n := .ok (cs "o" ++ [48 + n])
  dflt n := if n = 7 then some intT else if n = 8 then some (.tup [intT, strT]) else none
  comp s := if s = cs "(" then .error ("IndentationError", cs "x") else if s = cs "T" then .error ("ValueError", cs "null") else .ok ()
  hashV v _ := if v = 3 then some ("TypeError", cs "unhashable") else if v = 4 then some ("ValueError", cs "h") else none
  cPar n := if n = 20 then some [.tv 1, .tv 2] else if n = 21 then some [.ps 1] else if n = 22 then some [.tv 1, .tvt 3, .tv 7] else none
  getitem n x := .ok (.ga (.cls n) (items x) false)
  orV _ _ := .error ("TypeError", [])
  noPar _ := ("AttributeError", cs "__parameters__")
  sgaO s := if s = "List" then listT else tupleT

/-! ### Questions -/

/-- `...`, a tuple, a list, a ParamSpec or a `Concatenate[...]`. -/
def IsParamExpr (a : Ob) : Prop := a = .ell ∨ (∃ l, a = .tup l) ∨ (∃ l, a = .lst l) ∨ (∃ n, a = .ps n) ∨ ∃ o l n i, a = .gen .concat o l n i
theorem isParamExpr_iff (a : Ob) : isParamExpr a = true ↔ IsParamExpr a := by
  unfold IsParamExpr; cases a with
  | gen k o l n i => cases k <;> simp [isParamExpr]
  | _ => simp [isParamExpr]
/-- `Unpack[Ts]` for a TypeVarTuple. -/
def IsUnpackedTvt (a : Ob) : Prop := ∃ o t n i, a = .gen .unpack o [.tvt t] n i
theorem isUnpackedTvt_iff (a : Ob) : isUnpackedTvt a = true ↔ IsUnpackedTvt a := by
  unfold IsUnpackedTvt isUnpackedTvt; split
  · simp
  · rename_i h; simp only [Bool.false_eq_true, false_iff]; rintro ⟨o, t, n, i, rfl⟩; exact h _ _ _ _ rfl
def IsTypeVarLike (a : Ob) : Prop := (∃ n, a = .tv n) ∨ (∃ n, a = .ps n) ∨ IsUnpackedTvt a
theorem isTypeVarLike_iff (a : Ob) : isTypeVarLike a = true ↔ IsTypeVarLike a := by
  unfold isTypeVarLike IsTypeVarLike; rw [Bool.or_eq_true, isUnpackedTvt_iff]; cases a <;> simp
/-- The origin is `collections.abc.Callable`, and the arguments are not two of which the first stands for all parameters. -/
def Unflatten (i : Ob × List Ob) : Prop := i.1 = abcCallable ∧ ∀ a b, i.2 = [a, b] → ¬ IsParamExpr a
theorem unflatten_iff (i : Ob × List Ob) : shouldUnflatten i.1 i.2 = true ↔ Unflatten i := by
  obtain ⟨o, l⟩ := i; unfold shouldUnflatten Unflatten
  match l with
  | [] => simp
  | [a] => simp
  | [a, b] => simp [← isParamExpr_iff]
  | a :: b :: c :: l => simp
/-- `_is_dunder`, :1258-1259. -/
def isDunder (s : PStr) : Bool := (cs "__").isPrefixOf s && (cs "__").isSuffixOf s
/-- The first two characters are `_`, and the last two; they may be the same ones. -/
def IsDunder (s : PStr) : Prop := (∃ t, s = 95 :: 95 :: t) ∧ ∃ t, s = t ++ [95, 95]
theorem isDunder_iff (s : PStr) : isDunder s = true ↔ IsDunder s := by
  unfold isDunder IsDunder; rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix]
  exact and_congr ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩ ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩
theorem paramExprE : OnlyP (fun i r => r = true ↔ IsParamExpr i) isParamExpr := boolE isParamExpr_iff
theorem unflattenE : OnlyP (fun i r => r = true ↔ Unflatten i) (fun i => shouldUnflatten i.1 i.2) := boolE unflatten_iff
theorem unpackedTvtE : OnlyP (fun i r => r = true ↔ IsUnpackedTvt i) isUnpackedTvt := boolE isUnpackedTvt_iff
theorem typeVarLikeE : OnlyP (fun i r => r = true ↔ IsTypeVarLike i) isTypeVarLike := boolE isTypeVarLike_iff
theorem dunderE : OnlyP (fun i r => r = true ↔ IsDunder i) isDunder := boolE isDunder_iff
def concatI : Ob := .gen .concat (.form "Concatenate") [intT, .ps 1] none true
def unpackT : Ob := .gen .unpack (.form "Unpack") [.tvt 3] none true
def unpackI : Ob := .gen .unpack (.form "Unpack") [.ga tupleT [intT, .ell] false] none true
/-- Wrong `_is_param_expr`: without a tuple; without `Concatenate`; also a TypeVarTuple. Wrong `_should_unflatten_callable_args`: for each origin; without the look at the first argument; the second argument in place of the first; for any number of arguments. Wrong `_is_unpacked_typevartuple`: each `Unpack`; the TypeVarTuple itself; an unpacked TypeVar. Wrong `_is_typevar_like`: without ParamSpec; with a bare TypeVarTuple; without the unpacked one. Wrong `_is_dunder`: only the start; only the end; at least four characters; one `_`. -/
theorem askWrong : (let S := (fun (i : Ob) r => r = true ↔ IsParamExpr i);
      ¬ OnlyP S (fun a => isParamAbc a) ∧ ¬ OnlyP S (fun a => !isGen a && isParamExpr a) ∧ ¬ OnlyP S (fun a => isTvt a || isParamExpr a)) ∧
    (let S := (fun (i : Ob × List Ob) r => r = true ↔ Unflatten i);
      ¬ OnlyP S (fun i => shouldUnflatten abcCallable i.2) ∧ ¬ OnlyP S (fun i => i.1 = abcCallable && i.2.length ≠ 2) ∧ ¬ OnlyP S (fun i => shouldUnflatten i.1 i.2.reverse) ∧ ¬ OnlyP S (fun i => i.1 = abcCallable && !(i.2.head?.map isParamExpr).getD false)) ∧
    (let S := (fun (i : Ob) r => r = true ↔ IsUnpackedTvt i);
      ¬ OnlyP S isUnpack ∧ ¬ OnlyP S isTvt ∧ ¬ OnlyP S (fun a => isUnpack a && (genArgs a).any isParam)) ∧
    (let S := (fun (i : Ob) r => r = true ↔ IsTypeVarLike i);
      ¬ OnlyP S (fun a => isTypeVarLike a && !isParamExpr a) ∧ ¬ OnlyP S (fun a => isParam a || isUnpackedTvt a) ∧ ¬ OnlyP S (fun a => isParam a && !isTvt a)) ∧
    (let S := (fun (i : PStr) r => r = true ↔ IsDunder i);
      ¬ OnlyP S (fun s => (cs "__").isPrefixOf s) ∧ ¬ OnlyP S (fun s => (cs "__").isSuffixOf s) ∧ ¬ OnlyP S (fun s => isDunder s && 4 ≤ s.length) ∧ ¬ OnlyP S (fun s => (cs "_").isPrefixOf s && (cs "_").isSuffixOf s)) :=
  ⟨⟨notOnlyP paramExprE (.tup []) (by decide +kernel), notOnlyP paramExprE concatI (by decide +kernel), notOnlyP paramExprE (.tvt 3) (by decide +kernel)⟩,
    ⟨notOnlyP unflattenE (tupleT, []) (by decide +kernel), notOnlyP unflattenE (abcCallable, [intT, intT]) (by decide +kernel), notOnlyP unflattenE (abcCallable, [.ell, intT]) (by decide +kernel), notOnlyP unflattenE (abcCallable, [.ell, intT, intT]) (by decide +kernel)⟩,
    ⟨notOnlyP unpackedTvtE unpackI (by decide +kernel), notOnlyP unpackedTvtE (.tvt 3) (by decide +kernel), notOnlyP unpackedTvtE (.gen .unpack (.form "Unpack") [.tv 1] none true) (by decide +kernel)⟩,
    ⟨notOnlyP typeVarLikeE (.ps 1) (by decide +kernel), notOnlyP typeVarLikeE (.tvt 3) (by decide +kernel), notOnlyP typeVarLikeE unpackT (by decide +kernel)⟩,
    ⟨notOnlyP dunderE (cs "__a") (by decide +kernel), notOnlyP dunderE (cs "a__") (by decide +kernel), notOnlyP dunderE (cs "__") (by decide +kernel), notOnlyP dunderE (cs "_a_") (by decide +kernel)⟩⟩
def AskRow : Prop := (OnlyP (fun i r => r = true ↔ IsParamExpr i) isParamExpr ∧ OnlyP (fun i r => r = true ↔ Unflatten i) (fun i => shouldUnflatten i.1 i.2) ∧ OnlyP (fun i r => r = true ↔ IsUnpackedTvt i) isUnpackedTvt ∧
  OnlyP (fun i r => r = true ↔ IsTypeVarLike i) isTypeVarLike ∧ OnlyP (fun i r => r = true ↔ IsDunder i) isDunder) ∧ (type_of% askWrong)
theorem askRow_proven : AskRow := ⟨⟨paramExprE, unflattenE, unpackedTvtE, typeVarLikeE, dunderE⟩, askWrong⟩

/-! ### Forward references, conversion, check -/

variable (E : Env)
abbrev FwdIn := Ob × FKw × Option (Option PStr × Option Nat)
/-- A str that compiles gives a ForwardRef with this text and the flags of the call; its module and its owner are those of the parent, or those of the call where the parent has None or there is no parent. A SyntaxError, or one of its subclasses, becomes the SyntaxError with the text of the reference, any other exception passes; anything but a str is a TypeError. -/
def FwdIs (i : FwdIn) (r : R Ob) : Prop :=
  (∀ s, i.1 = .str s → (E.comp s = .ok () → r = .ok (.fwd s ((i.2.2.bind (·.1)).or i.2.1.module) ((i.2.2.bind (·.2)).or i.2.1.owner) i.2.1.isArg i.2.1.isCls)) ∧
    ∀ c t, E.comp s = .error (c, t) → (isSyntax c = true → r = .error ("SyntaxError", cs "Forward reference must be an expression -- got " ++ E.sRep s)) ∧ (isSyntax c = false → r = .error (c, t))) ∧
  ((∀ s, i.1 ≠ .str s) → After (rep E i.1) r fun t => r = .error ("TypeError", cs "Forward reference must be a string -- got " ++ t))
theorem fwdE : OnlyP (FwdIs E) (fun i => makeFwd E i.1 i.2.1 i.2.2) := by
  rintro ⟨a, ⟨m, o, x, y⟩, p⟩ r
  have hp : ∀ s, E.comp s = .ok () → makeFwd E (.str s) ⟨m, o, x, y⟩ p = .ok (.fwd s ((p.bind (·.1)).or m) ((p.bind (·.2)).or o) x y) := by
    intro s h; unfold makeFwd
    rcases p with _ | ⟨_ | m', _ | o'⟩ <;> simp [h, pure, Except.pure]
  have hs : ∀ s e, E.comp s = .error e → makeFwd E (.str s) ⟨m, o, x, y⟩ p = if isSyntax e.1 then .error ("SyntaxError", cs "Forward reference must be an expression -- got " ++ E.sRep s) else .error e := by
    intro s e h; unfold makeFwd; simp [h]
  unfold FwdIs; dsimp only
  by_cases h : ∃ s, a = .str s
  · obtain ⟨s, rfl⟩ := h
    have hx : (∀ t : PStr, Ob.str s ≠ .str t) ↔ False := ⟨fun h => h s rfl, False.elim⟩
    simp only [hx, false_implies, and_true, Ob.str.injEq, forall_eq']
    cases hc : E.comp s with
    | ok u => rw [hp s hc]; simp
    | error e => obtain ⟨c, t⟩ := e; rw [hs s _ hc]; cases hi : isSyntax c <;> simp [hi]
  · have h1 : ∀ s, a ≠ .str s := fun s hs => h ⟨s, hs⟩
    rw [show makeFwd E a ⟨m, o, x, y⟩ p = (do let t ← rep E a; .error ("TypeError", cs "Forward reference must be a string -- got " ++ t)) by
      unfold makeFwd; cases a <;> first | rfl | exact absurd rfl (h1 _), ← after_iff]
    exact ⟨fun k => k.2 h1, fun k => ⟨fun s hs => absurd hs (h1 s), fun _ => k⟩⟩
abbrev ConvIn := Ob × Option PStr × Bool × Option Nat
/-- None is `NoneType`; a str is the ForwardRef of `_make_forward_ref`, with the module and the owner, `is_class=allow_special_forms`, and `is_argument` as if not given; any other object is itself. -/
def ConvertIs (i : ConvIn) (r : R Ob) : Prop :=
  (i.1 = .none → r = .ok (.cls 0)) ∧ (∀ s, i.1 = .str s → FwdIs E (.str s, { module := i.2.1, owner := i.2.2.2, isArg := true, isCls := i.2.2.1 }, none) r) ∧ (i.1 ≠ .none → (∀ s, i.1 ≠ .str s) → r = .ok i.1)
theorem convertE : OnlyP (ConvertIs E) (fun i => typeConvert E i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨a, m, x, o⟩ r
  unfold ConvertIs; dsimp only
  cases a with
  | none => simp [typeConvert]
  | str s =>
    have hx : (∀ t : PStr, Ob.str s ≠ .str t) ↔ False := ⟨fun h => h s rfl, False.elim⟩
    simp only [hx, reduceCtorEq, false_implies, Ob.str.injEq, forall_eq', true_and, implies_true, and_true]; rw [fwdE E _ r]; simp [typeConvert]
  | _ => simp [typeConvert]
abbrev CheckIn := Ob × CKw
/-- An alias of typing whose origin is Generic or Protocol, or ClassVar without `allow_special_forms`, or Final without it for an argument. -/
def Invalid (k : CKw) (b : Ob) : Prop := ∃ o, ((∃ c l n i, b = .gen c o l n i) ∨ ∃ l, b = .ann o l) ∧ (o = generic ∨ o = protocol ∨ k.allow = false ∧ (o = .form "ClassVar" ∨ k.isArg = true ∧ o = .form "Final"))
/-- A special form that stands for a type by itself. -/
def Bare (k : CKw) (b : Ob) : Prop := b = any ∨ (∃ s ∈ ["LiteralString", "NoReturn", "Never", "Self", "TypeAlias"], b = .form s) ∨ k.allow = true ∧ (b = .form "ClassVar" ∨ b = .form "Final")
/-- The converted argument, or a TypeError for the first that holds of: an alias that is no argument; a special form (or Generic, Protocol) without its arguments, unless it can stand alone; a tuple, with the first 100 characters of its repr. -/
def CheckIs (i : CheckIn) (r : R Ob) : Prop := ∀ m, ConvertIs E (i.1, i.2.module, i.2.allow, i.2.owner) m → After m r fun b =>
  (Invalid i.2 b → After (strOb E b) r fun t => r = .error ("TypeError", t ++ cs " is not valid as type argument")) ∧
  (¬ Invalid i.2 b → (Bare i.2 b → r = .ok b) ∧ (¬ Bare i.2 b →
    ((∃ s, b = .form s) ∨ b = generic ∨ b = protocol → After (strOb E b) r fun t => r = .error ("TypeError", cs "Plain " ++ t ++ cs " is not valid as type argument")) ∧
    (∀ l, b = .tup l → After (rep E b) r fun t => r = .error ("TypeError", i.2.msg ++ cs " Got " ++ t.take 100 ++ cs ".")) ∧
    (¬ ((∃ s, b = .form s) ∨ b = generic ∨ b = protocol) → (∀ l, b ≠ .tup l) → r = .ok b)))
/-- The list `invalid_generic_forms`. -/
def invalidL (k : CKw) : List Ob := [generic, protocol] ++ (if ¬ k.allow then .form "ClassVar" :: (if k.isArg then [.form "Final"] else []) else [])
theorem invalid_iff (k : CKw) (b : Ob) : genOf (invalidL k) b = true ↔ Invalid k b := by
  have h : ∀ o, o ∈ invalidL k ↔ (o = generic ∨ o = protocol ∨ k.allow = false ∧ (o = .form "ClassVar" ∨ k.isArg = true ∧ o = .form "Final")) := by
    intro o; unfold invalidL; cases k.allow <;> cases k.isArg <;> simp
  unfold Invalid; simp only [← h]; cases b <;> simp [genOf]
/-- What follows the conversion. -/
def checkRest (k : CKw) (a : Ob) : R Ob :=
  if genOf (invalidL k) a then do tErr ((← strOb E a) ++ cs " is not valid as type argument")
  else if a ∈ [any, .form "LiteralString", .form "NoReturn", .form "Never", .form "Self", .form "TypeAlias"] then pure a
  else if k.allow ∧ a ∈ [.form "ClassVar", .form "Final"] then pure a
  else if isForm a ∨ a ∈ [generic, protocol] then do tErr (cs "Plain " ++ (← strOb E a) ++ cs " is not valid as type argument")
  else match a with
    | .tup _ => do tErr (k.msg ++ cs " Got " ++ (← rep E a).take 100 ++ cs ".")
    | a => pure a
theorem typeCheck_eq (a : Ob) (k : CKw) : typeCheck E a k = (do let b ← typeConvert E a k.module k.allow k.owner; checkRest E k b) := rfl
theorem isForm_iff (b : Ob) : isForm b = true ↔ ∃ s, b = .form s := by cases b <;> simp [isForm]
theorem checkE : OnlyP (CheckIs E) (fun i => typeCheck E i.1 i.2) := by
  rintro ⟨a, k⟩ r
  unfold CheckIs; dsimp only
  rw [viaE (convertE E) (a, k.module, k.allow, k.owner) fun m => After m r _, typeCheck_eq, ← after_iff]
  dsimp only
  refine and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun _ => ?_
  dsimp only; unfold checkRest
  by_cases h1 : genOf (invalidL k) b = true
  · rw [if_pos h1]; have h := (invalid_iff k b).1 h1; simp only [h, true_implies, not_true_eq_false, false_implies, and_true]; exact after_iff _ _ _
  rw [if_neg h1]; have h1' : ¬ Invalid k b := fun h => h1 ((invalid_iff k b).2 h)
  simp only [h1', false_implies, not_false_eq_true, true_implies, true_and]
  by_cases h2 : b ∈ [any, .form "LiteralString", .form "NoReturn", .form "Never", .form "Self", .form "TypeAlias"] ∨ (k.allow = true ∧ b ∈ [Ob.form "ClassVar", .form "Final"])
  · have hB : Bare k b := by
      unfold Bare; rcases h2 with h | ⟨h, h'⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h
        · exact .inl h
        · exact .inr (.inl (by simpa using h))
      · exact .inr (.inr ⟨h, by simpa using h'⟩)
    simp only [hB, true_implies, not_true_eq_false, false_implies, and_true]
    by_cases h3 : b ∈ [any, .form "LiteralString", .form "NoReturn", .form "Never", .form "Self", .form "TypeAlias"]
    · rw [if_pos h3]; rfl
    · rw [if_neg h3, if_pos (h2.resolve_left h3)]; rfl
  · have hB : ¬ Bare k b := by
      unfold Bare; rintro (h | h | ⟨h, h'⟩)
      · exact h2 (.inl (by simp [h]))
      · exact h2 (.inl (List.mem_cons_of_mem _ (by simpa using h)))
      · exact h2 (.inr ⟨h, by simpa using h'⟩)
    rw [if_neg fun h => h2 (.inl h), if_neg fun h => h2 (.inr h)]
    simp only [hB, false_implies, not_false_eq_true, true_implies, true_and]
    have h4 : (isForm b = true ∨ b ∈ [generic, protocol]) ↔ ((∃ s, b = .form s) ∨ b = generic ∨ b = protocol) := by rw [isForm_iff]; simp
    by_cases h5 : isForm b = true ∨ b ∈ [generic, protocol]
    · rw [if_pos h5]; have h6 := h4.1 h5
      have h7 : ∀ l, b ≠ .tup l := by rintro l rfl; simp at h6
      simp only [h6, true_implies, not_true_eq_false, false_implies, and_true]
      exact ⟨fun h => (after_iff _ _ _).1 h.1, fun h => ⟨(after_iff _ _ _).2 h, fun l hl => absurd hl (h7 l)⟩⟩
    · rw [if_neg h5]; have h6 : ¬ ((∃ s, b = .form s) ∨ b = generic ∨ b = protocol) := fun h => h5 (h4.2 h)
      simp only [eq_false h6, false_implies, not_false_eq_true, true_implies, true_and]
      cases b with
      | tup l =>
        have hx : (∀ t : List Ob, Ob.tup l ≠ .tup t) ↔ False := ⟨fun h => h l rfl, False.elim⟩
        simp only [hx, Ob.tup.injEq, forall_eq', false_implies, and_true]; exact after_iff _ _ _
      | _ => simp [pure, Except.pure]
def ck : CKw := { msg := cs "M." }
def cvI : Ob := .gen .plain (.form "ClassVar") [intT] none true
def finI : Ob := .gen .plain (.form "Final") [intT] none true
/-- Wrong `_make_forward_ref`: the module of the call before that of the parent; the owner of the parent also where it is None; the exception of the compiler as it comes; each exception as a SyntaxError; `is_argument` always true. Wrong `_type_convert`: None is not changed; `is_class` always false; without the owner; without the module; a list of strings is changed too.
Wrong `_type_check`: Final is never refused; ClassVar is refused also with `allow_special_forms`; a bare ClassVar is good; NoReturn alone is refused; a tuple is good; the text is not cut; without the owner; without the text of the caller. -/
theorem checkWrong : (let S := FwdIs E0;
      ¬ OnlyP S (fun i => makeFwd E0 i.1 i.2.1 (if i.2.1.module.isSome then none else i.2.2)) ∧ ¬ OnlyP S (fun i => makeFwd E0 i.1 { i.2.1 with owner := (i.2.2.map (·.2)).getD i.2.1.owner } i.2.2) ∧
      ¬ OnlyP S (fun i => match i.1 with | .str s => (match E0.comp s with | .error e => .error e | .ok _ => makeFwd E0 i.1 i.2.1 i.2.2) | _ => makeFwd E0 i.1 i.2.1 i.2.2) ∧
      ¬ OnlyP S (fun i => match makeFwd E0 i.1 i.2.1 i.2.2 with | .error (_, t) => .error ("SyntaxError", t) | r => r) ∧ ¬ OnlyP S (fun i => makeFwd E0 i.1 { i.2.1 with isArg := true } i.2.2)) ∧
    (let S := ConvertIs E0; let f := fun (i : ConvIn) => typeConvert E0 i.1 i.2.1 i.2.2.1 i.2.2.2;
      ¬ OnlyP S (fun i => if i.1 = .none then .ok .none else f i) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, false, i.2.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, none)) ∧ ¬ OnlyP S (fun i => f (i.1, none, i.2.2)) ∧
      ¬ OnlyP S (fun i => match i.1 with | .lst l => do pure (.lst (← l.mapM fun a => f (a, i.2))) | _ => f i)) ∧
    (let S := CheckIs E0; let f := fun (i : CheckIn) => typeCheck E0 i.1 i.2;
      ¬ OnlyP S (fun i => f (i.1, { i.2 with isArg := false })) ∧ ¬ OnlyP S (fun i => f (i.1, { i.2 with allow := false })) ∧ ¬ OnlyP S (fun i => if i.1 = .form "ClassVar" then .ok i.1 else f i) ∧ ¬ OnlyP S (fun i => if isForm i.1 then .error ("TypeError", []) else f i) ∧
      ¬ OnlyP S (fun i => match i.1 with | .tup _ => .ok i.1 | _ => f i) ∧ ¬ OnlyP S (fun i => match i.1 with | .tup _ => do tErr (i.2.msg ++ cs " Got " ++ (← rep E0 i.1) ++ cs ".") | _ => f i) ∧ ¬ OnlyP S (fun i => f (i.1, { i.2 with owner := none })) ∧ ¬ OnlyP S (fun i => f (i.1, { i.2 with msg := [] }))) :=
  ⟨⟨notOnlyP (fwdE E0) (.str (cs "a"), { module := some (cs "m") }, some (some (cs "p"), none)) (by decide +kernel), notOnlyP (fwdE E0) (.str (cs "a"), { owner := some 1 }, some (none, none)) (by decide +kernel), notOnlyP (fwdE E0) (.str (cs "("), {}, none) (by decide +kernel),
      notOnlyP (fwdE E0) (.str (cs "T"), {}, none) (by decide +kernel), notOnlyP (fwdE E0) (.str (cs "a"), { isArg := false }, none) (by decide +kernel)⟩,
    ⟨notOnlyP (convertE E0) (.none, none, false, none) (by decide +kernel), notOnlyP (convertE E0) (.str (cs "a"), none, true, none) (by decide +kernel), notOnlyP (convertE E0) (.str (cs "a"), none, true, some 1) (by decide +kernel), notOnlyP (convertE E0) (.str (cs "a"), some (cs "m"), true, some 1) (by decide +kernel),
      notOnlyP (convertE E0) (.lst [.str (cs "a")], none, false, none) (by decide +kernel)⟩,
    ⟨notOnlyP (checkE E0) (finI, ck) (by decide +kernel), notOnlyP (checkE E0) (cvI, { ck with allow := true }) (by decide +kernel), notOnlyP (checkE E0) (.form "ClassVar", ck) (by decide +kernel), notOnlyP (checkE E0) (.form "NoReturn", ck) (by decide +kernel),
      notOnlyP (checkE E0) (.tup [], ck) (by decide +kernel), notOnlyP (checkE E0) (.tup (List.replicate 40 .none), ck) (by decide +kernel), notOnlyP (checkE E0) (.str (cs "a"), { ck with owner := some 1 }) (by decide +kernel), notOnlyP (checkE E0) (.tup [], ck) (by decide +kernel)⟩⟩
def CheckRow : Prop := (∀ E : Env, OnlyP (FwdIs E) (fun i => makeFwd E i.1 i.2.1 i.2.2) ∧ OnlyP (ConvertIs E) (fun i => typeConvert E i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ OnlyP (CheckIs E) (fun i => typeCheck E i.1 i.2)) ∧ (type_of% checkWrong)
theorem checkRow_proven : CheckRow := ⟨fun E => ⟨fwdE E, convertE E, checkE E⟩, checkWrong⟩
end PyLean.CoreLibs.TypingMod
