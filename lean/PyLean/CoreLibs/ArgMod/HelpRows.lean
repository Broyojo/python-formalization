import PyLean.CoreLibs.ArgMod.Help

/-!
What the small functions of `HelpFormatter` give, as equations that leave no input out. Each statement is about any function, is proven for the model, and is refuted
for three wrong functions.
-/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- A small outside: lines of one word, and an operator `%` that puts the first value at the end. -/
def E0 : Env Nat where
  wrap s w := if w < 3 then .error (.py "ValueError" []) else .ok (words s)
  fill s w i := .ok (i ++ s ++ [w.toNat])
  mod s p := match p with | (_, .str t) :: _ => .ok (s ++ t) | _ => .error (.py "KeyError" [])
  lines s k := if k then [s, [1]] else [s]
  upper s := s.map (· - 32)
  decolor s := s.filter (· ≠ 7)
  str v := match v with | .str s => .ok s | .int n => .ok (intText n) | _ => .error (.py "TypeError" [])
  elems n := .ok [.int n]
  name _ := none
  typeName a := match a.type with | some n => .ok [n] | none => .error (.py "AttributeError" [])
  vars a := [(cs "prog", .none), (cs "dest", .str a.dest)]
  subs a := if a.id = 9 then some [{ opts := [cs "-q"] }] else none

/-- `_join_parts`: the parts one after the other, without the empty ones and `SUPPRESS`. -/
def JoinRow (f : List PStr → PStr) : Prop := f [] = [] ∧ ∀ p l, f (p :: l) = if p = SUPPRESS then f l else p ++ f l
theorem join_row : JoinRow joinParts := by
  refine ⟨rfl, fun p l => ?_⟩
  by_cases h : p = SUPPRESS
  · simp [joinParts, h]
  · by_cases h' : p = [] <;> simp [joinParts, h, h']
theorem join_wrong : ¬ JoinRow List.flatten ∧ ¬ JoinRow (fun l => joinParts (l.take 1)) ∧ ¬ JoinRow (fun l => join [32] l) :=
  ⟨fun h => absurd (h.2 SUPPRESS []) (by decide +kernel), fun h => absurd (h.2 [1] [[2]]) (by decide +kernel), fun h => absurd (h.2 [1] [[2]]) (by decide +kernel)⟩

/-- `_is_long_option`. -/
def LongRow (f : PStr → Bool) : Prop := ∀ s, f s = true ↔ 2 < s.length
theorem long_row : LongRow isLong := fun s => by simp [isLong]
theorem long_wrong : ¬ LongRow (fun s => decide (2 ≤ s.length)) ∧ ¬ LongRow (fun s => decide ([45, 45].isPrefixOf s)) ∧ ¬ LongRow (fun _ => true) :=
  ⟨fun h => absurd (h [1, 2]) (by decide), fun h => absurd (h [45, 97, 98]) (by decide), fun h => absurd (h []) (by decide)⟩

section
variable {U : Type}
/-- The shape of a function of an action. -/
abbrev OnAct (U α : Type) := Env U → Fmt → Act U → R U α

/-- `_get_default_metavar_for_optional` and `_for_positional`: the destination, in capitals for an option; `type.__name__`, or its error, in the class for types. -/
def MetaRow (o p : ∀ {U : Type}, OnAct U PStr) : Prop := ∀ {U : Type} (E : Env U) F (a : Act U),
  (F.style.types = false → o E F a = .ok (E.upper a.dest) ∧ p E F a = .ok a.dest) ∧ (F.style.types = true → o E F a = E.typeName a ∧ p E F a = E.typeName a)
theorem meta_row : MetaRow metaOpt metaPos := fun E F a => ⟨fun h => by simp [metaOpt, metaPos, h], fun h => by simp [metaOpt, metaPos, h]⟩
def AT : Act Nat := { dest := cs "dd", type := some 5, opts := [cs "-a", cs "--bb"], help := some (cs "h"), metavar := .str (cs "M") }
def FT : Fmt := { prog := cs "p", style := { types := true } }
def F0 : Fmt := { prog := cs "p" }
/-- Refutes a statement at an action, a formatter and the small outside. -/
macro "at0" : tactic => `(tactic| (intro h; first | exact absurd (h E0 F0 AT) (by decide +kernel) | exact absurd (h E0 FT AT) (by decide +kernel) | exact absurd (h E0 FT {}) (by decide +kernel)))
deriving instance DecidableEq for Exc, Except
theorem meta_wrong :
    ¬ MetaRow metaPos metaPos ∧ ¬ MetaRow metaOpt metaOpt ∧ ¬ MetaRow (fun E F a => if F.style.types then .ok [] else metaOpt E F a) metaPos ∧
    ¬ MetaRow metaOpt (fun E F a => if F.style.types then .ok a.dest else metaPos E F a) ∧ ¬ MetaRow (fun E _ a => .ok (E.upper a.dest)) metaPos ∧ ¬ MetaRow metaOpt (fun _ _ _ => .ok []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> at0

/-- `_metavar_formatter(action, default)(n)`: a tuple as it is, whatever `n`; else `n` times one text: the metavar, the choices in braces with commas, or the default. -/
def MetavarRow (f : ∀ {U : Type}, Env U → Act U → PStr → Int → R U (List PStr)) : Prop := ∀ {U : Type} (E : Env U) (a : Act U) d n,
  (∀ l, a.metavar = .tuple l → f E a d n = .ok l) ∧ (∀ s, a.metavar = .str s → f E a d n = .ok (List.replicate n.toNat s)) ∧
  (a.metavar = .none →
    (∀ (_ : a.choices = .none), f E a d n = .ok (List.replicate n.toNat d)) ∧
    (∀ s, a.choices = .chars s → f E a d n = .ok (List.replicate n.toNat (cs "{" ++ join [44] (s.map fun c => [c]) ++ cs "}"))) ∧
    (∀ l e, a.choices = .list l → l.mapM E.str = .error e → f E a d n = .error e) ∧
    (∀ l t, a.choices = .list l → l.mapM E.str = .ok t → f E a d n = .ok (List.replicate n.toNat (cs "{" ++ join [44] t ++ cs "}"))) ∧
    (∀ u e, a.choices = .other u → E.elems u = .error e → f E a d n = .error e) ∧
    (∀ u l e, a.choices = .other u → E.elems u = .ok l → l.mapM E.str = .error e → f E a d n = .error e) ∧
    (∀ u l t, a.choices = .other u → E.elems u = .ok l → l.mapM E.str = .ok t → f E a d n = .ok (List.replicate n.toNat (cs "{" ++ join [44] t ++ cs "}"))))
def metavarN (E : Env U) (a : Act U) (d : PStr) (n : Int) : R U (List PStr) := do .ok (tupleOf (← metavar E a d) n)
theorem metavar_row : MetavarRow metavarN := by
  intro U E a d n
  refine ⟨fun l h => by simp [metavarN, metavar, h, tupleOf, bind, Except.bind], fun s h => by simp [metavarN, metavar, h, tupleOf, bind, Except.bind], fun h => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals intros; simp_all [metavarN, metavar, tupleOf, choiceTexts, bind, Except.bind]
def AC : Act Nat := { choices := .list [.int 1, .str [98]] }
theorem metavar_wrong :
    ¬ MetavarRow (fun E a d n => metavarN E { a with choices := .none } d n) ∧ ¬ MetavarRow (fun E a d _ => metavarN E a d 1) ∧ ¬ MetavarRow (fun _ _ d n => .ok (List.replicate n.toNat d)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (((h E0 AC [] 1).2.2 rfl).2.2.2.1 _ [[49], [98]] rfl rfl) (by decide +kernel)
  · exact absurd ((h E0 AT [] 2).2.1 (cs "M") rfl) (by decide +kernel)
  · exact absurd ((h E0 AT [] 2).2.1 (cs "M") rfl) (by decide +kernel)

/-- The error of `%` for a tuple of `n` items where `k` are asked for. -/
def countError (k n : Nat) : R U PStr :=
  if n < k then bad "TypeError" ("not enough arguments for format string (got " ++ toString n ++ ")") else bad "TypeError" ("not all arguments converted during string formatting (required " ++ toString k ++ ", got " ++ toString n ++ ")")
/-- What `_format_args` makes of the metavars, for each `nargs`. -/
def argsText (n : NArgs) (m : Int → List PStr) : R U PStr := match n with
  | .one => match m 1 with | [x] => .ok x | l => countError 1 l.length
  | .opt => match m 1 with | [x] => .ok (cs "[" ++ x ++ cs "]") | l => countError 1 l.length
  | .star => match m 1 with | [x] => .ok (cs "[" ++ x ++ cs " ...]") | [x, y] => .ok (cs "[" ++ x ++ cs " [" ++ y ++ cs " ...]]") | l => countError 1 l.length
  | .plus => match m 2 with | [x, y] => .ok (x ++ cs " [" ++ y ++ cs " ...]") | l => countError 2 l.length
  | .rem => .ok (cs "...")
  | .parser => match m 1 with | [x] => .ok (x ++ cs " ...") | l => countError 1 l.length
  | .sup => .ok []
  | .num k => if (m k).length = k.toNat then .ok (join [32] (m k)) else countError k.toNat (m k).length
  | .bad => bad "ValueError" "invalid nargs value"
/-- `_format_args`: the error of the metavar, whatever `nargs` is; else the text above. -/
def ArgsRow (f : ∀ {U : Type}, Env U → Act U → PStr → R U PStr) : Prop := ∀ {U : Type} (E : Env U) (a : Act U) d,
  (∀ e, metavar E a d = .error e → f E a d = .error e) ∧ (∀ m, metavar E a d = .ok m → f E a d = argsText a.nargs (tupleOf m))
theorem fillIn_bad (p : List String) (l : List PStr) (h : l.length ≠ p.length - 1) : (fillIn p l : R U PStr) = countError (p.length - 1) l.length := by
  unfold fillIn countError
  by_cases h1 : l.length < p.length - 1
  · simp [h1]
  · have h2 : p.length - 1 < l.length := by omega
    simp [h1, h2]
theorem zip_join (l : List PStr) (n : Nat) (h : l.length = n + 1) : ((l.zip (List.replicate n " " ++ [""])).map fun q => q.1 ++ cs q.2).flatten = join [32] l := by
  induction n generalizing l with
  | zero => match l, h with | [x], _ => simp [join, cs]
  | succ n ih => match l, h with | x :: y :: l, h => rw [List.replicate_succ, List.cons_append, List.zip_cons_cons, List.map_cons, List.flatten_cons, ih (y :: l) (by simpa using h)]; simp [join, cs]
theorem fillIn_num (n : Int) (l : List PStr) : (fillIn ("" :: List.replicate (n.toNat - 1) " " ++ (if n ≤ 0 then [] else [""])) l : R U PStr) = if l.length = n.toNat then .ok (join [32] l) else countError n.toNat l.length := by
  have hl : ("" :: List.replicate (n.toNat - 1) " " ++ (if n ≤ 0 then [] else [""])).length - 1 = n.toNat := by split <;> simp <;> omega
  by_cases h : l.length = n.toNat
  · rw [if_pos h]
    unfold fillIn
    rw [hl, if_neg (by omega), if_neg (by omega)]
    by_cases h0 : n ≤ 0
    · have : l = [] := List.length_eq_zero_iff.1 (by omega)
      subst this; simp [join, cs]
    · simp only [h0, if_false, List.cons_append, List.drop_succ_cons, List.drop_zero, List.headD_cons]
      rw [zip_join l (n.toNat - 1) (by omega)]; simp [cs]
  · rw [if_neg h, fillIn_bad _ _ (by rw [hl]; exact h), hl]
theorem args_row : ArgsRow formatArgs := by
  intro U E a d
  refine ⟨fun e h => by simp [formatArgs, h, bind, Except.bind], fun m h => ?_⟩
  simp only [formatArgs, h, bind, Except.bind]
  cases a.nargs <;> simp only [argsText]
  case num n => exact fillIn_num n _
  case one => rcases h : tupleOf m 1 with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> first | (exact fillIn_bad _ _ (by simp)) | simp [fillIn, cs]
  case opt => rcases h : tupleOf m 1 with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> first | (exact fillIn_bad _ _ (by simp)) | simp [fillIn, cs]
  case parser => rcases h : tupleOf m 1 with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> first | (exact fillIn_bad _ _ (by simp)) | simp [fillIn, cs]
  case plus => rcases h : tupleOf m 2 with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> first | (exact fillIn_bad _ _ (by simp)) | simp [fillIn, cs]
  case star => rcases h : tupleOf m 1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> first | (simp [fillIn, cs]; done) | (rw [if_neg (by simp)]; exact fillIn_bad _ _ (by simp))
theorem args_wrong :
    ¬ ArgsRow (fun E a d => formatArgs E { a with nargs := .one } d) ∧ ¬ ArgsRow (fun E a d => formatArgs E { a with metavar := .none } d) ∧ ¬ ArgsRow (fun E a d => if a.nargs = .bad then .ok [] else formatArgs E a d) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h E0 { AT with nargs := .opt } []).2 _ rfl) (by decide +kernel)
  · exact absurd ((h E0 { AT with nargs := .plus } []).2 _ rfl) (by decide +kernel)
  · exact absurd ((h E0 { AT with nargs := .bad } []).2 _ rfl) (by decide +kernel)

/-- `_format_action_invocation`: for a positional its metavars with spaces; for an option its strings with commas, each in the colour of its length, and once, at the end,
the arguments, if there can be any. -/
def InvocationRow (f : ∀ {U : Type}, OnAct U PStr) : Prop := ∀ {U : Type} (E : Env U) F (a : Act U),
  let names := join (cs ", ") (a.opts.map fun s => (if 2 < s.length then F.t.long else F.t.short) ++ s ++ F.t.reset)
  (a.opts = [] → (∀ e, metaPos E F a = .error e → f E F a = .error e) ∧
    ∀ d, metaPos E F a = .ok d → (∀ e, metavarN E a d 1 = .error e → f E F a = .error e) ∧ (∀ l, metavarN E a d 1 = .ok l → f E F a = .ok (F.t.action ++ join [32] l ++ F.t.reset))) ∧
  (a.opts ≠ [] → (a.nargs = .num 0 → f E F a = .ok names) ∧
    (a.nargs ≠ .num 0 → (∀ e, metaOpt E F a = .error e → f E F a = .error e) ∧
      ∀ d, metaOpt E F a = .ok d → (∀ e, formatArgs E a d = .error e → f E F a = .error e) ∧ (∀ s, formatArgs E a d = .ok s → f E F a = .ok (names ++ [32] ++ F.t.label ++ s ++ F.t.reset))))
theorem invocation_row : InvocationRow invocation := by
  intro U E F a
  have hc : colored F F.t.long F.t.short = fun s => (if 2 < s.length then F.t.long else F.t.short) ++ s ++ F.t.reset := by funext s; simp [colored, isLong]
  refine ⟨fun h => ⟨fun e h1 => by simp [invocation, h, h1, bind, Except.bind], fun d h1 => ?_⟩, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun e h2 => ?_, fun d h2 => ⟨fun e h3 => ?_, fun s h3 => ?_⟩⟩⟩⟩
  · constructor <;> (intro x hx; revert hx; simp only [invocation, h, h1, bind, Except.bind, metavarN, if_true]; cases metavar E a d <;> simp <;> intro hx <;> simp [hx])
  · simp [invocation, h, noArgs, h1, hc]
  · simp [invocation, h, noArgs, h1, h2, bind, Except.bind]
  · simp [invocation, h, noArgs, h1, h2, h3, bind, Except.bind]
  · simp [invocation, h, noArgs, h1, h2, h3, bind, Except.bind, hc, cs]
theorem invocation_wrong :
    ¬ InvocationRow (fun E F a => invocation E F { a with opts := a.opts.take 1 }) ∧ ¬ InvocationRow (fun E F a => invocation E F { a with nargs := .num 0 }) ∧ ¬ InvocationRow (fun E F a => invocation E F { a with metavar := .none }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd ((((h E0 F0 AT).2 (by decide)).2 (by decide)).2 _ rfl |>.2 (cs "M") (by decide +kernel)) (by decide +kernel)

/-- `_get_help_string`: the help as it is; in the class for defaults, None counts as the empty text, and ` (default: %(default)s)`, with the codes around, goes at the end, exactly if
the text has no `%(default)`, the default is not `SUPPRESS`, the action is not required, and it is an option or takes `?` or `*`. -/
def HelpStringRow (f : ∀ {U : Type}, Fmt → Act U → Option PStr) : Prop := ∀ {U : Type} F (a : Act U),
  (F.style.defaults = false → f F a = a.help) ∧
  (F.style.defaults = true →
    let h := a.help.getD []
    let wants := hasSub (cs "%(default)") h = false ∧ isSup a.dflt = false ∧ a.required = false ∧ (a.opts ≠ [] ∨ a.nargs = .opt ∨ a.nargs = .star)
    (wants → f F a = some (h ++ cs " " ++ F.t.dflt ++ cs "(default: " ++ F.t.reset ++ cs "%(default)s" ++ F.t.dflt ++ cs ")" ++ F.t.reset)) ∧ (¬ wants → f F a = some h))
theorem helpString_row : HelpStringRow helpString := by
  intro U F a
  refine ⟨fun h => by simp [helpString, h], fun h => ⟨fun w => ?_, fun w => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := w
    simp only [helpString, h, if_true]
    rw [if_pos]
    simpa [h1, h2, h3, or_assoc] using h4
  · simp only [helpString, h, if_true]
    rw [if_neg]
    intro hh; apply w
    simpa [and_assoc, or_assoc] using hh
def FD : Fmt := { prog := cs "p", style := { defaults := true } }
theorem helpString_wrong :
    ¬ HelpStringRow (fun _ a => a.help) ∧ ¬ HelpStringRow (fun F a => helpString F { a with required := false }) ∧ ¬ HelpStringRow (fun F a => (helpString F a).map (· ++ [46])) ∧ ¬ HelpStringRow (fun F a => helpString { F with style := { defaults := true } } a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (((h FD AT).2 rfl).1 (by decide +kernel)) (by decide +kernel)
  · exact absurd (((h FD { AT with required := true }).2 rfl).2 (by decide +kernel)) (by decide +kernel)
  · exact absurd ((h F0 AT).1 rfl) (by decide +kernel)
  · exact absurd ((h F0 AT).1 rfl) (by decide +kernel)

/-! ### Blanks -/

/-- A run of ASCII white space becomes one space; everything else stays. -/
def BlanksRow (f : PStr → PStr) : Prop := f [] = [] ∧ (∀ c s, isAsciiSpace c = false → f (c :: s) = c :: f s) ∧
  (∀ w s, w ≠ [] → (∀ c ∈ w, isAsciiSpace c = true) → (∀ c, s.head? = some c → isAsciiSpace c = false) → f (w ++ s) = 32 :: f s)
theorem oneSpace_skip (c d : Nat) (l : PStr) (h : isAsciiSpace c = true) (h' : isAsciiSpace d = true) : oneSpace (c :: d :: l) = oneSpace (d :: l) := by rw [oneSpace]; simp [h, h']
theorem blanks_row : BlanksRow oneSpace := by
  refine ⟨rfl, fun c s h => by cases s <;> simp [oneSpace, h], fun w => ?_⟩
  induction w with
  | nil => intro s h; exact absurd rfl h
  | cons c w ih =>
    intro s _ hw hs
    cases w with
    | nil => cases s with
      | nil => simp [oneSpace, hw c (by simp)]
      | cons d s => simp [oneSpace, hw c (by simp), hs d rfl]
    | cons d w =>
      rw [List.cons_append, List.cons_append, oneSpace_skip c d _ (hw c (by simp)) (hw d (by simp))]
      exact ih s (by simp) (fun x hx => hw x (by simp [hx])) hs
/-- `_fill_text`: the text with each run of blanks as one space and none at the ends, filled by `textwrap`; in the raw classes each line as it is after the indent. -/
def FillRow (f : ∀ {U : Type}, Env U → Fmt → PStr → Int → PStr → R U PStr) : Prop := ∀ {U : Type} (E : Env U) F s w i,
  (F.style.rawDesc = false → F.style.rawText = false → f E F s w i = E.fill (strip (oneSpace s)) w i) ∧
  (F.style.rawDesc = true ∨ F.style.rawText = true → f E F s w i = .ok (((E.lines s true).map fun l => i ++ l).flatten))
theorem fill_row : FillRow fillText := fun E F s w i => ⟨fun h h' => by simp [fillText, h, h'], fun h => by simp only [fillText]; rw [if_pos h]⟩
def FR : Fmt := { prog := cs "p", style := { rawDesc := true } }
theorem fill_wrong :
    ¬ FillRow (fun E _ s w i => E.fill (strip (oneSpace s)) w i) ∧ ¬ FillRow (fun E _ s w i => E.fill s w i) ∧ ¬ FillRow (fun E F s w _ => fillText E F s w []) ∧
    ¬ FillRow (fun E F s w i => if F.style.rawDesc then .ok (i ++ s) else fillText E F s w i) ∧ ¬ FillRow (fun E F s w i => if F.style.rawDesc then .ok (((E.lines s false).map fun l => i ++ l).flatten) else fillText E F s w i) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h E0 FR [97] 5 [32]).2 (.inl rfl)) (by decide +kernel)
  · exact absurd ((h E0 F0 [97, 32] 5 [32]).1 rfl rfl) (by decide +kernel)
  · exact absurd ((h E0 F0 [97] 5 [32]).1 rfl rfl) (by decide +kernel)
  · exact absurd ((h E0 FR [97] 5 [32]).2 (.inl rfl)) (by decide +kernel)
  · exact absurd ((h E0 FR [97] 5 [32]).2 (.inl rfl)) (by decide +kernel)

/-- `_format_text`: `%` only if `%(prog)` is in the text; a width of at least 11; markup; a blank line at the end. -/
def TextRow (f : ∀ {U : Type}, Env U → Fmt → Int → PStr → R U PStr) : Prop := ∀ {U : Type} (E : Env U) F ind s,
  let fin (s : PStr) := (∀ e, fillText E F s (max (F.width - ind) 11) (spaces ind) = .error e → f E F ind s = .error e) ∧
    (∀ t, fillText E F s (max (F.width - ind) 11) (spaces ind) = .ok t → f E F ind s = .ok (markup F t ++ [10, 10]))
  (hasSub (cs "%(prog)") s = false → fin s) ∧ (hasSub (cs "%(prog)") s = true → (∀ e, E.mod s [(cs "prog", .str F.prog)] = .error e → f E F ind s = .error e) ∧ (∀ s', E.mod s [(cs "prog", .str F.prog)] = .ok s' →
    (∀ e, fillText E F s' (max (F.width - ind) 11) (spaces ind) = .error e → f E F ind s = .error e) ∧ (∀ t, fillText E F s' (max (F.width - ind) 11) (spaces ind) = .ok t → f E F ind s = .ok (markup F t ++ [10, 10]))))
theorem text_row : TextRow formatText := by
  intro U E F ind s
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, fun s' hs => ⟨?_, ?_⟩⟩⟩ <;> intros <;> simp_all [formatText, bind, Except.bind, cs]
theorem text_wrong :
    ¬ TextRow (fun E F ind s => formatText E F (ind + 1) s) ∧ ¬ TextRow (fun E F ind s => do .ok (markup F (← fillText E F s (F.width - ind) (spaces ind)) ++ [10, 10])) ∧ ¬ TextRow (fun E F ind s => do .ok ((← formatText E F ind s) ++ [10])) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (((h E0 F0 0 [97]).1 (by decide +kernel)).2 _ rfl) (by decide +kernel)
  · exact absurd (((h E0 { F0 with width := 3 } 0 [97]).1 (by decide +kernel)).2 _ rfl) (by decide +kernel)
  · exact absurd (((h E0 F0 0 [97]).1 (by decide +kernel)).2 _ rfl) (by decide +kernel)
end
end PyLean.CoreLibs.ArgMod.Help
