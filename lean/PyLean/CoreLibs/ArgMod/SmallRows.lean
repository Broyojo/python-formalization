import PyLean.CoreLibs.ArgMod.Small

/-! The rows of the small functions, with wrong functions. -/

namespace PyLean.CoreLibs.ArgMod.Small

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U β : Type} (W : World ω U)

/-! ### Constructors -/

/-- The attributes of every action, in order. -/
def eleven (o d n c f t h r p m x : Val U) : Attrs U := [("option_strings", o), ("dest", d), ("nargs", n), ("const", c), ("default", f), ("type", t), ("choices", h), ("required", r), ("help", p), ("metavar", m), ("deprecated", x)]
/-- `nargs` is compared with 0 first: equal to it is a ValueError. Then a `const` that is not None needs an `nargs` that is `'?'`. Else the attributes are the arguments. -/
def CheckedIs (zero : String) (a : Args U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Attrs U → St ω U → Prop) : Prop :=
  let all := eleven (strsV a.opts) (.str a.dest) a.nargs a.const a.dflt a.type a.choices a.required a.help a.metavar a.deprecated
  Then (isZero W a.nargs s) R fun z s => if z then R = (.error (.py "ValueError" (cs zero)), s) else
    match a.const with
    | .none => k all s
    | _ => Then (notOpt W a.nargs s) R fun b s => if b then R = (.error (.py "ValueError" (cs "nargs must be '?' to supply const")), s) else k all s
theorem checked_iff (zero : String) (a : Args U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Attrs U → St ω U → Prop) : CheckedIs W zero a s R k ↔ Then (checked W zero a s) R k := by
  unfold CheckedIs checked
  steps
  refine then_congr fun z s => ite_iff (by unfold valueError; steps) ?_
  have he : ∀ v, a.const = v → eleven (strsV a.opts) (.str a.dest) a.nargs v a.dflt a.type a.choices a.required a.help a.metavar a.deprecated = action a := by rintro _ rfl; rfl
  have hv : ∀ (t : PStr) (s : St ω U), Then ((valueError t : M ω U (Attrs U)) s) R k ↔ R = (.error (.py "ValueError" t), s) := fun t s => then_raise _ s R k
  cases hc : a.const <;> simp only [isNone, he _ hc, hv, ite_true, Bool.false_eq_true, ite_false]
def CheckedE (zero : String) (m : Args U → M ω U (Attrs U)) : Prop := ∀ a, Exact (fun s R => CheckedIs W zero a s R fun v s => R = (.ok v, s)) (m a)
def storeText : String := "nargs for store actions must be != 0; if you have nothing to store, actions such as store true or store const may be more appropriate"
def appendText : String := "nargs for append actions must be != 0; if arg strings are not supplying the value to append, the append const action may be more appropriate"
theorem storeE : CheckedE W storeText (store W) := fun a => exact_of fun s R k => checked_iff W _ a s R k
theorem appendE : CheckedE W appendText (append W) := fun a => exact_of fun s R k => checked_iff W _ a s R k
end

/-- The constructors that check nothing: an attribute for each parameter that is passed on; the others are None, or False for `required` and `deprecated`. -/
structure Makers where
  action : ∀ U, Args U → Attrs U
  storeConst : ∀ U, Args U → Attrs U
  storeTrue : ∀ U, Args U → Attrs U
  storeFalse : ∀ U, Args U → Attrs U
  appendConst : ∀ U, Args U → Attrs U
  count : ∀ U, Args U → Attrs U
  help : ∀ U, Args U → Attrs U
  version : ∀ U, Args U → Val U → Attrs U
  pseudo : ∀ U, PStr → List PStr → Val U → Attrs U
  subParsers : ∀ U, Args U → Val U → Val U → U → U → U → Attrs U
def py : Makers := ⟨@action, @storeConst, @storeTrue, @storeFalse, @appendConst, @count, @help, @version, @pseudo, @subParsers⟩
def Makers.Action (m : Makers) : Prop := ∀ U (a : Args U), m.action U a = eleven (strsV a.opts) (.str a.dest) a.nargs a.const a.dflt a.type a.choices a.required a.help a.metavar a.deprecated
def Makers.StoreConst (m : Makers) : Prop := ∀ U (a : Args U), m.storeConst U a = eleven (strsV a.opts) (.str a.dest) (.int 0) a.const a.dflt .none .none a.required a.help .none a.deprecated
def Makers.StoreTrue (m : Makers) : Prop := ∀ U (a : Args U), m.storeTrue U a = eleven (strsV a.opts) (.str a.dest) (.int 0) (.bool true) a.dflt .none .none a.required a.help .none a.deprecated
def Makers.StoreFalse (m : Makers) : Prop := ∀ U (a : Args U), m.storeFalse U a = eleven (strsV a.opts) (.str a.dest) (.int 0) (.bool false) a.dflt .none .none a.required a.help .none a.deprecated
def Makers.AppendConst (m : Makers) : Prop := ∀ U (a : Args U), m.appendConst U a = eleven (strsV a.opts) (.str a.dest) (.int 0) a.const a.dflt .none .none a.required a.help a.metavar a.deprecated
def Makers.Count (m : Makers) : Prop := ∀ U (a : Args U), m.count U a = eleven (strsV a.opts) (.str a.dest) (.int 0) .none a.dflt .none .none a.required a.help .none a.deprecated
def Makers.Help (m : Makers) : Prop := ∀ U (a : Args U), m.help U a = eleven (strsV a.opts) (.str a.dest) (.int 0) .none a.dflt .none .none (.bool false) a.help .none a.deprecated
/-- `deprecated` is always False here. -/
def Makers.Version (m : Makers) : Prop := ∀ U (a : Args U) v, m.version U a v = eleven (strsV a.opts) (.str a.dest) (.int 0) .none a.dflt .none .none (.bool false)
  (if isNone a.help then .str (cs "show program's version number and exit") else a.help) .none (.bool false) ++ [("version", v)]
def Makers.Pseudo (m : Makers) : Prop := ∀ U name (h : Val U), m.pseudo U name [] h = eleven (strsV []) (.str name) .none .none .none .none .none (.bool false) h (.str name) (.bool false) ∧
  ∀ x l, m.pseudo U name (x :: l) h = eleven (strsV []) (.str name) .none .none .none .none .none (.bool false) h (.str (name ++ cs " (" ++ join (cs ", ") (x :: l) ++ cs ")")) (.bool false)
/-- `choices` is the same dict as `_name_parser_map`. -/
def Makers.SubParsers (m : Makers) : Prop := ∀ U (a : Args U) prog cls map l d, m.subParsers U a prog cls map l d =
  [("_prog_prefix", prog), ("_parser_class", cls), ("_name_parser_map", .other map), ("_choices_actions", .other l), ("_deprecated", .other d), ("_color", .bool true)] ++
    eleven (strsV a.opts) (.str a.dest) (.str (cs "A...")) .none .none .none (.other map) a.required a.help a.metavar (.bool false)
def MakersE (m : Makers) : Prop := m.Action ∧ m.StoreConst ∧ m.StoreTrue ∧ m.StoreFalse ∧ m.AppendConst ∧ m.Count ∧ m.Help ∧ m.Version ∧ m.Pseudo ∧ m.SubParsers
theorem makersE : MakersE py := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun U a v => ?_, fun _ name _ => ⟨rfl, fun x l => ?_⟩, fun _ _ _ _ _ _ _ => rfl⟩
  · show version a v = _; unfold version; cases a.help <;> rfl
  · show pseudo name (x :: l) _ = _; unfold pseudo; dsimp only; rw [if_pos (by simp)]; simp only [List.append_assoc]; rfl

/-- The option strings of a `BooleanOptionalAction`: after each one of three characters or more its opposite, `--no-foo` for `--foo` and `-nofoo` for `-foo`, where two equal characters at the beginning make the first kind. The first
one that begins with `no-` or `no` there is a ValueError with it. -/
def Opposite (o : PStr) (r : Except PStr (Option PStr)) : Prop :=
  (o.length ≤ 2 → r = .ok none) ∧ (∀ a rest, o = a :: a :: rest → rest ≠ [] → r = if (cs "no-").isPrefixOf rest then .error o else .ok (some (a :: a :: cs "no-" ++ rest))) ∧
  ∀ a b rest, o = a :: b :: rest → rest ≠ [] → a ≠ b → r = if (cs "no").isPrefixOf (b :: rest) then .error o else .ok (some (a :: cs "no" ++ b :: rest))
theorem pre3 (a b c : Nat) : ∀ l : PStr, l.take 3 = [a, b, c] ↔ ([a, b, c] : PStr).isPrefixOf l
  | [] => by simp
  | [x] => by simp [List.isPrefixOf]
  | [x, y] => by simp [List.isPrefixOf]
  | x :: y :: z :: l => by
    simp only [List.take_succ_cons, List.take_zero, List.isPrefixOf, Bool.and_true, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true]
    constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
theorem pre2 (a b : Nat) : ∀ l : PStr, l.take 2 = [a, b] ↔ ([a, b] : PStr).isPrefixOf l
  | [] => by simp
  | [x] => by simp [List.isPrefixOf]
  | x :: y :: l => by
    simp only [List.take_succ_cons, List.take_zero, List.isPrefixOf, Bool.and_true, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true]
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
theorem opposite (o : PStr) (r : Except PStr (Option PStr)) : Opposite o r ↔ r = negation o := by
  have e1 : cs "no-" = [110, 111, 45] := by decide
  have e2 : cs "no" = [110, 111] := by decide
  unfold Opposite negation
  rcases o with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp
  · simp
  · refine ⟨fun H => H.1 (by simp), fun h => ⟨fun _ => h, fun x rest g hr => ?_, fun x y rest g hr => ?_⟩⟩
    · cases g; exact absurd rfl hr
    · cases g; exact absurd rfl hr
  · dsimp only
    by_cases h : a = b
    · subst h
      rw [if_pos rfl]
      simp only [pre3, e1]
      constructor
      · intro H; exact H.2.1 a (c :: l) rfl (by simp)
      · rintro rfl
        refine ⟨fun h => by simp at h, fun x rest h _ => ?_, fun x y rest h _ hn => ?_⟩
        · cases h; rfl
        · cases h; exact absurd rfl hn
    · rw [if_neg h]
      simp only [pre2, e2]
      constructor
      · intro H; exact H.2.2 a b (c :: l) rfl (by simp) h
      · rintro rfl
        refine ⟨fun h => by simp at h, fun x rest g _ => ?_, fun x y rest g _ _ => ?_⟩
        · cases g; exact absurd rfl h
        · cases g; rfl
/-- The attributes, with the option strings and their opposites in order, and the opposites alone as `neg_option_strings`; or the ValueError of the first option string that is not allowed. -/
def BooleanE (m : ∀ U, Args U → Except (Exc U) (Attrs U)) : Prop := ∀ U (a : Args U),
  (∀ pre o post, a.opts = pre ++ o :: post → (∀ x ∈ pre, ∃ n, Opposite x (.ok n)) → Opposite o (.error o) → m U a = .error (.py "ValueError" (cs "invalid option name " ++ repr o ++ cs " for BooleanOptionalAction"))) ∧
  ∀ f : PStr → Option PStr, (∀ x ∈ a.opts, Opposite x (.ok (f x))) → m U a = .ok (eleven (strsV (a.opts.flatMap fun o => o :: (f o).toList)) (.str a.dest) (.int 0) .none a.dflt .none .none a.required a.help .none a.deprecated ++
    [("neg_option_strings", strsV (a.opts.flatMap fun o => (f o).toList))])
theorem booleanE : BooleanE @boolean := by
  intro U a
  constructor
  · intro pre o post h h1 h2
    have : negations a.opts = .error o := by
      rw [h]
      clear h
      induction pre with
      | nil => rw [List.nil_append]; unfold negations; rw [← (opposite _ _).1 h2]
      | cons x pre ih =>
        obtain ⟨n, hn⟩ := h1 x (by simp)
        rw [List.cons_append]; unfold negations
        rw [← (opposite _ _).1 hn, ih fun y hy => h1 y (by simp [hy])]
    unfold boolean; rw [this]
  · intro f h
    have : ∀ l : List PStr, (∀ x ∈ l, Opposite x (.ok (f x))) → negations l = .ok (l.flatMap (fun o => o :: (f o).toList), l.flatMap fun o => (f o).toList) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro h; unfold negations
        rw [← (opposite _ _).1 (h x (by simp)), ih fun y hy => h y (by simp [hy])]; simp
    unfold boolean; rw [this _ h]; rfl
/-- Every list of option strings is one of the two cases of `BooleanE`. -/
theorem boolean_cases (l : List PStr) : (∃ pre o post, l = pre ++ o :: post ∧ (∀ x ∈ pre, ∃ n, Opposite x (.ok n)) ∧ Opposite o (.error o)) ∨ ∃ f : PStr → Option PStr, ∀ x ∈ l, Opposite x (.ok (f x)) := by
  have herr : ∀ o e, negation o = .error e → e = o := by
    intro o e h; unfold negation at h
    split at h
    · split at h
      · split at h <;> cases h; rfl
      · split at h <;> cases h; rfl
    · cases h
  by_cases h : ∀ x ∈ l, ∃ n, negation x = .ok n
  · right
    refine ⟨fun x => match negation x with | .ok n => n | .error _ => none, fun x hx => (opposite ..).2 ?_⟩
    obtain ⟨n, hn⟩ := h x hx; simp only [hn]
  · left
    induction l with
    | nil => exact absurd (fun x hx => by cases hx) h
    | cons x l ih =>
      cases hn : negation x with
      | error e => exact ⟨[], x, l, rfl, (fun _ hx => by cases hx), (opposite ..).2 (by rw [hn, herr x e hn])⟩
      | ok n =>
        have : ¬ ∀ y ∈ l, ∃ n, negation y = .ok n := fun H => h fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨n, hn⟩
          · exact H y hy
        obtain ⟨pre, o, post, h1, h2, h3⟩ := ih this
        refine ⟨x :: pre, o, post, by rw [h1]; rfl, fun y hy => ?_, h3⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨n, (opposite ..).2 hn.symm⟩
        · exact h2 y hy
def MakerRow : Prop := (∀ (ω U : Type) (W : World ω U), CheckedE W storeText (store W) ∧ CheckedE W appendText (append W)) ∧ MakersE py ∧ BooleanE @boolean ∧
  ∀ l : List PStr, (∃ pre o post, l = pre ++ o :: post ∧ (∀ x ∈ pre, ∃ n, Opposite x (.ok n)) ∧ Opposite o (.error o)) ∨ ∃ f : PStr → Option PStr, ∀ x ∈ l, Opposite x (.ok (f x))
theorem makerRow_proven : MakerRow := ⟨fun _ _ W => ⟨storeE W, appendE W⟩, makersE, booleanE, boolean_cases⟩

def codeA (a : Attrs Nat) : List Nat := a.flatMap fun q => q.1.toList.map Char.toNat ++ q.2.code
def full : Args Nat := { opts := [cs "-x", cs "--yy"], dest := cs "d", nargs := .int 3, const := .int 4, dflt := .int 5, type := .other 6, choices := .int 7, required := .bool true, help := .str [8], metavar := .str [9], deprecated := .bool true }
/-- Wrong constructors for each class: all arguments passed on; no `deprecated`; nothing but the option strings. For `_VersionAction` and `_SubParsersAction` one that passes `deprecated` on. -/
theorem makersWrong : (¬ { py with action := fun _ a => storeConst a }.Action ∧ ¬ { py with action := fun _ a => action { a with deprecated := .bool false } }.Action ∧ ¬ { py with action := fun _ a => action { opts := a.opts } }.Action) ∧
    (¬ { py with storeConst := fun _ a => action a }.StoreConst ∧ ¬ { py with storeConst := fun _ a => storeConst { a with deprecated := .bool false } }.StoreConst ∧ ¬ { py with storeConst := fun _ a => appendConst a }.StoreConst) ∧
    (¬ { py with storeTrue := fun _ a => storeConst a }.StoreTrue ∧ ¬ { py with storeTrue := fun _ a => storeFalse a }.StoreTrue ∧ ¬ { py with storeTrue := fun _ a => storeTrue { a with dflt := .bool false } }.StoreTrue) ∧
    (¬ { py with storeFalse := fun _ a => storeConst a }.StoreFalse ∧ ¬ { py with storeFalse := fun _ a => storeTrue a }.StoreFalse ∧ ¬ { py with storeFalse := fun _ a => storeFalse { a with dflt := .bool true } }.StoreFalse) ∧
    (¬ { py with appendConst := fun _ a => storeConst a }.AppendConst ∧ ¬ { py with appendConst := fun _ a => action a }.AppendConst ∧ ¬ { py with appendConst := fun _ a => count a }.AppendConst) ∧
    (¬ { py with count := fun _ a => storeConst a }.Count ∧ ¬ { py with count := fun _ a => count { a with dflt := .int 0 } }.Count ∧ ¬ { py with count := fun _ a => help a }.Count) ∧
    (¬ { py with help := fun _ a => count a }.Help ∧ ¬ { py with help := fun _ a => action a }.Help ∧ ¬ { py with help := fun _ a => help { a with dest := SUPPRESS } }.Help) ∧
    (¬ { py with version := fun _ a v => help a ++ [("version", v)] }.Version ∧ ¬ { py with version := fun _ a _ => version a .none }.Version ∧ ¬ { py with version := fun _ a v => version { a with help := .none } v }.Version) ∧
    (¬ { py with pseudo := fun _ n _ h => pseudo n [] h }.Pseudo ∧ ¬ { py with pseudo := fun _ n l h => pseudo (n ++ join (cs ", ") l) [] h }.Pseudo ∧ ¬ { py with pseudo := fun _ n l _ => pseudo n l .none }.Pseudo) ∧
    (¬ { py with subParsers := fun _ a p c m l _ => subParsers a p c m l l }.SubParsers ∧ ¬ { py with subParsers := fun _ a p c m l d => subParsers a c p m l d }.SubParsers ∧
      ¬ { py with subParsers := fun _ a p c m l d => subParsers { a with required := .bool false } p c m l d }.SubParsers) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  iterate 21 exact fun h => absurd (congrArg codeA (h Nat full)) (by decide +kernel)
  iterate 3 exact fun h => absurd (congrArg codeA (h Nat full (.int 1))) (by decide +kernel)
  iterate 2 exact fun h => absurd (congrArg codeA ((h Nat [97] (.int 1)).2 [98] [])) (by decide +kernel)
  · exact fun h => absurd (congrArg codeA ((h Nat [97] (.int 1)).1)) (by decide +kernel)
  iterate 3 exact fun h => absurd (congrArg codeA (h Nat full (.int 1) (.int 2) 3 4 5)) (by decide +kernel)
/-- Wrong: no check of 0; `const` always allowed; `const` checked first. -/
theorem checkedWrong : ¬ CheckedE T storeText (fun a => pure (action a)) ∧ ¬ CheckedE T storeText (fun a => do
      if ← isZero T a.nargs then valueError (cs storeText) else pure (action a)) ∧ ¬ CheckedE T storeText (fun a => if isNone a.const then store T a else valueError (cs "nargs must be '?' to supply const")) ∧
    ¬ CheckedE T appendText (fun a => pure (action a)) ∧ ¬ CheckedE T appendText (fun a => do
      if ← isZero T a.nargs then valueError (cs appendText) else pure (action a)) ∧ ¬ CheckedE T appendText (store T) :=
  ⟨fun h => other (storeE T { nargs := .int 0 }) e0 (see codeA) (by decide +kernel) (h _), fun h => other (storeE T { const := .int 1 }) e0 (see codeA) (by decide +kernel) (h _),
   fun h => other (storeE T { nargs := .bool false, const := .int 1 }) e0 (see codeA) (by decide +kernel) (h _), fun h => other (appendE T { nargs := .int 0 }) e0 (see codeA) (by decide +kernel) (h _),
   fun h => other (appendE T { const := .int 1 }) e0 (see codeA) (by decide +kernel) (h _), fun h => other (appendE T { nargs := .int 0 }) e0 (see codeA) (by decide +kernel) (h _)⟩
def codeR (r : Except (Exc Nat) (Attrs Nat)) : List Nat ⊕ Exc Nat := match r with | .ok a => .inl (codeA a) | .error e => .inr e
theorem boolean_other (m : ∀ U, Args U → Except (Exc U) (Attrs U)) (a : Args Nat) (h : codeR (m Nat a) ≠ codeR (boolean a)) : ¬ BooleanE m := by
  intro H
  obtain ⟨h1, h2⟩ := H Nat a; obtain ⟨g1, g2⟩ := booleanE Nat a
  rcases boolean_cases a.opts with ⟨pre, o, post, a1, a2, a3⟩ | ⟨f, hf⟩
  · exact h (by rw [h1 pre o post a1 a2 a3, g1 pre o post a1 a2 a3])
  · exact h (by rw [h2 f hf, g2 f hf])
/-- Wrong: no opposites; `--no-` for a short option too; `-no-foo` for `-foo`; `--no-x` allowed. -/
theorem booleanWrong : ¬ BooleanE (fun _ a => .ok (count a ++ [("neg_option_strings", strsV [])])) ∧ ¬ BooleanE (fun _ a => boolean { a with opts := a.opts.map fun o => if o.length = 2 then o ++ o else o }) ∧
    ¬ BooleanE (fun _ a => boolean { a with opts := a.opts.map fun o => match o with | x :: y :: l => if x = y then o else x :: x :: y :: l | _ => o }) ∧
    ¬ BooleanE (fun _ a => match boolean a with | .ok r => .ok r | .error _ => .ok (count a ++ [("neg_option_strings", strsV [])])) :=
  ⟨boolean_other _ { opts := [cs "--foo"] } (by decide +kernel), boolean_other _ { opts := [cs "-x"] } (by decide +kernel), boolean_other _ { opts := [cs "-foo"] } (by decide +kernel), boolean_other _ { opts := [cs "--no-x"] } (by decide +kernel)⟩

/-- An action whose class accepts `deprecated` has it. This is false: `_VersionAction` accepts it and does not pass it on. -/
def DeprecatedKept : Prop := ∀ (U : Type) (a : Args U) (v : Val U), ∀ r ∈ [action a, storeConst a, storeTrue a, storeFalse a, appendConst a, count a, help a, version a v], r.lookup "deprecated" = some a.deprecated
theorem deprecatedKept_refuted : ¬ DeprecatedKept := fun h => by
  have := h Nat { deprecated := .bool true } .none (version { deprecated := .bool true } .none) (by simp)
  exact absurd (congrArg (fun o : Option (Val Nat) => (o.getD .none).code) this) (by decide +kernel)
/-- It holds for all other classes. -/
theorem deprecated_rest (U : Type) (a : Args U) : ∀ r ∈ [action a, storeConst a, storeTrue a, storeFalse a, appendConst a, count a, help a], r.lookup "deprecated" = some a.deprecated := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
end PyLean.CoreLibs.ArgMod.Small
