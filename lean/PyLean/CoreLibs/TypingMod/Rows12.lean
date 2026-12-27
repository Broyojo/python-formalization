import PyLean.CoreLibs.TypingMod.Rows11
import PyLean.CoreLibs.TypingMod.Simple

/-! What the registry names for Lib/typing.py, twelfth part: short methods and functions. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

theorem nameAttr_iff (s : PStr) : isNameAttr s = true ↔ s = cs "__name__" ∨ s = cs "__qualname__" := by simp [isNameAttr]
/-- A branch on a question. -/
theorem iteE {α : Type} (P : Prop) [Decidable P] (a b r : α) : ((P → r = a) ∧ (¬ P → r = b)) ↔ r = if P then a else b := by by_cases h : P <;> simp [h]

/-! ### Special forms -/

/-- A TypeError unless there is a keyword `_root`; nothing else is looked at. -/
def FinalIs (i : List Ob × Kw) (r : R Unit) : Prop := ((∃ v, (cs "_root", v) ∈ i.2) → r = .ok ()) ∧ ((∀ v, (cs "_root", v) ∉ i.2) → r = .error ("TypeError", cs "Cannot subclass special typing classes"))
theorem finalInitE : OnlyP FinalIs (fun i => finalInit i.1 i.2) := by
  rintro ⟨a, kw⟩ r; unfold FinalIs finalInit; dsimp only
  have h : kw.any (fun p => p.1 = cs "_root") = true ↔ ∃ v, (cs "_root", v) ∈ kw := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨⟨k, v⟩, h, e⟩ => ⟨v, by simp only [decide_eq_true_eq] at e; rw [← e]; exact h⟩, fun ⟨v, h⟩ => ⟨_, h, by simp⟩⟩
  have h2 : (∀ v, (cs "_root", v) ∉ kw) ↔ ¬ ∃ v, (cs "_root", v) ∈ kw := by simp
  rw [h2, ← h]; by_cases k : kw.any (fun p => p.1 = cs "_root") = true
  · rw [if_neg fun h => h k]; simp only [k, true_implies, not_true_eq_false, false_implies, and_true]; rfl
  · rw [if_pos k]; simp [eq_false_of_ne_true k, tErr]
/-- The three fields of a new special form. -/
theorem sfInitE : OnlyP (fun (g : Getter) (f : SF) => f.getter = g ∧ f.name = g.name ∧ f.doc = g.doc) sfInit := by
  intro g f; obtain ⟨a, b, c⟩ := f; simp only [sfInit, SF.mk.injEq]
theorem sfGetattrE : OnlyP (fun (i : SF × PStr) r => (i.2 = cs "__name__" ∨ i.2 = cs "__qualname__" → r = .ok i.1.name) ∧ (¬ (i.2 = cs "__name__" ∨ i.2 = cs "__qualname__") → r = .error ("AttributeError", i.2))) (fun i => sfGetattr i.1 i.2) := by
  rintro ⟨f, s⟩ r; dsimp only; unfold sfGetattr; rw [iteE]; simp only [← nameAttr_iff]; rfl
/-- The bodies of `__mro_entries__`, `__repr__`, `__reduce__`, `__call__`, `__instancecheck__`, `__subclasscheck__` and of `TypeForm(...)` are constant: each reads the name alone, or gives its argument. -/
def ConstForms : Prop :=
  (∀ f b, sfMro f b = .error ("TypeError", cs "Cannot subclass typing." ++ f.name)) ∧ (∀ f, sfRepr f = cs "typing." ++ f.name) ∧ (∀ f, sfReduce f = f.name) ∧ (∀ f a k, sfCall f a k = .error ("TypeError", cs "Cannot instantiate typing." ++ f.name)) ∧
  (∀ f o, sfInst f o = .error ("TypeError", cs "typing." ++ f.name ++ cs " cannot be used with isinstance()")) ∧ (∀ f o, sfSub f o = .error ("TypeError", cs "typing." ++ f.name ++ cs " cannot be used with issubclass()")) ∧ ∀ f x, typeFormCall f x = .ok x
theorem constForms : ConstForms := ⟨fun f _ => by unfold sfMro sfRepr; rw [← List.append_assoc]; rfl, fun _ => rfl, fun _ => rfl, fun f _ _ => by unfold sfCall sfRepr; rw [← List.append_assoc]; rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
/-- `__getitem__`: one call of the function with the form and the parameters, as one argument, or, for Literal and Annotated, a tuple as so many arguments. -/
def ItemIs (call : Getter → SF → List Ob → R Ob) (typed : Bool) (i : SF × Ob) (r : R Ob) : Prop :=
  (typed = false → r = call i.1.getter i.1 [i.2]) ∧ (typed = true → (∀ l, i.2 = .tup l → r = call i.1.getter i.1 l) ∧ ((∀ l, i.2 ≠ .tup l) → r = call i.1.getter i.1 [i.2]))
theorem sfItemE (call : Getter → SF → List Ob → R Ob) : OnlyP (ItemIs call false) (fun i => sfItem call i.1 i.2) ∧ OnlyP (ItemIs call true) (fun i => sfTyped call i.1 i.2) := by
  constructor
  · rintro ⟨f, x⟩ r; simp [ItemIs, sfItem]
  · rintro ⟨f, x⟩ r; unfold ItemIs sfTyped; cases x <;> simp [items]
def getI : Getter := ⟨cs "N", some (cs "D"), 1⟩
def sfI : SF := ⟨⟨cs "N2", none, 2⟩, cs "N", some (cs "D")⟩
def callI2 (g : Getter) (f : SF) (l : List Ob) : R Ob := .ok (.tup (.str g.name :: .str f.name :: l))
/-- Wrong ones for `__init_subclass__`: always good; always an error; `_root` as an argument counts. For `__init__`: without the docstring; another name; the function is lost. For `__getattr__`: `__name__` alone; the name of the function; each dunder. For the constant ones: the text of a neighbour; the name of the function; for `TypeForm(x)` an error. For `__getitem__`: a tuple is taken apart; it is not; the form is not given on. -/
theorem formsWrong : (let S := FinalIs;
      ¬ OnlyP S (fun _ => .ok ()) ∧ ¬ OnlyP S (fun i => finalInit i.1 []) ∧ ¬ OnlyP S (fun i => if i.1 ≠ [] then .ok () else finalInit i.1 i.2)) ∧
    (let S := fun (g : Getter) (f : SF) => f.getter = g ∧ f.name = g.name ∧ f.doc = g.doc;
      ¬ OnlyP S (fun g => ⟨g, g.name, none⟩) ∧ ¬ OnlyP S (fun g => ⟨g, cs "typing." ++ g.name, g.doc⟩) ∧ ¬ OnlyP S (fun g => ⟨{ g with id := 0 }, g.name, g.doc⟩)) ∧
    (let S := fun (i : SF × PStr) r => (i.2 = cs "__name__" ∨ i.2 = cs "__qualname__" → r = .ok i.1.name) ∧ (¬ (i.2 = cs "__name__" ∨ i.2 = cs "__qualname__") → r = .error ("AttributeError", i.2));
      ¬ OnlyP S (fun i => if i.2 = cs "__name__" then .ok i.1.name else .error ("AttributeError", i.2)) ∧ ¬ OnlyP S (fun i => sfGetattr { i.1 with name := i.1.getter.name } i.2) ∧ ¬ OnlyP S (fun i => if dunder i.2 then .ok i.1.name else sfGetattr i.1 i.2)) ∧
    (sfMro sfI [] ≠ sfMro { sfI with name := sfI.getter.name } [] ∧ sfRepr sfI ≠ sfI.name ∧ sfReduce sfI ≠ sfRepr sfI ∧ sfCall sfI [] [] ≠ .ok .none ∧ sfInst sfI intT ≠ sfSub sfI intT ∧ sfSub sfI intT ≠ .ok false ∧ typeFormCall sfI intT ≠ sfCall sfI [intT] []) ∧
    (¬ OnlyP (ItemIs callI2 false) (fun i => sfTyped callI2 i.1 i.2) ∧ ¬ OnlyP (ItemIs callI2 false) (fun i => sfItem callI2 { i.1 with name := [] } i.2) ∧ ¬ OnlyP (ItemIs callI2 false) (fun i => .ok i.2) ∧
      ¬ OnlyP (ItemIs callI2 true) (fun i => sfItem callI2 i.1 i.2) ∧ ¬ OnlyP (ItemIs callI2 true) (fun i => sfTyped callI2 { i.1 with name := [] } i.2) ∧ ¬ OnlyP (ItemIs callI2 true) (fun i => callI2 i.1.getter i.1 (items i.2).eraseDups)) :=
  ⟨⟨notOnlyP finalInitE ([], []) (by decide +kernel), notOnlyP finalInitE ([], [(cs "_root", .none)]) (by decide +kernel), notOnlyP finalInitE ([.str (cs "_root")], []) (by decide +kernel)⟩,
    ⟨notOnlyP sfInitE getI (by decide +kernel), notOnlyP sfInitE getI (by decide +kernel), notOnlyP sfInitE getI (by decide +kernel)⟩,
    ⟨notOnlyP sfGetattrE (sfI, cs "__qualname__") (by decide +kernel), notOnlyP sfGetattrE (sfI, cs "__name__") (by decide +kernel), notOnlyP sfGetattrE (sfI, cs "__x__") (by decide +kernel)⟩, by decide +kernel,
    ⟨notOnlyP (sfItemE callI2).1 (sfI, .tup []) (by decide +kernel), notOnlyP (sfItemE callI2).1 (sfI, intT) (by decide +kernel), notOnlyP (sfItemE callI2).1 (sfI, intT) (by decide +kernel),
      notOnlyP (sfItemE callI2).2 (sfI, .tup []) (by decide +kernel), notOnlyP (sfItemE callI2).2 (sfI, intT) (by decide +kernel), notOnlyP (sfItemE callI2).2 (sfI, .tup [intT, intT]) (by decide +kernel)⟩⟩
def FormsRow : Prop := (OnlyP FinalIs (fun i => finalInit i.1 i.2) ∧ OnlyP (fun (g : Getter) (f : SF) => f.getter = g ∧ f.name = g.name ∧ f.doc = g.doc) sfInit ∧
    OnlyP (fun (i : SF × PStr) r => (i.2 = cs "__name__" ∨ i.2 = cs "__qualname__" → r = .ok i.1.name) ∧ (¬ (i.2 = cs "__name__" ∨ i.2 = cs "__qualname__") → r = .error ("AttributeError", i.2))) (fun i => sfGetattr i.1 i.2) ∧
    ConstForms ∧ ∀ call, OnlyP (ItemIs call false) (fun i => sfItem call i.1 i.2) ∧ OnlyP (ItemIs call true) (fun i => sfTyped call i.1 i.2)) ∧ (type_of% formsWrong)
theorem formsRow_proven : FormsRow := ⟨⟨finalInitE, sfInitE, sfGetattrE, constForms, sfItemE⟩, formsWrong⟩

/-! ### `Any` -/

/-- For `Any` itself a TypeError, or the text `typing.Any`; for a subclass what the method of the base gives, where `object.__new__` gets no arguments. -/
def AnyRow : Prop :=
  (∀ sup o, anyInst true sup o = .error ("TypeError", cs "typing.Any cannot be used with isinstance()")) ∧ (∀ sup o, anyInst false sup o = sup o) ∧ (∀ sup, anyRepr true sup = .ok (cs "typing.Any")) ∧ (∀ sup, anyRepr false sup = sup) ∧
  (∀ sup a k, anyNew true sup a k = .error ("TypeError", cs "Any cannot be instantiated")) ∧ (∀ sup a k, anyNew false sup a k = sup []) ∧
  (let sup : List Ob → R Ob := fun l => if l = [] then .ok .none else .error ("TypeError", cs "object.__new__() takes exactly one argument")
   ¬ (∀ a k, anyNew false sup a k = sup a) ∧ ¬ (∀ b a k, anyNew b sup a k = .ok .none) ∧ ¬ (∀ b a k, anyNew b sup a k = .error ("TypeError", cs "Any cannot be instantiated"))) ∧
  (let sup : Ob → R Bool := fun _ => .ok false; ¬ (∀ b o, anyInst b sup o = sup o) ∧ ¬ (∀ b o, anyInst b sup o = .error ("TypeError", cs "typing.Any cannot be used with isinstance()")) ∧ ¬ (∀ b o, anyInst b sup o = .ok true)) ∧
  (let sup : R PStr := .ok (cs "C"); ¬ (∀ b, anyRepr b sup = sup) ∧ ¬ (∀ b, anyRepr b sup = .ok (cs "typing.Any")) ∧ ¬ (∀ b, anyRepr b sup = .ok (cs "Any")))
theorem anyRow_proven : AnyRow :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨fun h => absurd (h [.none] []) (by decide +kernel), fun h => absurd (h true [] []) (by decide +kernel), fun h => absurd (h false [] []) (by decide +kernel)⟩,
    ⟨fun h => absurd (h true .none) (by decide +kernel), fun h => absurd (h false .none) (by decide +kernel), fun h => absurd (h false .none) (by decide +kernel)⟩, ⟨fun h => absurd (h true) (by decide +kernel), fun h => absurd (h false) (by decide +kernel), fun h => absurd (h true) (by decide +kernel)⟩⟩

/-! ### Aliases -/

/-- Everything `alias(*args, **kw)` asks: the alias; `origin.__name__`; the call of the origin; the assignment of an attribute of the result, by its name; the arguments. -/
abbrev CallQ := BA × R PStr × (List Ob → Kw → R Ob) × (Ob → PStr → BA → Set) × List Ob × Kw
/-- Without `_inst` a TypeError with both names. Else the origin is called with the same arguments; an exception of it passes; of the result `__orig_class__` is set to the alias, and an Exception of this is dropped; the result is that of the origin. -/
def BaseCallIs (i : CallQ) (r : R Ob) : Prop :=
  (i.1.inst = false → After i.2.1 r fun n => r = .error ("TypeError", cs "Type " ++ i.1.name.getD (cs "None") ++ cs " cannot be instantiated; use " ++ n ++ cs "() instead")) ∧
  (i.1.inst = true → After (i.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) r fun v => (∀ e, i.2.2.2.1 v (cs "__orig_class__") i.1 = some (false, e) → r = .error e) ∧ ((∀ e, i.2.2.2.1 v (cs "__orig_class__") i.1 ≠ some (false, e)) → r = .ok v))
theorem baseCallE : OnlyP BaseCallIs (fun i => baseCall i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) := by
  rintro ⟨⟨o, n, b⟩, nm, call, set, args, kw⟩ r; unfold BaseCallIs baseCall; dsimp only
  cases b
  · simp only [true_implies, Bool.false_eq_true, false_implies, and_true, not_false_eq_true, if_true]; exact after_iff _ _ _
  · simp only [Bool.true_eq_false, false_implies, true_implies, true_and, not_true_eq_false, if_false]
    rw [← after_iff]; refine after_congr fun v => ?_
    rcases set v (cs "__orig_class__") ⟨o, n, true⟩ with _ | ⟨_ | _, e⟩ <;> simp [pure, Except.pure]
/-- `alias.attr` where the alias has no such attribute itself. -/
abbrev GetQ := BA × Bool × R PStr × (PStr → R Ob) × PStr
/-- For `__name__` and `__qualname__` the name of the alias, or without one (or with an empty one) `origin.__name__`; else, for no dunder, the attribute of the origin, if the alias has its `__origin__` already; else an AttributeError. -/
def BaseGetIs (i : GetQ) (r : R Ob) : Prop :=
  (i.2.2.2.2 = cs "__name__" ∨ i.2.2.2.2 = cs "__qualname__" → (∀ n, i.1.name = some n → n ≠ [] → r = .ok (.str n)) ∧ ((∀ n, i.1.name = some n → n = []) → After i.2.2.1 r fun n => r = .ok (.str n))) ∧
  (¬ (i.2.2.2.2 = cs "__name__" ∨ i.2.2.2.2 = cs "__qualname__") → (i.2.1 = true ∧ ¬ IsDunder i.2.2.2.2 → r = i.2.2.2.1 i.2.2.2.2) ∧ (¬ (i.2.1 = true ∧ ¬ IsDunder i.2.2.2.2) → r = .error ("AttributeError", i.2.2.2.2)))
theorem baseGetE : OnlyP BaseGetIs (fun i => baseGetattr i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := by
  rintro ⟨⟨o, n, b⟩, has, nm, og, s⟩ r; unfold BaseGetIs baseGetattr; dsimp only
  rw [← nameAttr_iff, ← isDunder_iff, show isDunder s = dunder s from rfl]
  by_cases h : isNameAttr s = true
  · rw [if_pos h]; simp only [h, true_implies, not_true_eq_false, false_implies, and_true]
    cases n with
    | none => simp only [reduceCtorEq, false_implies, implies_true, true_implies, true_and]; exact after_iff _ _ _
    | some n =>
      by_cases hn : n = []
      · subst hn; simp only [Option.some.injEq, forall_eq', ne_eq, not_true_eq_false, false_implies, true_implies, true_and, if_false]; exact after_iff _ _ _
      · simp only [Option.some.injEq, forall_eq', ne_eq, hn, not_false_eq_true, true_implies, false_implies, and_true, if_true]; rfl
  · rw [if_neg h]; simp only [h, false_implies, Bool.false_eq_true, not_false_eq_true, true_implies, true_and]; exact iteE ..
/-- The same for an `_AnnotatedAlias`, whose two names are `Annotated`. -/
def AnnGetIs (i : GetQ) (r : R Ob) : Prop := (i.2.2.2.2 = cs "__name__" ∨ i.2.2.2.2 = cs "__qualname__" → r = .ok (.str (cs "Annotated"))) ∧ (¬ (i.2.2.2.2 = cs "__name__" ∨ i.2.2.2.2 = cs "__qualname__") → BaseGetIs i r)
theorem annGetE : OnlyP AnnGetIs (fun i => annGetattr i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := by
  rintro i r; unfold AnnGetIs annGetattr; rw [baseGetE i r, ← nameAttr_iff]; exact iteE ..
/-- `alias.attr = val` is an assignment to the alias for a dunder, `_name`, `_inst`, `_nparams` and `_defaults`, and to the origin for each other name. -/
def BaseSetIs (i : (Bool → PStr → Ob → R Unit) × PStr × Ob) (r : R Unit) : Prop :=
  (IsDunder i.2.1 ∨ i.2.1 ∈ [cs "_name", cs "_inst", cs "_nparams", cs "_defaults"] → r = i.1 true i.2.1 i.2.2) ∧ (¬ (IsDunder i.2.1 ∨ i.2.1 ∈ [cs "_name", cs "_inst", cs "_nparams", cs "_defaults"]) → r = i.1 false i.2.1 i.2.2)
theorem baseSetE : OnlyP BaseSetIs (fun i => baseSetattr i.1 i.2.1 i.2.2) := by
  rintro ⟨set, s, v⟩ r; unfold BaseSetIs baseSetattr; dsimp only
  have h : (IsDunder s ∨ s ∈ [cs "_name", cs "_inst", cs "_nparams", cs "_defaults"]) ↔ (dunder s = true ∨ ownAttr s = true) := by rw [← isDunder_iff, show isDunder s = dunder s from rfl]; simp [ownAttr]
  rw [h]; exact iteE ..
/-- `dir(alias)`: the names of the alias itself, and those of the origin that are no dunders, each once, in some order. -/
def DirIs (i : List PStr × List PStr) (r : List PStr) : Prop := r.Nodup ∧ ∀ s, s ∈ r ↔ s ∈ i.1 ∨ s ∈ i.2 ∧ ¬ IsDunder s
theorem mem_eraseDups' {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) : a ∈ l.eraseDups ↔ a ∈ l := by simp
theorem nodup_eraseDups' : ∀ (n : Nat) (l : List PStr), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, nodup_eraseDups' n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩
theorem dirIs (sup orig : List PStr) : DirIs (sup, orig) (baseDir sup orig) := by
  refine ⟨nodup_eraseDups' _ _ (Nat.le_refl _), fun s => ?_⟩
  unfold baseDir; rw [mem_eraseDups', List.mem_append, List.mem_filter, ← isDunder_iff, show isDunder s = dunder s from rfl]; simp
def baI : BA := ⟨intT, none, true⟩
def baL : BA := ⟨intT, some (cs "L"), false⟩
def okC (l : List Ob) (k : Kw) : R Ob := .ok (.tup (l ++ k.map (·.2)))
def setN (_ : Ob) (_ : PStr) (_ : BA) : Set := none
def setX (_ : Ob) (_ : PStr) (_ : BA) : Set := some (true, "ValueError", [])
def setK (_ : Ob) (n : PStr) (_ : BA) : Set := if n = cs "__orig_class__" then some (false, "KeyboardInterrupt", []) else none
def ogI (s : PStr) : R Ob := .ok (.str s)
def setS (b : Bool) (s : PStr) (_ : Ob) : R Unit := .error (if b then "self" else "origin", s)
/-- Wrong `__call__`: `_inst` has no effect; the keywords are lost; an exception of the assignment passes; each is dropped, KeyboardInterrupt too; another attribute. Wrong `__getattr__`: the name of the origin always; a dunder is asked of the origin; the origin is asked before it is there; no name for an `_AnnotatedAlias`, and that of the origin. Wrong `__setattr__`: always the alias; always the origin; `_defaults` goes to the origin. Wrong `__dir__`: with the dunders of the origin; without the names of the alias; a name twice. -/
theorem baseWrong : (let S := BaseCallIs; let f := fun (i : CallQ) => baseCall i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
      ¬ OnlyP S (fun i => f ({ i.1 with inst := true }, i.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, [])) ∧ ¬ OnlyP S (fun i => do let v ← f i; match i.2.2.2.1 v (cs "__orig_class__") i.1 with | some (_, e) => .error e | none => .ok v) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, fun _ _ _ => none, i.2.2.2.2)) ∧
      ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, fun v _ a => i.2.2.2.1 v (cs "__origin__") a, i.2.2.2.2))) ∧
    (let S := BaseGetIs; let f := fun (i : GetQ) => baseGetattr i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2;
      ¬ OnlyP S (fun i => f ({ i.1 with name := none }, i.2)) ∧ ¬ OnlyP S (fun i => match f i with | .error _ => i.2.2.2.1 i.2.2.2.2 | r => r) ∧ ¬ OnlyP S (fun i => f (i.1, true, i.2.2))) ∧
    (let S := AnnGetIs; let f := fun (i : GetQ) => annGetattr i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2;
      ¬ OnlyP S (fun i => baseGetattr i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ∧ ¬ OnlyP S (fun i => if dunder i.2.2.2.2 then .ok (.str (cs "Annotated")) else f i) ∧ ¬ OnlyP S (fun i => f (i.1, true, i.2.2))) ∧
    (let S := BaseSetIs;
      ¬ OnlyP S (fun i => i.1 true i.2.1 i.2.2) ∧ ¬ OnlyP S (fun i => i.1 false i.2.1 i.2.2) ∧ ¬ OnlyP S (fun i => if i.2.1 = cs "_defaults" then i.1 false i.2.1 i.2.2 else baseSetattr i.1 i.2.1 i.2.2)) ∧
    (¬ (∀ a b, DirIs (a, b) (a ++ b).eraseDups) ∧ ¬ (∀ a b, DirIs (a, b) (baseDir [] b)) ∧ ¬ (∀ a b, DirIs (a, b) (a ++ b.filter fun s => !dunder s))) := by
  refine ⟨⟨notOnlyP baseCallE (baL, .ok [], okC, setN, [], []) (by decide +kernel), notOnlyP baseCallE (baI, .ok [], okC, setN, [], [([], .none)]) (by decide +kernel), notOnlyP baseCallE (baI, .ok [], okC, setX, [], []) (by decide +kernel), notOnlyP baseCallE (baI, .ok [], okC, setK, [], []) (by decide +kernel), notOnlyP baseCallE (baI, .ok [], okC, setK, [], []) (by decide +kernel)⟩,
    ⟨notOnlyP baseGetE (baL, true, .ok [], ogI, cs "__name__") (by decide +kernel), notOnlyP baseGetE (baL, true, .ok [], ogI, cs "__x__") (by decide +kernel), notOnlyP baseGetE (baL, false, .ok [], ogI, cs "x") (by decide +kernel)⟩,
    ⟨notOnlyP annGetE (baL, true, .ok [], ogI, cs "__name__") (by decide +kernel), notOnlyP annGetE (baL, true, .ok [], ogI, cs "__x__") (by decide +kernel), notOnlyP annGetE (baL, false, .ok [], ogI, cs "x") (by decide +kernel)⟩,
    ⟨notOnlyP baseSetE (setS, cs "x", .none) (by decide +kernel), notOnlyP baseSetE (setS, cs "__x__", .none) (by decide +kernel), notOnlyP baseSetE (setS, cs "_defaults", .none) (by decide +kernel)⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := ((h [] [cs "__x__"]).2 (cs "__x__")).1 (by decide +kernel); rw [← isDunder_iff] at this; revert this; decide +kernel
  · have := ((h [cs "x"] []).2 (cs "x")).2 (.inl (by decide +kernel)); revert this; decide +kernel
  · have := (h [cs "x"] [cs "x"]).1; revert this; decide +kernel
/-- `_BaseGenericAlias.__init__` keeps its three arguments. `__instancecheck__` asks `__subclasscheck__` of the alias about the class of the object, and nothing else. `__subclasscheck__` is a TypeError; this body is constant. -/
def ConstBase : Prop := (∀ o b n, baseInit o b n = { origin := o, name := n, inst := b }) ∧ (∀ sub typ o, baseInst sub typ o = sub (typ o)) ∧ (∀ a c, baseSub a c = .error ("TypeError", cs "Subscripted generics cannot be used with class and instance checks")) ∧
  ¬ (∀ o b n, baseInit o b n = { origin := o, name := n, inst := true }) ∧ ¬ (∀ o b n, baseInit o b n = { origin := o, name := none, inst := b }) ∧ ¬ (∀ (sub : Ob → R Bool) typ o, baseInst sub typ o = sub o) ∧ ¬ (∀ a c, baseSub a c = .ok false)
def BaseRow : Prop := (OnlyP BaseCallIs (fun i => baseCall i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) ∧ OnlyP BaseGetIs (fun i => baseGetattr i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ∧ OnlyP AnnGetIs (fun i => annGetattr i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ∧
    OnlyP BaseSetIs (fun i => baseSetattr i.1 i.2.1 i.2.2) ∧ (∀ a b, DirIs (a, b) (baseDir a b)) ∧ ConstBase) ∧ (type_of% baseWrong)
theorem baseRow_proven : BaseRow := ⟨⟨baseCallE, baseGetE, annGetE, baseSetE, dirIs, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun h => absurd (h .none false none) (by decide +kernel), fun h => absurd (h .none true (some [])) (by decide +kernel),
  fun h => absurd (h (fun o => .ok (decide (o = .none))) (fun _ => intT) .none) (by decide +kernel), fun h => absurd (h baI .none) (by decide +kernel)⟩, baseWrong⟩

/-! ### Special aliases -/

abbrev SaIn := Ob × Cls × Int × Bool × Option PStr × List Ob
/-- The name of the class if no name is given; the arguments; and the docstring with the qualified name, after the module for one that is not builtins. -/
def SaIs (i : SaIn) (a : SA) : Prop := a.base.origin = i.1 ∧ a.base.inst = i.2.2.2.1 ∧ a.nparams = i.2.2.1 ∧ a.defaults = i.2.2.2.2.2 ∧
  (∀ n, i.2.2.2.2.1 = some n → a.base.name = some n) ∧ (i.2.2.2.2.1 = none → a.base.name = some i.2.1.name) ∧
  (i.2.1.module = cs "builtins" → a.doc = cs "Deprecated alias to " ++ i.2.1.qual ++ cs ".") ∧ (i.2.1.module ≠ cs "builtins" → a.doc = cs "Deprecated alias to " ++ i.2.1.module ++ cs "." ++ i.2.1.qual ++ cs ".")
theorem saInitE : OnlyP SaIs (fun i => saInit i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) := by
  rintro ⟨o, ⟨cn, cm, cq⟩, np, b, n, d⟩ ⟨⟨o', n', b'⟩, np', d', doc⟩; unfold SaIs saInit baseInit; dsimp only
  rw [SA.mk.injEq, BA.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl, h1, h2, h3, h4⟩
    refine ⟨⟨rfl, ?_, rfl⟩, rfl, rfl, (iteE ..).1 ⟨h3, h4⟩⟩
    cases n with
    | none => exact h2 rfl
    | some n => exact h1 n rfl
  · rintro ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, h⟩
    exact ⟨rfl, rfl, rfl, rfl, fun m h => by rw [h]; rfl, fun h => by rw [h]; rfl, ((iteE ..).2 h).1, ((iteE ..).2 h).2⟩
/-- `issubclass(c, alias)`: of the origins for two special aliases, of c and the origin for an object that is no alias; a TypeError for an alias with arguments. -/
def SaSubIs (issub : Ob → Ob → R Bool) (i : SA × Asked) (r : R Bool) : Prop := (∀ o, i.2 = .special o → r = issub o i.1.base.origin) ∧ (∀ c, i.2 = .other c → r = issub c i.1.base.origin) ∧ (i.2 = .alias → r = .error ("TypeError", cs "Subscripted generics cannot be used with class and instance checks"))
theorem saSubE (issub : Ob → Ob → R Bool) : OnlyP (SaSubIs issub) (fun i => saSub issub i.1 i.2) := by
  rintro ⟨a, c⟩ r; cases c <;> simp [SaSubIs, saSub, baseSub, tErr]
def clsI : Cls := ⟨cs "n", cs "m", cs "q"⟩
def saI : SA := saInit intT clsI 1 true none []
def isI (a b : Ob) : R Bool := .ok (a = b)
/-- Wrong `__init__`: `_inst` always false; the name of the class in place of the given one; always the module in the docstring; the number of defaults for `_nparams`. Wrong `__subclasscheck__`: an alias is no subclass; the arguments the other way; always a TypeError. Wrong `__repr__` and `__reduce__`: the name alone, and the text of repr. -/
theorem saWrong : (let S := SaIs; let f := fun (i : SaIn) => saInit i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
      ¬ OnlyP S (fun i => saInit i.1 i.2.1 i.2.2.1 false i.2.2.2.2.1 i.2.2.2.2.2) ∧ ¬ OnlyP S (fun i => saInit i.1 i.2.1 i.2.2.1 i.2.2.2.1 none i.2.2.2.2.2) ∧ ¬ OnlyP S (fun i => { f i with doc := cs "Deprecated alias to " ++ i.2.1.module ++ cs "." ++ i.2.1.qual ++ cs "." }) ∧ ¬ OnlyP S (fun i => { f i with nparams := i.2.2.2.2.2.length })) ∧
    (let S := SaSubIs (fun a b => .ok (decide (a = intT ∧ b = strT)));
      ¬ OnlyP S (fun i => match i.2 with | .alias => .ok false | _ => saSub (fun a b => .ok (decide (a = intT ∧ b = strT))) i.1 i.2) ∧ ¬ OnlyP S (fun i => saSub (fun b a => .ok (decide (a = intT ∧ b = strT))) i.1 i.2) ∧ ¬ OnlyP S (fun i => baseSub i.1.base .none)) ∧
    ¬ (∀ a : SA, saRepr a = a.base.name.getD []) ∧ ¬ (∀ a : SA, saReduce a = some (saRepr a)) :=
  ⟨⟨notOnlyP saInitE (intT, clsI, 1, true, none, []) (by decide +kernel), notOnlyP saInitE (intT, clsI, 1, true, some [], []) (by decide +kernel), notOnlyP saInitE (intT, { clsI with module := cs "builtins" }, 1, true, none, []) (by decide +kernel), notOnlyP saInitE (intT, clsI, 1, true, none, []) (by decide +kernel)⟩,
    ⟨notOnlyP (saSubE _) (saI, .alias) (by decide +kernel), notOnlyP (saSubE _) ({ saI with base := { saI.base with origin := strT } }, .other intT) (by decide +kernel), notOnlyP (saSubE _) (saI, .other intT) (by decide +kernel)⟩, fun h => absurd (h saI) (by decide +kernel), fun h => absurd (h saI) (by decide +kernel)⟩
/-- `repr` is `typing.` and the name, and `__reduce__` gives the name, which an alias has always. -/
def SaRow : Prop := (OnlyP SaIs (fun i => saInit i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) ∧ (∀ issub, OnlyP (SaSubIs issub) (fun i => saSub issub i.1 i.2)) ∧ (∀ (a : SA) n, a.base.name = some n → saRepr a = cs "typing." ++ n) ∧ ∀ (a : SA), saReduce a = a.base.name) ∧ (type_of% saWrong)
theorem saRow_proven : SaRow := ⟨⟨saInitE, saSubE, fun a n h => by unfold saRepr; rw [h]; rfl, fun _ => rfl⟩, saWrong⟩
end PyLean.CoreLibs.TypingMod
