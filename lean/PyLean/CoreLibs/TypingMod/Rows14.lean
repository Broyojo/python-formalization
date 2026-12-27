import PyLean.CoreLibs.TypingMod.Rows13

/-! What the registry names for Lib/typing.py, fourteenth part: repr and `==` of aliases, the decorators, `overload`, NewType, and the bodies that do nothing. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

theorem repsL_eq : ∀ l : List Ob, repsL E l = l.map (reps E)
  | [] => rfl
  | a :: l => by rw [repsL, repsL_eq l]; rfl
theorem commas_map (f : Ob → R PStr) (l : List Ob) : commas (l.map f) = (do let t ← l.mapM f; pure (sjoin (cs ", ") t)) := by
  have : ∀ l : List Ob, (l.map f).mapM id = l.mapM f := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]; rfl
  unfold commas; rw [this]
theorem rep_ann (o : Ob) (md : List Ob) : rep E (.ann o md) = (do let t ← typeRepr E o; let m ← md.mapM (rep E); .ok (cs "typing.Annotated[" ++ t ++ cs ", " ++ sjoin (cs ", ") m ++ cs "]")) := by
  unfold rep; rw [reps]; unfold allR; dsimp only
  rw [repsL_eq, List.map_map, commas_map]; unfold typeRepr
  cases (reps E o).2.1 with
  | error e => rfl
  | ok t =>
    rw [okB]; show _ = (do let m ← md.mapM ((fun x : Reps => x.1) ∘ reps E); Except.ok _)
    cases md.mapM ((fun x : Reps => x.1) ∘ reps E) <;> rfl
def isPar2 (l : List Ob) : Bool := l.length = 2 ∧ (l.head?.map isParamExpr).getD false
theorem isPar2_iff (l : List Ob) : isPar2 l = true ↔ ∃ p q, l = [p, q] ∧ IsParamExpr p := by
  unfold isPar2
  match l with
  | [] => simp
  | [_] => simp
  | [p, q] => simp [isParamExpr_iff]
  | _ :: _ :: _ :: _ => simp
/-- The text before the bracket. -/
def headText (n : Option String) (o : Ob) : R PStr := match n with
  | some s => .ok (cs "typing." ++ cs s)
  | none => typeRepr E o
theorem rep_gen (k : Kind) (o : Ob) (l : List Ob) (n : Option String) (b : Bool) : rep E (.gen k o l n b) =
    if k = .unpack then (match l with | x :: _ => (do let t ← typeRepr E x; .ok (cs "typing.Unpack[" ++ t ++ cs "]")) | [] => .error ("IndexError", cs "tuple index out of range"))
    else if k = .callable ∧ ¬ isPar2 l = true then (match l.getLast? with
      | some q => (do let t ← l.dropLast.mapM (typeRepr E); let s ← typeRepr E q; .ok (cs "typing.Callable[[" ++ sjoin (cs ", ") t ++ cs "], " ++ s ++ cs "]"))
      | none => .error ("IndexError", cs "tuple index out of range"))
    else (do let w ← headText E n o; if l = [] then .ok (w ++ cs "[()]") else do let t ← l.mapM (typeRepr E); .ok (w ++ cs "[" ++ sjoin (cs ", ") t ++ cs "]")) := by
  have hm : l.map ((fun x => x.2.1) ∘ reps E) = l.map (typeRepr E) := rfl
  unfold rep; rw [reps]; unfold allR; dsimp only
  rw [repsL_eq, List.map_map, hm]
  by_cases h1 : k = .unpack
  · rw [if_pos h1, if_pos h1]; cases l with
    | nil => rfl
    | cons x m => show (do let t ← typeRepr E x; pure (cs "typing.Unpack[" ++ t ++ cs "]")) = (do let t ← typeRepr E x; Except.ok (cs "typing.Unpack[" ++ t ++ cs "]")); rfl
  rw [if_neg h1, if_neg h1]
  by_cases h2 : k = .callable ∧ ¬ isPar2 l = true
  · rw [if_pos h2, if_pos (by simpa [isPar2] using h2)]
    rcases List.eq_nil_or_concat l with rfl | ⟨u, q, rfl⟩
    · rfl
    · rw [List.concat_eq_append]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, List.map_append, List.map_cons, List.map_nil, List.getLastD_eq_getLast?, Option.getD_some]
      rw [commas_map]
      cases u.mapM (typeRepr E) with
      | error e => rfl
      | ok t => rw [okB]; cases typeRepr E q <;> rfl
  · rw [if_neg h2, if_neg (by simpa [isPar2] using h2)]
    rw [commas_map]
    have fin : ∀ w : PStr, w ++ cs "[" ++ cs "()" ++ cs "]" = w ++ cs "[()]" := fun w => by rw [List.append_assoc, List.append_assoc]; rfl
    by_cases h3 : l = []
    · subst h3
      cases n with
      | some s => exact congrArg Except.ok (fin _)
      | none =>
        show (do let w ← typeRepr E o; _) = (do let w ← typeRepr E o; _)
        cases typeRepr E o with
        | error e => rfl
        | ok w => exact congrArg Except.ok (fin w)
    · simp only [if_neg h3]
      cases n with
      | some s => show _ = (do let t ← l.mapM (typeRepr E); _); cases l.mapM (typeRepr E) <;> rfl
      | none =>
        show (do let w ← typeRepr E o; _) = (do let w ← typeRepr E o; _)
        cases typeRepr E o with
        | error e => rfl
        | ok w => show _ = (do let t ← l.mapM (typeRepr E); _); cases l.mapM (typeRepr E) <;> rfl
theorem repE : OnlyP (RepIs E) (fun a => rep E a.1) := by
  rintro ⟨a, ha⟩ r; unfold RepIs; dsimp only
  cases a with
  | ann o md =>
    rw [rep_ann, ← after_iff]
    refine Iff.trans ⟨fun h => h.1 o md rfl, fun h => ⟨fun _ _ e => (by cases e; exact h), fun _ _ _ _ _ e => (by cases e)⟩⟩ (after_congr fun t => ?_)
    exact after_iff _ _ _
  | gen k o l n b =>
    clear ha
    rw [rep_gen]; refine Iff.trans ⟨fun h => h.2 _ _ _ _ _ rfl, fun h => ⟨fun _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e; exact h)⟩⟩ ?_
    by_cases h1 : k = .unpack
    · subst h1
      rw [if_pos rfl]; refine Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h' => (by cases h'), fun h' => absurd rfl h'⟩⟩ ?_
      cases l with
      | nil => exact ⟨fun h => h.2 rfl, fun h => ⟨fun _ _ e => (by cases e), fun _ => h⟩⟩
      | cons x m => dsimp only; rw [← after_iff]; exact ⟨fun h => h.1 x m rfl, fun h => ⟨fun _ _ e => (by cases e; exact h), fun e => (by cases e)⟩⟩
    rw [if_neg h1]
    have hp := isPar2_iff l
    by_cases h2 : k = .callable ∧ ¬ isPar2 l = true
    · rw [if_pos h2]
      have h3 : ∀ p q, l = [p, q] → ¬ IsParamExpr p := fun p q e hq => h2.2 (hp.2 ⟨p, q, e, hq⟩)
      refine Iff.trans ⟨fun h => h.2.1 h2.1 h3, fun h => ⟨fun h' => absurd h' h1, fun _ _ => h, fun _ h' => absurd (hp.2 (h' h2.1)) h2.2⟩⟩ ?_
      rcases List.eq_nil_or_concat l with rfl | ⟨u, q, rfl⟩
      · exact ⟨fun h => h.2 rfl, fun h => ⟨fun _ _ e => (by simp at e), fun _ => h⟩⟩
      · rw [List.concat_eq_append]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
        rw [← after_iff]; simp only [← after_iff]
        refine ⟨fun h => h.1 u q rfl, fun h => ⟨fun u' q' e => ?_, fun e => (by simp at e)⟩⟩
        have h1 := List.append_inj' e rfl; have h2 : q = q' := by simpa using h1.2
        rw [← h1.1, ← h2]; exact h
    · rw [if_neg h2]
      have h3 : k = .callable → ∃ p q, l = [p, q] ∧ IsParamExpr p := fun h => hp.1 (Classical.byContradiction fun h' => h2 ⟨h, h'⟩)
      have hw : ∀ w, (∀ s, n = some s → w = .ok (cs "typing." ++ cs s)) → (n = none → w = typeRepr E o) → w = headText E n o := fun w a b => by cases n with
        | none => exact b rfl
        | some s => exact a s rfl
      have hw' : (∀ s, n = some s → headText E n o = .ok (cs "typing." ++ cs s)) ∧ (n = none → headText E n o = typeRepr E o) := by cases n <;> simp [headText]
      rw [← after_iff]
      have hb : ∀ w : PStr, ((l = [] → r = .ok (w ++ cs "[()]")) ∧ (l ≠ [] → After (l.mapM (typeRepr E)) r fun t => r = .ok (w ++ cs "[" ++ sjoin (cs ", ") t ++ cs "]"))) ↔ r = if l = [] then .ok (w ++ cs "[()]") else (do let t ← l.mapM (typeRepr E); .ok (w ++ cs "[" ++ sjoin (cs ", ") t ++ cs "]")) := fun w => by
        rw [← iteE, after_iff]
      refine ⟨fun h => ?_, fun h => ⟨fun h' => absurd h' h1, fun h4 h5 => absurd (h3 h4) fun ⟨p, q, e, h6⟩ => h5 p q e h6, fun _ _ w a b => ?_⟩⟩
      · exact (after_congr hb).1 (h.2.2 h1 h3 _ hw'.1 hw'.2)
      · rw [hw w a b]; exact (after_congr hb).2 h
  | _ => cases ha
/-- Wrong: the name alone; repr for the arguments; a `Callable` as the others; `()` left out; the metadata by `_type_repr`; the name of the class with a named alias; all arguments of `Unpack`. -/
theorem repWrong : let S := RepIs E0; let f := fun (a : Alias) => rep E0 a.1; let g := fun (h : Kind → Ob → List Ob → Option String → R PStr) (a : Alias) => match a.1 with | .gen k o l n _ => h k o l n | a => rep E0 a
    ¬ OnlyP S (fun a => do let t ← f a; pure (t.drop 7)) ∧ ¬ OnlyP S (g fun _ o l _ => do pure ((← typeRepr E0 o) ++ cs "[" ++ (← commas (l.map (rep E0))) ++ cs "]")) ∧ ¬ OnlyP S (g fun k o l n => rep E0 (.gen (if k = .callable then .plain else k) o l n true)) ∧ ¬ OnlyP S (g fun k o l n => if l = [] then do pure ((← typeRepr E0 o) ++ cs "[]") else rep E0 (.gen k o l n true)) ∧
    ¬ OnlyP S (fun a => match a.1 with | .ann o m => do pure (cs "typing.Annotated[" ++ (← typeRepr E0 o) ++ cs ", " ++ (← commas (m.map (typeRepr E0))) ++ cs "]") | _ => f a) ∧ ¬ OnlyP S (g fun k o l _ => rep E0 (.gen k o l none true)) ∧ ¬ OnlyP S (g fun k o l n => rep E0 (.gen (if k = .unpack then .plain else k) o l (if k = .unpack then some "Unpack" else n) true)) :=
  ⟨notOnlyP (repE E0) ⟨listI, rfl⟩ (by decide +kernel), notOnlyP (repE E0) (aGen .plain c20 [intT]) (by decide +kernel), notOnlyP (repE E0) ⟨callI, rfl⟩ (by decide +kernel), notOnlyP (repE E0) (aGen .plain c20 []) (by decide +kernel),
    notOnlyP (repE E0) ⟨.ann intT [intT], rfl⟩ (by decide +kernel), notOnlyP (repE E0) ⟨listI, rfl⟩ (by decide +kernel), notOnlyP (repE E0) (aGen .unpack (.form "Unpack") [intT, intT]) (by decide +kernel)⟩
def RepRow : Prop := (∀ E : Env, OnlyP (RepIs E) (fun a => rep E a.1)) ∧ (type_of% repWrong)
theorem repRow_proven : RepRow := ⟨repE, repWrong⟩

/-! ### `==` and `hash` -/

/-- `_GenericAlias.__eq__`; None for NotImplemented. `==` of the parts is `peq`, that of the tuples `oeqs`. -/
def genEq (a : Alias) (b : Ob) : Option Bool := if isGen b then some (peq (originOf a.1) (originOf b) && oeqs (genArgs a.1) (genArgs b)) else none
def metaOf : Ob → List Ob
  | .ann _ m => m
  | _ => []
abbrev Ann := { a : Ob // ∃ o m, a = .ann o m }
/-- `_AnnotatedAlias.__eq__`. -/
def annEq (a : Ann) (b : Ob) : Option Bool := match b with
  | .ann o m => some (peq (originOf a.1) o && oeqs (metaOf a.1) m)
  | _ => none
/-- `__hash__` of the two, where `H` is the hash of an object. -/
def genHash (H : Ob → R Int) (a : Alias) : R Int := H (.tup [originOf a.1, .tup (genArgs a.1)])
def annHash (H : Ob → R Int) (a : Ann) : R Int := H (.tup [originOf a.1, .tup (metaOf a.1)])
/-- NotImplemented for an object that is no alias of typing. Else that the origins are equal and the tuples of the arguments are; an `Annotated[C, ...]` has the one argument C, and its metadata are not looked at. -/
def GenEqIs (i : Alias × Ob) (r : Option Bool) : Prop :=
  (∀ k o l n b, i.2 = .gen k o l n b → ∃ t, r = some t ∧ (t = true ↔ peq (originOf i.1.1) o = true ∧ oeqs (genArgs i.1.1) l = true)) ∧ (∀ o m, i.2 = .ann o m → ∃ t, r = some t ∧ (t = true ↔ peq (originOf i.1.1) o = true ∧ oeqs (genArgs i.1.1) [o] = true)) ∧
  ((∀ k o l n b, i.2 ≠ .gen k o l n b) → (∀ o m, i.2 ≠ .ann o m) → r = none)
theorem someE (r : Option Bool) (a b : Bool) : (∃ t, r = some t ∧ (t = true ↔ a = true ∧ b = true)) ↔ r = some (a && b) := by
  constructor
  · rintro ⟨t, rfl, h⟩; congr 1; rw [Bool.eq_iff_iff, h, Bool.and_eq_true]
  · rintro rfl; exact ⟨_, rfl, by rw [Bool.and_eq_true]⟩
theorem genEqE : OnlyP GenEqIs (fun i => genEq i.1 i.2) := by
  rintro ⟨a, b⟩ r; unfold GenEqIs; dsimp only; simp only [someE]
  cases b with
  | gen k o l n b => exact ⟨fun h => h.1 _ _ _ _ _ rfl, fun h => ⟨fun _ _ _ _ _ e => (by cases e; exact h), fun _ _ e => (by cases e), fun h' => absurd rfl (h' _ _ _ _ _)⟩⟩
  | ann o m => exact ⟨fun h => h.2.1 _ _ rfl, fun h => ⟨fun _ _ _ _ _ e => (by cases e), fun _ _ e => (by cases e; exact h), fun _ h' => absurd rfl (h' _ _)⟩⟩
  | _ => exact ⟨fun h => h.2.2 (fun _ _ _ _ _ e => by cases e) (fun _ _ e => by cases e), fun h => ⟨fun _ _ _ _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ => h⟩⟩
/-- NotImplemented for all but an `Annotated[...]`; else that the types are equal, and the tuples of the metadata. -/
def AnnEqIs (i : Ann × Ob) (r : Option Bool) : Prop := (∀ o m, i.2 = .ann o m → ∃ t, r = some t ∧ (t = true ↔ peq (originOf i.1.1) o = true ∧ oeqs (metaOf i.1.1) m = true)) ∧ ((∀ o m, i.2 ≠ .ann o m) → r = none)
theorem annEqE : OnlyP AnnEqIs (fun i => annEq i.1 i.2) := by
  rintro ⟨a, b⟩ r; unfold AnnEqIs; dsimp only; simp only [someE]
  cases b with
  | ann o m => exact ⟨fun h => h.1 _ _ rfl, fun h => ⟨fun _ _ e => (by cases e; exact h), fun h' => absurd rfl (h' _ _)⟩⟩
  | _ => exact ⟨fun h => h.2 (fun _ _ e => by cases e), fun h => ⟨fun _ _ e => (by cases e), fun _ => h⟩⟩
def aA : Ann := ⟨.ann intT [.none], _, _, rfl⟩
/-- Wrong: False in place of NotImplemented; only an alias of the same class counts; the origins alone; the arguments alone; the metadata of an `Annotated` are lost, and its type. The hash of the origin alone, of the arguments alone, and, for `Annotated`, of the one argument. -/
theorem eqWrong : (let S := GenEqIs;
      ¬ OnlyP S (fun i => some ((genEq i.1 i.2).getD false)) ∧ ¬ OnlyP S (fun i => match i.2 with | .ann _ _ => none | b => genEq i.1 b) ∧ ¬ OnlyP S (fun i => (genEq i.1 i.2).map fun _ => peq (originOf i.1.1) (originOf i.2)) ∧ ¬ OnlyP S (fun i => (genEq i.1 i.2).map fun _ => oeqs (genArgs i.1.1) (genArgs i.2))) ∧
    (let S := AnnEqIs;
      ¬ OnlyP S (fun i => genEq ⟨i.1.1, by obtain ⟨o, m, h⟩ := i.1.2; rw [h]; rfl⟩ i.2) ∧ ¬ OnlyP S (fun i => some ((annEq i.1 i.2).getD false)) ∧ ¬ OnlyP S (fun i => (annEq i.1 i.2).map fun _ => oeqs (metaOf i.1.1) (metaOf i.2))) ∧
    (let H := fun (a : Ob) => (.ok (depth a) : R Int); let H2 := fun (a : Ob) => (.ok (match a with | .tup [a, _] => if a = intT then 1 else 0 | _ => 5) : R Int);
      ¬ (∀ a, genHash H a = H (originOf a.1)) ∧ ¬ (∀ a, genHash H2 a = H2 (.tup (genArgs a.1))) ∧ ¬ (∀ a : Ann, annHash H a = H (.tup [originOf a.1, originOf a.1])) ∧ ¬ (∀ a : Ann, annHash H2 a = H2 (.tup (metaOf a.1)))) :=
  ⟨⟨notOnlyP genEqE (gT, .none) (by decide +kernel), notOnlyP genEqE (gT, .ann intT []) (by decide +kernel), notOnlyP genEqE (gT, gI generic [.tv 2]) (by decide +kernel), notOnlyP genEqE (gT, gI protocol [.tv 1]) (by decide +kernel)⟩,
    ⟨notOnlyP annEqE (aA, .ann intT []) (by decide +kernel), notOnlyP annEqE (aA, .none) (by decide +kernel), notOnlyP annEqE (aA, .ann strT [.none]) (by decide +kernel)⟩,
    fun h => absurd (h gT) (by decide +kernel), fun h => absurd (h (aGen .plain intT [.none])) (by decide +kernel), fun h => absurd (h aA) (by decide +kernel), fun h => absurd (h aA) (by decide +kernel)⟩
def EqRow : Prop := (OnlyP GenEqIs (fun i => genEq i.1 i.2) ∧ OnlyP AnnEqIs (fun i => annEq i.1 i.2) ∧ (∀ H k o l n b, genHash H ⟨.gen k o l n b, rfl⟩ = H (.tup [o, .tup l])) ∧ (∀ H o m, annHash H ⟨.ann o m, o, m, rfl⟩ = H (.tup [o, .tup m]))) ∧ (type_of% eqWrong)
theorem eqRow_proven : EqRow := ⟨⟨genEqE, annEqE, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, eqWrong⟩
end PyLean.CoreLibs.TypingMod
