import PyLean.CoreLibs.AnnotLib.Rows6
import PyLean.CoreLibs.AnnotLib.Ref

/-! What the registry names for Lib/annotationlib.py, ninth part: statements for ForwardRef and `_ExtraNameFixer`. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable {τ : Type} (W : RefWorld τ)

theorem via {α : Type} {S : α → Prop} {x : α} (h : ∀ o, S o ↔ o = x) (P : α → Prop) : (∀ o, S o → P o) ↔ P x := by simp only [h, forall_eq]

/-! ### Creation -/

/-- `ForwardRef(arg, module=, owner=, is_argument=, is_class=)` on an object with the slots `f`. An `arg` that is no str is a TypeError with its repr. Or else eleven slots are set: the text, the four options as they are given, and None for the globals, the cell, the extra names, the code, the tree and the resolved text. The class and `__stringifier_dict__` stay. -/
def InitRefIs (i : Fr × RefArgs × (St × τ)) (r : R Fr × (St × τ)) : Prop := let (f, (arg, module, owner, isArg, isClass), s) := i
  let new := fun (t : PStr) => ({ isRef := f.isRef, arg := some t, isArg := isArg, isClass := isClass, module := module, code := none, node := .none, globals := none, extra := none, cell := .none, owner := owner, sd := f.sd, cache := none } : Fr)
  (¬ IsStr W.toWorld arg → Then (W.repr arg s) r fun t s' => r = (.error ("TypeError", cs "Forward reference must be a string -- got " ++ t), s')) ∧
  (∀ t, arg = .k (.str t) → r = (.ok (new t), s)) ∧ ((∀ t, arg ≠ .k (.str t)) → W.isStr arg = true → Then (W.str arg s) r fun t s' => r = (.ok (new t), s'))
theorem strText (arg : V) (hn : ∀ t, arg ≠ .k (.str t)) : strOf W arg = W.str arg := by
  unfold strOf; split
  · exact absurd rfl (hn _)
  · rfl
theorem initRefE : OnlyP (InitRefIs W) (fun i => initRef W i.1 i.2.1 i.2.2) := by
  rintro ⟨f, ⟨arg, module, owner, isArg, isClass⟩, s⟩ r; unfold InitRefIs initRef; dsimp only
  by_cases h : ∃ t, arg = .k (.str t)
  · obtain ⟨t, rfl⟩ := h
    have : IsStr W.toWorld (.k (.str t)) := .inl ⟨t, rfl⟩
    simp only [this, not_true_eq_false, false_implies, true_and, V.k.injEq, K.str.injEq, forall_eq', ne_eq, forall_eq, and_true]; exact Iff.rfl
  · have hn : ∀ t, arg ≠ .k (.str t) := fun t e => h ⟨t, e⟩
    have e1 : IsStr W.toWorld arg ↔ W.isStr arg = true := by unfold IsStr; simp [hn]
    have e2 : isStrV W.toWorld arg = true ↔ W.isStr arg = true := (isStr_iff W.toWorld arg).trans e1
    have e3 := strText W arg hn
    rw [e3, iteApp]; by_cases hs : W.isStr arg = true
    · rw [if_neg (by simp [e2, hs])]; simp only [e1, hs, not_true_eq_false, false_implies, true_and, hn, ne_eq, not_false_eq_true, forall_const, implies_true]
      exact thenC (W.str arg) _ s r _ fun _ _ => Iff.rfl
    · rw [if_pos (by simp [e2, hs])]; simp only [e1, hs, not_false_eq_true, forall_const, hn, false_implies, implies_true, and_true, reduceCtorEq]
      exact thenC (W.repr arg) _ s r _ fun _ _ => Iff.rfl

/-! ### The text and the code -/

/-- The state with the object `i` changed. -/
def withFr (s : St × τ) (i : Nat) (g : Fr → Fr) : St × τ := (s.1.setFr i (g (s.1.fr i)), s.2)
/-- The tree of `__ast_node__`; a str there would be unparsed as it is. -/
def nodeTree : Nd → Option A | .none => none | .ast a => some a | .name n => some (.id n)
/-- `__forward_arg__`: `__arg__` if it is not None; or else the text of the tree, which is stored in `__arg__`; an AssertionError if there is no tree. -/
def ArgIs (i : Nat) (s : St × τ) (r : R PStr × (St × τ)) : Prop := (∀ t, (s.1.fr i).arg = some t → r = (.ok t, s)) ∧ ((s.1.fr i).arg = none →
  (nodeTree (s.1.fr i).node = none → r = (.error ("AssertionError", cs "Attempted to access '__forward_arg__' on an uninitialized ForwardRef"), s)) ∧
  ∀ a, nodeTree (s.1.fr i).node = some a → Then (W.unparse a s) r fun t s' => r = (.ok t, withFr s' i fun f => { f with arg := some t }))
theorem argC (i : Nat) (s) (r) : ArgIs W i s r ↔ r = argOf W i s := by
  have e : argOf W i s = (match (s.1.fr i).arg with | some t => pure t | none => match (s.1.fr i).node with
    | .none => throw ("AssertionError", cs "Attempted to access '__forward_arg__' on an uninitialized ForwardRef")
    | .ast a => W.unparse a >>= fun t => setM i (fun f => { f with arg := some t }) >>= fun _ => pure t
    | .name n => W.unparse (.id n) >>= fun t => setM i (fun f => { f with arg := some t }) >>= fun _ => pure t : M (St × τ) PStr) s := rfl
  rw [e]; unfold ArgIs; cases (s.1.fr i).arg with
  | some t => simp; exact Iff.rfl
  | none =>
    cases (s.1.fr i).node <;> simp only [nodeTree, reduceCtorEq, false_implies, implies_true, true_and, forall_const, and_true, Option.some.injEq, forall_eq']
    · exact Iff.rfl
    · exact thenC (W.unparse _) _ s r _ fun _ _ => Iff.rfl
    · exact thenC (W.unparse _) _ s r _ fun _ _ => Iff.rfl
/-- `visit_Name(node)` for a Name with the identifier `n`: if the names have it, a new Name with the `type_repr` of the value; or else the node itself. -/
def VNameIs (i : Names × PStr × A × (St × τ)) (r : R A × (St × τ)) : Prop := let (names, n, node, s) := i
  (names.lookup n = none → r = (.ok node, s)) ∧ ∀ v, names.lookup n = some v → ∀ o, TypeReprIs W.toWorld (v, s) o → Then o r fun t s' => r = (.ok (.node "Name" [.id t, .node "Load" []]), s')
theorem vnameE : OnlyP (VNameIs W) (fun i => visitName W i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨names, n, node, s⟩ r; unfold VNameIs visitName; dsimp only; cases names.lookup n with
  | none => simp; exact Iff.rfl
  | some v =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    rw [via (typeReprE W.toWorld (v, s)) fun o => Then o r _]; exact thenC (typeRepr W.toWorld v) _ s r _ fun _ _ => Iff.rfl
/-- What the function `F` on trees has to be: at a Name it is `visit_Name`; at any other node, and at a list, it is a node of the same class, or a list, with the results for the parts, which are visited from left to right; the first exception ends it; all other values stay. -/
def VisitLaw (names : Names) (F : A → M (St × τ) A) : Prop :=
  (∀ n c s, VNameIs W (names, n, .node "Name" [.id n, c], s) (F (.node "Name" [.id n, c]) s)) ∧
  (∀ c l s, (∀ n x, A.node c l ≠ .node "Name" [.id n, x]) → Loop F l s (F (.node c l) s) fun l' s' => F (.node c l) s = (.ok (.node c l'), s')) ∧
  (∀ l s, Loop F l s (F (.seq l) s) fun l' s' => F (.seq l) s = (.ok (.seq l'), s')) ∧
  ∀ a s, (∀ c l, a ≠ .node c l) → (∀ l, a ≠ .seq l) → F a s = (.ok a, s)
theorem visitL_seq (names : Names) : ∀ l, visitL W names l = seqM (visit W names) l
  | [] => by unfold visitL seqM; rfl
  | a :: l => by unfold visitL seqM; rw [visitL_seq names l]
theorem visit_node (names : Names) (c : String) (l : List A) (h : ∀ n x, A.node c l ≠ .node "Name" [.id n, x]) : visit W names (.node c l) = (seqM (visit W names) l >>= fun l => pure (.node c l)) := by
  rw [← visitL_seq]; conv => lhs; unfold visit
  split
  · rename_i e; exact absurd e (h _ _)
  · rename_i e; injection e with e1 e2; subst e1 e2; rfl
  · rename_i e; cases e
  · rename_i _ e _; exact absurd rfl (e _ _)
theorem visit_seq (names : Names) (l : List A) : visit W names (.seq l) = (seqM (visit W names) l >>= fun l => pure (.seq l)) := by
  rw [← visitL_seq]; conv => lhs; unfold visit
theorem visitLaw_iff (names : Names) (F : A → M (St × τ) A) : VisitLaw W names F ↔ F = visit W names := by
  have hseq : ∀ (l : List A) (g : List A → A) (s) (r), Loop F l s r (fun l' s' => r = (.ok (g l'), s')) ↔ r = (seqM F l >>= fun l => pure (g l)) s := fun l g s r => loop_iff F (fun l => pure (g l)) l s r
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have key : ∀ a, F a = visit W names a := by
      intro a
      refine A.rec (motive_1 := fun a => F a = visit W names a) (motive_2 := fun l => seqM F l = seqM (visit W names) l) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
      · intro c l ih; by_cases hn : ∃ n x, A.node c l = .node "Name" [.id n, x]
        · obtain ⟨n, x, e⟩ := hn; rw [e]; funext s; rw [(vnameE W _ _).1 (h1 n x s)]; unfold visit; rfl
        · have hn' : ∀ n x, A.node c l ≠ .node "Name" [.id n, x] := fun n x e => hn ⟨n, x, e⟩
          rw [visit_node W names c l hn']; funext s; rw [(hseq l (.node c) s _).1 (h2 c l s hn'), ih]
      · intro l ih; funext s; rw [(hseq l .seq s _).1 (h3 l s), ih, visit_seq]
      · intro t; funext s; rw [h4 _ s (fun _ _ h => by cases h) (fun _ h => by cases h)]; unfold visit; rfl
      · intro t; funext s; rw [h4 _ s (fun _ _ h => by cases h) (fun _ h => by cases h)]; unfold visit; rfl
      · intro t; funext s; rw [h4 _ s (fun _ _ h => by cases h) (fun _ h => by cases h)]; unfold visit; rfl
      · funext s; rw [h4 _ s (fun _ _ h => by cases h) (fun _ h => by cases h)]; unfold visit; rfl
      · rfl
      · intro a l h1 h2; unfold seqM; rw [h1, h2]
    exact funext key
  · rintro rfl
    refine ⟨fun n c s => (vnameE W _ _).2 (by unfold visit; rfl), fun c l s h => (hseq l (.node c) s _).2 (by rw [visit_node W names c l h]), fun l s => (hseq l .seq s _).2 (by rw [visit_seq W names l]), fun a s h1 h2 => ?_⟩
    cases a with
    | node c l => exact absurd rfl (h1 c l)
    | seq l => exact absurd rfl (h2 l)
    | _ => unfold visit; rfl
/-- `__resolved_str__`: the stored one if it is not None. Or else the text; if there are extra names, the text is parsed, each of those names in the tree is replaced by the `type_repr` of its value, and the tree is unparsed. The result is stored; `__arg__` keeps the text with the old names. -/
def ResolvedIs (i : Nat) (s : St × τ) (r : R PStr × (St × τ)) : Prop := let store := fun (t : PStr) (s : St × τ) => r = (.ok t, withFr s i fun f => { f with cache := some t })
  (∀ t, (s.1.fr i).cache = some t → r = (.ok t, s)) ∧ ((s.1.fr i).cache = none → ∀ o, ArgIs W i s o → Then o r fun t s1 => let names := (s1.1.fr i).extra.getD []
    (names = [] → store t s1) ∧ (¬ names = [] → (∀ e, W.parseEval t = .error e → r = (.error e, s1)) ∧ ∀ a, W.parseEval t = .ok a → ∀ F, VisitLaw W names F → Then (F a s1) r fun a s2 => Then (W.unparse a s2) r store))
theorem resolvedC (i : Nat) (s) (r) : ResolvedIs W i s r ↔ r = resolvedStr W i s := by
  unfold ResolvedIs; dsimp only
  have e : resolvedStr W i s = (match (s.1.fr i).cache with | some t => pure t | none => argOf W i >>= fun t => frM i >>= fun f =>
      (if f.extra.getD [] = [] then pure t else lift (W.parseEval t) >>= fun e => visit W (f.extra.getD []) e >>= fun e => W.unparse e : M (St × τ) PStr) >>= fun t => setM i (fun f => { f with cache := some t }) >>= fun _ => pure t : M (St × τ) PStr) s := rfl
  rw [e]; cases (s.1.fr i).cache with
  | some t => simp; exact Iff.rfl
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
    rw [via (argC W i s) fun o => Then o r _]; refine thenC (argOf W i) _ s r _ fun t s1 => ?_
    show _ ↔ r = ((if (s1.1.fr i).extra.getD [] = [] then pure t else lift (W.parseEval t) >>= fun e => visit W ((s1.1.fr i).extra.getD []) e >>= fun e => W.unparse e : M (St × τ) PStr) >>= fun t => setM i (fun f => { f with cache := some t }) >>= fun _ => pure t) s1
    generalize (s1.1.fr i).extra.getD [] = names
    by_cases hn : names = []
    · rw [if_pos hn]; simp only [hn, forall_const, not_true_eq_false, false_implies, and_true]; exact Iff.rfl
    · rw [if_neg hn, bindA]; simp only [hn, false_implies, true_and, not_false_eq_true, forall_const, visitLaw_iff, forall_eq]
      refine thenC (lift (W.parseEval t)) _ s1 r (fun a s1 => Then (visit W names a s1) r fun a s2 => Then (W.unparse a s2) r fun t s => r = (.ok t, withFr s i fun f => { f with cache := some t })) fun a s2 => ?_
      rw [bindA]; exact thenC (visit W names a) _ s2 r _ fun a s3 => thenC (W.unparse a) _ s3 r _ fun _ _ => Iff.rfl
/-- `__forward_code__`: the stored code if there is one. Or else the text, with a star in front rewritten, is compiled and the code is stored. A SyntaxError, also of a subclass, becomes a SyntaxError with the repr of the text; every other exception passes, and nothing is stored then. -/
def CodeIs (i : Nat) (s : St × τ) (r : R Nat × (St × τ)) : Prop := (∀ c, (s.1.fr i).code = some c → r = (.ok c, s)) ∧ ((s.1.fr i).code = none → ∀ o, ArgIs W i s o → Then o r fun t s1 => ∀ t', RewriteIs t t' →
  Try W.isa "SyntaxError" (W.compile t' s1) r (fun c s2 => r = (.ok c, withFr s2 i fun f => { f with code := some c })) fun _ s2 => Then (W.repr (.k (.str t)) s2) r fun q s3 => r = (.error ("SyntaxError", cs "Forward reference must be an expression -- got " ++ q), s3))
theorem codeC (i : Nat) (s) (r) : CodeIs W i s r ↔ r = codeOf W i s := by
  unfold CodeIs
  have e : codeOf W i s = (match (s.1.fr i).code with | some c => pure c | none => argOf W i >>= fun t => (fun s => match W.compile (rewriteStar t) s with
      | (.ok c, s) => (.ok c, withFr s i fun f => { f with code := some c })
      | (.error e, s) => if W.isa e.1 "SyntaxError" = true then (W.repr (.k (.str t)) >>= fun r => throw ("SyntaxError", cs "Forward reference must be an expression -- got " ++ r) : M (St × τ) Nat) s else (.error e, s)) : M (St × τ) Nat) s := rfl
  rw [e]; cases (s.1.fr i).code with
  | some t => simp; exact Iff.rfl
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
    rw [via (argC W i s) fun o => Then o r _]; refine thenC (argOf W i) _ s r _ fun t s1 => ?_
    rw [via (rewriteE t) fun t' => Try W.isa "SyntaxError" (W.compile t' s1) r _ _]
    refine Iff.trans (tryC W.isa "SyntaxError" (W.compile (rewriteStar t) s1) r _ _ (fun c s2 => (.ok c, withFr s2 i fun f => { f with code := some c })) (fun _ => (W.repr (.k (.str t)) >>= fun r => throw ("SyntaxError", cs "Forward reference must be an expression -- got " ++ r))) (fun _ _ => Iff.rfl) fun _ s => thenC (W.repr (.k (.str t))) _ s r _ fun _ _ => Iff.rfl) (Iff.of_eq ?_)
    rcases W.compile (rewriteStar t) s1 with ⟨_ | _, _⟩ <;> rfl
end PyLean.CoreLibs.AnnotLib
