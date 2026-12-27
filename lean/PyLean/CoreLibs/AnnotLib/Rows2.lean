import PyLean.CoreLibs.AnnotLib.Rows1

/-! What the registry names for Lib/annotationlib.py, second part: `__convert_to_ast` and `__convert_to_ast_getitem`. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)
open PyLean.CoreLibs.TypingMod (iteE viaE)

variable (E : Env)

/-- The values for which the format does not matter: the stringifiers and the templates. -/
def Special (s : St) (v : V) : Prop := (∃ j, v = .st j ∧ (s.fr j).isRef = false) ∨ ∃ l, v = .tmpl l
/-- The result for a display: the trees of the items in `C`, and the names of all items as one dict, where a later one wins. -/
def Shown (f : V → M Nat (A × Option Names)) (C : List A → A) (l : List V) (n : Nat) (r : R (A × Option Names) × Nat) : Prop :=
  Loop f l n r fun bs n' => r = (.ok (C (trees bs), some (namesOf bs)), n')
def pairM (f : V → M Nat (A × Option Names)) (p : V × V) : M Nat ((A × Option Names) × (A × Option Names)) := fun n => match f p.1 n with
  | (.ok x, n1) => (match f p.2 n1 with | (.ok y, n2) => (.ok (x, y), n2) | (.error e, n2) => (.error e, n2))
  | (.error e, n1) => (.error e, n1)
/-- The rules for the conversion `f` of a value to a tree, with the dict of the names that stand for objects, and `next_id`.
A stringifier: its tree, a Name for a single name, and its names; `next_id` is unchanged. A template: `_template_to_ast`, no names. Every other value in the format STRING: a constant with the value itself. In the other formats: None, a str, int, float, bool or complex is a constant; a list, tuple or set is the display of the trees of its items, from left to right, with all their names, and a dict likewise with key, value, key, value; anything else, also a slice, bytes, `...` and a ForwardRef, gets the next name `__annotationlib_name_N__`, which stands for the value itself, and `next_id` grows by one. -/
def ConvRules (s : St) (fmt : Nat) (f : V → M Nat (A × Option Names)) : Prop :=
  (∀ j n, (s.fr j).isRef = false → f (.st j) n = (.ok (treeOf (s.fr j), (s.fr j).extra), n)) ∧
  (∀ l n t, TmplIs E l t → (∀ a, t = .ok a → f (.tmpl l) n = (.ok (a, none), n)) ∧ ∀ e, t = .error e → f (.tmpl l) n = (.error e, n)) ∧
  (fmt = 4 → ∀ v n, ¬ Special s v → f v n = (.ok (aConst v, none), n)) ∧
  (fmt ≠ 4 → (∀ c n, c ∉ [K.ell] → (∀ b, c ≠ .bytes b) → f (.k c) n = (.ok (aConst (.k c), none), n)) ∧
    (∀ l n, Shown f aList l n (f (.list l) n)) ∧ (∀ l n, Shown f aTup l n (f (.tup l) n)) ∧ (∀ l n, Shown f aSet l n (f (.set l) n)) ∧
    (∀ l n, Loop (pairM f) l n (f (.dict l) n) fun bs n' => f (.dict l) n = (.ok (aDict (bs.map (·.1.1)) (bs.map (·.2.1)), some (namesOf (flat bs))), n')) ∧
    ∀ v n, (v = .k .ell ∨ (∃ b, v = .k (.bytes b)) ∨ (∃ j, v = .st j ∧ (s.fr j).isRef = true) ∨ (∃ a b c, v = .slice a b c) ∨ (∃ a b c d, v = .itp a b c d) ∨ ∃ o, v = .obj o) →
      f v n = (.ok (aName (uniq n), some [(uniq n, v)]), n + 1))
theorem convL_seq (s : St) (fmt : Nat) : ∀ l, convL E s fmt l = seqM (conv E s fmt) l
  | [] => by unfold convL seqM; rfl
  | a :: l => by unfold convL seqM; rw [convL_seq s fmt l]
theorem convD_seq (s : St) (fmt : Nat) : ∀ l, convD E s fmt l = seqM (pairM (conv E s fmt)) l
  | [] => by unfold convD seqM; rfl
  | (a, b) :: l => by
    unfold convD seqM; rw [convD_seq s fmt l]; funext n; rw [bind_eq, bind_eq]; unfold pairM; dsimp only
    rcases conv E s fmt a n with ⟨e | x, n1⟩ <;> dsimp only
    rw [bind_eq]; rcases conv E s fmt b n1 with ⟨e | y, n2⟩ <;> rfl
theorem conv_rules (s : St) (fmt : Nat) : ConvRules E s fmt (conv E s fmt) := by
  refine ⟨fun j n h => ?_, fun l n t h => ?_, fun h v n hv => ?_, fun h => ⟨fun c n h1 h2 => ?_, fun l n => ?_, fun l n => ?_, fun l n => ?_, fun l n => ?_, fun v n hv => ?_⟩⟩
  · unfold conv; rw [if_neg (by rw [h]; decide)]; rfl
  · have := (tmplE E l t).1 h; subst this; refine ⟨fun a h => ?_, fun e h => ?_⟩ <;> unfold conv
    · exact bind_ok (show lift (tmplAst E l) n = _ by rw [h]; rfl)
    · exact bind_err (show lift (tmplAst E l) n = _ by rw [h]; rfl)
  · subst h; cases v with
    | st j => unfold conv; rw [if_pos, if_pos rfl]; rfl; cases hj : (s.fr j).isRef with | true => rfl | false => exact absurd (.inl ⟨j, rfl, hj⟩) hv
    | tmpl l => exact absurd (.inr ⟨l, rfl⟩) hv
    | k c => unfold conv; rw [if_pos (.inl rfl)]; rfl
    | _ => unfold conv; rw [if_pos rfl]; rfl
  · unfold conv; rw [if_pos (.inr (by cases c <;> first | rfl | exact absurd rfl (h2 _) | exact absurd (.head _) h1))]; rfl
  · unfold Shown; rw [loop_iff (conv E s fmt) (fun bs n' => (.ok (aList (trees bs), some (namesOf bs)), n'))]; conv => lhs; unfold conv
    rw [if_neg h, convL_seq]; rfl
  · unfold Shown; rw [loop_iff (conv E s fmt) (fun bs n' => (.ok (aTup (trees bs), some (namesOf bs)), n'))]; conv => lhs; unfold conv
    rw [if_neg h, convL_seq]; rfl
  · unfold Shown; rw [loop_iff (conv E s fmt) (fun bs n' => (.ok (aSet (trees bs), some (namesOf bs)), n'))]; conv => lhs; unfold conv
    rw [if_neg h, convL_seq]; rfl
  · rw [loop_iff (pairM (conv E s fmt)) (fun bs n' => (.ok (aDict (bs.map (·.1.1)) (bs.map (·.2.1)), some (namesOf (flat bs))), n'))]; conv => lhs; unfold conv
    rw [if_neg h, convD_seq]; rfl
  · rcases hv with rfl | ⟨b, rfl⟩ | ⟨j, rfl, hj⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, d, rfl⟩ | ⟨o, rfl⟩ <;> unfold conv
    · rw [if_neg (by simp [h, K.simple])]; rfl
    · rw [if_neg (by simp [h, K.simple])]; rfl
    · rw [if_pos hj, if_neg h]; rfl
    all_goals rw [if_neg h]; rfl
theorem seq_eq {σ α β : Type} (f g : α → M σ β) : ∀ l : List α, (∀ a ∈ l, f a = g a) → seqM f l = seqM g l
  | [], _ => by unfold seqM; rfl
  | a :: l, h => by unfold seqM; rw [h a (.head _), seq_eq f g l fun b hb => h b (.tail _ hb)]
mutual
theorem conv_only (s : St) (fmt : Nat) (f : V → M Nat (A × Option Names)) (h : ConvRules E s fmt f) : ∀ v, f v = conv E s fmt v
  | .st j => by
    funext n; by_cases hj : (s.fr j).isRef = true
    · by_cases h4 : fmt = 4
      · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e; rw [hj] at h'; cases h') fun ⟨l, e⟩ => by cases e
      · rw [(h.2.2.2 h4).2.2.2.2.2 _ n (.inr (.inr (.inl ⟨j, rfl, hj⟩))), ((conv_rules E s fmt).2.2.2 h4).2.2.2.2.2 _ n (.inr (.inr (.inl ⟨j, rfl, hj⟩)))]
    · rw [h.1 j n (by simpa using hj), (conv_rules E s fmt).1 j n (by simpa using hj)]
  | .tmpl l => by
    funext n; obtain ⟨a1, a2⟩ := h.2.1 l n _ ((tmplE E l _).2 rfl); obtain ⟨b1, b2⟩ := (conv_rules E s fmt).2.1 l n _ ((tmplE E l _).2 rfl)
    cases ht : tmplAst E l with
    | ok a => rw [a1 a ht, b1 a ht]
    | error e => rw [a2 e ht, b2 e ht]
  | .k c => by
    funext n; by_cases h4 : fmt = 4
    · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e) fun ⟨l, e⟩ => by cases e
    · have k := h.2.2.2 h4; have k' := (conv_rules E s fmt).2.2.2 h4
      cases c with
      | ell => rw [k.2.2.2.2.2 _ n (.inl rfl), k'.2.2.2.2.2 _ n (.inl rfl)]
      | bytes b => rw [k.2.2.2.2.2 _ n (.inr (.inl ⟨b, rfl⟩)), k'.2.2.2.2.2 _ n (.inr (.inl ⟨b, rfl⟩))]
      | _ => rw [k.1 _ n (by simp) (fun b h => by cases h), k'.1 _ n (by simp) (fun b h => by cases h)]
  | .slice a b c => by
    funext n; by_cases h4 : fmt = 4
    · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e) fun ⟨l, e⟩ => by cases e
    · rw [(h.2.2.2 h4).2.2.2.2.2 _ n (.inr (.inr (.inr (.inl ⟨a, b, c, rfl⟩)))), ((conv_rules E s fmt).2.2.2 h4).2.2.2.2.2 _ n (.inr (.inr (.inr (.inl ⟨a, b, c, rfl⟩))))]
  | .itp a b c d => by
    funext n; by_cases h4 : fmt = 4
    · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e) fun ⟨l, e⟩ => by cases e
    · rw [(h.2.2.2 h4).2.2.2.2.2 _ n (.inr (.inr (.inr (.inr (.inl ⟨a, b, c, d, rfl⟩))))), ((conv_rules E s fmt).2.2.2 h4).2.2.2.2.2 _ n (.inr (.inr (.inr (.inr (.inl ⟨a, b, c, d, rfl⟩)))))]
  | .obj o => by
    funext n; by_cases h4 : fmt = 4
    · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e) fun ⟨l, e⟩ => by cases e
    · rw [(h.2.2.2 h4).2.2.2.2.2 _ n (.inr (.inr (.inr (.inr (.inr ⟨o, rfl⟩))))), ((conv_rules E s fmt).2.2.2 h4).2.2.2.2.2 _ n (.inr (.inr (.inr (.inr (.inr ⟨o, rfl⟩)))))]
  | .list l => by
    funext n; by_cases h4 : fmt = 4
    · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e) fun ⟨l, e⟩ => by cases e
    · have a := (h.2.2.2 h4).2.1 l n; have b := ((conv_rules E s fmt).2.2.2 h4).2.1 l n; unfold Shown at a b
      rw [loop_iff _ (fun bs n' => (.ok (aList (trees bs), some (namesOf bs)), n'))] at a b; rw [a, b, seq_eq f _ l (only_list s fmt f h l)]
  | .tup l => by
    funext n; by_cases h4 : fmt = 4
    · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e) fun ⟨l, e⟩ => by cases e
    · have a := (h.2.2.2 h4).2.2.1 l n; have b := ((conv_rules E s fmt).2.2.2 h4).2.2.1 l n; unfold Shown at a b
      rw [loop_iff _ (fun bs n' => (.ok (aTup (trees bs), some (namesOf bs)), n'))] at a b; rw [a, b, seq_eq f _ l (only_list s fmt f h l)]
  | .set l => by
    funext n; by_cases h4 : fmt = 4
    · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e) fun ⟨l, e⟩ => by cases e
    · have a := (h.2.2.2 h4).2.2.2.1 l n; have b := ((conv_rules E s fmt).2.2.2 h4).2.2.2.1 l n; unfold Shown at a b
      rw [loop_iff _ (fun bs n' => (.ok (aSet (trees bs), some (namesOf bs)), n'))] at a b; rw [a, b, seq_eq f _ l (only_list s fmt f h l)]
  | .dict l => by
    funext n; by_cases h4 : fmt = 4
    · rw [h.2.2.1 h4 _ n, (conv_rules E s fmt).2.2.1 h4 _ n] <;> exact fun k => k.elim (fun ⟨j', e, h'⟩ => by cases e) fun ⟨l, e⟩ => by cases e
    · have a := (h.2.2.2 h4).2.2.2.2.1 l n; have b := ((conv_rules E s fmt).2.2.2 h4).2.2.2.2.1 l n
      rw [loop_iff _ (fun bs n' => (.ok (aDict (bs.map (·.1.1)) (bs.map (·.2.1)), some (namesOf (flat bs))), n'))] at a b; rw [a, b, seq_eq (pairM f) _ l (only_pairs s fmt f h l)]
theorem only_list (s : St) (fmt : Nat) (f : V → M Nat (A × Option Names)) (h : ConvRules E s fmt f) : ∀ (l : List V), ∀ a ∈ l, f a = conv E s fmt a
  | [], _, ha => nomatch ha
  | b :: l, a, ha => (List.mem_cons.1 ha).elim (fun e => by rw [e]; exact conv_only s fmt f h b) fun ha => only_list s fmt f h l a ha
theorem only_pairs (s : St) (fmt : Nat) (f : V → M Nat (A × Option Names)) (h : ConvRules E s fmt f) : ∀ (l : List (V × V)), ∀ p ∈ l, pairM f p = pairM (conv E s fmt) p
  | [], _, ha => nomatch ha
  | (b, c) :: l, p, ha => (List.mem_cons.1 ha).elim (fun e => by rw [e]; unfold pairM; dsimp only; rw [conv_only s fmt f h b, conv_only s fmt f h c]) fun ha => only_pairs s fmt f h l p ha
end
/-- The conversion is the one function with these rules. -/
def ConvIs (s : St) (fmt : Nat) (f : V → M Nat (A × Option Names)) : Prop := ConvRules E s fmt f ↔ f = conv E s fmt
theorem convIs (s : St) (fmt : Nat) (f) : ConvIs E s fmt f := ⟨fun h => funext (conv_only E s fmt f h), fun h => h ▸ conv_rules E s fmt⟩
/-- For an index: a slice is a Slice of its three parts, from start to step, where None is a part that is left out; the names are those of all parts. Everything else is converted as anywhere. -/
def ConvGIs (s : St) (fmt : Nat) (i : V × Nat) (r : R (A × Option Names) × Nat) : Prop := ∀ f, ConvRules E s fmt f →
  (∀ a b c, i.1 = .slice a b c → Loop (fun v n => (if v = .k .none then (.ok (.nul, none), n) else f v n : R (A × Option Names) × Nat)) [a, b, c] i.2 r fun bs n' => r = (.ok (.node "Slice" (trees bs), some (namesOf bs)), n')) ∧
  ((∀ a b c, i.1 ≠ .slice a b c) → r = f i.1 i.2)
theorem convGE (s : St) (fmt : Nat) : OnlyP (ConvGIs E s fmt) (fun i => convG E s fmt i.1 i.2) := by
  rintro ⟨v, n⟩ r; unfold ConvGIs
  simp only [show ∀ f, ConvRules E s fmt f ↔ f = conv E s fmt from convIs E s fmt, forall_eq]
  by_cases h : ∃ a b c, v = .slice a b c
  · obtain ⟨a, b, c, rfl⟩ := h
    have e : (fun (v : V) (n : Nat) => (if v = .k .none then (.ok (.nul, none), n) else conv E s fmt v n : R (A × Option Names) × Nat)) = convS E s fmt := by
      funext v n; unfold convS; split <;> rfl
    rw [e]
    have key := loop_iff (convS E s fmt) (fun bs n' => ((.ok (.node "Slice" (trees bs), some (namesOf bs)), n') : R (A × Option Names) × Nat)) [a, b, c] n r
    have e2 : (seqM (convS E s fmt) [a, b, c] >>= fun bs n' => ((.ok (.node "Slice" (trees bs), some (namesOf bs)), n') : R (A × Option Names) × Nat)) = convG E s fmt (.slice a b c) := by
      show (seqM (convS E s fmt) [a, b, c] >>= fun bs => (pure (.node "Slice" (trees bs), some (namesOf bs)) : M Nat (A × Option Names))) = _
      unfold convG; simp only [seqM, bindA, pureB]; rfl
    rw [e2] at key
    exact ⟨fun k => key.1 (k.1 a b c rfl), fun k => ⟨fun a' b' c' h => by cases h; exact key.2 k, fun h => absurd rfl (h _ _ _)⟩⟩
  · have hn : ∀ a b c, v ≠ .slice a b c := fun a b c e => h ⟨a, b, c, e⟩
    have e : convG E s fmt v n = conv E s fmt v n := by unfold convG; cases v <;> first | rfl | exact absurd rfl (hn _ _ _)
    show _ ↔ r = convG E s fmt v n
    rw [e]; exact ⟨fun k => k.2 hn, fun k => ⟨fun a b c h => absurd h (hn _ _ _), fun _ => k⟩⟩

/-! ### Wrong functions -/

/-- Object 0 is the name x; 1 the tree of `x.a`, with a name for an object; 2 a ForwardRef; 3 is `__classdict__`. -/
def s0 : St := ⟨[{ isRef := false, node := .name (cs "x"), globals := some 5, sd := some 0 }, { isRef := false, node := .ast (aAttr (aName (cs "x")) (cs "a")), extra := some [(cs "n", .obj 1)], owner := some 7, sd := some 0 }, { isRef := true, arg := some (cs "r") }, { isRef := false, node := .name (cs "__classdict__"), sd := some 0 }], [⟨[], [], none, none, .k .none, [0, 1], 3, 3⟩]⟩
theorem notConv {fmt : Nat} {g : V → M Nat (A × Option Names)} (v : V) (n : Nat) (h : g v n ≠ conv E0 s0 fmt v n) : ¬ ConvRules E0 s0 fmt g := fun k => h (by rw [conv_only E0 s0 fmt g k v])
/-- Wrong: the names of a stringifier are dropped; a list becomes a tuple; bytes are a constant in FORWARDREF; a list is a constant in FORWARDREF; an object has a name in STRING; the name does not count up; the last of two equal objects has the name of the first. For an index: the parts from step to start; None is a constant in a slice; a slice is an object. -/
theorem convWrong : (¬ ConvRules E0 s0 3 fun v n => ((conv E0 s0 3 v n).1.map fun p => (p.1, none), (conv E0 s0 3 v n).2)) ∧ (¬ ConvRules E0 s0 3 fun v => conv E0 s0 3 (match v with | .list l => .tup l | v => v)) ∧
    (¬ ConvRules E0 s0 3 fun v => match v with | .k c => pure (aConst (.k c), none) | v => conv E0 s0 3 v) ∧ (¬ ConvRules E0 s0 3 fun v => match v with | .list l => pure (aConst (.list l), none) | v => conv E0 s0 3 v) ∧
    (¬ ConvRules E0 s0 4 (conv E0 s0 3)) ∧ (¬ ConvRules E0 s0 3 fun v n => ((conv E0 s0 3 v n).1, n)) ∧
    (let S := ConvGIs E0 s0 3; let f := fun (i : V × Nat) => convG E0 s0 3 i.1 i.2; ¬ OnlyP S (fun i => f (match i.1 with | .slice a b c => .slice c b a | v => v, i.2)) ∧ ¬ OnlyP S (fun i => conv E0 s0 3 i.1 i.2) ∧
      ¬ OnlyP S (fun i => match i.1 with | .slice a b c => (do let r ← seqM (conv E0 s0 3) [a, b, c]; pure (.node "Slice" (trees r), some (namesOf r)) : M Nat _) i.2 | v => conv E0 s0 3 v i.2)) :=
  ⟨notConv (.st 1) 1 (by decide +kernel), notConv (.list []) 1 (by decide +kernel), notConv (.k (.bytes [])) 1 (by decide +kernel), notConv (.list []) 1 (by decide +kernel), notConv (.obj 1) 1 (by decide +kernel), notConv (.obj 1) 1 (by decide +kernel),
   notOnlyP (convGE E0 s0 3) (.slice (.obj 1) (.k .none) (.k .none), 1) (by decide +kernel), notOnlyP (convGE E0 s0 3) (.slice (.obj 1) (.k .none) (.k .none), 1) (by decide +kernel), notOnlyP (convGE E0 s0 3) (.slice (.obj 1) (.k .none) (.k .none), 1) (by decide +kernel)⟩
def ConvRow : Prop := (∀ E s fmt, (∀ f, ConvIs E s fmt f) ∧ OnlyP (ConvGIs E s fmt) (fun i => convG E s fmt i.1 i.2)) ∧ (type_of% convWrong)
theorem convRow_proven : ConvRow := ⟨fun E s fmt => ⟨convIs E s fmt, convGE E s fmt⟩, convWrong⟩
end PyLean.CoreLibs.AnnotLib
