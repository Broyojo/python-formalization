import PyLean.CoreLibs.Uni.Laws

/-! Each function of Objects/unionobject.c gives what its law says. -/

namespace PyLean.CoreLibs.Uni

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step step_iff make_iff withS_bind bind_last bool_iff eq_iff' pair_iff)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)

section
variable {O E S α β : Type} {W : World O E S} {s : S} {y : Res E S β}
theorem bf {c : Bool} {A B : Prop} {p q : L E S β} (h1 : A ↔ Gives p s y) (h2 : B ↔ Gives q s y) : ((c = true → A) ∧ (c = false → B)) ↔ Gives (if c = true then p else q) s y := bool_iff h1 h2
theorem bf' {c : Bool} {A B : Prop} {p q : L E S β} (h1 : A ↔ Gives p s y) (h2 : B ↔ Gives q s y) : ((c = false → A) ∧ (c = true → B)) ↔ Gives (if c = false then p else q) s y := by
  cases c
  · rw [ite_eq_left rfl]; exact ⟨fun g => h1.1 (g.1 rfl), fun g => ⟨fun _ => h1.2 g, nofun⟩⟩
  · rw [ite_eq_right (by decide)]; exact ⟨fun g => h2.1 (g.2 rfl), fun g => ⟨nofun, fun _ => h2.2 g⟩⟩
/-- A choice, with the condition said another way -/
theorem ifc {c d : Prop} [Decidable c] {A B : Prop} {p q : L E S β} (e : c ↔ ¬d) (h1 : A ↔ Gives p s y) (h2 : B ↔ Gives q s y) : ((¬d → A) ∧ (d → B)) ↔ Gives (if c then p else q) s y := by
  by_cases x : c
  · rw [ite_eq_left x]; exact ⟨fun g => h1.1 (g.1 (e.1 x)), fun g => ⟨fun _ => h1.2 g, fun z => absurd z (e.1 x)⟩⟩
  · rw [ite_eq_right x]; have z : d := Classical.byContradiction fun h => x (e.2 h)
    exact ⟨fun g => h2.1 (g.2 z), fun g => ⟨fun h => absurd z h, fun _ => h2.2 g⟩⟩
theorem ifd {c d : Prop} [Decidable c] {A B : Prop} {p q : L E S β} (e : c ↔ d) (h1 : A ↔ Gives p s y) (h2 : B ↔ Gives q s y) : ((d → A) ∧ (¬d → B)) ↔ Gives (if c then p else q) s y := by
  by_cases x : c
  · rw [ite_eq_left x]; exact ⟨fun g => h1.1 (g.1 (e.1 x)), fun g => ⟨fun _ => h1.2 g, fun z => absurd (e.1 x) z⟩⟩
  · rw [ite_eq_right x]; exact ⟨fun g => h2.1 (g.2 fun h => x (e.2 h)), fun g => ⟨fun h => absurd (e.2 h) x, fun _ => h2.2 g⟩⟩
variable [DecidableEq O]
theorem same_iff {a b : O} {k : Bool → L E S β} {K : Bool → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : SameAt W a b s y K ↔ Gives (same_ W a b >>= k) s y := by
  unfold SameAt same_; rw [ite_bind]; exact if_iff (pb (h _ _)) (ask_iff h)
theorem has_iff {x : O} {k : Bool → L E S β} {K : Bool → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : ∀ (l : List O) (s : S), HasAt W x l s y K ↔ Gives (has_ W x l >>= k) s y
  | [], s => pb (h _ _)
  | a :: l, s => bb (same_iff fun r s => by rw [ite_bind]; exact bf (pb (h _ _)) (has_iff h l s))
theorem all_iff {m : List O} {k : Bool → L E S β} {K : Bool → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : ∀ (l : List O) (s : S), AllAt W m l s y K ↔ Gives (allIn_ W m l >>= k) s y
  | [], s => pb (h _ _)
  | a :: l, s => bb (has_iff (fun r s => by rw [ite_bind]; exact bf (all_iff h l s) (pb (h _ _))) m s)
theorem equal_iff {a b : O} {k : Bool → L E S β} {K : Bool → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : EqualAt W a b s y K ↔ Gives (equal_ W a b >>= k) s y := by
  unfold EqualAt equal_; refine bb (wb (same_iff fun r s => ?_)); rw [ite_bind]; refine bf' (pb (h _ _)) (wb ?_)
  cases ha : (W.union a s).unhashable <;> cases hb : (W.union b s).unhashable
  · exact (⟨fun g => g.1 rfl rfl, fun g => ⟨fun _ _ => g, nofun, nofun, nofun⟩⟩ : _ ↔ _).trans (pb (h _ _))
  · exact (⟨fun g => g.2.2.1 _ rfl rfl, fun g => ⟨nofun, nofun, fun _ _ _ => g, nofun⟩⟩ : _ ↔ _).trans (pb (h _ _))
  · exact (⟨fun g => g.2.1 _ rfl rfl, fun g => ⟨nofun, fun _ _ _ => g, nofun, nofun⟩⟩ : _ ↔ _).trans (pb (h _ _))
  · refine (⟨fun g => g.2.2.2 _ _ rfl rfl, fun g => ⟨nofun, nofun, nofun, fun _ _ e f => by cases e; cases f; exact g⟩⟩ : _ ↔ _).trans ?_
    dsimp only; rw [ite_bind]
    exact ifc Iff.rfl (pb (h _ _)) (bb (all_iff (fun r s => by rw [ite_bind]; exact bf' (pb (h _ _)) (all_iff h _ _)) _ _))
theorem add_iff {b : Ub O} {x : O} {k : Ub O → L E S β} {K : Ub O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : AddAt W b x s y K ↔ Gives (addUnchecked_ W b x >>= k) s y := by
  unfold AddAt addUnchecked_; refine bb (try_iff (fun e s => ?_) fun _ s => ?_)
  · cases e2 : b.unhashable with
    | none => exact (opt_none rfl).trans (pb (h _ _))
    | some l => refine (opt_some rfl).trans (bb (has_iff (fun r s => ?_) _ _)); rw [ite_bind]; exact bf (pb (h _ _)) (pb (h _ _))
  · refine bb (ask_iff fun r s => ?_); rw [ite_bind]; exact bf (pb (h _ _)) (bb (ask_iff fun l s => pb (h _ _)))
theorem unionable_iff {x : O} : unionable_ W x s = true ↔ Unionable W x s := by
  unfold unionable_ Unionable; by_cases h : x = W.none ∨ W.isType x s = true ∨ W.isSentinel x s = true ∨ W.isAlias x s = true ∨ W.isUnion x s = true ∨ W.isTypeAlias x s = true
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨nofun, fun g => absurd g h⟩
omit [DecidableEq O] in
theorem typing_iff {n : String} {a : List O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : TypingAt W n a s y K ↔ Gives (callTyping_ W n a >>= k) s y := by
  unfold TypingAt callTyping_; exact bb (ask_iff fun _ _ => bb (ask_iff fun _ _ => ask_iff h))
theorem check_iff {x : O} {m : String} {k : O → L E S β} {K : O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : CheckAt W x m s y K ↔ Gives (typeCheck_ W x m >>= k) s y := by
  unfold CheckAt typeCheck_; rw [ite_bind]; refine if_iff (pb (h _ _)) (wb ?_); rw [ite_bind]
  exact ifd unionable_iff (pb (h _ _)) ((pair_iff (A := fun m1 s1 => TypingAt W "_type_check" [x, m1] s1 y K) (typing_iff h)).trans (bb (make_iff (k := fun a => callTyping_ W "_type_check" [x, a] >>= k)).symm))
theorem turn_iff (st : Ub O × List O) (s : S) (x : Res E S ((Ub O × List O) ⊕ Ub O)) : AddTurn W st s x ↔ Gives (match st.2 with
  | [] => return .inr st.1
  | x :: l => withS fun s =>
    if x ≠ W.none ∧ W.isUnion x s = true then return .inl (st.1, W.items (W.union x s).args s ++ l)
    else do
      let x := if x = W.none then W.noneType else x
      if st.1.checked = true then do
        let t ← typeCheck_ W x argMsg
        let ub ← addUnchecked_ W st.1 t
        return .inl (ub, l)
      else do
        let ub ← addUnchecked_ W st.1 x
        return .inl (ub, l) : L E S _) s x := by
  obtain ⟨b, l⟩ := st
  unfold AddTurn
  cases l with
  | nil => exact (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans gives_pure
  | cons a l =>
    refine (⟨fun g => g.2 a l rfl, fun g => ⟨nofun, fun _ _ e => by cases e; exact g⟩⟩ : _ ↔ _).trans (w1 ?_)
    have key : ∀ a', ((b.checked = true → CheckAt W a' "Union[arg, ...]: each arg must be a type." s x fun t s => AddAt W b t s x fun b s => x = (.ok (.inl (b, l)), s)) ∧ (b.checked = false → AddAt W b a' s x fun b s => x = (.ok (.inl (b, l)), s))) ↔
        Gives (if b.checked = true then (typeCheck_ W a' argMsg >>= fun t => addUnchecked_ W b t >>= fun ub => (return .inl (ub, l) : L E S _)) else (addUnchecked_ W b a' >>= fun ub => (return .inl (ub, l) : L E S _))) s x :=
      fun a' => bf (check_iff fun _ _ => add_iff fun _ _ => gives_pure) (add_iff fun _ _ => gives_pure)
    by_cases n : a = W.none
    · rw [ite_eq_right fun h => h.1 n]; dsimp only; rw [ite_eq_left n, ← key]
      exact ⟨fun g => g.2 (.inl n) _ (fun _ => rfl) fun h => absurd n h, fun g => ⟨fun h => absurd n h, fun _ a' h _ => by rw [h n]; exact g⟩⟩
    · cases u : W.isUnion a s
      · rw [ite_eq_right fun h => by cases h.2]; dsimp only; rw [ite_eq_right n, ← key]
        exact ⟨fun g => g.2 (.inr rfl) _ (fun h => absurd h n) fun _ => rfl, fun g => ⟨nofun, fun _ a' _ h => by rw [h n]; exact g⟩⟩
      · rw [ite_eq_left ⟨n, rfl⟩]
        exact (⟨fun g => g.1 n rfl, fun g => ⟨fun _ _ => g, fun h => (h.elim n nofun).elim⟩⟩ : _ ↔ _).trans gives_pure
theorem adds_iff {b : Ub O} {l : List O} {k : Ub O → L E S β} {K : Ub O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : AddsAt W b l s y K ↔ Gives (addAll_ W b l >>= k) s y :=
  behind_iff (fun _ => loop_iff turn_iff) h
omit [DecidableEq O] in
theorem make_ok {b : Ub O} {y : Res E S O} : MakeAt W b s y ↔ Gives (make_ W b) s y := by
  unfold MakeAt make_
  rcases b.args with _ | ⟨a, _ | ⟨c, l⟩⟩
  · exact (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, fun h => absurd h (by simp)⟩⟩ : _ ↔ _).trans gives_fail
  · exact (⟨fun g => g.2.1 _ rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g, fun h => absurd h (by simp)⟩⟩ : _ ↔ _).trans gives_pure
  · refine (⟨fun g => g.2.2 (by simp), fun g => ⟨nofun, nofun, fun _ => g⟩⟩ : _ ↔ _).trans ?_
    dsimp only
    refine (⟨fun g => g _ _ _ _ rfl rfl, fun g t s1 h s2 e f => by
      have a1 := congrArg Prod.fst e; have a2 := congrArg Prod.snd e; dsimp only at a1 a2; subst a1 a2
      have b1 := congrArg Prod.fst f; have b2 := congrArg Prod.snd f; dsimp only at b1 b2; subst b1 b2
      exact g⟩ : _ ↔ _).trans (mb (mb ?_))
    cases b.unhashable with
    | none => exact (opt_none rfl).trans make_last
    | some u => exact (opt_some rfl).trans ((pair_iff Iff.rfl).trans (mb make_last))
theorem from_iff {t : O} {y : Res E S O} : FromAt W t s y ↔ Gives (fromTuple_ W t) s y := by
  unfold FromAt fromTuple_; refine w1 ?_
  exact bf (wb (adds_iff fun _ _ => make_ok)) (adds_iff fun _ _ => make_ok)
omit [DecidableEq O] in
theorem hashes_iff {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ∀ (l : List O) (s : S), HashesAt W l s y K ↔ Gives (hashes_ W l >>= k) s y
  | [], _ => pb (h _)
  | _ :: l, _ => bb (ask_iff fun _ s => hashes_iff h l s)
omit [DecidableEq O] in
theorem params_iff {u : O} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ParamsAt W u s y K ↔ Gives (initParams_ W u >>= k) s y := by
  unfold ParamsAt initParams_; refine wb ?_
  cases (W.union u s).params with
  | none => exact (opt_none rfl).trans (bb (ask_iff fun _ _ => (h _).trans step_iff.symm))
  | some _ => exact (opt_some rfl).trans (pb (h _))
/-- The texts behind the first one, each with its separator -/
def tail : List String → String | [] => "" | t :: l => " | " ++ t ++ tail l
theorem joined_eq : ∀ (t : String) (l : List String), joined (t :: l) = t ++ tail l
  | t, [] => by show t = t ++ ""; rw [String.append_empty]
  | t, u :: l => by show t ++ " | " ++ joined (u :: l) = t ++ (" | " ++ u ++ tail l); rw [joined_eq u l]; simp only [String.append_assoc]
set_option linter.unusedVariables false in
omit [DecidableEq O] in
theorem texts_iff {K : String → S → Prop} {k : String → L E S β} (h : ∀ r s, K r s ↔ Gives (k r) s y) : ∀ (l : List O) (i : Nat) (acc : String) (s : S), 0 < i → (TextsAt W l s y (fun ts s => K (acc ++ tail ts) s) ↔ Gives (reprs_ W l i acc >>= k) s y)
  | [], i, acc, s, _ => by show K (acc ++ "") s ↔ _; rw [String.append_empty]; exact pb (h _ _)
  | a :: l, i, acc, s, p => by
    unfold reprs_ TextsAt; dsimp only; rw [ite_eq_left p]
    refine bb (ask_iff fun t s => ?_)
    refine Iff.trans ?_ (texts_iff h l (i + 1) _ s (Nat.succ_pos _))
    have : (fun ts s => K (acc ++ tail (t :: ts)) s) = fun ts s => K (acc ++ " | " ++ t ++ tail ts) s := by funext ts s; show K (acc ++ (" | " ++ t ++ tail ts)) s = _; simp only [String.append_assoc]
    rw [this]
omit [DecidableEq O] in
theorem drop_iff {o : Option O} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : DropAt W o s K ↔ Gives ((match o with | none => return () | some x => step (W.drop x) : L E S Unit) >>= k) s y := by
  cases o with
  | none => exact (opt_none rfl).trans (pb (h _))
  | some x => exact (opt_some rfl).trans ((h _).trans step_iff.symm)
end

theorem law : Law fns where
  hash W u s y := by
    show _ ↔ Gives (hash_ W u) s y; unfold hash_; refine w1 ?_
    cases (W.union u s).unhashable with
    | none => exact (opt_none rfl).trans ask_last
    | some t => exact (opt_some rfl).trans (hashes_iff (fun _ => gives_fail) _ _)
  equal W a b s y := (equal_iff fun _ _ => gives_pure).trans bind_last
  compare W a b c s y := by
    show _ ↔ Gives (compare_ W a b c) s y; unfold compare_; refine w1 ?_
    by_cases h : W.isUnion b s = true ∧ (c = .eq ∨ c = .ne)
    · rw [ite_eq_right fun g => g.elim (fun g => by rw [h.1] at g; cases g) fun g => h.2.elim g.1 g.2]
      refine (⟨fun g => g.2 h, fun g => ⟨fun n => absurd h n, fun _ => g⟩⟩ : _ ↔ _).trans (equal_iff fun r s => ?_)
      rcases h.2 with rfl | rfl
      · exact (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans gives_pure
      · exact (⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ : _ ↔ _).trans gives_pure
    · have g : W.isUnion b s = false ∨ (c ≠ .eq ∧ c ≠ .ne) := by
        cases e : W.isUnion b s
        · exact .inl rfl
        · exact .inr ⟨fun x => h ⟨e, .inl x⟩, fun x => h ⟨e, .inr x⟩⟩
      rw [ite_eq_left g]; exact (⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun n => absurd n h⟩⟩ : _ ↔ _).trans gives_pure
  init _ := rfl
  addUnchecked W b x s y := (add_iff fun _ _ => gives_pure).trans bind_last
  addSingle W b x s y := (adds_iff fun _ _ => gives_pure).trans bind_last
  addTuple W b t s y := by
    refine (adds_iff fun _ _ => gives_pure).trans (bind_last.trans ?_); exact w1 Iff.rfl
  unionable _ _ _ := unionable_iff
  typeOr W a b s y := by
    show _ ↔ Gives (typeOr_ W a b) s y; unfold typeOr_; refine w1 (ifc ?_ gives_pure (adds_iff fun _ _ => adds_iff fun _ _ => make_ok))
    rw [← unionable_iff, ← unionable_iff]; cases unionable_ W a s <;> cases unionable_ W b s <;> decide
  repr W u s y := by
    show _ ↔ Gives (repr_ W u) s y; unfold repr_; refine w1 ?_
    cases W.items (W.union u s).args s with
    | nil => exact gives_pure
    | cons a l =>
      unfold TextsAt reprs_; dsimp only; rw [ite_eq_right (Nat.lt_irrefl 0)]
      refine ask_iff fun t s => ?_
      rw [show "" ++ t = t from String.empty_append]
      refine Iff.trans ?_ ((texts_iff (W := W) (K := fun r s => y = (.ok r, s)) (k := pure) (fun _ _ => gives_pure) l 1 t s Nat.one_pos).trans bind_last)
      have : (fun (ts : List String) s => y = (.ok (joined (t :: ts)), s)) = fun ts s => y = (.ok (t ++ tail ts), s) := by funext ts s; rw [joined_eq]
      rw [this]
  initParams W u s y := (params_iff fun _ => gives_pure).trans bind_last
  getitem W u i s y := by
    show _ ↔ Gives (getitem_ W u i) s y; unfold getitem_; exact params_iff fun _ => wb (ask_iff fun _ _ => from_iff)
  parameters W u s y := by
    show _ ↔ Gives (parameters_ W u) s y; unfold parameters_; exact params_iff fun _ => w1 gives_pure
  name _ _ _ _ := make_last
  origin _ _ _ _ := gives_pure
  nbOr W a b s y := adds_iff fun _ _ => adds_iff fun _ _ => make_ok
  getattro W u n s y := by
    show _ ↔ Gives (getattro_ W u n) s y; unfold getattro_; exact w1 (if_iff ask_last ask_last)
  args _ _ _ _ := w1 gives_pure
  callTyping W n a s y := (typing_iff fun _ _ => gives_pure).trans bind_last
  typeCheck W x m s y := (check_iff fun _ _ => gives_pure).trans bind_last
  fromTuple _ _ _ _ := from_iff
  classGetitem _ _ _ _ _ := from_iff
  mroEntries _ _ _ _ _ := ask_iff fun _ _ => gives_fail
  make _ _ _ _ := make_ok
  dealloc W u s y := by
    show _ ↔ Gives (dealloc_ W u) s y; unfold dealloc_
    refine (⟨fun g => g _ _ rfl rfl, fun g s1 r e f => by subst e; subst f; exact g⟩ : _ ↔ _).trans (sb (wb (bb (sb (bb (sb (bb (drop_iff fun _ => ?_))))))))
    exact drop_iff fun _ => s1
end PyLean.CoreLibs.Uni
