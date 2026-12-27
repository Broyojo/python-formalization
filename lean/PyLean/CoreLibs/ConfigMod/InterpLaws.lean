import PyLean.CoreLibs.ConfigMod.ReadLaws

/-! Laws of the interpolations: they end, and a value that is set can be got back. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U F I α β : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

/-- The outcome of a loop of the model that was not given enough passes. It is none of Python. -/
def ranOut : Except (Exc U) β := .error (.py .modelFuel)
structure Never (m : M ω U α) : Prop where
  out : ∀ s t, m s ≠ (ranOut, t)
theorem then_out {r : Out (Exc U) (St ω U) α} {t : St ω U} {k : α → St ω U → Prop} (h : Then r ((ranOut, t) : Out (Exc U) (St ω U) β) k) :
    (∃ u, r = (ranOut, u)) ∨ ∃ a u, r = (.ok a, u) ∧ k a u := by
  rcases r with ⟨e | a, u⟩
  · rw [then_error] at h; cases h; exact .inl ⟨_, rfl⟩
  · rw [then_ok] at h; exact .inr ⟨a, u, rfl, h⟩
theorem then_never {m : M ω U α} {s t : St ω U} {k : α → St ω U → Prop} (hm : Never m) (h : Then (m s) ((ranOut, t) : Out (Exc U) (St ω U) β) k) : ∃ a u, k a u := by
  rcases then_out h with ⟨u, h⟩ | ⟨a, u, _, h⟩
  · exact absurd h (hm.out _ _)
  · exact ⟨a, u, h⟩
/-- No call of something outside has that outcome. -/
structure Quiet : Prop where
  repr : ∀ u s, (W.repr u s).1 ≠ ranOut
  str : ∀ u s, (W.str u s).1 ≠ ranOut
  truth : ∀ u s, (W.truth u s).1 ≠ ranOut
  contains : ∀ u p s, (W.contains u p s).1 ≠ ranOut
  xform : ∀ o s, (W.xform o s).1 ≠ ranOut
variable {W}
theorem never_run {f : Op ω U α} (h : ∀ s, (f s).1 ≠ ranOut) : Never (run f) := by
  constructor; intro s t e; unfold run at e; exact h s (congrArg Prod.fst e)
theorem never_repr (q : Quiet W) (o : Obj U) : Never (reprM W o) := by
  cases o <;> first | exact never_run (q.repr _) | (constructor; intro s t e; cases e)
theorem never_missing (q : Quiet W) (a b c d : Obj U) : Never (missingOptionError W a b c d) := by
  constructor; intro s t e
  have := ((errorsAre W s (missingOptionError W a b c d s)).missingOption a b c d).2 rfl
  rw [e] at this
  obtain ⟨_, _, h⟩ := then_never (never_repr q a) this
  obtain ⟨_, _, h⟩ := then_never (never_repr q b) h
  obtain ⟨_, _, h⟩ := then_never (never_repr q d) h
  obtain ⟨_, _, h⟩ := then_never (never_repr q c) h
  cases h
theorem never_depth (q : Quiet W) (a b c : Obj U) : Never (depthError W a b c) := by
  constructor; intro s t e
  have := ((errorsAre W s (depthError W a b c s)).depth a b c).2 rfl
  rw [e] at this
  obtain ⟨_, _, h⟩ := then_never (never_repr q a) this
  obtain ⟨_, _, h⟩ := then_never (never_repr q b) h
  obtain ⟨_, _, h⟩ := then_never (never_repr q c) h
  cases h
theorem never_noSection (q : Quiet W) (a : Obj U) : Never (noSectionError W a) := by
  constructor; intro s t e
  have := ((errorsAre W s (noSectionError W a s)).noSection a).2 rfl
  rw [e] at this
  obtain ⟨_, _, h⟩ := then_never (never_repr q a) this
  cases h
theorem never_noOption (q : Quiet W) (a b : Obj U) : Never (noOptionError W a b) := by
  constructor; intro s t e
  have := ((errorsAre W s (noOptionError W a b s)).noOption a b).2 rfl
  rw [e] at this
  obtain ⟨_, _, h⟩ := then_never (never_repr q a) this
  obtain ⟨_, _, h⟩ := then_never (never_repr q b) h
  cases h
theorem never_contains (q : Quiet W) (c : Nat) (o : Obj U) : Never (contains W c o) := by
  cases o <;> first | exact never_run (q.contains _ _) | (constructor; intro s t e; cases e)
theorem never_truth (q : Quiet W) (o : Obj U) : Never (truth W o) := by
  cases o <;> first | exact never_run (q.truth _) | (constructor; intro s t e; cases e)

theorem piece_len (c o : Nat) (s : PStr) : match pieceOf c o s with
    | .twice _ t => t.length < s.length
    | .open_ _ r => r.length ≤ s.length
    | _ => True := by
  unfold pieceOf
  split
  · next e => split at e <;> first | (cases e; done) | skip
              rcases hc : cutAt c s with ⟨a, _ | ⟨d, r⟩⟩
              · rw [hc] at e; cases e
              · rw [hc] at e
                have := congrArg List.length ((cut_law ..).1 hc).1
                simp only [List.length_append, List.length_cons, List.drop_succ_cons, List.drop_zero] at this e
                rcases r with _ | ⟨x, r⟩
                · cases e
                · dsimp only at e
                  split at e
                  · cases e; simp at this; omega
                  · split at e <;> cases e
  · next e => split at e <;> first | (cases e; done) | skip
              rcases hc : cutAt c s with ⟨a, _ | ⟨d, r⟩⟩
              · rw [hc] at e; cases e
              · rw [hc] at e
                have := congrArg List.length ((cut_law ..).1 hc).1
                simp only [List.length_append, List.length_cons, List.drop_succ_cons, List.drop_zero] at this e
                rcases r with _ | ⟨x, r⟩
                · cases e
                · dsimp only at e
                  split at e
                  · cases e
                  · split at e <;> cases e
                    simp at this ⊢; omega
  · trivial
theorem basic_key_len {r t : PStr} {g : List (String × PStr)} (h : basicKey.matchEnd r = some (g, t)) : t.length < r.length := by
  obtain ⟨name, _, _, _, rfl⟩ := (key_law (cs "%(") [115] 41 r t g).1 h
  simp [cs]; omega
theorem ext_key_len {r t : PStr} {g : List (String × PStr)} (h : extendedKey.matchEnd r = some (g, t)) : t.length < r.length := by
  obtain ⟨name, _, _, _, rfl⟩ := (key_law (cs "${") [] 125 r t g).1 h
  simp [cs]; omega
theorem basicLoop_never (q : Quiet W) (rec : Obj U → List (Obj U) → M ω U (List (Obj U))) (hr : ∀ v a, Never (rec v a)) (opt sec rawval : Obj U) (map : List (Dict U)) :
    ∀ (n : Nat) (rest : PStr) (acc : List (Obj U)) (s t : St ω U) (k : List (Obj U) → St ω U → Prop), rest.length < n →
    BasicLoopIs W rec opt sec rawval map n rest acc s ((ranOut, t) : Out (Exc U) (St ω U) β) k → ∃ a u, k a u
  | 0, _, _, _, _, _, h, _ => by omega
  | n + 1, rest, acc, s, t, k, h, H => by
    have ih := basicLoop_never q rec hr opt sec rawval map n
    have pl := piece_len 37 40 rest
    unfold BasicLoopIs at H
    cases hp : pieceOf 37 40 rest with
    | done => rw [hp] at H; exact ⟨_, _, H⟩
    | last a => rw [hp] at H; exact ⟨_, _, H⟩
    | twice a t' => rw [hp] at H pl; dsimp only at pl; exact ih _ _ _ _ _ (by omega) H
    | wrong a r => rw [hp] at H; cases H
    | open_ a r =>
      rw [hp] at H pl; dsimp only at H pl
      cases hk : basicKey.matchEnd r with
      | none => rw [hk] at H; cases H
      | some p =>
        obtain ⟨g, t'⟩ := p
        have kl := basic_key_len hk
        rw [hk] at H; dsimp only at H
        obtain ⟨var, u, H⟩ := then_never (never_run (q.xform _)) H
        cases hg : getKey map var with
        | none => rw [hg] at H; obtain ⟨_, _, H⟩ := then_never (never_missing q ..) H; cases H
        | some v =>
          rw [hg] at H
          obtain ⟨b, u, H⟩ := then_never (never_contains q ..) H
          split at H
          · obtain ⟨a, u, H⟩ := then_never (hr ..) H; exact ih _ _ _ _ _ (by omega) H
          · exact ih _ _ _ _ _ (by omega) H
theorem notStr_never (q : Quiet W) {acc : List (Obj U)} {v : Obj U} {s t : St ω U} {k : List (Obj U) → St ω U → Prop} (H : NotStrIs W acc v s ((ranOut, t) : Out (Exc U) (St ω U) β) k) : ∃ a u, k a u := by
  obtain ⟨b, u, H⟩ := then_never (never_truth q v) H
  split at H
  · cases H
  · exact ⟨_, _, H⟩
theorem basic_never (q : Quiet W) (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (hg : ∀ a b c, Never (getRaw a b c)) (opt sec : Obj U) (map : List (Dict U)) :
    ∀ (j : Nat) (rest : Obj U) (acc : List (Obj U)), Never (basicSome W getRaw opt sec map j rest acc)
  | j, rest, acc => by
    constructor; intro s t e
    have H := (basic_iff W getRaw opt sec map j rest acc s ((ranOut, t) : Out (Exc U) (St ω U) (List (Obj U))) fun _ _ => False).2 (by rw [e]; exact (then_error ..).2 rfl)
    unfold BasicIs at H
    obtain ⟨rawval, u, H⟩ := then_never (hg ..) H
    cases j with
    | zero => obtain ⟨_, _, H⟩ := then_never (never_depth q ..) H; cases H
    | succ j =>
      dsimp only at H
      have hr := fun v a => basic_never q getRaw hg opt sec map j v a
      cases rest with
      | str x => obtain ⟨_, _, H⟩ := basicLoop_never q _ hr opt sec rawval map _ x acc u t _ (Nat.lt_succ_self _) H; exact H
      | _ => obtain ⟨_, _, H⟩ := notStr_never q H; exact H
theorem path_never (q : Quiet W) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (hg : ∀ a b, Never (getRaw2 a b)) (opt sec rawval : Obj U) (map : List (Dict U)) (path : List PStr) (rest : PStr)
    (s t : St ω U) (k : Obj U × Obj U × Obj U → St ω U → Prop) (H : PathIs W getRaw2 opt sec rawval map path rest s ((ranOut, t) : Out (Exc U) (St ω U) β) k) : ∃ a u, k a u := by
  have err : ∀ (e : Exc U) (s : St ω U), e ≠ .py .modelFuel → ¬ (if isA W "KeyError" e ∨ isA W "NoSectionError" e ∨ isA W "NoOptionError" e then
      Then (missingOptionError W opt sec rawval (.str (List.intercalate [58] path)) s) ((ranOut, t) : Out (Exc U) (St ω U) β) fun e s => ((ranOut, t) : Out (Exc U) (St ω U) β) = (.error (.cfg e), s)
    else ((ranOut, t) : Out (Exc U) (St ω U) β) = (.error e, s)) := by
    intro e s he h
    split at h
    · obtain ⟨_, _, h⟩ := then_never (never_missing q ..) h; cases h
    · cases h; exact he rfl
  have tr : ∀ {γ : Type} {m : M ω U γ} {s : St ω U} {k1 : γ → St ω U → Prop} (_ : Never m) (_ : Tries (m s) k1 fun e s => (if isA W "KeyError" e ∨ isA W "NoSectionError" e ∨ isA W "NoOptionError" e then
      Then (missingOptionError W opt sec rawval (.str (List.intercalate [58] path)) s) ((ranOut, t) : Out (Exc U) (St ω U) β) fun e s => ((ranOut, t) : Out (Exc U) (St ω U) β) = (.error (.cfg e), s)
    else ((ranOut, t) : Out (Exc U) (St ω U) β) = (.error e, s))), ∃ a u, k1 a u := by
    intro γ m s k1 hm h
    rcases hms : m s with ⟨e | a, u⟩
    · rw [hms, tries_error] at h
      exact absurd h (err e u fun he => hm.out s u (by rw [hms, he]; rfl))
    · rw [hms, tries_ok] at h; exact ⟨a, u, h⟩
  unfold PathIs at H
  dsimp only at H
  rcases path with _ | ⟨p, _ | ⟨p2, _ | ⟨x, l⟩⟩⟩
  · exact absurd H (err _ _ (by simp [synExc]))
  · obtain ⟨o, u, H⟩ := tr (never_run (q.xform _)) H
    cases hk : getKey map o with
    | none => rw [hk] at H; exact absurd H (err _ _ (by simp))
    | some v => rw [hk] at H; exact ⟨_, _, H⟩
  · obtain ⟨o, u, H⟩ := tr (never_run (q.xform _)) H
    obtain ⟨v, u, H⟩ := tr (hg ..) H
    exact ⟨_, _, H⟩
  · exact absurd H (err _ _ (by simp [synExc]))
theorem extLoop_never (q : Quiet W) (rec : Obj U → Obj U → List (Dict U) → Obj U → List (Obj U) → M ω U (List (Obj U))) (hr : ∀ a b c d e, Never (rec a b c d e))
    (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (hg : ∀ a b, Never (getRaw2 a b)) (itemsRaw : Obj U → M ω U (Dict U)) (hi : ∀ a, Never (itemsRaw a)) (opt sec rawval : Obj U) (map : List (Dict U)) :
    ∀ (n : Nat) (rest : PStr) (acc : List (Obj U)) (s t : St ω U) (k : List (Obj U) → St ω U → Prop), rest.length < n →
    ExtLoopIs W rec getRaw2 itemsRaw opt sec rawval map n rest acc s ((ranOut, t) : Out (Exc U) (St ω U) β) k → ∃ a u, k a u
  | 0, _, _, _, _, _, h, _ => by omega
  | n + 1, rest, acc, s, t, k, h, H => by
    have ih := extLoop_never q rec hr getRaw2 hg itemsRaw hi opt sec rawval map n
    have pl := piece_len 36 123 rest
    unfold ExtLoopIs at H
    cases hp : pieceOf 36 123 rest with
    | done => rw [hp] at H; exact ⟨_, _, H⟩
    | last a => rw [hp] at H; exact ⟨_, _, H⟩
    | twice a t' => rw [hp] at H pl; dsimp only at pl; exact ih _ _ _ _ _ (by omega) H
    | wrong a r => rw [hp] at H; cases H
    | open_ a r =>
      rw [hp] at H pl; dsimp only at H pl
      cases hk : extendedKey.matchEnd r with
      | none => rw [hk] at H; cases H
      | some p =>
        obtain ⟨g, t'⟩ := p
        have kl := ext_key_len hk
        rw [hk] at H; dsimp only at H
        obtain ⟨p, u, H⟩ := path_never q getRaw2 hg _ _ _ _ _ _ _ _ _ H
        split at H
        · exact ih _ _ _ _ _ (by omega) H
        · obtain ⟨b, u, H⟩ := then_never (never_contains q ..) H
          split at H
          · obtain ⟨d, u, H⟩ := then_never (hi ..) H
            obtain ⟨a, u, H⟩ := then_never (hr ..) H; exact ih _ _ _ _ _ (by omega) H
          · exact ih _ _ _ _ _ (by omega) H
theorem ext_never (q : Quiet W) (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (hg : ∀ a b c, Never (getRaw a b c)) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (hg2 : ∀ a b, Never (getRaw2 a b))
    (itemsRaw : Obj U → M ω U (Dict U)) (hi : ∀ a, Never (itemsRaw a)) :
    ∀ (j : Nat) (opt sec : Obj U) (map : List (Dict U)) (rest : Obj U) (acc : List (Obj U)), Never (extendedSome W getRaw getRaw2 itemsRaw j opt sec map rest acc)
  | j, opt, sec, map, rest, acc => by
    constructor; intro s t e
    have H := (ext_iff W getRaw getRaw2 itemsRaw j opt sec map rest acc s ((ranOut, t) : Out (Exc U) (St ω U) (List (Obj U))) fun _ _ => False).2 (by rw [e]; exact (then_error ..).2 rfl)
    unfold ExtIs at H
    obtain ⟨rawval, u, H⟩ := then_never (hg ..) H
    cases j with
    | zero => obtain ⟨_, _, H⟩ := then_never (never_depth q ..) H; cases H
    | succ j =>
      dsimp only at H
      have hr := fun a b c d e => ext_never q getRaw hg getRaw2 hg2 itemsRaw hi j a b c d e
      cases rest with
      | str x => obtain ⟨_, _, H⟩ := extLoop_never q _ hr getRaw2 hg2 itemsRaw hi opt sec rawval map _ x acc u t _ (Nat.lt_succ_self _) H; exact H
      | _ => obtain ⟨_, _, H⟩ := notStr_never q H; exact H

/-! ### `get` of a parser -/

theorem never_unify (q : Quiet W) (n : Nat) (sec : Obj U) : Never (unifyValues W C n sec .none) := by
  constructor; intro s t e
  have H := (unify_iff W C n sec .none s ((ranOut, t) : Out (Exc U) (St ω U) (List (Dict U))) fun _ _ => False).2 (by rw [e]; exact (then_error ..).2 rfl)
  unfold UnifyIs at H
  split at H
  · obtain ⟨_, _, H⟩ := then_never (never_noSection q ..) H; cases H
  · have : truth W .none s = (.ok false, s) := rfl
    rw [this, then_ok] at H; exact H
theorem never_get (q : Quiet W) (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat) (sec opt : Obj U) (raw : Bool) (hb : raw = false → ∀ a b c d, Never (before a b c d))
    (fallback : Option (Obj U)) : Never (getWith W C before n sec opt raw .none fallback) := by
  constructor; intro s t e
  have H := (get_iff W C before n sec opt raw .none fallback s (ranOut, t)).2 e.symm
  obtain ⟨r, h1, h2⟩ := H
  rw [unify_iff, then_last] at h1
  rcases r with ⟨x | d, u⟩
  · have hx : x ≠ .py .modelFuel := by rintro rfl; exact (never_unify C q n sec).out s u h1.symm
    dsimp only at h2
    split at h2
    · split at h2
      · cases h2
      · cases h2; exact hx rfl
    · cases h2; exact hx rfl
  · dsimp only at h2
    obtain ⟨o, u, H⟩ := then_never (never_run (q.xform _)) h2
    split at H
    · split at H
      · cases H
      · obtain ⟨_, _, H⟩ := then_never (never_noOption q ..) H; cases H
    · split at H
      · cases H
      · next hr => exact (hb (by simpa using (not_or.1 hr).1) _ _ _ _).out _ _ H.symm
theorem never_items (q : Quiet W) (n : Nat) (sec : Obj U) : Never (itemsRaw W C n sec) := by
  constructor; intro s t e
  have H := (then_last (itemsRaw W C n sec s) (ranOut, t)).2 e.symm
  unfold itemsRaw at H
  rw [then_bind, ← items_iff] at H
  unfold ItemsAre at H
  split at H
  · obtain ⟨_, _, H⟩ := then_never (never_noSection q ..) H; cases H
  · have : truth W .none s = (.ok false, s) := rfl
    rw [this, then_ok] at H
    simp only [Bool.false_eq_true, ite_false] at H
    rw [itemValues_iff] at H
    have vals : ∀ (d : Dict U) (os : List PStr), Never (itemValues (fun _ _ _ _ => (fuel : M ω U (Obj U))) sec true d os) := by
      intro d os
      induction os with
      | nil => constructor; intro s t e; cases e
      | cons o os ih =>
        constructor; intro s t e
        have H := (itemValues_iff (fun _ _ _ _ => (fuel : M ω U (Obj U))) sec true d (o :: os) s (ranOut, t) fun a s => ((ranOut, t) : Out (Exc U) (St ω U) (Dict U)) = (.ok a, s)).2 ((then_last ..).2 e.symm)
        unfold ItemValuesAre at H
        split at H
        · cases H
        · simp only [ite_true] at H; rw [itemValues_iff] at H
          obtain ⟨_, _, H⟩ := then_never ih H; cases H
    obtain ⟨_, _, H⟩ := then_never (vals _ _) H
    rw [then_pure] at H; cases H
theorem never_joins {l : List (Obj U)} {s t : St ω U} {k : PStr → St ω U → Prop} (h : ∀ a u, ¬ k a u) : ¬ JoinsTo W l s ((ranOut, t) : Out (Exc U) (St ω U) β) k := by
  intro H
  rw [joins_iff] at H
  have : ∀ (l : List (Obj U)) (i : Nat), Never (joinAll W i l) := by
    intro l
    induction l with
    | nil => intro i; constructor; intro s t e; cases e
    | cons o l ih =>
      intro i; constructor; intro s t e
      cases o with
      | str x =>
        have H := (then_last _ _).2 e.symm
        unfold joinAll at H; rw [then_bind] at H
        obtain ⟨_, _, H⟩ := then_never (ih _) H; rw [then_pure] at H; cases H
      | _ => cases e
  obtain ⟨a, u, H⟩ := then_never (this _ _) H
  exact h a u H
theorem never_interpolate (q : Quiet W) (hu : ∀ a b c d s, (W.beforeGet a b c d s).1 ≠ ranOut) (n : Nat) (sec opt v : Obj U) (map : List (Dict U)) : Never (interpolate W C n sec opt v map) := by
  have g1 : ∀ a b c, Never (getRaw W C n a b (some c)) := fun a b c => never_get C q _ n a b true (by simp) _
  have g2 : ∀ a b, Never (getRaw W C n a b none) := fun a b => never_get C q _ n a b true (by simp) _
  constructor; intro s t e
  unfold interpolate beforeGet at e
  have H := (then_last _ _).2 e.symm
  rw [then_bind, then_peek] at H
  cases hi : s.interp with
  | plain => rw [hi] at H; dsimp only at H; rw [then_pure] at H; cases H
  | user => rw [hi] at H; obtain ⟨_, _, H⟩ := then_never (never_run (hu _ _ _ _)) H; cases H
  | basic =>
    rw [hi] at H; dsimp only at H; rw [then_last, ← basicGet_iff] at H
    unfold BasicGetIs at H; rw [basic_iff] at H
    obtain ⟨_, _, H⟩ := then_never (basic_never q _ g1 ..) H
    exact never_joins (fun _ _ h => by cases h) H
  | extended =>
    rw [hi] at H; dsimp only at H; rw [then_last, ← extGet_iff] at H
    unfold ExtGetIs at H; rw [ext_iff] at H
    obtain ⟨_, _, H⟩ := then_never (ext_never q _ g1 _ g2 _ (never_items C q n) ..) H
    exact never_joins (fun _ _ h => by cases h) H
end
/-- `get` of a parser ends: the loop over a value of `L` characters makes at most `L + 1` passes, and ten levels are the most. The bounds of the model are never
reached, whatever the values are and whatever refers to what. -/
def EndsLaw : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U), Quiet W → (∀ a b c d s, (W.beforeGet a b c d s).1 ≠ ranOut) →
  ∀ n sec opt raw fallback, Never (get W C n sec opt raw .none fallback)
theorem endsLaw_proven : EndsLaw := fun _ _ _ _ _ _ C q hu n sec opt raw fallback => never_get C q _ n sec opt raw (fun _ a b c d => never_interpolate C q hu n a b c d) fallback

/-! ### A value that is set can be got back -/

section
variable {ω U F I α β : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

/-- Every `c` twice. -/
def esc (c : Nat) (s : PStr) : PStr := s.flatMap fun x => if x = c then [c, c] else [x]
theorem esc_cons (c x : Nat) (s : PStr) : esc c (x :: s) = (if x = c then [c, c] else [x]) ++ esc c s := by simp [esc]
theorem esc_free (c : Nat) : ∀ s : PStr, c ∉ s → esc c s = s
  | [], _ => rfl
  | x :: s, h => by
    have : x ≠ c := fun e => h (by simp [e])
    rw [esc_cons, if_neg this, esc_free c s fun m => h (by simp [m])]; rfl
theorem esc_app (c : Nat) (s t : PStr) : esc c (s ++ t) = esc c s ++ esc c t := by simp [esc]
theorem split_at (c : Nat) : ∀ s : PStr, c ∉ s ∨ ∃ a t, s = a ++ c :: t ∧ c ∉ a
  | [] => .inl (by simp)
  | x :: s => by
    by_cases h : x = c
    · subst h; exact .inr ⟨[], s, rfl, by simp⟩
    · rcases split_at c s with g | ⟨a, t, rfl, g⟩
      · exact .inl (by simp only [List.mem_cons, not_or]; exact ⟨fun e => h e.symm, g⟩)
      · exact .inr ⟨x :: a, t, rfl, by simp only [List.mem_cons, not_or]; exact ⟨fun e => h e.symm, g⟩⟩
theorem piece_free (c o : Nat) (s : PStr) (h : c ∉ s) : pieceOf c o s = if s = [] then .done else .last s := by
  unfold pieceOf
  rw [(cut_law c s s []).2 ⟨by simp, h, by simp⟩]
theorem piece_twice (c o : Nat) (a t : PStr) (h : c ∉ a) : pieceOf c o (a ++ c :: c :: t) = .twice a t := by
  unfold pieceOf
  rw [(cut_law c _ a (c :: c :: t)).2 ⟨rfl, h, by simp⟩]
  simp
theorem basicLoop_esc (rec : Obj U → List (Obj U) → M ω U (List (Obj U))) (opt sec rawval : Obj U) (map : List (Dict U)) : ∀ (n : Nat) (v : PStr) (acc : List (Obj U)) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop), (esc 37 v).length < n → (∀ ts : List PStr, ts.flatten = v → k (acc ++ ts.map .str) s) →
    BasicLoopIs W rec opt sec rawval map n (esc 37 v) acc s R k
  | 0, _, _, _, _, _, h, _ => by omega
  | n + 1, v, acc, s, R, k, h, H => by
    unfold BasicLoopIs
    rcases split_at 37 v with g | ⟨a, t, rfl, g⟩
    · rw [esc_free 37 v g, piece_free _ _ _ g]
      by_cases e : v = []
      · subst e; simpa using H [] rfl
      · rw [if_neg e]; exact H [v] (by simp)
    · have e : esc 37 (a ++ 37 :: t) = a ++ 37 :: 37 :: esc 37 t := by rw [esc_app, esc_free _ _ g, esc_cons]; simp
      rw [e] at h ⊢
      rw [piece_twice _ _ _ _ g]
      refine basicLoop_esc rec opt sec rawval map n t _ s R k (by simp at h; omega) fun ts hts => ?_
      unfold addText
      split
      · next e => subst e; simpa using H ([37] :: ts) (by simp [hts])
      · simpa using H (a :: [37] :: ts) (by simp [hts])
theorem extLoop_esc (rec : Obj U → Obj U → List (Dict U) → Obj U → List (Obj U) → M ω U (List (Obj U))) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U))
    (opt sec rawval : Obj U) (map : List (Dict U)) : ∀ (n : Nat) (v : PStr) (acc : List (Obj U)) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop), (esc 36 v).length < n → (∀ ts : List PStr, ts.flatten = v → k (acc ++ ts.map .str) s) →
    ExtLoopIs W rec getRaw2 itemsRaw opt sec rawval map n (esc 36 v) acc s R k
  | 0, _, _, _, _, _, h, _ => by omega
  | n + 1, v, acc, s, R, k, h, H => by
    unfold ExtLoopIs
    rcases split_at 36 v with g | ⟨a, t, rfl, g⟩
    · rw [esc_free 36 v g, piece_free _ _ _ g]
      by_cases e : v = []
      · subst e; simpa using H [] rfl
      · rw [if_neg e]; exact H [v] (by simp)
    · have e : esc 36 (a ++ 36 :: t) = a ++ 36 :: 36 :: esc 36 t := by rw [esc_app, esc_free _ _ g, esc_cons]; simp
      rw [e] at h ⊢
      rw [piece_twice _ _ _ _ g]
      refine extLoop_esc rec getRaw2 itemsRaw opt sec rawval map n t _ s R k (by simp at h; omega) fun ts hts => ?_
      unfold addText
      split
      · next e => subst e; simpa using H ([36] :: ts) (by simp [hts])
      · simpa using H (a :: [36] :: ts) (by simp [hts])
theorem drop_cons (c x : Nat) (h : x ≠ c) (s : PStr) : dropPairs c (x :: s) = x :: dropPairs c s := by
  cases s with
  | nil => simp [dropPairs]
  | cons y s => rw [dropPairs, if_neg (fun e => h e.1)]
theorem drop_esc (c : Nat) : ∀ s : PStr, c ∉ dropPairs c (esc c s)
  | [] => by simp [esc, dropPairs]
  | x :: s => by
    rw [esc_cons]
    by_cases h : x = c
    · subst h; simp only [ite_true, List.cons_append, List.nil_append]; rw [dropPairs, if_pos ⟨rfl, rfl⟩]; exact drop_esc x s
    · simp only [h, ite_false, List.cons_append, List.nil_append]; rw [drop_cons c x h]
      simp only [List.mem_cons, not_or]; exact ⟨fun e => h e.symm, drop_esc c s⟩
theorem search_free (c : Nat) (z : PStr) (r : Rx) (b : Bool) : ∀ (s : PStr) (i : Nat), c ∉ s → (Rx.seq (lit (c :: z)) r).search b ⟨i, s, []⟩ = none := by
  intro s
  induction s generalizing b with
  | nil =>
    intro i _; rw [Rx.search, seq_m, lit_m, if_neg (by simp)]
  | cons x s ih =>
    intro i h
    have : x ≠ c := fun e => h (by simp [e])
    rw [Rx.search, seq_m, lit_m, if_neg (by simp; intro e; exact absurd e.symm this)]
    dsimp only
    rw [ih false (i + 1) fun m => h (by simp [m])]; rfl
theorem sub_free (c : Nat) (z : PStr) (r : Rx) (s : PStr) (h : c ∉ s) : (Rx.seq (lit (c :: z)) r).sub s = s := by
  unfold Rx.sub Rx.subGo; rw [search_free c z r false s 0 h]
theorem check_esc (c : Nat) (z : PStr) (r : Rx) (v : PStr) : (checkSyntax c (Rx.seq (lit (c :: z)) r) (esc c v) : M ω U (Obj U)) = pure (.str (esc c v)) := by
  unfold checkSyntax
  dsimp only
  rw [sub_free c z r _ (drop_esc c v), if_neg (drop_esc c v)]
/-- What must be set for the value `v`. -/
def written (i : Interp) (v : PStr) : PStr := match i with
  | .basic => esc 37 v
  | .extended => esc 36 v
  | _ => v
/-- `optionxform` is a function of the name, as the one of the class is, and has no other effect. -/
def Pure (W : World ω U F I) (f : PStr → PStr) : Prop := ∀ t s, W.xform (.str t) s = (.ok (f t), s.ext)
variable {W}
theorem run_pure {f : PStr → PStr} (h : Pure W f) (t : PStr) (s : St ω U) : run (W.xform (.str t)) s = (.ok (f t), s) := by
  unfold run; rw [h t s]
theorem raw_ok {f : PStr → PStr} (h : Pure W f) (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat) (sec : Obj U) (o : PStr) (fb : Obj U) (s : St ω U)
    (hs : (s.sections.lookup sec).isSome = true ∨ sec = C.dflt) :
    ∃ x, getWith W C before n sec (.str o) true .none (some fb) s = (.ok x, s) := by
  have H : ∃ x, GetIs W C before n sec (.str o) true .none (some fb) s (.ok x, s) := by
    have hu : UnifyIs W C n sec .none s (.ok [[], (s.sections.lookup sec).getD [], s.defaults], s) fun d t => ((.ok [[], (s.sections.lookup sec).getD [], s.defaults], s) : Out (Exc U) (St ω U) (List (Dict U))) = (.ok d, t) := by
      unfold UnifyIs
      rw [if_neg]
      · have : truth W .none s = (.ok false, s) := rfl
        rw [this, then_ok]; simp
      · rintro ⟨a, b⟩; rcases hs with h | h
        · rw [a] at h; cases h
        · exact b h
    cases hk : getKey [[], (s.sections.lookup sec).getD [], s.defaults] (f o) with
    | none => refine ⟨fb, _, hu, ?_⟩; dsimp only; rw [run_pure h, then_ok, hk]
    | some v => refine ⟨v, _, hu, ?_⟩; dsimp only; rw [run_pure h, then_ok, hk]; simp
  obtain ⟨x, H⟩ := H
  exact ⟨x, ((get_iff ..).1 H).symm⟩
theorem interp_esc {f : PStr → PStr} (h : Pure W f) (n : Nat) (sec : Obj U) (o v : PStr) (map : List (Dict U)) (s : St ω U) (hi : s.interp ≠ .user)
    (hs : (s.sections.lookup sec).isSome = true ∨ sec = C.dflt) : interpolate W C n sec (.str o) (.str (written s.interp v)) map s = (.ok (.str v), s) := by
  symm
  unfold interpolate beforeGet
  refine (then_last ..).1 ?_
  rw [then_bind, then_peek]
  obtain ⟨x, hx⟩ := raw_ok C h (fun _ _ _ _ => fuel) n sec o (.str (written s.interp v)) s hs
  have join : ∀ ts : List PStr, ts.flatten = v → JoinsTo W ([] ++ ts.map .str) s ((.ok (.str v), s) : Out (Exc U) (St ω U) (Obj U)) fun t u => ((.ok (.str v), s) : Out (Exc U) (St ω U) (Obj U)) = (.ok (.str t), u) := by
    intro ts hts
    refine ⟨fun ts' e => ?_, fun ts' o r e ho => ?_⟩
    · have : ts = ts' := (List.map_inj_right (fun a b h => Obj.str.inj h)).1 (by simpa using e)
      rw [← this, hts]
    · exfalso
      have : o ∈ ts.map Obj.str := by
        rw [List.nil_append] at e; rw [e]; simp
      obtain ⟨t, _, ht⟩ := List.mem_map.1 this
      exact ho t ht.symm
  cases hk : s.interp with
  | user => exact absurd hk hi
  | plain => dsimp only; rw [then_pure]; rfl
  | basic =>
    rw [hk] at hx
    dsimp only; rw [then_last, ← basicGet_iff]
    unfold BasicGetIs BasicIs
    unfold getRaw
    show Then (getWith W C (fun _ _ _ _ => fuel) n sec (.str o) true .none (some (.str (written Interp.basic v))) s) _ _
    rw [hx, then_ok]
    exact basicLoop_esc W _ _ _ _ _ _ v [] s _ _ (Nat.lt_succ_self _) join
  | extended =>
    rw [hk] at hx
    dsimp only; rw [then_last, ← extGet_iff]
    unfold ExtGetIs ExtIs
    unfold getRaw
    show Then (getWith W C (fun _ _ _ _ => fuel) n sec (.str o) true .none (some (.str (written Interp.extended v))) s) _ _
    rw [hx, then_ok]
    exact extLoop_esc W _ _ _ _ _ _ _ _ v [] s _ _ (Nat.lt_succ_self _) join
theorem set_interp (l : Loc U) (o : PStr) (v : Obj U) (s : St ω U) : (setSt l o v s).interp = s.interp := by cases l <;> rfl
theorem truth_str (t : PStr) (s : St ω U) : truth W (.str t) s = (.ok (decide (t ≠ [])), s) := rfl
end
/-- For every text `v`: with each `%` doubled for BasicInterpolation, each `$` for ExtendedInterpolation, and as it is without an interpolation, `ConfigParser.set`
accepts it, `get` gives `v`, and `get` with `raw` gives what was set. -/
def SetGetLaw : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U) (f : PStr → PStr), Pure W f → ∀ (n : Nat) (sec o v : PStr) (s : St ω U), sec ≠ [] →
  s.interp ≠ .user → C.dflt ∉ s.sections.map (·.1) → (.str sec = C.dflt ∨ .str sec ∈ s.sections.map (·.1)) →
  ∃ s1, cpSet W C (.str sec) (.str o) (.str (written s.interp v)) s = (.ok (), s1) ∧ get W C n (.str sec) (.str o) false .none none s1 = (.ok (.str v), s1) ∧
    get W C n (.str sec) (.str o) true .none none s1 = (.ok (.str (written s.interp v)), s1)
theorem setGetLaw_proven : SetGetLaw := by
  intro ω U F I _ W C f h n sec o v s hne hi hd hs
  let l : Loc U := if .str sec = C.dflt then .dflt else .sect (.str sec)
  let w := written s.interp v
  refine ⟨setSt l (f o) (.str w) s, ?_, ?_⟩
  · symm; rw [← cpSet_iff]
    have hset : SetIs W C (.str sec) (.str o) (.str w) s (.ok (), setSt l (f o) (.str w) s) fun u => ((.ok (), setSt l (f o) (.str w) s) : Out (Exc U) (St ω U) Unit) = (.ok (), u) := by
      have k1 : WhichIs W C (.str sec) s ((.ok (), setSt l (f o) (.str w) s) : Out (Exc U) (St ω U) Unit) fun l' u => Then (run (W.xform (.str o)) u) ((.ok (), setSt l (f o) (.str w) s) : Out (Exc U) (St ω U) Unit)
          fun o' u => ((.ok (), setSt l (f o) (.str w) s) : Out (Exc U) (St ω U) Unit) = (.ok (), setSt l' o' (.str w) u) := by
        unfold WhichIs
        rw [truth_str, then_ok]
        by_cases e : Obj.str sec = C.dflt
        · rw [if_pos (.inr e)]; dsimp only; rw [run_pure h, then_ok]; simp only [l, if_pos e]
        · have : (s.sections.lookup (.str sec)).isSome = true := (isSome_mem ..).2 (hs.resolve_left e)
          rw [if_neg (by simp [e, hne]), if_pos this]; dsimp only; rw [run_pure h, then_ok]; simp only [l, if_neg e]
      unfold SetIs
      rw [truth_str, then_ok]
      by_cases hw : w = []
      · rw [hw] at k1 ⊢; simp only [ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false]; exact k1
      · simp only [ne_eq, hw, not_false_eq_true, decide_true, ite_true]
        have : beforeSet W (.str sec) (.str o) (.str w) s = (.ok (.str w), s) := by
          symm; refine (then_last ..).1 ?_
          unfold beforeSet; rw [then_bind, then_peek]
          cases hk : s.interp with
          | user => exact absurd hk hi
          | plain => dsimp only; rw [then_pure]
          | basic =>
            have : w = esc 37 v := by simp only [w, hk, written]
            dsimp only; rw [this]; unfold basicSet basicKey; rw [show cs "%(" = 37 :: [40] from rfl]; dsimp only; rw [check_esc, then_pure]
          | extended =>
            have : w = esc 36 v := by simp only [w, hk, written]
            dsimp only; rw [this]; unfold extendedSet extendedKey; rw [show cs "${" = 36 :: [123] from rfl]; dsimp only; rw [check_esc, then_pure]
        rw [this, then_ok]; exact k1
    unfold TypesIs
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    dsimp only
    split
    · rw [truth_str, then_ok]; split
      · rw [if_pos ⟨_, rfl⟩]; exact hset
      · exact hset
    · rw [if_pos ⟨_, rfl⟩]; exact hset
  · let s1 := setSt l (f o) (.str w) s
    have hint : s1.interp = s.interp := set_interp ..
    have hsec : (s1.sections.lookup (.str sec)).isSome = true ∨ Obj.str sec = C.dflt := by
      by_cases e : Obj.str sec = C.dflt
      · exact .inr e
      · left; simp only [s1, l, if_neg e, setSt]; rw [lookup_put, if_pos rfl]; rfl
    have hkey : getKey [[], (s1.sections.lookup (.str sec)).getD [], s1.defaults] (f o) = some (.str w) := by
      by_cases e : Obj.str sec = C.dflt
      · have : s.sections.lookup (.str sec) = none := by
          cases q : s.sections.lookup (.str sec) with
          | none => rfl
          | some d => exact absurd ((isSome_mem ..).1 (by rw [q]; rfl)) (e ▸ hd)
        simp only [s1, l, if_pos e, setSt, this, Option.getD_none, getKey, List.lookup_nil]
        rw [lookup_put, if_pos rfl]
      · simp only [s1, l, if_neg e, setSt]
        rw [lookup_put, if_pos rfl]
        simp only [Option.getD_some, getKey, List.lookup_nil]
        rw [lookup_put, if_pos rfl]
    have hu : UnifyIs W C n (.str sec) .none s1 (.ok [[], (s1.sections.lookup (.str sec)).getD [], s1.defaults], s1) fun d t =>
        ((.ok [[], (s1.sections.lookup (.str sec)).getD [], s1.defaults], s1) : Out (Exc U) (St ω U) (List (Dict U))) = (.ok d, t) := by
      unfold UnifyIs
      rw [if_neg]
      · have : truth W .none s1 = (.ok false, s1) := rfl
        rw [this, then_ok]; simp
      · rintro ⟨a, b⟩; rcases hsec with h | h
        · rw [a] at h; cases h
        · exact b h
    constructor
    · symm; unfold get; rw [← get_iff]
      refine ⟨_, hu, ?_⟩
      dsimp only; rw [run_pure h, then_ok, hkey]
      simp only [Bool.false_eq_true, reduceCtorEq, or_self, ite_false]
      have := interp_esc C h n (.str sec) (f o) v [[], (s1.sections.lookup (.str sec)).getD [], s1.defaults] s1 (hint ▸ hi) hsec
      rw [hint] at this; exact this.symm
    · symm; unfold get; rw [← get_iff]
      refine ⟨_, hu, ?_⟩
      dsimp only; rw [run_pure h, then_ok, hkey]
      simp [w]; rfl
end PyLean.CoreLibs.ConfigMod
