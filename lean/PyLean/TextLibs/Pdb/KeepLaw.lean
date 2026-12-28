import PyLean.TextLibs.Pdb.LineLaw
import PyLean.TextLibs.Bd.Breaks

/-! The laws of Pdb/Show.lean: display and the aliases -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-! ### display -/
/-- One line of the list: the expression and the value of the last time -/
def KeptLaw (p : Env → T × Val → C Unit) : Prop := ∀ env x v s, p env (x, v) s = Then (safeRepr env v x s) fun t s => (.ok (), say (x ++ cs ": " ++ t) s)
theorem kept_proven : KeptLaw displayLine := fun _ _ _ _ => rfl
/-- `do_display`. The value is kept for the current frame before its repr is made. -/
def DisplayLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → (s.displaying = [] → p env arg s = (.ok (), say (cs "No expression is being displayed") s)) ∧
    (s.displaying ≠ [] →
      (dget s.cur s.displaying = none → p env arg s = (.ok (), say (cs "Currently displaying:") s)) ∧
      ∀ l, dget s.cur s.displaying = some l → ∀ y, Goes (displayLine env) l (say (cs "Currently displaying:") s) y → p env arg s = y)) ∧
  (arg ≠ [] →
    (∀ e, compileE env arg = .error e → p env arg s = (.error e, s)) ∧
    (∀ m, compileE env arg = .ok m → m ≠ [] → p env arg s = (.ok (), complain (cs "Unable to display " ++ arg ++ cs ": " ++ m) s)) ∧
    (compileE env arg = .ok [] → ∀ v s1, exceptO env arg none s = (.ok v, s1) →
      p env arg s = Then (safeRepr env v arg { s1 with displaying := dset s1.cur (dset arg v (shownHere s1)) s1.displaying }) fun t s => (.ok (), say (cs "display " ++ arg ++ cs ": " ++ t) s)))
theorem display_proven : DisplayLaw doDisplay := fun env arg s => by
  refine ⟨fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun l h2 y hy => ?_⟩⟩, fun h => ⟨fun e h1 => ?_, fun m h1 h2 => ?_, fun h1 v s1 h2 => ?_⟩⟩
  · unfold doDisplay; rw [if_pos h, if_pos h1]; rfl
  · unfold doDisplay; rw [if_pos h, if_neg h1, shownHere, h2]; rfl
  · unfold doDisplay; rw [if_pos h, if_neg h1, shownHere, h2, ← goes_eq hy]; rfl
  · unfold doDisplay; rw [if_neg h, bind_eq]; unfold compileMsg; rw [h1]; rfl
  · unfold doDisplay; rw [if_neg h, bind_eq]; unfold compileMsg; rw [h1]; simp only [lift, pure_eq, if_pos h2]; exact error_eq _ _
  · unfold doDisplay; rw [if_neg h, bind_eq]; unfold compileMsg; rw [h1]; simp only [lift, pure_eq, ne_eq, not_true_eq_false, if_false, bind_eq]
    rw [show getvalExcept env arg none s = _ from h2]; rfl
theorem except_ok (env arg o s) : ∃ v s1, exceptO env arg o s = (.ok v, s1) := by
  unfold exceptO getvalExcept
  simp only
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
theorem display_only {p : Env → T → C Unit} (L : DisplayLaw p) : p = doDisplay := by
  funext env arg s
  have l := L env arg s; have m := display_proven env arg s
  by_cases h : arg = []
  · have l := l.1 h; have m := m.1 h
    by_cases h1 : s.displaying = []
    · rw [l.1 h1, m.1 h1]
    · cases h2 : dget s.cur s.displaying with
      | none => rw [(l.2 h1).1 h2, (m.2 h1).1 h2]
      | some a => rw [(l.2 h1).2 a h2 _ (goes_each _ _ _), (m.2 h1).2 a h2 _ (goes_each _ _ _)]
  · have l := l.2 h; have m := m.2 h
    cases h1 : compileE env arg with
    | error e => rw [l.1 e h1, m.1 e h1]
    | ok t =>
      by_cases h2 : t = []
      · subst h2
        obtain ⟨v, s1, h3⟩ := except_ok env arg none s
        rw [l.2.2 h1 v s1 h3, m.2.2 h1 v s1 h3]
      · rw [l.2.1 t h1 h2, m.2.1 t h1 h2]
/-- `do_undisplay` -/
def UndisplayLaw (p : T → C Unit) : Prop := ∀ arg s,
  (arg = [] → p arg s = (.ok (), { s with displaying := ddel s.cur s.displaying })) ∧
  (arg ≠ [] → ((dget s.cur s.displaying = none ∨ ∃ l, dget s.cur s.displaying = some l ∧ dget arg l = none) → p arg s = (.ok (), complain (cs "not displaying " ++ arg) s)) ∧
    ∀ l v, dget s.cur s.displaying = some l → dget arg l = some v → p arg s = (.ok (), { s with displaying := dset s.cur (ddel arg l) s.displaying }))
theorem undisplay_proven : UndisplayLaw doUndisplay := fun arg s => by
  refine ⟨fun h => by unfold doUndisplay; rw [if_pos h], fun h => ⟨fun h1 => ?_, fun l v h1 h2 => ?_⟩⟩ <;> unfold doUndisplay shownHere <;> rw [if_neg h]
  · rcases h1 with h1 | ⟨l, h1, h2⟩
    · rw [h1]; exact error_eq _ _
    · rw [h1]; simp only [Option.getD_some, h2]; exact error_eq _ _
  · rw [h1]; simp only [Option.getD_some, h2]
theorem undisplay_only {p : T → C Unit} (L : UndisplayLaw p) : p = doUndisplay := by
  funext arg s
  have l := L arg s; have m := undisplay_proven arg s
  by_cases h : arg = []
  · rw [l.1 h, m.1 h]
  · cases h1 : dget s.cur s.displaying with
    | none => rw [(l.2 h).1 (.inl h1), (m.2 h).1 (.inl h1)]
    | some a => cases h2 : dget arg a with
      | none => rw [(l.2 h).1 (.inr ⟨a, h1, h2⟩), (m.2 h).1 (.inr ⟨a, h1, h2⟩)]
      | some v => rw [(l.2 h).2 a v h1 h2, (m.2 h).2 a v h1 h2]
/-- Starting text names r: r are the names that begin with text, in their order. -/
inductive Starting (text : T) : List T → List T → Prop
  | nil : Starting text [] []
  | take {r l q} : Starting text l q → Starting text ((text ++ r) :: l) ((text ++ r) :: q)
  | skip {n l q} : (∀ r, n ≠ text ++ r) → Starting text l q → Starting text (n :: l) q
theorem starting_iff {text : T} : ∀ {l r : List T}, Starting text l r ↔ l.filter (fun e => text.isPrefixOf e) = r := by
  have mp : ∀ {l r : List T}, Starting text l r → l.filter (fun e => text.isPrefixOf e) = r := by
    intro l r h
    induction h with
    | nil => rfl
    | take _ ih => rw [List.filter_cons_of_pos (List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩), ih]
    | skip h _ ih => rw [List.filter_cons_of_neg fun k => by obtain ⟨r, e⟩ := List.isPrefixOf_iff_prefix.1 k; exact h r e.symm, ih]
  have ex : ∀ l : List T, ∃ r, Starting text l r := by
    intro l
    induction l with
    | nil => exact ⟨_, .nil⟩
    | cons x l ih =>
      obtain ⟨q, ih⟩ := ih
      by_cases h : ∃ r, x = text ++ r
      · obtain ⟨r, e⟩ := h; subst e; exact ⟨_, .take ih⟩
      · exact ⟨_, .skip (fun r e => h ⟨r, e⟩) ih⟩
  exact fun {l r} => ⟨mp, fun h => by obtain ⟨q, k⟩ := ex l; rw [← h, mp k]; exact k⟩
/-- `complete_undisplay` and `complete_unalias`; the line and the two places are not looked at. -/
def CompleteLaw (names : P → List T) (p : T → T → Int → Int → P → List T) : Prop := ∀ text line a b s r, Starting text (names s) r → p text line a b s = r
def shownNames (s : P) : List T := match dget s.cur s.displaying with | some l => l.map (·.1) | none => []
def aliasNames (s : P) : List T := s.aliases.map (·.1)
theorem cundisplay_proven : CompleteLaw shownNames completeUndisplay := fun text line a b s r h => by
  rw [← starting_iff.1 h]; unfold completeUndisplay shownHere shownNames; cases dget s.cur s.displaying <;> rfl
theorem cunalias_proven : CompleteLaw aliasNames completeUnalias := fun text line a b s r h => by rw [← starting_iff.1 h]; rfl
theorem complete_eq {names} {p q : T → T → Int → Int → P → List T} (L : CompleteLaw names p) (M : CompleteLaw names q) : p = q := by
  funext text line a b s; rw [L text line a b s _ (starting_iff.2 rfl), M text line a b s _ (starting_iff.2 rfl)]
/-- `new is not old and new != old`: no question for one and the same object; two texts of _getval_except are compared as texts. -/
def DiffersLaw (p : Env → Val → Val → C Bool) : Prop := ∀ env new old s,
  (∀ a b, new = .failed a → old = .failed b → (a = b → p env new old s = (.ok false, s)) ∧ (a ≠ b → p env new old s = (.ok true, s))) ∧
  (∀ n, new = .obj n → old = .obj n → p env new old s = (.ok false, s)) ∧
  ((∃ n, new = .obj n ∨ old = .obj n) → new ≠ old → (∀ b, env.neV s.tick new old = .ok b → p env new old s = (.ok b, tock s)) ∧ ∀ r, env.neV s.tick new old = .error r → p env new old s = (.error r.e, tock s))
theorem differs_ask {env : Env} {new old s} (h : ∃ n, new = .obj n ∨ old = .obj n) (h1 : new ≠ old) : differs env new old s = match env.neV s.tick new old with | .ok b => (.ok b, tock s) | .error r => (.error r.e, tock s) := by
  have : differs env new old s = orRaise (env.neV s.tick new old) (tock s) := by
    obtain ⟨n, h | h⟩ := h
    · subst h; simp only [differs, if_neg h1]; rfl
    · subst h; cases new <;> simp only [differs, if_neg h1] <;> rfl
  rw [this]; cases env.neV s.tick new old <;> rfl
theorem differs_proven : DiffersLaw differs := fun env new old s => by
  refine ⟨fun a b h h' => ⟨fun k => ?_, fun k => ?_⟩, fun n h h' => ?_, fun h h1 => ⟨fun b h2 => by rw [differs_ask h h1, h2], fun r h2 => by rw [differs_ask h h1, h2]⟩⟩
  · subst h; subst h'; subst k; simp only [differs, ne_eq, not_true_eq_false, decide_false]; rfl
  · subst h; subst h'; simp only [differs, k, ne_eq, not_false_eq_true, decide_true]; rfl
  · subst h; subst h'; simp only [differs, if_true]; rfl
theorem differs_only {p : Env → Val → Val → C Bool} (L : DiffersLaw p) : p = differs := by
  funext env new old s
  have l := L env new old s; have m := differs_proven env new old s
  have key : (∃ n, new = .obj n ∨ old = .obj n) → p env new old s = differs env new old s := fun h => by
    by_cases h1 : new = old
    · obtain ⟨n, h | h⟩ := h
      · rw [l.2.1 n h (h1 ▸ h), m.2.1 n h (h1 ▸ h)]
      · rw [l.2.1 n (h1 ▸ h) h, m.2.1 n (h1 ▸ h) h]
    · cases h2 : env.neV s.tick new old with
      | ok b => rw [(l.2.2 h h1).1 b h2, (m.2.2 h h1).1 b h2]
      | error r => rw [(l.2.2 h h1).2 r h2, (m.2.2 h h1).2 r h2]
  cases new with
  | obj n => exact key ⟨n, .inl rfl⟩
  | failed a => cases old with
    | obj n => exact key ⟨n, .inr rfl⟩
    | failed b =>
      by_cases h : a = b
      · rw [(l.1 a b rfl rfl).1 h, (m.1 a b rfl rfl).1 h]
      · rw [(l.1 a b rfl rfl).2 h, (m.1 a b rfl rfl).2 h]
/-- One expression of `_show_display`: when its value is another than before, that is kept first, and then both are shown, the new one first. -/
def OneLaw (p : Env → T × Val → C Unit) : Prop := ∀ env x old s new s1, exceptO env x none s = (.ok new, s1) → ∀ r s2, differs env new old s1 = (r, s2) →
  (∀ e, r = .error e → p env (x, old) s = (.error e, s2)) ∧ (r = .ok false → p env (x, old) s = (.ok (), s2)) ∧
  (r = .ok true → p env (x, old) s = Then (safeRepr env new x { s2 with displaying := dset s2.cur (dset x new (shownHere s2)) s2.displaying }) fun a s =>
    Then (safeRepr env old x s) fun b s => (.ok (), say (cs "display " ++ x ++ cs ": " ++ a ++ cs "  [old: " ++ b ++ cs "]") s))
theorem one_proven : OneLaw showOne := fun env x old s new s1 h r s2 h1 => by
  have e : showOne env (x, old) s = match differs env new old s1 with
      | (.ok b, s) => (if b = true then (do
          modify fun s => { s with displaying := dset s.cur (dset x new (shownHere s)) s.displaying }
          let a ← safeRepr env new x
          let b ← safeRepr env old x
          message (cs "display " ++ x ++ cs ": " ++ a ++ cs "  [old: " ++ b ++ cs "]")) else pure () : C Unit) s
      | (.error e, s) => (.error e, s) := by
    unfold showOne; rw [bind_eq, show getvalExcept env x none s = _ from h]; simp only [bind_eq]
    generalize differs env new old s1 = y
    match y with
    | (.ok _, _) => rfl
    | (.error _, _) => rfl
  rw [e, h1]
  refine ⟨fun e h => by subst h; rfl, fun h => by subst h; rfl, fun h => by subst h; rfl⟩
theorem one_only {p : Env → T × Val → C Unit} (L : OneLaw p) : p = showOne := by
  funext env x s
  obtain ⟨new, s1, h⟩ := except_ok env x.1 none s
  rcases h1 : differs env new x.2 s1 with ⟨r, s2⟩
  have l := L env x.1 x.2 s new s1 h r s2 h1; have m := one_proven env x.1 x.2 s new s1 h r s2 h1
  show p env (x.1, x.2) s = showOne env (x.1, x.2) s
  match r with
  | .error e => rw [l.1 e rfl, m.1 e rfl]
  | .ok false => rw [l.2.1 rfl, m.2.1 rfl]
  | .ok true => rw [l.2.2 rfl, m.2.2 rfl]
/-- `_show_display`: the expressions of the current frame, in order -/
def ShowLaw (p : Env → C Unit) : Prop := ∀ env s, (dget s.cur s.displaying = none → p env s = (.ok (), s)) ∧ ∀ l, dget s.cur s.displaying = some l → ∀ y, Goes (showOne env) l s y → p env s = y
theorem show_proven : ShowLaw showDisplay := fun env s => ⟨fun h => by unfold showDisplay shownHere; rw [h]; rfl, fun l h y hy => by unfold showDisplay shownHere; rw [h, ← goes_eq hy]; rfl⟩
theorem show_only {p : Env → C Unit} (L : ShowLaw p) : p = showDisplay := by
  funext env s
  cases h : dget s.cur s.displaying with
  | none => rw [(L env s).1 h, (show_proven env s).1 h]
  | some l => rw [(L env s).2 l h _ (goes_each _ _ _), (show_proven env s).2 l h _ (goes_each _ _ _)]
/-- `_pdbcmd_print_frame_status`: the current entry of the stack, the look at the file, the expressions; the argument is not looked at. -/
def StatusLaw (p : Env → T → C Unit) : Prop := ∀ env arg s, p env arg s = Then (traceO env (some (some 0)) s) fun _ s => Then (validate env s) fun _ s => showDisplay env s
theorem status_proven : StatusLaw frameStatus := fun _ _ _ => rfl

/-! ### Aliases -/
/-- `sub in t` -/
def Has (sub t : T) : Prop := ∃ a b, t = a ++ sub ++ b
theorem has_iff {sub t : T} (h : sub ≠ []) : (cutSub sub t).isSome = true ↔ Has sub t := by
  cases hc : cutSub sub t with
  | none => exact ⟨fun k => (nomatch k), fun ⟨a, b, e⟩ => absurd e ((cutSub_none h).1 hc a b)⟩
  | some x => exact ⟨fun _ => ⟨x.1, x.2, (cutSub_some h (show cutSub sub t = some (x.1, x.2) from hc)).1⟩, fun _ => rfl⟩
/-- A parameter %j is there, and one with a smaller number, from 1 on, is not. (%10 counts as %1.) -/
def Skipping (alias : T) : Prop := ∃ i j : Nat, 1 ≤ i ∧ i < j ∧ j ≤ 9 ∧ ¬Has [37, 48 + i] alias ∧ Has [37, 48 + j] alias
theorem skips_iff (alias : T) : ∀ (l : List Nat) c, skips alias c l = true ↔ (c = false ∧ ∃ j ∈ l, Has [37, 48 + j] alias) ∨ ∃ i j, [i, j].Sublist l ∧ ¬Has [37, 48 + i] alias ∧ Has [37, 48 + j] alias
  | [], c => by simp [skips]
  | x :: l, c => by
    have hh := has_iff (sub := [37, 48 + x]) (t := alias) (by simp)
    unfold skips
    simp only
    by_cases hx : (cutSub [37, 48 + x] alias).isSome = true
    · have hx' := hh.1 hx
      cases c with
      | false => simp only [hx, Bool.true_eq_false, if_false, and_self, if_true, true_iff]; exact .inl ⟨trivial, x, by simp, hx'⟩
      | true =>
        simp only [hx, Bool.true_eq_false, if_false, and_false, skips_iff alias l true]
        constructor
        · rintro (⟨h, _⟩ | ⟨i, j, h, h1⟩)
          · cases h
          · exact .inr ⟨i, j, h.cons x, h1⟩
        · rintro (⟨h, _⟩ | ⟨i, j, h, h1, h2⟩)
          · cases h
          · cases h with
            | cons _ h => exact .inr ⟨i, j, h, h1, h2⟩
            | cons_cons _ h => exact absurd hx' h1
    · have hx' : ¬Has [37, 48 + x] alias := fun k => hx (hh.2 k)
      have hf : (cutSub [37, 48 + x] alias).isSome = false := by simpa using hx
      simp only [hf, if_true, Bool.false_eq_true, false_and, if_false, skips_iff alias l false, true_and]
      constructor
      · rintro (⟨j, h, h1⟩ | ⟨i, j, h, h1⟩)
        · exact .inr ⟨x, j, .cons_cons _ (List.singleton_sublist.2 h), hx', h1⟩
        · exact .inr ⟨i, j, h.cons x, h1⟩
      · rintro (⟨_, j, h, h1⟩ | ⟨i, j, h, h1, h2⟩)
        · rcases List.mem_cons.1 h with h | h
          · subst h; exact absurd h1 hx'
          · exact .inl ⟨j, h, h1⟩
        · cases h with
          | cons _ h => exact .inr ⟨i, j, h, h1, h2⟩
          | cons_cons _ h => exact .inl ⟨j, List.singleton_sublist.1 h, h2⟩
theorem pairs_nine : ∀ i j : Nat, [i, j].Sublist [1, 2, 3, 4, 5, 6, 7, 8, 9] ↔ 1 ≤ i ∧ i < j ∧ j ≤ 9 := fun i j => by
  constructor
  · intro h
    have hi : i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := h.subset (by simp)
    have hj : j ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := h.subset (by simp)
    have k : List.Pairwise (· < ·) [i, j] := List.Pairwise.sublist h (by decide)
    simp at k hi hj; omega
  · rintro ⟨a, b, c⟩
    have : ∀ j, j < 10 → ∀ i, i < j → 1 ≤ i → [i, j].isSublist [1, 2, 3, 4, 5, 6, 7, 8, 9] = true := by decide
    exact List.isSublist_iff_sublist.1 (this j (by omega) i b a)
theorem skipping_iff (alias : T) : skips alias true [1, 2, 3, 4, 5, 6, 7, 8, 9] = true ↔ Skipping alias := by
  rw [skips_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨i, j, h, h1⟩)
    · cases h
    · obtain ⟨a, b, c⟩ := (pairs_nine i j).1 h; exact ⟨i, j, a, b, c, h1⟩
  · rintro ⟨i, j, a, b, c, h1⟩; exact .inr ⟨i, j, (pairs_nine i j).2 ⟨a, b, c⟩, h1⟩
/-- The names in the order of their code points -/
def Ordered (l r : List T) : Prop := r.Perm l ∧ r.Pairwise (· ≤ ·)
theorem ordered_iff {l r : List T} : Ordered l r ↔ r = Op.sortT l := by
  have ok : Ordered l (Op.sortT l) := by
    refine ⟨List.mergeSort_perm .., ?_⟩
    have := List.pairwise_mergeSort (le := fun a b : T => decide (a ≤ b)) (fun a b c h h' => by simp only [decide_eq_true_eq] at *; exact List.le_trans h h') (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total a b) l
    exact this.imp fun h => by simpa using h
  exact ⟨fun h => List.Perm.eq_of_pairwise (fun a b _ _ x y => List.le_antisymm x y) h.2 ok.2 (h.1.trans ok.1.symm), fun h => h ▸ ok⟩
/-- `do_alias`, by the words of the argument: all aliases in order; the one that is named, or a message; else the alias is set, its words with one blank between them, unless a parameter is skipped and there is no %*. -/
def AliasLaw (p : T → C Unit) : Prop := ∀ arg s ws, Words arg ws →
  (ws = [] → ∀ ks y, Ordered (aliasNames s) ks → Goes (fun k s => (.ok (), say (k ++ cs " = " ++ (dget k s.aliases).getD []) s)) ks s y → p arg s = y) ∧
  (∀ n, ws = [n] → (∀ v, dget n s.aliases = some v → p arg s = (.ok (), say (n ++ cs " = " ++ v) s)) ∧ (dget n s.aliases = none → p arg s = (.ok (), complain (cs "Unknown alias '" ++ n ++ cs "'") s))) ∧
  ∀ n a r, ws = n :: a :: r → let alias := spaced (a :: r)
    (Has (cs "%*") alias ∨ ¬Skipping alias → p arg s = (.ok (), { s with aliases := dset n alias s.aliases })) ∧
    (¬Has (cs "%*") alias → Skipping alias → p arg s = (.ok (), complain (cs "Replaceable parameters must be consecutive") s))
theorem goes_same {α : Type} {f : P → α → T} (hf : ∀ s m, f (say m s) = f s) : ∀ (l : List α) (s : P) (g : α → T), g = f s → each (fun k => message (g k)) l s = each (fun k s => (.ok (), say (f s k) s)) l s
  | [], _, _, _ => rfl
  | x :: l, s, g, h => by
    show each (fun k => message (g k)) l (say (g x) s) = each (fun k s => (.ok (), say (f s k) s)) l (say (f s x) s)
    rw [h]; exact goes_same hf l _ _ (by rw [hf])
theorem alias_proven : AliasLaw doAlias := fun arg s ws hw => by
  have hw := words_iff.1 hw
  refine ⟨fun h ks y hk hy => ?_, fun n h => ⟨fun v h1 => ?_, fun h1 => ?_⟩, fun n a r h => ?_⟩ <;> subst h
  · rw [← goes_eq (step := fun k s => (.ok (), say (k ++ cs " = " ++ (dget k s.aliases).getD []) s)) hy, ordered_iff.1 hk]
    unfold doAlias; rw [hw]
    exact goes_same (f := fun s k => k ++ cs " = " ++ (dget k s.aliases).getD []) (fun _ _ => rfl) _ s _ rfl
  · unfold doAlias; rw [hw]; simp only [h1]; rfl
  · unfold doAlias; rw [hw]; simp only [h1]; exact error_eq _ _
  · have hs := has_iff (sub := cs "%*") (t := spaced (a :: r)) (by decide +kernel)
    have hk := skipping_iff (spaced (a :: r))
    refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩ <;> unfold doAlias <;> rw [hw] <;> simp only
    · rw [if_neg]
      rintro ⟨k, k'⟩
      rcases h1 with h1 | h1
      · rw [hs.2 h1] at k; cases k
      · exact h1 (hk.1 k')
    · rw [if_pos ⟨by simpa using fun k => h1 (hs.1 k), hk.2 h2⟩]; exact error_eq _ _
theorem alias_only {p : T → C Unit} (L : AliasLaw p) : p = doAlias := by
  funext arg s
  have l := L arg s _ (words_words arg); have m := alias_proven arg s _ (words_words arg)
  match h : words arg with
  | [] => rw [l.1 h _ _ (ordered_iff.2 rfl) (goes_each _ _ _), m.1 h _ _ (ordered_iff.2 rfl) (goes_each _ _ _)]
  | [n] => cases h1 : dget n s.aliases with
    | none => rw [(l.2.1 n h).2 h1, (m.2.1 n h).2 h1]
    | some v => rw [(l.2.1 n h).1 v h1, (m.2.1 n h).1 v h1]
  | n :: a :: r =>
    have l := l.2.2 n a r h; have m := m.2.2 n a r h
    by_cases h1 : Has (cs "%*") (spaced (a :: r)) ∨ ¬Skipping (spaced (a :: r))
    · rw [l.1 h1, m.1 h1]
    · have h2 := not_or.1 h1
      rw [l.2 h2.1 (Classical.not_not.1 h2.2), m.2 h2.1 (Classical.not_not.1 h2.2)]
/-- `do_unalias`: the first word is taken out, if it is there. -/
def UnaliasLaw (p : Env → T → C Unit) : Prop := ∀ env arg s ws, Words arg ws →
  (ws = [] → p env arg s = invalidArg env (cs "do_unalias") arg s) ∧ ∀ n r, ws = n :: r → p env arg s = (.ok (), { s with aliases := ddel n s.aliases })
theorem unalias_proven : UnaliasLaw doUnalias := fun env arg s ws hw => by
  have hw := words_iff.1 hw
  exact ⟨fun h => by subst h; unfold doUnalias; rw [hw], fun n r h => by subst h; unfold doUnalias; rw [hw]⟩
theorem unalias_only {p : Env → T → C Unit} (L : UnaliasLaw p) : p = doUnalias := by
  funext env arg s
  have l := L env arg s _ (words_words arg); have m := unalias_proven env arg s _ (words_words arg)
  cases h : words arg with
  | nil => rw [l.1 h, m.1 h]
  | cons n r => rw [l.2 n r h, m.2 n r h]
end PyLean.TextLibs.Pdb
