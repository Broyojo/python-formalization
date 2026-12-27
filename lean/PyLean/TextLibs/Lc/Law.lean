import PyLean.TextLibs.Lc.Names

/-! `getpreferredencoding` and the two functions that print, and `delocalize` after `localize`. -/

namespace PyLean.TextLibs.Lc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (lift lift_iff)

section
variable {U V α β : Type} (W : World U V)

/-- A warning if the flag for it is set; `utf-8` in UTF-8 mode; without `do_setlocale` just `getencoding()`. Else the locale of LC_CTYPE is asked for and set to `''`, where `Error` is nothing; then
`getencoding()`. In any case, after every exception too, the old locale is set again, and an exception of that is the outcome. -/
def PrefSteps (doSet : Bool) (s : U) (R : Res U T) : Prop := Then (W.warnDefault s) R fun w s =>
  let go (s : U) : Prop := Then (W.utf8Mode s) R fun u s => if u = true then Ret R (cs "utf-8") s else if doSet = false then R = W.getencoding s else
    Then (W.setl W.ctype .none s) R fun old s => ∀ R1 : Res U T,
      ((∀ t s', W.setl W.ctype (.str []) s = (.ok t, s') → R1 = W.getencoding s') ∧ ∀ e s', W.setl W.ctype (.str []) s = (.error e, s') → if W.isError e = true then R1 = W.getencoding s' else R1 = (.error e, s')) →
      Then (W.setl W.ctype (.str old) R1.2) R fun _ s => R = (R1.1, s)
  if w = true then Then (W.warn s) R fun _ s => go s else go s
theorem setl_plain (c : Int) (l : Loc) (s : U) (h : toName W l = return l) : setlocale W c l s = W.setl c l s := by unfold setlocale; rw [h]; rfl
theorem one_res {P Q : Res U α → Prop} {r : Res U α} (h : ∀ R1, P R1 ↔ R1 = r) : (∀ R1, P R1 → Q R1) ↔ Q r := ⟨fun h' => h' r ((h r).2 rfl), fun h' R1 h1 => by rw [(h R1).1 h1]; exact h'⟩
theorem preferred_only : Only (PrefSteps W) (getpreferred W) := by
  intro d s R; rw [then_run]; unfold PrefSteps getpreferred; rw [then_bind]; nx; rename_i w s
  have go : ∀ s, (Then (W.utf8Mode s) R fun u s => if u = true then Ret R (cs "utf-8") s else if d = false then R = W.getencoding s else
      Then (W.setl W.ctype .none s) R fun old s => ∀ R1 : Res U T,
        ((∀ t s', W.setl W.ctype (.str []) s = (.ok t, s') → R1 = W.getencoding s') ∧ ∀ e s', W.setl W.ctype (.str []) s = (.error e, s') → if W.isError e = true then R1 = W.getencoding s' else R1 = (.error e, s')) →
        Then (W.setl W.ctype (.str old) R1.2) R fun _ s => R = (R1.1, s)) ↔ Then ((do
      if (← W.utf8Mode) = true then return cs "utf-8"
      if d = false then W.getencoding else do
        let old ← setlocale W W.ctype .none
        finallyX (do
          tryX (do let _ ← setlocale W W.ctype (.str []); return ()) (fun e => if W.isError e = true then some (pure ()) else none)
          W.getencoding) (do let _ ← setlocale W W.ctype (.str old); return ()) : M U T) s) R fun a s => R = (.ok a, s) := by
    intro s; rw [then_bind]; nx; rename_i u s
    by_cases hu : u = true
    · simp only [if_pos hu]; exact (then_pure _ _ _ _).symm
    · simp only [if_neg hu]
      by_cases hd : d = false
      · simp only [if_pos hd]; exact then_run
      · simp only [if_neg hd]; rw [then_bind, setl_plain W _ _ _ rfl]; nx; rename_i old s
        rw [← then_run]
        let m : M U T := do
          tryX (do let _ ← setlocale W W.ctype (.str []); return ()) (fun e => if W.isError e = true then some (pure ()) else none)
          W.getencoding
        have hm : ∀ R1 : Res U T, ((∀ t s', W.setl W.ctype (.str []) s = (.ok t, s') → R1 = W.getencoding s') ∧ ∀ e s', W.setl W.ctype (.str []) s = (.error e, s') →
            if W.isError e = true then R1 = W.getencoding s' else R1 = (.error e, s')) ↔ R1 = m s := by
          intro R1
          have e1 : m s = match W.setl W.ctype (.str []) s with
            | (.ok _, s') => W.getencoding s'
            | (.error e, s') => if W.isError e = true then W.getencoding s' else (.error e, s') := by
            show (tryX _ _ >>= fun _ => W.getencoding) s = _
            rw [bind_run]; unfold tryX; rw [bind_run, setl_plain W _ _ _ rfl]
            rcases W.setl W.ctype (.str []) s with ⟨e | t, s'⟩
            · dsimp only; by_cases he : W.isError e = true
              · simp only [if_pos he]; rfl
              · simp only [if_neg he]
            · rfl
          rw [e1]
          rcases W.setl W.ctype (.str []) s with ⟨e | t, s'⟩
          · exact ⟨fun h => by have := h.2 e s' rfl; dsimp only; split at this <;> simp_all, fun h => ⟨fun t s2 h2 => (by cases h2), fun e' s2 h2 => by cases h2; dsimp only at h; split at h <;> simp_all⟩⟩
          · exact ⟨fun h => h.1 t s' rfl, fun h => ⟨fun t s2 h2 => by cases h2; exact h, fun e' s2 h2 => (by cases h2)⟩⟩
        refine (one_res hm).trans ?_
        show _ ↔ R = finallyX m _ s
        unfold finallyX
        rcases m s with ⟨r, s1⟩
        dsimp only
        rw [bind_run, setl_plain W _ _ _ rfl]
        rcases W.setl W.ctype (.str old) s1 with ⟨e | t, s2⟩
        · rw [then_error]
        · rw [then_ok]; exact Iff.rfl
  by_cases hw : w = true
  · simp only [if_pos hw]; rw [then_bind]; nx; exact go _
  · simp only [if_neg hw]; exact go _

/-! ### Printing -/

/-- One line of texts -/
def Line (l : List T) (s : U) (R : Res U β) (k : U → Prop) : Prop := Then (W.print (l.map .inl) s) R fun _ s => k s
def line72 : T := List.replicate 72 45
/-- The two lines for a pair, where None and `''` are `(undefined)`, and an empty line -/
def PairThen (pre : String) (p : Pair) (s : U) (R : Res U β) (k : U → Prop) : Prop :=
  Line W [cs (pre ++ "Language: "), if p.1 = none ∨ p.1 = some [] then cs "(undefined)" else p.1.getD []] s R fun s =>
  Line W [cs (pre ++ "Encoding: "), if p.2 = none ∨ p.2 = some [] then cs "(undefined)" else p.2.getD []] s R fun s => Line W [] s R k
/-- For each category: its name and `...`, `getlocale`, and the lines for that -/
def AllThen (R : Res U β) (k : U → Prop) : List (T × Int) → U → Prop
  | [], s => k s
  | (n, c) :: r, s => Line W [n, cs "..."] s R fun s => Then (getlocale W c s) R fun p s => PairThen W "   " p s R fun s => AllThen R k r s
/-- The names that start with LC_, but LC_ALL, in their order; KeyError if that is missing. The default locale; the locale of each category; then `setlocale(LC_ALL, '')`: after any exception of it three lines
that say so, else the locales once more. -/
def PrintSteps (vars : List T) (names : List (T × Int)) (s : U) (R : Res U Unit) : Prop :=
  let cats := names.filter fun p => p.1.take 3 = cs "LC_"
  if (cats.lookup (cs "LC_ALL")).isNone = true then Err R (.keyError "'LC_ALL'") s else
  let cats := cats.filter fun p => p.1 ≠ cs "LC_ALL"
  Line W [cs "Locale defaults as determined by getdefaultlocale():"] s R fun s => Line W [line72] s R fun s => Then (getdefault W vars s) R fun p s => PairThen W "" p s R fun s =>
  Line W [cs "Locale settings on startup:"] s R fun s => Line W [line72] s R fun s => AllThen W R (fun s =>
    (∀ t s', W.setl W.all (.str []) s = (.ok t, s') → Line W [] s' R fun s => Line W [cs "Locale settings after calling setlocale(LC_ALL, \"\"):"] s R fun s => Line W [line72] s R fun s =>
      AllThen W R (fun s => Ret R () s) cats s) ∧
    ∀ e s', W.setl W.all (.str []) s = (.error e, s') → Line W [cs "NOTE:"] s' R fun s => Line W [cs "setlocale(LC_ALL, \"\") does not support the default locale"] s R fun s =>
      R = W.print [.inl (cs "given in the OS environment variables.")] s) cats s
theorem undef (o : Option T) : orUndefined o = if o = none ∨ o = some [] then cs "(undefined)" else o.getD [] := by
  match o with
  | none => rfl
  | some [] => rfl
  | some (c :: s) => simp [orUndefined]
theorem pair_iff (pre : String) (p : Pair) (s : U) (R : Res U β) (k : U → Prop) : Then (showPair W pre p s) R (fun _ s => k s) ↔ PairThen W pre p s R k := by
  unfold showPair PairThen Line; simp only [then_bind, undef, List.map_cons, List.map_nil]
theorem all_iff (R : Res U β) (k : U → Prop) : ∀ l s, Then (showAll W l s) R (fun _ s => k s) ↔ AllThen W R k l s
  | [], s => then_pure _ _ _ _
  | (n, c) :: r, s => by unfold showAll AllThen Line; simp only [then_bind, List.map_cons, List.map_nil, pair_iff, all_iff R k r]
theorem print_only (vars : List T) : Only (PrintSteps W vars) fun names => printLocale W names vars := by
  intro names s R; rw [then_run]; unfold PrintSteps printLocale; dsimp only
  by_cases h : ((names.filter fun p => p.1.take 3 = cs "LC_").lookup (cs "LC_ALL")).isNone = true
  · rw [if_pos h, if_pos h, then_bind, then_raise]; exact Iff.rfl
  · rw [if_neg h, if_neg h]
    simp only [then_bind, pair_iff, all_iff]
    unfold Line say rule line72; dsimp only [List.map_cons, List.map_nil]
    nx; nx; nx
    have cg : ∀ {pre p s} {k k' : U → Prop}, (∀ s, k s ↔ k' s) → (PairThen W pre p s R k ↔ PairThen W pre p s R k') := fun h => by have := funext fun s => propext (h s); rw [this]
    have cg2 : ∀ {l s} {k k' : U → Prop}, (∀ s, k s ↔ k' s) → (AllThen W R k l s ↔ AllThen W R k' l s) := fun h => by have := funext fun s => propext (h s); rw [this]
    refine cg fun s => ?_
    nx; nx; refine cg2 fun s => ?_
    unfold tryX; rw [bind_run, setl_plain W _ _ _ rfl]
    rcases W.setl W.all (.str []) s with ⟨e | t, s'⟩
    · dsimp only; rw [pure_run, then_ok]; simp only [Bool.false_eq_true, if_false, then_bind]
      constructor
      · intro h; refine (then_congr fun _ _ => then_congr fun _ _ => then_run).1 (h.2 e s' rfl)
      · intro h; refine ⟨fun t s2 h2 => (by cases h2), fun e' s2 h2 => ?_⟩; cases h2; exact (then_congr fun _ _ => then_congr fun _ _ => then_run).2 h
    · have ai : ∀ l s, Then (showAll W l s) R (fun a s => R = (.ok a, s)) ↔ AllThen W R (fun s => Ret R () s) l s := fun l s => all_iff W R (fun s => Ret R () s) l s
      dsimp only [pure_run]; rw [then_ok]; simp only [if_true, then_bind, ai, List.map_nil, List.map_cons]
      constructor
      · intro h; exact h.1 t s' rfl
      · intro h; refine ⟨fun t s2 h2 => ?_, fun e' s2 h2 => (by cases h2)⟩; cases h2; exact h

/-! ### `delocalize` after `localize` -/

theorem prefix_one (c x : Nat) (r : T) : [c].isPrefixOf (x :: r) = decide (x = c) := by simp [List.isPrefixOf, eq_comm, BEq.beq]
theorem replace_one (c : Nat) (new : T) : ∀ (n : Nat) (s : T), s.length ≤ n → replace [c] new n s = subst c new s
  | 0, s, h => by have := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); subst this; rfl
  | n + 1, [], _ => rfl
  | n + 1, x :: r, h => by
    have ih := replace_one c new n r (by simpa using h)
    unfold replace; rw [prefix_one]
    by_cases hx : x = c
    · simp only [hx, decide_true, if_true, List.length_singleton, List.drop_one, List.tail_cons]; rw [ih]; simp [subst]
    · simp only [hx, decide_false, Bool.false_eq_true, if_false]; rw [ih]; simp [subst, hx]
theorem subst_app (c : Nat) (new a b : T) : subst c new (a ++ b) = subst c new a ++ subst c new b := List.flatMap_append
theorem subst_no (c : Nat) (new : T) : ∀ s : T, c ∉ s → subst c new s = s
  | [], _ => rfl
  | x :: r, h => by
    have hx : x ≠ c := fun h' => h (by simp [h'])
    have := subst_no c new r fun h' => h (by simp [h'])
    unfold subst at this ⊢; rw [List.flatMap_cons, this, if_neg hx]; rfl
theorem subst_join (c : Nat) : ∀ l : List T, (∀ p ∈ l, c ∉ p) → subst c [] (join [c] l) = l.flatten
  | [], _ => rfl
  | [p], h => by simp [join, subst_no c [] p (h p (by simp))]
  | p :: q :: r, h => by
    show subst c [] (p ++ [c] ++ join [c] (q :: r)) = _
    rw [subst_app, subst_app, subst_no c [] p (h p (by simp)), subst_join c (q :: r) fun p hp => h p (by simp [hp])]
    simp [subst]
/-- A number `a` or `a.b` as `format` writes it, where `a` has no space at its ends and neither `a` nor `b` has a dot, the separator or the decimal point in it. The dict is the same at each call and has one
character for each of the two, which are different, the decimal point no space, a grouping that does not start with 0 and has no negative item. Then `localize` with grouping gives the text with separators and with the decimal point, and
`delocalize` gives the number back. -/
def UndoLaw : Prop := ∀ (U V : Type) (W : World U V) (s : U) (d : Dict) (ts dd : Nat) (g : List Int) (n : Nat) (a : T) (b : Option T), localeconv W s = (.ok d, s) → d.str "thousands_sep" = .ok [ts] →
  d.str "decimal_point" = .ok [dd] → d.ints "grouping" = .ok g → ts ≠ dd → dd ≠ 32 → (∀ i ∈ g, 0 ≤ i) → g.head? ≠ some 0 → a.length < n → a ≠ [] → a.head? ≠ some 32 → a.getLast? ≠ some 32 → 46 ∉ a → ts ∉ a → dd ∉ a →
  endsD a → (∀ b', b = some b' → 46 ∉ b' ∧ ts ∉ b' ∧ dd ∉ b' ∧ b'.getLast? ≠ some 32) →
  let x := a ++ (match b with | some b => 46 :: b | none => [])
  ∃ gs : List T, gs.flatten = a ∧ localize W n x true false s = (.ok (join [ts] gs ++ (match b with | some b => dd :: b | none => [])), s) ∧
    delocalize W (join [ts] gs ++ (match b with | some b => dd :: b | none => [])) s = (.ok x, s)
theorem join_cons (sep p : T) (r : List T) (left : T) : left ++ join sep (p :: r) = join sep ((left ++ p) :: r) := by cases r <;> simp [join]
theorem join_ends (ts : Nat) : ∀ gs : List T, gs ≠ [] → (∀ p ∈ gs, p ≠ []) → (join [ts] gs).head? = gs.flatten.head? ∧ (join [ts] gs).getLast? = gs.flatten.getLast? ∧ join [ts] gs ≠ []
  | [], h, _ => absurd rfl h
  | [p], _, h => by simp [join]; exact h p (by simp)
  | p :: q :: r, _, h => by
    obtain ⟨_, h2, h3⟩ := join_ends ts (q :: r) (by simp) fun p hp => h p (by simp [hp])
    cases p with
    | nil => exact absurd rfl (h [] (by simp))
    | cons c p =>
      have hq := h q (by simp)
      have hf : (q :: r).flatten ≠ [] := by simp [hq]
      refine ⟨rfl, ?_, by simp [join]⟩
      show ((c :: p) ++ [ts] ++ join [ts] (q :: r)).getLast? = ((c :: p) ++ (q :: r).flatten).getLast?
      rw [List.getLast?_append, h2, List.getLast?_append (l := c :: p) (l' := (q :: r).flatten), List.getLast?_eq_some_getLast hf]; rfl
theorem no_strip (m : T) (a : Int) (h : m ≠ []) (h1 : m.head? ≠ some 32) (h2 : m.getLast? ≠ some 32) (ha : 0 < a) : stripPadding m a = .ok m := by
  have := strip_proven.2.2 0 0 m a h h1 h2 (by omega)
  simpa [sp, Int.not_lt.2 (Int.le_of_lt ha)] using this
theorem undo_law : UndoLaw := by
  intro U V W s d ts dd g n a b hd h1 h2 h3 hne h32 hg h0 hn ha hh hl a46 ats add hend hb
  have hg0 : g ≠ [] ∨ g = [] := (Classical.em (g = [])).symm
  -- the groups
  obtain ⟨gs, e1, e2, e3, e4⟩ : ∃ gs : List T, gs.flatten = a ∧ gs ≠ [] ∧ (∀ p ∈ gs, p ≠ []) ∧ ∃ k : Int, 0 ≤ k ∧ groupStr W.charMax n [ts] g a = .ok (join [ts] gs, k) := by
    by_cases hgn : g = []
    · exact ⟨[a], by simp, by simp, by simpa using ha, 0, Int.le_refl _, (group_proven W.charMax n [ts] g a).1 hgn⟩
    · obtain ⟨left, right, gs, f1, f2, f3, f4, f5, f6⟩ := (group_proven W.charMax n [ts] g a).2.2.2 hgn ha hn hg h0
      have hr : right = [] := Classical.not_not.1 fun h => hl (f4.1 h)
      subst hr
      rw [List.append_nil] at f2
      have hgs : gs ≠ [] := by
        rintro rfl
        simp only [List.flatten_nil, List.append_nil] at f2
        subst f2
        simp only [List.reverse_nil, Sizes] at f6
        rcases f6 with h | h
        · exact ha h
        · exact h.2 hend
      have hp : ∀ p ∈ gs, p ≠ [] := fun p hp => sizes_ne _ _ _ _ f6 p (by simpa using hp)
      cases gs with
      | nil => exact absurd rfl hgs
      | cons p r =>
        refine ⟨(left ++ p) :: r, by rw [f2]; simp, by simp, fun q hq => ?_, ((r.length : Nat) : Int), Int.natCast_nonneg _, ?_⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · simp [hp p (by simp)]
          · exact hp q (by simp [hq])
        · rw [f1, List.append_nil, join_cons]; simp
  obtain ⟨k, hk, e4⟩ := e4
  obtain ⟨j1, j2, j3⟩ := join_ends ts gs e2 e3
  rw [e1] at j1 j2
  have hgr : groupIf W n a true false s = (.ok (join [ts] gs, k), s) := by
    unfold groupIf group; rw [if_pos rfl, bind_run, hd]; dsimp only
    simp only [Bool.false_eq_true, if_false, h1, h3]
    show lift (groupStr W.charMax n [ts] g a) s = _
    unfold lift; rw [e4]
  have hst : ∀ m : T, m ≠ [] → m.head? ≠ some 32 → m.getLast? ≠ some 32 → stripIf m k s = ((.ok m, s) : Res U T) := by
    intro m m1 m2 m3; unfold stripIf
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · rw [if_pos hk0, no_strip m k m1 m2 m3 (by omega)]; rfl
  have hnots : ∀ p ∈ gs, ts ∉ p := fun p hp h => ats (by rw [← e1]; exact List.mem_flatten.2 ⟨p, hp, h⟩)
  have de : ∀ t t' : T, subst ts [] t = t' → delocalize W t s = (.ok (subst dd (cs ".") t'), s) := by
    intro t t' h
    unfold delocalize; rw [bind_run, hd]; dsimp only
    simp only [h1, h2]
    show ((.ok _, s) : Res U T) = _
    try dsimp only
    rw [if_pos (by simp), if_pos (by simp), replace_one ts [] _ _ (Nat.le_refl _), replace_one dd _ _ _ (Nat.le_refl _), h]
  refine ⟨gs, e1, ?_, ?_⟩
  · unfold localize localize_
    cases b with
    | none =>
      simp only [List.append_nil]
      rw [if_neg a46, bind_run, hgr]; dsimp only
      exact hst _ j3 (by rw [j1]; exact hh) (by rw [j2]; exact hl)
    | some b =>
      obtain ⟨b1, b2, b3, b4⟩ := hb b rfl
      have hs : split 46 (a ++ 46 :: b) = [a, b] := (split_proven 46 _ _).2 ⟨by simp [join], by simp, by simp [a46, b1]⟩
      rw [if_pos (by simp), hs]
      simp only [List.headD_cons, List.tail_cons]
      rw [bind_run, hgr]; dsimp only
      rw [bind_run, hd]; dsimp only
      simp only [Bool.false_eq_true, if_false, h2]
      show stripIf (join [dd] [join [ts] gs, b]) k s = _
      have : join [dd] [join [ts] gs, b] = join [ts] gs ++ dd :: b := by simp [join]
      rw [this]
      refine hst _ (by simp) ?_ ?_
      · rw [List.head?_append, j1]
        cases a with
        | nil => exact absurd rfl ha
        | cons c a => exact hh
      · rw [List.getLast?_append]
        cases b with
        | nil => simpa using h32
        | cons c b =>
          rw [List.getLast?_cons_cons]
          cases h : (c :: b).getLast? with
          | none => simp at h
          | some x => rw [h] at b4; simpa using b4
  · cases b with
    | none =>
      simp only [List.append_nil]
      rw [de _ a (by rw [subst_join ts gs hnots, e1]), subst_no dd _ a add]
    | some b =>
      obtain ⟨b1, b2, b3, b4⟩ := hb b rfl
      dsimp only
      rw [de _ (a ++ dd :: b) (by
        rw [subst_app, subst_join ts gs hnots, e1, subst_no ts [] (dd :: b)]
        simp only [List.mem_cons, not_or]; exact ⟨hne, b2⟩)]
      rw [subst_app, subst_no dd _ a add]
      have : subst dd (cs ".") (dd :: b) = 46 :: b := by
        have := subst_no dd (cs ".") b b3
        unfold subst at this ⊢; rw [List.flatMap_cons, this, if_pos rfl]; rfl
      rw [this]
end
end PyLean.TextLibs.Lc
