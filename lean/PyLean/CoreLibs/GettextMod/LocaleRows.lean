import PyLean.CoreLibs.GettextMod.Locale
import PyLean.CoreLibs.GettextMod.MoSpec
import PyLean.CoreLibs.GettextMod.Tape

/-! The exact outcomes of `_expand_lang`, `find` and `translation`, their rows and laws. -/

namespace PyLean.CoreLibs.GettextMod.Locale

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.GettextMod.Mo (splitC Pieces pieces_iff)
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

/-! ### `_expand_lang` -/

/-- A part that is there may also be left out. -/
def opts (x : Str) : List Str := if x = [] then [[]] else [x, []]
/-- A part is empty or begins with its mark. -/
def Part (c : Nat) (x : Str) : Prop := x = [] ∨ ∃ y, x = c :: y
/-- The locale is `language[_territory][.codeset][@modifier]`: the modifier from the first `@`, the codeset from the first `.` before it, the
territory from the first `_` before that. The list has every way to leave parts out, from none to all; the modifier is kept longest, then the
territory. -/
def ExpandIs (loc : Str) (l : List Str) : Prop := ∃ language territory codeset modifier, loc = language ++ territory ++ codeset ++ modifier ∧
  Part 64 modifier ∧ 64 ∉ language ++ territory ++ codeset ∧ Part 46 codeset ∧ 46 ∉ language ++ territory ∧ Part 95 territory ∧ 95 ∉ language ∧
  l = (opts modifier).flatMap fun m => (opts territory).flatMap fun t => (opts codeset).map fun c => language ++ t ++ c ++ m

theorem run_mem {f : Nat → Bool} {s : Str} {c : Nat} (h : c ∈ s.takeWhile f) : f c = true := (run_split f s).2.1 c h
theorem cut_part (c : Nat) (s : Str) : s = (cut c s).1 ++ (cut c s).2 ∧ c ∉ (cut c s).1 ∧ Part c (cut c s).2 := by
  unfold cut
  by_cases h : c ∈ s
  · rw [ite_eq_left h]
    refine ⟨List.takeWhile_append_dropWhile.symm, fun h => ?_, ?_⟩
    · have := (run_mem h); simp at this
    · cases q : s.dropWhile (· ≠ c) with
      | nil => exact .inl rfl
      | cons d y =>
        have := List.head_dropWhile_not (p := (· ≠ c)) (l := s) (by rw [q]; nofun)
        simp only [q, List.head_cons] at this
        exact .inr ⟨y, by simp at this; rw [this]⟩
  · rw [ite_eq_right h]; exact ⟨(List.append_nil s).symm, h, .inl rfl⟩
theorem cut_eq {c : Nat} {a b : Str} (ha : c ∉ a) (hb : Part c b) : cut c (a ++ b) = (a, b) := by
  obtain ⟨h1, h2, h3⟩ := cut_part c (a ++ b)
  generalize cut c (a ++ b) = p at h1 h2 h3
  obtain ⟨x, y⟩ := p
  dsimp only at h1 h2 h3
  rcases hb with rfl | ⟨b, rfl⟩ <;> rcases h3 with rfl | ⟨y, rfl⟩
  · simp at h1; rw [h1]
  · exact absurd (by rw [List.append_nil] at h1; rw [h1]; simp) ha
  · exact absurd (by rw [List.append_nil] at h1; rw [← h1]; simp) h2
  · obtain ⟨rfl, rfl⟩ := Mo.head_split ha h2 h1; rfl
theorem expand_parts {l t c m : Str} (h1 : Part 64 m) (h2 : 64 ∉ l ++ t ++ c) (h3 : Part 46 c) (h4 : 46 ∉ l ++ t) (h5 : Part 95 t) (h6 : 95 ∉ l) :
    expand (l ++ t ++ c ++ m) = (opts m).flatMap fun m => (opts t).flatMap fun t => (opts c).map fun c => l ++ t ++ c ++ m := by
  unfold expand
  rw [cut_eq h2 h1]; dsimp only
  rw [cut_eq h4 h3]; dsimp only
  rw [cut_eq h6 h5]; dsimp only
  cases t <;> cases c <;> cases m <;> simp [opts, List.range_succ]
theorem expand_iff (loc : Str) (l : List Str) : ExpandIs loc l ↔ l = expand loc := by
  constructor
  · rintro ⟨a, t, c, m, rfl, h1, h2, h3, h4, h5, h6, rfl⟩; exact (expand_parts h1 h2 h3 h4 h5 h6).symm
  · rintro rfl
    obtain ⟨e1, a1, b1⟩ := cut_part 64 loc
    obtain ⟨e2, a2, b2⟩ := cut_part 46 (cut 64 loc).1
    obtain ⟨e3, a3, b3⟩ := cut_part 95 (cut 46 (cut 64 loc).1).1
    generalize (cut 95 (cut 46 (cut 64 loc).1).1) = p at *
    generalize (cut 46 (cut 64 loc).1) = q at *
    generalize (cut 64 loc) = u at *
    obtain ⟨u, m⟩ := u; obtain ⟨q, c⟩ := q; obtain ⟨a, t⟩ := p
    dsimp only at *
    subst e3 e2 e1
    exact ⟨a, t, c, m, rfl, b1, a1, b2, a2, b3, a3, expand_parts b1 a1 b2 a2 b3 a3⟩

/-- The list begins with the locale itself and ends with its language. -/
def ExpandLaw : Prop := ∀ loc, (expand loc).head? = some loc ∧ (expand loc).getLast? = some (loc.takeWhile fun c => c ≠ 64 ∧ c ≠ 46 ∧ c ≠ 95)
theorem expandLaw_proven : ExpandLaw := by
  intro loc
  obtain ⟨a, t, c, m, rfl, h1, h2, h3, h4, h5, h6, _⟩ := (expand_iff loc _).2 rfl
  rw [expand_parts h1 h2 h3 h4 h5 h6]
  have ha : ∀ x ∈ a, x ≠ 64 ∧ x ≠ 46 ∧ x ≠ 95 := fun x h => ⟨fun e => h2 (by simp [← e, h]), fun e => h4 (by simp [← e, h]), fun e => h6 (e ▸ h)⟩
  have tl : ∀ s : Str, (s = [] ∨ ∃ y u, s = y :: u ∧ (y = 64 ∨ y = 46 ∨ y = 95)) → (a ++ s).takeWhile (fun c => c ≠ 64 ∧ c ≠ 46 ∧ c ≠ 95) = a := by
    intro s hs
    rw [List.takeWhile_append_of_pos (fun x h => by simpa using ha x h)]
    rcases hs with rfl | ⟨y, u, rfl, h | h | h⟩ <;> simp [*]
  rw [List.append_assoc, List.append_assoc, tl _ (by
    rcases h5 with rfl | ⟨_, rfl⟩
    · rcases h3 with rfl | ⟨_, rfl⟩
      · rcases h1 with rfl | ⟨_, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨_, _, rfl, .inl rfl⟩
      · exact .inr ⟨_, _, rfl, .inr (.inl rfl)⟩
    · exact .inr ⟨_, _, rfl, .inr (.inr rfl)⟩)]
  cases t <;> cases c <;> cases m <;> simp [opts]

section
variable {σ V : Type} [DecidableEq V] (W : World σ V)

def ExpandLangIs (loc : V) (s : σ) (r : Py (List Str) × σ) : Prop := Then (W.normalize loc s) r fun x s => ∃ l, ExpandIs x l ∧ r = (.ok l, s)
omit [DecidableEq V] in
theorem expandLang_iff (loc : V) (s : σ) (r : Py (List Str) × σ) : ExpandLangIs W loc s r ↔ r = expandLang W loc s :=
  then_iff fun _ _ => by simp only [expand_iff, exists_eq_left]; exact Iff.rfl

/-! ### `find` -/

/-- The languages of the environment: the first variable that is not empty, split at the colons. The ones after it are not read. -/
def EnvIs : List Str → σ → Py (List Str) × σ → Prop
  | [], s, r => r = (.ok [], s)
  | v :: l, s, r => Then (W.environ v s) r fun x s =>
    (∀ t, x = some t → t ≠ [] → ∃ p, Pieces 58 t p ∧ r = (.ok p, s)) ∧ (x = none ∨ x = some [] → EnvIs l s r)
omit [DecidableEq V] in
theorem env_iff : ∀ (l : List Str) (s : σ) (r : Py (List Str) × σ), EnvIs W l s r ↔ r = fromEnv W l s
  | [], _, _ => Iff.rfl
  | v :: l, s, r => then_iff fun x s => by
    have ih := env_iff l s r
    simp only [pieces_iff, exists_eq_left]
    rcases x with _ | t
    · exact ⟨fun h => ih.1 (h.2 (.inl rfl)), fun h => ⟨nofun, fun _ => ih.2 h⟩⟩
    · by_cases c : t = []
      · subst c; exact ⟨fun h => ih.1 (h.2 (.inr rfl)), fun h => ⟨fun _ e c => by cases e; exact absurd rfl c, fun _ => ih.2 h⟩⟩
      · have e : (if t ≠ [] then pure (splitC 58 t) else fromEnv W l : EM σ (List Str)) = pure (splitC 58 t) := ite_eq_left c
        show _ ↔ r = (if t ≠ [] then pure (splitC 58 t) else fromEnv W l : EM σ (List Str)) s
        rw [e]
        exact ⟨fun h => h.1 t rfl c, fun h => ⟨fun _ e _ => by cases e; exact h, fun h => by rcases h with h | h <;> cases h; exact absurd rfl c⟩⟩
/-- The languages that are given, for a str its characters; without them those of the environment, and 'C' at the end if it is not there. -/
def LangsIs (languages : Given V) (s : σ) (r : Py (List V) × σ) : Prop :=
  (∀ l, languages = .list l → r = (.ok l, s)) ∧ (∀ t, languages = .str t → r = (.ok (t.map fun c => W.str [c]), s)) ∧
  (languages = .none → ∃ m, EnvIs W [cs "LANGUAGE", cs "LC_ALL", cs "LC_MESSAGES", cs "LANG"] s m ∧ Then m r fun l s =>
    ∃ l', (cs "C" ∈ l → l' = l) ∧ (cs "C" ∉ l → l' = l ++ [cs "C"]) ∧ r = (.ok (l'.map W.str), s))
omit [DecidableEq V] in
theorem langs_iff (languages : Given V) (s : σ) (r : Py (List V) × σ) : LangsIs W languages s r ↔ r = langs W languages s := by
  unfold LangsIs
  simp only [env_iff, exists_eq_left]
  rcases languages with _ | l | t
  · refine (⟨fun h => h.2.2 rfl, fun h => ⟨nofun, nofun, fun _ => h⟩⟩ : _ ↔ _).trans (then_iff fun l s => ?_)
    by_cases c : cs "C" ∈ l
    · show _ ↔ r = (.ok ((if cs "C" ∈ l then l else l ++ [cs "C"]).map W.str), s)
      rw [ite_eq_left c]; exact ⟨by rintro ⟨_, h, _, h'⟩; cases h c; exact h', fun h => ⟨_, fun _ => rfl, fun h => absurd c h, h⟩⟩
    · show _ ↔ r = (.ok ((if cs "C" ∈ l then l else l ++ [cs "C"]).map W.str), s)
      rw [ite_eq_right c]; exact ⟨by rintro ⟨_, _, h, h'⟩; cases h c; exact h', fun h => ⟨_, fun h => absurd h c, fun _ => rfl, h⟩⟩
  · exact ⟨fun h => h.1 l rfl, fun h => ⟨fun _ e => by cases e; exact h, nofun, nofun⟩⟩
  · exact ⟨fun h => h.2.1 t rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h, nofun⟩⟩

/-- Every language expanded, one list after the other. -/
def AllIs : List V → σ → Py (List Str) × σ → Prop
  | [], s, r => r = (.ok [], s)
  | l :: ls, s, r => ∃ m, ExpandLangIs W l s m ∧ Then m r fun a s => ∃ m, AllIs ls s m ∧ Then m r fun b s => r = (.ok (a ++ b), s)
/-- Each text once, where it comes first. -/
def firsts : List Str → List Str
  | [] => []
  | x :: l => x :: (firsts l).filter (· ≠ x)
theorem addNew_append : ∀ (a b acc : List Str), addNew acc (a ++ b) = addNew (addNew acc a) b
  | [], _, _ => rfl
  | _ :: a, b, _ => addNew_append a b _
theorem addNew_eq : ∀ (l acc : List Str), addNew acc l = acc ++ (firsts l).filter (· ∉ acc)
  | [], acc => (List.append_nil acc).symm
  | x :: l, acc => by
    unfold addNew firsts
    rw [addNew_eq l]
    by_cases c : x ∈ acc
    · rw [ite_eq_left c, List.filter_cons_of_neg (by simpa using c), List.filter_filter]
      congr 1
      apply List.filter_congr
      intro y _
      by_cases h : y ∈ acc
      · simp [h]
      · simp only [h, not_false_eq_true, decide_true, Bool.true_and]
        have : y ≠ x := fun e => h (e ▸ c)
        simp [this]
    · rw [ite_eq_right c, List.filter_cons_of_pos (by simpa using c), List.filter_filter, List.append_assoc, List.singleton_append]
      congr 2
      apply List.filter_congr
      intro y _
      by_cases h1 : y ∈ acc <;> by_cases h2 : y = x <;> simp [h1, h2]
omit [DecidableEq V] in
theorem all_iff : ∀ (ls : List V) (s : σ) (r : Py (List Str) × σ), AllIs W ls s r ↔
    r = ls.foldr (fun l k => (do let a ← expandLang W l; let b ← k; pure (a ++ b) : EM σ (List Str))) (pure []) s
  | [], _, _ => Iff.rfl
  | l :: ls, s, r => by
    unfold AllIs
    simp only [expandLang_iff, all_iff ls, exists_eq_left]
    exact then_iff fun _ _ => then_iff fun _ _ => Iff.rfl
omit [DecidableEq V] in
theorem nelangs_run : ∀ (ls : List V) (acc : List Str) (s : σ), nelangs W acc ls s =
    (ls.foldr (fun l k => (do let a ← expandLang W l; let b ← k; pure (a ++ b) : EM σ (List Str))) (pure []) >>= fun l => pure (addNew acc l)) s
  | [], _, _ => rfl
  | l :: ls, acc, s => by
    show (expandLang W l >>= fun a => nelangs W (addNew acc a) ls) s = _
    rw [List.foldr_cons]
    generalize hk : ls.foldr (fun l k => (do let a ← expandLang W l; let b ← k; pure (a ++ b) : EM σ (List Str))) (pure []) = k
    simp only [bind_run]
    rcases expandLang W l s with ⟨_ | a, s⟩
    · rfl
    · dsimp only
      rw [nelangs_run ls, hk, bind_run]
      rcases k s with ⟨_ | b, s⟩
      · rfl
      · exact congrArg (fun x => (Except.ok x, s)) (addNew_append a b acc).symm

/-- The languages are tried in their order: the path is built, looked for, and if it is there `all` is asked: a true one adds the path to the
result, else the path is the result. -/
def SearchIs (localedir domain all : V) : Option (List Str) → List Str → σ → Py Found × σ → Prop
  | res, [], s, r => (res = none → r = (.ok .none, s)) ∧ ∀ l, res = some l → r = (.ok (.files l), s)
  | res, lang :: l, s, r => Then (W.join localedir lang domain s) r fun p s => Then (W.exist p s) r fun b s =>
    (b = true → Then (W.truth all s) r fun a s =>
      (a = true → (∀ rs, res = some rs → SearchIs localedir domain all (some (rs ++ [p])) l s r) ∧
        -- `all` was false before
        (res = none → r = (.error (.named "AttributeError" "'NoneType' object has no attribute 'append'"), s))) ∧
      (a = false → r = (.ok (.file p), s))) ∧
    (b = false → SearchIs localedir domain all res l s r)
omit [DecidableEq V] in
theorem search_iff (localedir domain all : V) : ∀ (l : List Str) (res : Option (List Str)) (s : σ) (r : Py Found × σ),
    SearchIs W localedir domain all res (l.takeWhile (· ≠ cs "C")) s r ↔ r = search W localedir domain all res l s
  | [], res, s, r => by cases res <;> simp [SearchIs, search] <;> exact Iff.rfl
  | lang :: l, res, s, r => by
    by_cases c : lang = cs "C"
    · rw [List.takeWhile_cons_of_neg (by simpa using c)]
      have e : search W localedir domain all res (lang :: l) = pure (match res with | some l => .files l | none => .none) := by
        unfold search; exact ite_eq_left c
      rw [e]; cases res <;> simp [SearchIs] <;> exact Iff.rfl
    · rw [List.takeWhile_cons_of_pos (by simpa using c)]
      have e : search W localedir domain all res (lang :: l) = (do
          let p ← W.join localedir lang domain
          if ← W.exist p then
            if ← W.truth all then match res with
              | some r => search W localedir domain all (some (r ++ [p])) l
              | none => raise appendErr
            else pure (.file p)
          else search W localedir domain all res l) := by
        conv => lhs; unfold search
        exact ite_eq_right c
      rw [e]
      refine then_iff fun p s => then_iff fun b s => bool_iff (then_iff fun a s => bool_iff ?_ Iff.rfl) (search_iff localedir domain all l res s r)
      rcases res with _ | rs
      · exact ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩
      · exact (⟨fun h => h.1 rs rfl, fun h => ⟨fun _ e => by cases e; exact h, nofun⟩⟩ : _ ↔ _).trans (search_iff localedir domain all l _ s r)

/-- `find`: None for the directory is the default one; the languages; all of them expanded, each result once; then `all`; and the search up to the
first 'C'. -/
def FindIs (domain localedir : V) (languages : Given V) (all : V) (s : σ) (r : Py Found × σ) : Prop :=
  ∃ dir, (localedir = W.none → dir = W.defaultDir) ∧ (localedir ≠ W.none → dir = localedir) ∧
  ∃ m, LangsIs W languages s m ∧ Then m r fun l s => ∃ m, AllIs W l s m ∧ Then m r fun ne s => Then (W.truth all s) r fun a s =>
    SearchIs W dir domain all (if a then some [] else none) ((firsts ne).takeWhile (· ≠ cs "C")) s r
theorem find_iff (domain localedir : V) (languages : Given V) (all : V) (s : σ) (r : Py Found × σ) :
    FindIs W domain localedir languages all s r ↔ r = find W domain localedir languages all s := by
  unfold FindIs
  simp only [langs_iff, all_iff, exists_eq_left, search_iff]
  have dir : ∀ Q : V → Prop, (∃ dir, (localedir = W.none → dir = W.defaultDir) ∧ (localedir ≠ W.none → dir = localedir) ∧ Q dir) ↔
      Q (if localedir = W.none then W.defaultDir else localedir) := by
    intro Q
    by_cases c : localedir = W.none
    · rw [ite_eq_left c]; exact ⟨fun ⟨_, h, _, q⟩ => h c ▸ q, fun q => ⟨_, fun _ => rfl, fun h => absurd c h, q⟩⟩
    · rw [ite_eq_right c]; exact ⟨fun ⟨_, _, h, q⟩ => h c ▸ q, fun q => ⟨_, fun h => absurd h c, fun _ => rfl, q⟩⟩
  rw [dir]
  unfold find
  generalize (if localedir = W.none then W.defaultDir else localedir) = d
  refine then_iff fun l s => ?_
  have e : (nelangs W [] l >>= fun ne => (do let a ← W.truth all; search W d domain all (if a then some [] else none) ne : EM σ Found)) s =
      (l.foldr (fun l k => (do let a ← expandLang W l; let b ← k; pure (a ++ b) : EM σ (List Str))) (pure []) >>= fun ne =>
        (do let a ← W.truth all; search W d domain all (if a then some [] else none) (firsts ne) : EM σ Found)) s := by
    rw [bind_run, nelangs_run, bind_run, bind_run]
    rcases (l.foldr (fun l k => (do let a ← expandLang W l; let b ← k; pure (a ++ b) : EM σ (List Str))) (pure [])) s with ⟨_ | ne, s⟩
    · rfl
    · show (do let a ← W.truth all; search W d domain all (if a then some [] else none) (addNew [] ne) : EM σ Found) s = _
      rw [addNew_eq, List.nil_append, List.filter_eq_self.2 (by simp)]
  show _ ↔ r = (nelangs W [] l >>= fun ne => (do let a ← W.truth all; search W d domain all (if a then some [] else none) ne : EM σ Found)) s
  rw [e]
  exact then_iff fun _ _ => then_iff fun _ _ => Iff.rfl

/-! ### `translation` -/

/-- A file that is not in the cache: opened, read by the class; what is in the cache by now stays there and is taken, else the new object is put
there; the file is closed, whatever happens, and an exception of that is the outcome. -/
def LoadIs (cls : V) (p key : Str) (s : σ) (r : Py V × σ) : Prop := Then (W.open_ p s) r fun fp s =>
  (∀ e s', W.make cls fp s = (.error e, s') → Then (W.close fp s') r fun _ s => r = (.error e, s)) ∧
  (∀ t s', W.make cls fp s = (.ok t, s') →
    (∀ t', W.cached s' cls key = some t' → Then (W.close fp s') r fun _ s => r = (.ok t', s)) ∧
    (W.cached s' cls key = none → Then (W.close fp (W.store cls key t s')) r fun _ s => r = (.ok t, s)))
theorem close_iff {α β : Type} {m : Py β × σ} {r : Py α × σ} {x : Py α} : Then m r (fun _ s => r = (x, s)) ↔ r = match m with
    | (.error e, s) => (.error e, s) | (.ok _, s) => (x, s) := by
  rcases m with ⟨e | u, s⟩
  · exact ⟨fun h => h.1 e s rfl, fun h => ⟨by rintro _ _ ⟨⟩; exact h, nofun⟩⟩
  · exact ⟨fun h => h.2 u s rfl, fun h => ⟨nofun, by rintro _ _ ⟨⟩; exact h⟩⟩
omit [DecidableEq V] in
theorem load_iff (cls : V) (p key : Str) (s : σ) (r : Py V × σ) : LoadIs W cls p key s r ↔ r = load W cls p key s := by
  refine then_iff fun fp s => ?_
  dsimp only
  rcases W.make cls fp s with ⟨e | t, s'⟩
  · refine (⟨fun h => h.1 e s' rfl, fun h => ⟨by rintro _ _ ⟨⟩; exact h, nofun⟩⟩ : _ ↔ _).trans (close_iff.trans ?_)
    dsimp only
    rcases W.close fp s' with ⟨_ | _, _⟩ <;> exact Iff.rfl
  · refine (⟨fun h => h.2 t s' rfl, fun h => ⟨nofun, by rintro _ _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans ?_
    dsimp only
    rcases W.cached s' cls key with _ | t'
    · refine (⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ : _ ↔ _).trans (close_iff.trans ?_)
      dsimp only
      rcases W.close fp _ with ⟨_ | _, _⟩ <;> exact Iff.rfl
    · refine (⟨fun h => h.1 t' rfl, fun h => ⟨by rintro _ ⟨⟩; exact h, nofun⟩⟩ : _ ↔ _).trans (close_iff.trans ?_)
      dsimp only
      rcases W.close fp _ with ⟨_ | _, _⟩ <;> exact Iff.rfl
/-- One file: the object that the cache has for the class and the absolute path, if it is not None, else as `LoadIs`; and a copy of it. -/
def OneIs (cls : V) (p : Str) (s : σ) (r : Py V × σ) : Prop := Then (W.abspath p s) r fun key s => ∃ m,
  (∀ t, W.cached s cls key = some t → t ≠ W.none → m = (.ok t, s)) ∧ (W.cached s cls key = none ∨ W.cached s cls key = some W.none → LoadIs W cls p key s m) ∧
  Then m r fun t s => r = W.copy t s
theorem one_iff' (cls : V) (p : Str) (s : σ) (r : Py V × σ) : OneIs W cls p s r ↔ r = one W cls p s := by
  refine then_iff fun key s => ?_
  simp only [load_iff]
  have e : ∀ m : Py V × σ, ((∀ t, W.cached s cls key = some t → t ≠ W.none → m = (.ok t, s)) ∧
      (W.cached s cls key = none ∨ W.cached s cls key = some W.none → m = load W cls p key s)) ↔
      m = (match W.cached s cls key with | some t => if t ≠ W.none then (.ok t, s) else load W cls p key s | none => load W cls p key s) := by
    intro m
    rcases W.cached s cls key with _ | t
    · exact ⟨fun h => h.2 (.inl rfl), fun h => ⟨nofun, fun _ => h⟩⟩
    · by_cases c : t = W.none
      · dsimp only
        rw [ite_eq_right (fun h => h c)]
        exact ⟨fun h => h.2 (.inr (c ▸ rfl)), fun h => ⟨fun _ e h => by cases e; exact absurd c h, fun _ => h⟩⟩
      · dsimp only
        rw [ite_eq_left c]
        exact ⟨fun h => h.1 t rfl c, fun h => ⟨fun _ e _ => by cases e; exact h, fun h => by rcases h with h | h <;> cases h; exact absurd rfl c⟩⟩
  simp only [← and_assoc, e, exists_eq_left]
  exact then_iff (m := fun s => match W.cached s cls key with | some t => if t ≠ W.none then (.ok t, s) else load W cls p key s | none => load W cls p key s)
    fun _ _ => Iff.rfl
/-- The files, `result` being what is found by then: None gives way to the copy of the file, whatever that is, also None again; any other object
gets the copy as a fallback and stays. At the end `result`. -/
def FilesIs (cls : V) : V → List Str → σ → Py V × σ → Prop
  | result, [], s, r => r = (.ok result, s)
  | result, p :: l, s, r => ∃ m, OneIs W cls p s m ∧ Then m r fun t s =>
    (result = W.none → FilesIs cls t l s r) ∧ (result ≠ W.none → Then (W.addFallback result t s) r fun _ s => FilesIs cls result l s r)
theorem files_iff (cls : V) : ∀ (l : List Str) (result : V) (s : σ) (r : Py V × σ), FilesIs W cls result l s r ↔ r = chain W cls result l s
  | [], _, _, _ => Iff.rfl
  | p :: l, result, s, r => by
    unfold FilesIs
    simp only [one_iff', exists_eq_left]
    exact then_iff fun t s => prop_iff (files_iff cls l t s r) (then_iff fun _ s => files_iff cls l result s r)
/-- `translation`: the files are what `find(domain, localedir, languages, all=True)` gives. -/
def TranslationIs (find : FindOp σ V) (domain localedir languages cls fallback : V) (s : σ) (r : Py V × σ) : Prop :=
  ∃ c, (cls = W.none → c = W.gnu) ∧ (cls ≠ W.none → c = cls) ∧ Then (find domain localedir languages true s) r fun l s =>
    (l = [] → Then (W.truth fallback s) r fun b s => (b = true → r = W.null s) ∧
      (b = false → r = (.error (.named "FileNotFoundError" "~[Errno 2] No translation file found for domain"), s))) ∧
    (l ≠ [] → FilesIs W c W.none l s r)
theorem translation_iff (find : FindOp σ V) (domain localedir languages cls fallback : V) (s : σ) (r : Py V × σ) :
    TranslationIs W find domain localedir languages cls fallback s r ↔ r = translationOf W find domain localedir languages cls fallback s := by
  unfold TranslationIs
  simp only [files_iff]
  have dir : ∀ Q : V → Prop, (∃ c, (cls = W.none → c = W.gnu) ∧ (cls ≠ W.none → c = cls) ∧ Q c) ↔ Q (if cls = W.none then W.gnu else cls) := by
    intro Q
    by_cases c : cls = W.none
    · rw [ite_eq_left c]; exact ⟨fun ⟨_, h, _, q⟩ => h c ▸ q, fun q => ⟨_, fun _ => rfl, fun h => absurd c h, q⟩⟩
    · rw [ite_eq_right c]; exact ⟨fun ⟨_, _, h, q⟩ => h c ▸ q, fun q => ⟨_, fun h => absurd h c, fun _ => rfl, q⟩⟩
  rw [dir]
  unfold translationOf
  generalize (if cls = W.none then W.gnu else cls) = c
  refine then_iff fun l s => ?_
  exact prop_iff (then_iff fun _ _ => bool_iff Iff.rfl Iff.rfl) Iff.rfl

/-- With a true `all`, a `find` that does not raise gives a list, if the truth of `all` does not change: so `find` is a `FindOp`. And without files
there is None or an empty list, never a path. -/
def FindAllLaw : Prop := ∀ (σ V : Type) [DecidableEq V] (W : World σ V) (domain localedir all : V) (languages : Given V) (s s' : σ) (x : Found),
  find W domain localedir languages all s = (.ok x, s') →
  ((∀ t, W.truth all t = (.ok true, t)) → ∃ l, x = .files l) ∧ ((∀ t, W.truth all t = (.ok false, t)) → x = .none ∨ ∃ p, x = .file p)
theorem bind_ok {α β : Type} {m : EM σ α} {f : α → EM σ β} {s s' : σ} {b : β} (h : (m >>= f) s = (.ok b, s')) : ∃ a s1, m s = (.ok a, s1) ∧ f a s1 = (.ok b, s') := by
  rw [bind_run] at h
  cases q : m s with
  | mk x s1 => rw [q] at h; cases x with
    | error => cases h
    | ok a => exact ⟨a, s1, rfl, h⟩
omit [DecidableEq V] in
theorem search_true (localedir domain all : V) (h : ∀ t, W.truth all t = (.ok true, t)) : ∀ (l r : List Str) (s s' : σ) (x : Found),
    search W localedir domain all (some r) l s = (.ok x, s') → ∃ l, x = .files l
  | [], r, s, s', x, e => by cases e; exact ⟨_, rfl⟩
  | lang :: l, r, s, s', x, e => by
    unfold search at e
    by_cases c : lang = cs "C"
    · rw [ite_eq_left c] at e; cases e; exact ⟨_, rfl⟩
    · rw [ite_eq_right c] at e
      obtain ⟨p, s1, _, e⟩ := bind_ok e
      obtain ⟨b, s2, _, e⟩ := bind_ok e
      cases b
      · exact search_true localedir domain all h l r s2 s' x e
      · obtain ⟨a, s3, q, e⟩ := bind_ok e
        rw [h] at q; cases q
        exact search_true localedir domain all h l (r ++ [p]) _ s' x e
omit [DecidableEq V] in
theorem search_false (localedir domain all : V) (h : ∀ t, W.truth all t = (.ok false, t)) : ∀ (l : List Str) (s s' : σ) (x : Found),
    search W localedir domain all none l s = (.ok x, s') → x = .none ∨ ∃ p, x = .file p
  | [], s, s', x, e => by cases e; exact .inl rfl
  | lang :: l, s, s', x, e => by
    unfold search at e
    by_cases c : lang = cs "C"
    · rw [ite_eq_left c] at e; cases e; exact .inl rfl
    · rw [ite_eq_right c] at e
      obtain ⟨p, s1, _, e⟩ := bind_ok e
      obtain ⟨b, s2, _, e⟩ := bind_ok e
      cases b
      · exact search_false localedir domain all h l s2 s' x e
      · obtain ⟨a, s3, q, e⟩ := bind_ok e
        rw [h] at q; cases q
        cases e; exact .inr ⟨p, rfl⟩

/-- A file that is in the cache is not opened: the outcome is that of the copy. And after a file is read, the cache has the object that was used, if
closing the file leaves the cache alone. -/
def CacheLaw : Prop := ∀ (σ V : Type) [DecidableEq V] (W : World σ V) (cls : V) (p : Str) (s : σ),
  (∀ key s1 t, W.abspath p s = (.ok key, s1) → W.cached s1 cls key = some t → t ≠ W.none → one W cls p s = W.copy t s1) ∧
  (∀ key t s2, (∀ c k t s, W.cached s c k = none → W.cached (W.store c k t s) c k = some t) → (∀ fp s c k, W.cached (W.close fp s).2 c k = W.cached s c k) →
    load W cls p key s = (.ok t, s2) → W.cached s2 cls key = some t)
end
theorem findAllLaw_proven : FindAllLaw := by
  intro σ V _ W domain localedir all languages s s' x e
  unfold find at e
  generalize (if localedir = W.none then W.defaultDir else localedir) = d at e
  obtain ⟨l, s1, _, e⟩ := bind_ok e
  obtain ⟨ne, s2, _, e⟩ := bind_ok e
  obtain ⟨a, s3, q, e⟩ := bind_ok e
  constructor
  · intro h; rw [h] at q; cases q; exact search_true W d domain all h ne [] _ s' x e
  · intro h; rw [h] at q; cases q; exact search_false W d domain all h ne _ s' x e
theorem cacheLaw_proven : CacheLaw := by
  intro σ V _ W cls p s
  constructor
  · intro key s1 t h1 h2 h3
    refine ((one_iff' W cls p s _).1 ⟨fun _ _ h => (by rw [h1] at h; cases h), ?_⟩).symm
    intro k s' h
    rw [h1] at h; cases h
    exact ⟨(.ok t, s1), fun t' h _ => by rw [h2] at h; cases h; rfl, fun h => by rcases h with h | h <;> rw [h2] at h <;> cases h; exact absurd rfl h3,
      nofun, by rintro _ _ ⟨⟩; rfl⟩
  · intro key t s2 hs hc h
    have h := (load_iff W cls p key s _).2 h.symm
    rcases q : W.open_ p s with ⟨e | fp, s1⟩
    · have := h.1 e s1 q; cases this
    have h := h.2 fp s1 q
    rcases q : W.make cls fp s1 with ⟨e | t1, s3⟩
    · have h := h.1 e s3 q
      rcases q : W.close fp s3 with ⟨e' | u, s4⟩
      · have := h.1 e' s4 q; cases this
      · have := h.2 u s4 q; cases this
    have h := h.2 t1 s3 q
    rcases c : W.cached s3 cls key with _ | t'
    · have h := h.2 c
      rcases q : W.close fp (W.store cls key t1 s3) with ⟨e' | u, s4⟩
      · have := h.1 e' s4 q; cases this
      · have h := h.2 u s4 q; cases h
        have := hc fp (W.store cls key t s3) cls key
        rw [q] at this
        exact this.trans (hs _ _ _ _ c)
    · have h := h.1 t' c
      rcases q : W.close fp s3 with ⟨e' | u, s4⟩
      · have := h.1 e' s4 q; cases this
      · have h := h.2 u s4 q; cases h
        have := hc fp s3 cls key
        rw [q] at this
        exact this.trans c

/-! ### The rows -/

open Tape (Val exc shows typeName)
structure LS where
  tape : List (Except Nat Val)
  log : List String := []
  cache : List ((Val × Str) × Val) := []

def op (line : String) : EM LS Val := fun s =>
  let s := { s with log := line :: s.log }
  match s.tape with
  | [] => (.ok .none, s)
  | .ok v :: t => (.ok v, { s with tape := t })
  | .error k :: t => (.error (exc k), { s with tape := t })
def asStr (d : String) : Val → Str | .str s => cs s | _ => cs d
def truth : Val → EM LS Bool
  | .none => pure false | .int n => pure (n ≠ 0) | .str s => pure (s ≠ "")
  | .obj k => do match ← op s!"bool S{k}" with | .int n => pure (n % 2 = 1) | _ => pure true
/-- A scripted world. A result that has to be a str is one. -/
def world : World LS Val where
  none := .none
  truth := truth
  normalize l := do pure (asStr "en_US.UTF-8@x" (← op s!"normalize {l.show}"))
  str s := .str (ofStr s)
  environ n := do match ← op s!"environ {ofStr n}" with | .str s => pure (some (cs s)) | _ => pure none
  defaultDir := .str "DEF"
  join a l d := do pure (asStr s!"/{ofStr l}" (← op s!"join {a.show} {ofStr l} {d.show}"))
  exist p := do match ← op s!"exists {ofStr p}" with | .none => pure false | .int 0 => pure false | _ => pure true
  abspath p := do pure (asStr s!"/abs{ofStr p}" (← op s!"abspath {ofStr p}"))
  gnu := .str "GNU"
  null := op "NullTranslations"
  cached s c k := s.cache.lookup (c, k)
  store c k t s := { s with cache := ((c, k), t) :: s.cache }
  open_ p := op s!"open {ofStr p}"
  make c f := op s!"{c.show}({f.show})"
  close f := do let _ ← op s!"close {f.show}"; pure ()
  copy t := do match ← op s!"copy {t.show}" with | .none => pure .none | v => pure (Tape.asObj v)
  addFallback a b := do let _ ← op s!"{a.show}.add_fallback({b.show})"; pure ()

def view {A : Type} (r : Py A × LS) : (A ⊕ String) × List String × List ((Val × Str) × Val) :=
  ((match r.1 with | .ok a => .inl a | .error e => .inr (e.className ++ e.message)), r.2.log, r.2.cache)

def IsExpand (f : {σ V : Type} → World σ V → V → EM σ (List Str)) : Prop :=
  ∀ (σ V : Type) (W : World σ V) a s r, ExpandLangIs W a s r ↔ r = f W a s
theorem not_expand {f : {σ V : Type} → World σ V → V → EM σ (List Str)} (t : List (Except Nat Val))
    (h : view (f world .none { tape := t }) ≠ view (expandLang world .none { tape := t })) : ¬ IsExpand f := fun hf =>
  h (congrArg view ((expandLang_iff world .none _ _).1 ((hf _ _ world .none { tape := t } _).2 rfl)))
/-- Wrong ways: from the shortest; only the locale and its language; the marks in another order. -/
def ExpandRow : Prop := IsExpand expandLang ∧ ¬ IsExpand (fun W a => do pure (← expandLang W a).reverse) ∧
  ¬ IsExpand (fun W a => do let l ← expandLang W a; pure (l.take 1 ++ l.drop (l.length - 1))) ∧
  ¬ IsExpand (fun W a => do
    let x ← W.normalize a
    let (x, c) := cut 46 x
    let (l, t) := cut 95 x
    pure ((opts t).flatMap fun t => (opts c).map fun c => l ++ t ++ c)) ∧
  ¬ IsExpand (fun W a => do let l ← expandLang W a; pure (l.filter (46 ∉ ·)))
theorem expandRow_proven : ExpandRow :=
  ⟨fun _ _ W a s r => expandLang_iff W a s r, not_expand [] (by decide +kernel), not_expand [] (by decide +kernel), not_expand [] (by decide +kernel),
    not_expand [] (by decide +kernel)⟩

abbrev FindFn := {σ V : Type} → [DecidableEq V] → World σ V → V → V → Given V → V → EM σ Found
def IsFind (f : FindFn) : Prop := ∀ (σ V : Type) [DecidableEq V] (W : World σ V) d l ls a s r, FindIs W d l ls a s r ↔ r = f W d l ls a s
theorem not_find {f : FindFn} (ls : Given Val) (a : Val) (t : List (Except Nat Val))
    (h : view (f world (.obj 0) .none ls a { tape := t }) ≠ view (find world (.obj 0) .none ls a { tape := t })) : ¬ IsFind f := fun hf =>
  h (congrArg view ((find_iff world (.obj 0) .none ls a _ _).1 ((hf _ _ world (.obj 0) .none ls a { tape := t } _).2 rfl)))
/-- Wrong ways: a str is one language; 'C' is skipped and does not end the search; the variables after the first are read; None stays the directory; the languages are not
expanded; a language is tried as often as it comes. -/
def FindRow : Prop := IsFind find ∧
  ¬ IsFind (fun W d l ls a => find W d l (match ls with | .str s => .list [W.str s] | ls => ls) a) ∧
  ¬ IsFind (fun W d l ls a => do
    let l := if l = W.none then W.defaultDir else l
    let ne ← nelangs W [] (← langs W ls)
    let b ← W.truth a
    search W l d a (if b then some [] else none) (ne.filter (· ≠ cs "C"))) ∧
  ¬ IsFind (fun W d l ls a => do
    if ls = .none then do for v in envars do let _ ← W.environ v
    find W d l ls a) ∧
  ¬ IsFind (fun W d l ls a => find { W with defaultDir := W.none } d l ls a) ∧
  ¬ IsFind (fun W d l ls a => find { W with normalize := fun v => do pure ((← W.normalize v).takeWhile (· ≠ 64)) } d l ls a) ∧
  ¬ IsFind (fun W d l ls a => do
    let l := if l = W.none then W.defaultDir else l
    let ne ← (← langs W ls).foldlM (fun acc x => do pure (acc ++ (← expandLang W x))) []
    let b ← W.truth a
    search W l d a (if b then some [] else none) ne)
theorem findRow_proven : FindRow :=
  ⟨fun _ _ _ W d l ls a s r => find_iff W d l ls a s r,
    not_find (.str (cs "de")) .none [] (by decide +kernel),
    not_find (.list [.none, .none]) .none [.ok (.str "C"), .ok (.str "de")] (by decide +kernel),
    not_find .none .none [] (by decide +kernel), not_find (.list [.none]) .none [] (by decide +kernel), not_find (.list [.none]) .none [] (by decide +kernel),
    not_find (.list [.none, .none]) .none [.ok (.str "de"), .ok (.str "de")] (by decide +kernel)⟩

abbrev TransFn := {σ V : Type} → [DecidableEq V] → World σ V → FindOp σ V → V → V → V → V → V → EM σ V
def IsTrans (f : TransFn) : Prop := ∀ (σ V : Type) [DecidableEq V] (W : World σ V) fd d l ls c b s r, TranslationIs W fd d l ls c b s r ↔ r = f W fd d l ls c b s
/-- A `find` that writes its arguments to the log, and takes the number of files from the tape. -/
def findLog : FindOp LS Val := fun d l ls all => do
  match ← op s!"find {d.show} {l.show} {ls.show} {all}" with
  | .int n => pure ((List.range n.toNat).map fun i => cs s!"/{i}")
  | _ => pure []
theorem not_trans {f : TransFn} (b : Val) (t : List (Except Nat Val)) (c : List ((Val × Str) × Val))
    (h : view (f world findLog (.obj 1) (.obj 2) (.obj 3) .none b { tape := t, cache := c }) ≠
      view (translationOf world findLog (.obj 1) (.obj 2) (.obj 3) .none b { tape := t, cache := c })) : ¬ IsTrans f := fun hf =>
  h (congrArg view ((translation_iff world findLog (.obj 1) (.obj 2) (.obj 3) .none b _ _).1
    ((hf _ _ world findLog (.obj 1) (.obj 2) (.obj 3) .none b { tape := t, cache := c } _).2 rfl)))
/-- `result` is what the first file gives, also if that is None. -/
def firstStays {σ V : Type} [DecidableEq V] (W : World σ V) (fd : FindOp σ V) (d l ls c b : V) : EM σ V := do
  let c := if c = W.none then W.gnu else c
  match ← fd d l ls true with
  | [] => if ← W.truth b then W.null else raise notFound
  | p :: ps => do
    let t ← one W c p
    ps.foldlM (fun _ p => do W.addFallback t (← one W c p)) ()
    pure t
/-- Wrong ways: nothing is kept; the cached object itself is given; the first file only; NullTranslations whatever `fallback` is; the cache is not
asked; the directory, the languages or the domain lost on the way to `find`; `all` false; a None of the first file kept. -/
def TranslationRow : Prop := IsTrans translationOf ∧
  ¬ IsTrans (fun W fd => translationOf { W with store := fun _ _ _ s => s } fd) ∧
  ¬ IsTrans (fun W fd => translationOf { W with copy := pure } fd) ∧
  ¬ IsTrans (fun W fd => translationOf W fun d l ls a => do pure ((← fd d l ls a).take 1)) ∧
  ¬ IsTrans (fun W fd d l ls c b => do let fs ← fd d l ls true; if fs = [] then W.null else translationOf W (fun _ _ _ _ => pure fs) d l ls c b) ∧
  ¬ IsTrans (fun W fd => translationOf { W with cached := fun _ _ _ => none } fd) ∧
  ¬ IsTrans (fun W fd d _ ls => translationOf W fd d W.none ls) ∧ ¬ IsTrans (fun W fd d l _ => translationOf W fd d l W.none) ∧
  ¬ IsTrans (fun W fd _ => translationOf W fd W.none) ∧ ¬ IsTrans (fun W fd => translationOf W fun d l ls _ => fd d l ls false) ∧
  ¬ IsTrans firstStays
theorem translationRow_proven : TranslationRow :=
  ⟨fun _ _ _ W fd d l ls c b s r => translation_iff W fd d l ls c b s r, not_trans .none [.ok (.int 1)] [] (by decide +kernel),
    not_trans .none [.ok (.int 1), .ok .none, .ok .none, .ok .none, .ok .none, .ok (.obj 7)] [] (by decide +kernel),
    not_trans .none [.ok (.int 2)] [] (by decide +kernel), not_trans .none [] [] (by decide +kernel),
    not_trans .none [.ok (.int 1)] [((.str "GNU", cs "/abs/0"), .obj 5)] (by decide +kernel),
    not_trans .none [] [] (by decide +kernel), not_trans .none [] [] (by decide +kernel), not_trans .none [] [] (by decide +kernel), not_trans .none [] [] (by decide +kernel),
    not_trans .none [.ok (.int 2)] [] (by decide +kernel)⟩

end PyLean.CoreLibs.GettextMod.Locale
