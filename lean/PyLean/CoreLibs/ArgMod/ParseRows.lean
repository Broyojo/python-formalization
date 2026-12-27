import PyLean.CoreLibs.ArgMod.Rows

/-! The rows of the patterns, the options and the parse methods, and wrong functions for each of them. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-! ### Patterns -/

/-- The text for each `nargs`, for an option and for a positional. -/
def PatternE (g : NArgs → Bool → Except (String × PStr) String) : Prop :=
  g .one true = .ok "([A])" ∧ g .one false = .ok "(-*A-*)" ∧ g .opt true = .ok "(A?)" ∧ g .opt false = .ok "(-*A?-*)" ∧ g .star true = .ok "(A*)" ∧ g .star false = .ok "(-*[A-]*)" ∧
  g .plus true = .ok "(A+)" ∧ g .plus false = .ok "(-*A[A-]*)" ∧ (∀ o, g .rem o = .ok "(.*)") ∧ g .parser true = .ok "(A[AO]*)" ∧ g .parser false = .ok "(-*A[-AO]*)" ∧
  g .sup true = .ok "()" ∧ g .sup false = .ok "(-*)" ∧ (∀ n : Int, g (.num n) true = .ok ("([AO]{" ++ toString n ++ "})") ∧ g (.num n) false = .ok ("((?:-*A){" ++ toString n ++ "}-*)")) ∧
  ∀ o, ∃ t, g .bad o = .error ("TypeError", t)
/-- `_match_argument`: the length of the best match of the pattern. -/
def MatchE (g : ∀ U : Type, Act U → List L → Option Nat) : Prop := ∀ (U : Type) (a : Act U) (l : List L),
  match items a.nargs (decide (a.opts ≠ [])) with
  | none => g U a l = none
  | some is => ∃ r, Best is l r ∧ g U a l = r.map List.sum
/-- What the ArgumentError says that is expected. -/
def expected : NArgs → PStr
  | .one => cs "expected one argument"
  | .opt => cs "expected at most one argument"
  | .plus => cs "expected at least one argument"
  | .star => cs "expected * arguments"
  | .rem => cs "expected ... arguments"
  | .parser => cs "expected A... arguments"
  | .sup => cs "expected ==SUPPRESS== arguments"
  | .num n => cs "expected " ++ cs (toString n) ++ cs (if n = 1 then " argument" else " arguments")
  | .bad => []
/-- `_match_argument` with its exceptions: an `nargs` that is no int is a TypeError, before anything is matched; else the best match counts, and without one it is an ArgumentError of the action with the text for its `nargs`. Nothing changes but by the name of the action. -/
def MatchArgE (g : ∀ (ω U : Type) [DecidableEq U] (_ : World ω U), Act U → List L → M ω U Nat) : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (a : Act U) (l : List L) (s : St ω U),
  if a.nargs = .bad then g ω U W a l s = (.error (.py "TypeError" (cs "~%d format: a real number is required")), s)
  else match items a.nargs (decide (a.opts ≠ [])) with
    | none => ErrorIs W a (expected a.nargs) s (g ω U W a l s)
    | some is => ∃ r, Best is l r ∧ match r with
      | some r => g ω U W a l s = (.ok r.sum, s)
      | none => ErrorIs W a (expected a.nargs) s (g ω U W a l s)
def PartialE (g : ∀ U : Type, List (Act U) → List L → List Nat) : Prop := ∀ (U : Type) (acts : List (Act U)) (l : List L), PartialIs acts l (g U acts l)
theorem patternE : PatternE nargsPattern := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨_, rfl⟩⟩
theorem matchE : MatchE (fun _ => matchArgument) := by
  intro U a l
  dsimp only
  unfold matchArgument
  cases items a.nargs (decide (a.opts ≠ [])) with
  | none => rfl
  | some is => exact ⟨_, runs_best is l, rfl⟩
theorem expected_eq (n : NArgs) : nargsError n = expected n := by
  cases n with
  | num n => unfold nargsError expected intText; by_cases h : n = 1 <;> simp [h] <;> decide
  | _ => decide +kernel
theorem errorIs_iff {ω U α : Type} [DecidableEq U] (W : World ω U) (a : Act U) (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) α) : ErrorIs W a t s R ↔ R = argError W a t s :=
  (error_iff W a t s R fun v s => R = (.ok v, s)).trans (then_last ..)
theorem matchArgE : MatchArgE fun _ _ _ => matchArg := by
  intro ω U _ W a l s
  by_cases h : a.nargs = .bad
  · rw [if_pos h]; dsimp only; unfold matchArg; rw [if_pos h]; rfl
  · rw [if_neg h]
    have bad (hm : matchArgument a l = none) : ErrorIs W a (expected a.nargs) s (matchArg W a l s) := by
      unfold matchArg; rw [if_neg h, hm]; dsimp only; rw [expected_eq]
      exact (errorIs_iff W a (expected a.nargs) s _).2 rfl
    cases hi : items a.nargs (decide (a.opts ≠ [])) with
    | none => exact bad (by unfold matchArgument; rw [hi]; rfl)
    | some is =>
      refine ⟨runs is l, runs_best is l, ?_⟩
      have e : matchArgument a l = (runs is l).map List.sum := by unfold matchArgument; rw [hi]; rfl
      cases hr : runs is l with
      | none => exact bad (by rw [e, hr]; rfl)
      | some r => dsimp only; unfold matchArg; rw [if_neg h, e, hr]; rfl
/-- There is one best match of a sequence of patterns, and one number of actions from the front that has any, so there is one answer. -/
theorem partial_unique {U : Type} (acts : List (Act U)) (l : List L) (r : List Nat) (h : PartialIs acts l r) : r = matchPartial acts l acts.length := by
  rcases h with ⟨h1, h2⟩ | ⟨n, gs, ns, h1, h2, h3, h4, h5, h6⟩ <;> rcases partial_law acts l with ⟨g1, g2⟩ | ⟨n', gs', ns', g1, g2, g3, g4, g5, g6⟩
  · rw [h1, g1]
  · exact absurd g5.1 (h2 n' g1 g2 gs' g4 ns')
  · exact absurd h5.1 (g2 n h1 h2 gs h4 ns)
  · have : n = n' := by
      rcases Nat.lt_trichotomy n n' with h | h | h
      · exact absurd g5.1 (h3 n' h g2 gs' g4 ns')
      · exact h
      · exact absurd h5.1 (g3 n h h2 gs h4 ns)
    subst this
    rw [h4] at g4; cases g4
    have := (best_iff _ _ _).1 h5; have g := (best_iff _ _ _).1 g5
    rw [← g] at this; cases this
    rw [h6, g6]
def PatternRow : Prop := PatternE nargsPattern ∧ (MatchE (fun _ => matchArgument) ∧ MatchArgE fun _ _ _ => matchArg) ∧ OptionCount ∧ PartialE (fun _ acts l => matchPartial acts l acts.length) ∧
  (∀ (U : Type) (acts : List (Act U)) (l : List L) (r : List Nat), PartialIs acts l r ↔ r = matchPartial acts l acts.length) ∧
  ∀ (U : Type) (acts : List (Act U)) (l : List L), (matchPartial acts l acts.length).length ≤ acts.length ∧ (matchPartial acts l acts.length).sum ≤ l.length
theorem patternRow_proven : PatternRow := ⟨patternE, ⟨matchE, matchArgE⟩, optionCount, fun _ acts l => partial_law acts l, fun _ acts l r => ⟨partial_unique acts l r, fun h => h ▸ partial_law acts l⟩, fun _ acts l => partial_bound acts l⟩
def posN (n : NArgs) : Act Nat := { posA with nargs := n }
/-- Wrong patterns: the same text for an option as for a positional; `[A]` where 3.15 has `[AO]` for a number; `(A*)` for `'+'`. -/
theorem patternWrong : ¬ PatternE (fun n _ => nargsPattern n false) ∧ ¬ PatternE (fun n o => match n with | .num k => .ok (if o then "([A]{" ++ toString k ++ "})" else "((?:-*A){" ++ toString k ++ "}-*)") | n => nargsPattern n o) ∧
    ¬ PatternE (fun n o => nargsPattern (if n = .plus then .star else n) o) :=
  ⟨fun h => absurd (Except.ok.inj h.1) (by decide +kernel), fun h => absurd (Except.ok.inj (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2).1) (by decide +kernel), fun h => absurd (Except.ok.inj h.2.2.2.2.2.2.1) (by decide +kernel)⟩
theorem match_other (g : ∀ U : Type, Act U → List L → Option Nat) (a : Act Nat) (l : List L) (h : g Nat a l ≠ matchArgument a l) : ¬ MatchE g := by
  intro H
  have h1 := H Nat a l; have h2 := matchE Nat a l
  dsimp only at h1 h2
  cases e : items a.nargs (decide (a.opts ≠ [])) with
  | none => rw [e] at h1 h2; exact h (h1.trans h2.symm)
  | some is =>
    rw [e] at h1 h2
    obtain ⟨r, a1, a2⟩ := h1; obtain ⟨r', b1, b2⟩ := h2
    rw [(best_iff ..).1 a1] at a2; rw [(best_iff ..).1 b1] at b2
    exact h (a2.trans b2.symm)
/-- Wrong: all plain arguments whatever `nargs` is; the shortest match; an option is the same as a positional. -/
theorem matchWrong : ¬ MatchE (fun _ _ l => some (lead [.A] l)) ∧ ¬ MatchE (fun _ a l => match a.nargs with | .star => some 0 | _ => matchArgument a l) ∧ ¬ MatchE (fun _ a l => matchArgument { a with opts := [] } l) :=
  ⟨match_other _ optA [.A, .A] (by decide +kernel), match_other _ { optA with nargs := .star } [.A] (by decide +kernel), match_other _ optA [.A, .D] (by decide +kernel)⟩
/-- Wrong: always the text for one argument; a TypeError for a match that fails; no TypeError for a bad `nargs`; the error has no name; no match gives 0. -/
theorem matchArgWrong : ¬ MatchArgE (fun _ _ _ W a l => match matchArgument a l with | some n => pure n | none => if a.nargs = .bad then matchArg W a l else argError W a (cs "expected one argument")) ∧
    ¬ MatchArgE (fun _ _ _ W a l => match matchArgument a l with | some n => pure n | none => matchArg W { a with nargs := .bad } l) ∧
    ¬ MatchArgE (fun _ _ _ W a l => match matchArgument a l with | some n => pure n | none => argError W a (expected a.nargs)) ∧
    ¬ MatchArgE (fun _ _ _ W a l => match matchArgument a l with | some n => pure n | none => if a.nargs = .bad then matchArg W a l else raise (.arg none (expected a.nargs))) ∧
    ¬ MatchArgE (fun _ _ _ W a l => match matchArgument a l with | some n => pure n | none => if a.nargs = .bad then matchArg W a l else pure 0) := by
  have key (g : ∀ (ω U : Type) [DecidableEq U] (_ : World ω U), Act U → List L → M ω U Nat) (hg : see (fun n => [n]) (g Log Nat T { optA with nargs := .plus } [] e0) ≠ see (fun n => [n]) (matchArg T { optA with nargs := .plus } [] e0)) : ¬ MatchArgE g := by
    intro H
    have h := H Log Nat T { optA with nargs := .plus } [] e0
    rw [if_neg (by decide)] at h
    obtain ⟨r, h1, h2⟩ := h
    have hr : r = none := by
      rw [(best_iff _ _ _).1 h1]; decide +kernel
    subst hr
    refine hg (congrArg (see fun n => [n]) ?_)
    exact (errorIs_iff T { optA with nargs := .plus } (expected .plus) e0 _).1 h2
  refine ⟨key _ (by decide +kernel), key _ (by decide +kernel), fun H => ?_, key _ (by decide +kernel), key _ (by decide +kernel)⟩
  exact absurd (congrArg (see fun n => [n]) (H Log Nat T { optA with nargs := .bad } [] e0)) (by decide +kernel)
/-- Wrong: each action alone, the first one takes all it can; the counts of all or nothing; the empty ones at the end are kept before an option, or go always. -/
theorem partialWrong : ¬ PartialE (fun _ acts l => match acts with | [] => [] | a :: _ => (matchArgument a l).toList) ∧ ¬ PartialE (fun _ acts l => (matchAll acts l).getD []) ∧
    ¬ PartialE (fun _ acts l => ((acts.mapM fun a => items a.nargs (decide (a.opts ≠ []))).bind fun gs => (runs gs.flatten l).map (groups gs)).getD []) ∧ ¬ PartialE (fun _ acts l => trim (matchPartial acts l acts.length)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (partial_unique _ _ _ (h Nat [posN .star, posN .one] [.A, .A])) (by decide +kernel)
  · exact absurd (partial_unique _ _ _ (h Nat [posN .one, posN .one] [.A])) (by decide +kernel)
  · exact absurd (partial_unique _ _ _ (h Nat [posN .star] [.O])) (by decide +kernel)
  · exact absurd (partial_unique _ _ _ (h Nat [posN .star] [])) (by decide +kernel)

/-! ### Options -/

abbrev Opts := ∀ ω U : Type, World ω U → Parser U → PStr → Except (Exc U) (Option (List (Tup U)))
def TuplesE (g : ∀ U : Type, Parser U → PStr → Except (Exc U) (List (Tup U))) : Prop := ∀ (U : Type) (P : Parser U) (s : PStr),
  (∀ r, (∃ c d rest, s = c :: d :: rest ∧ c ∈ P.chars) → (TuplesAre P s r ↔ g U P s = .ok r)) ∧
  (s = [] → g U P s = .error (.py "IndexError" (cs "string index out of range"))) ∧ (∀ c rest, s = c :: rest → c ∉ P.chars → g U P s = .error (.arg none (cs "unexpected option string: " ++ s))) ∧
  ∀ c, s = [c] → c ∈ P.chars → g U P s = .error (.py "IndexError" (cs "string index out of range"))
def OptionalE (g : Opts) : Prop := ∀ (ω U : Type) (W : World ω U) (P : Parser U) (s : PStr) r, OptionalIs W P s r ↔ g ω U W P s = .ok r
def OptionRow : Prop := TuplesE (fun _ => optionTuples) ∧ OptionalE (fun _ _ => parseOptional)
theorem optionRow_proven : OptionRow := ⟨fun _ P s => ⟨fun r h => tuples_iff P s r h, tuples_other P s⟩, fun _ _ W P s r => optional_iff W P s r⟩
def P1 : Parser Nat := { acts := [optA, { optA with id := 1, opts := [cs "--foo", cs "-f"] }, { optA with id := 2, opts := [cs "--fob"] }], optMap := [(cs "-x", optA), (cs "--foo", { optA with id := 1, opts := [cs "--foo", cs "-f"] }), (cs "-f", { optA with id := 1, opts := [cs "--foo", cs "-f"] }), (cs "--fob", { optA with id := 2, opts := [cs "--fob"] })] }
def seeT (t : Tup Nat) : List Nat := (match t.act with | none => 0 | some a => a.id + 1) :: t.os.length :: t.os ++ (match t.sep with | none => [0] | some s => 1 :: s) ++ (match t.expl with | none => [0] | some s => 1 :: s)
def seeO (r : Except (Exc Nat) (Option (List (Tup Nat)))) : List (List Nat) ⊕ Exc Nat ⊕ Unit := match r with
  | .ok (some l) => .inl (l.map seeT)
  | .ok none => .inr (.inr ())
  | .error e => .inr (.inl e)
theorem optional_other (g : Opts) (P : Parser Nat) (s : PStr) (h : seeO (g _ _ T P s) ≠ seeO (parseOptional T P s)) (h2 : ∃ r, parseOptional T P s = .ok r) : ¬ OptionalE g := by
  intro H
  obtain ⟨r, hr⟩ := h2
  exact h (by rw [(H _ _ T P s r).1 ((optional_iff T P s r).2 hr), hr])
theorem optional_ok {ω U : Type} (W : World ω U) (P : Parser U) (s : PStr) : ∃ r, parseOptional W P s = .ok r := by
  unfold parseOptional
  cases s with
  | nil => exact ⟨_, rfl⟩
  | cons c rest =>
    dsimp only
    by_cases hc : c ∉ P.chars
    · rw [if_pos hc]; exact ⟨_, rfl⟩
    rw [if_neg hc]
    cases P.optMap.lookup (c :: rest) with
    | some a => exact ⟨_, rfl⟩
    | none =>
      cases rest with
      | nil => exact ⟨_, rfl⟩
      | cons d rest =>
        have : ∃ ts, optionTuples P (c :: d :: rest) = .ok ts := by
          unfold optionTuples; dsimp only; rw [if_neg hc]; split <;> exact ⟨_, rfl⟩
        obtain ⟨ts, h⟩ := this
        rw [h]
        have last : ∃ r, (match (.ok ts : Except (Exc U) (List (Tup U))) with
            | .error e => .error e
            | .ok (t :: ts) => .ok (some (t :: ts))
            | .ok [] => if negNumber W (c :: d :: rest) ∧ P.neg = false then .ok none else if 32 ∈ c :: d :: rest then .ok none else .ok (some [⟨none, c :: d :: rest, none, none⟩]) : Except (Exc U) (Option (List (Tup U)))) = .ok r := by
          cases ts with
          | cons t ts => exact ⟨_, rfl⟩
          | nil => dsimp only; split
                   · exact ⟨_, rfl⟩
                   · split <;> exact ⟨_, rfl⟩
        have hr : ¬ d :: rest = [] := by simp
        dsimp only
        rw [if_neg hr]
        cases (partEq (c :: d :: rest)).2 with
        | none => exact last
        | some e => cases P.optMap.lookup (partEq (c :: d :: rest)).1 with
          | none => exact last
          | some a => exact ⟨_, rfl⟩
/-- Wrong: every word with a prefix character is one unknown option if it is no option string; an abbreviation is read although it is off; a negative number is always an option; a word with a space is one too; an abbreviation goes before the exact option. -/
theorem optionalWrong : ¬ OptionalE (fun _ _ _ P s => match P.optMap.lookup s with | some a => .ok (some [⟨some a, s, none, none⟩]) | none => .ok (some [⟨none, s, none, none⟩])) ∧
    ¬ OptionalE (fun _ _ W P s => parseOptional W { P with abbrev_ := true } s) ∧ ¬ OptionalE (fun _ _ W P s => parseOptional W { P with neg := true } s) ∧
    ¬ OptionalE (fun _ _ W P s => if 32 ∈ s then .ok none else parseOptional W P s) ∧ ¬ OptionalE (fun _ _ W P s => parseOptional W { P with neg := false } s) :=
  ⟨optional_other _ P1 (cs "--fo") (by decide +kernel) (optional_ok ..), optional_other _ { P1 with abbrev_ := false } (cs "--fo") (by decide +kernel) (optional_ok ..),
   optional_other _ P1 (cs "-1") (by decide +kernel) (optional_ok ..), optional_other _ P1 (cs "--foo=a b") (by decide +kernel) (optional_ok ..), optional_other _ { P1 with neg := true } (cs "-1") (by decide +kernel) (optional_ok ..)⟩
def seeL (r : Except (Exc Nat) (List (Tup Nat))) : List (List Nat) ⊕ Exc Nat := match r with
  | .ok l => .inl (l.map seeT)
  | .error e => .inr e
theorem tuples_wrong (g : ∀ U : Type, Parser U → PStr → Except (Exc U) (List (Tup U))) (P : Parser Nat) (c d : Nat) (rest : PStr) (hc : c ∈ P.chars) (h : seeL (g _ P (c :: d :: rest)) ≠ seeL (optionTuples P (c :: d :: rest))) : ¬ TuplesE g := by
  intro H
  have hr : ∃ r, optionTuples P (c :: d :: rest) = .ok r := by
    unfold optionTuples; dsimp only; rw [if_neg (not_not_intro hc)]; split <;> exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hr
  have h1 := ((H Nat P (c :: d :: rest)).1 r ⟨c, d, rest, rfl, hc⟩).1 ((tuples_iff P _ r ⟨c, d, rest, rfl, hc⟩).2 hr)
  exact h (by rw [h1, hr])
/-- Wrong: none at all; the option strings that begin with the whole word, the `=` too; the first one only; an exact short option without what comes after it. -/
theorem tuplesWrong : ¬ TuplesE (fun _ _ _ => .ok []) ∧ ¬ TuplesE (fun _ P s => .ok (P.optMap.filterMap fun q => if s.isPrefixOf q.1 then some ⟨some q.2, q.1, none, none⟩ else none)) ∧
    ¬ TuplesE (fun _ P s => (optionTuples P s).map fun l => l.take 1) ∧ ¬ TuplesE (fun _ P s => (optionTuples P s).map fun l => l.map fun t => { t with sep := none }) :=
  ⟨tuples_wrong _ P1 45 45 (cs "fo") (by decide) (by decide +kernel), tuples_wrong _ P1 45 45 (cs "fo=1") (by decide) (by decide +kernel), tuples_wrong _ P1 45 45 (cs "fo") (by decide) (by decide +kernel),
   tuples_wrong _ P1 45 120 (cs "1") (by decide) (by decide +kernel)⟩

/-! ### `_parse_known_args` -/

/-- The letters of the arguments before a `--`: the interpretation of each, in order; the first one that raises ends it. -/
def LettersE (g : ∀ ω U : Type, World ω U → Parser U → List PStr → Except (Exc U) (List (Tok U))) : Prop := ∀ (ω U : Type) (W : World ω U) (P : Parser U) (l m : List PStr), [45, 45] ∉ l →
  ∃ f : PStr → Tok U, (∀ s ∈ l, ∃ r, OptionalIs W P s r ∧ f s = match r with | none => ⟨s, .A, []⟩ | some ts => ⟨s, .O, ts⟩) ∧ g ω U W P l = .ok (l.map f) ∧
    g ω U W P (l ++ [45, 45] :: m) = .ok (l.map f ++ ⟨[45, 45], .D, []⟩ :: m.map fun s => ⟨s, .A, []⟩)
theorem lettersE : LettersE (fun _ _ => classify) := by
  intro ω U W P l m hl
  dsimp only
  let f : PStr → Tok U := fun s => match parseOptional W P s with | .ok (some ts) => ⟨s, .O, ts⟩ | _ => ⟨s, .A, []⟩
  have h1 : ∀ l : List PStr, [45, 45] ∉ l → classify W P l = .ok (l.map f) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s l ih =>
      intro h
      simp only [List.mem_cons, not_or] at h
      unfold classify
      rw [if_neg fun e => h.1 e.symm, ih h.2]
      obtain ⟨r, hr⟩ := optional_ok W P s
      have hf : f s = match r with | none => ⟨s, .A, []⟩ | some ts => ⟨s, .O, ts⟩ := by
        show (match parseOptional W P s with | .ok (some ts) => (⟨s, .O, ts⟩ : Tok U) | _ => ⟨s, .A, []⟩) = _
        cases r <;> simp only [hr]
      rw [hr, List.map_cons, hf]; cases r <;> rfl
  refine ⟨f, fun s _ => ?_, h1 l hl, by rw [dashesLaw ω U W P l m hl, h1 l hl]; rfl⟩
  obtain ⟨r, hr⟩ := optional_ok W P s
  refine ⟨r, (optional_iff ..).2 hr, ?_⟩
  show (match parseOptional W P s with | .ok (some ts) => (⟨s, .O, ts⟩ : Tok U) | _ => ⟨s, .A, []⟩) = _
  cases r <;> simp only [hr]
/-- The plan: the rules of the loop, with the positionals of the parser. The extras are those of the pieces, in order. With `intermixed`, if there was no error, the positionals then take from all that is loose, and what they take is no extra. -/
def PlanIs {U : Type} (P : Parser U) (mixed : Bool) (l : List (Tok U)) (r : Plan U × List PStr) : Prop := ∃ q, LoopIs P mixed (positionals P) l q ∧
  if mixed = true ∧ q.2.isNone = true then
    let p := planPositionals (positionals P) (looseOf q.1)
    r = ((q.1 ++ p.1, none), extrasMixed q.1 ((looseOf q.1).length - p.2.1.length))
  else r = (q, extras q.1)
theorem plan_iff {U : Type} (P : Parser U) (mixed : Bool) (l : List (Tok U)) (r : Plan U × List PStr) : PlanIs P mixed l r ↔ r = plan P mixed l := by
  unfold PlanIs plan
  constructor
  · rintro ⟨q, h, g⟩
    rw [loop_iff P mixed (l.length + 1) _ l q (by omega)] at h; subst h
    dsimp only; split at g
    · next e => rw [if_pos e]; exact g
    · next e => rw [if_neg e]; exact g
  · rintro rfl
    refine ⟨_, (loop_iff P mixed (l.length + 1) _ l _ (by omega)).2 rfl, ?_⟩
    dsimp only; split <;> rfl
def ParseRow : Prop := LettersE (fun _ _ => classify) ∧ (∀ (U : Type) (P : Parser U) (mixed : Bool) (l : List (Tok U)) r, PlanIs P mixed l r ↔ r = plan P mixed l) ∧
  (∀ (U : Type) (P : Parser U) (w : PStr) (ts : List (Tup U)) (l : List (Tok U)) r, OptionPieceIs P w ts l r ↔ r = planOptional P w ts l) ∧
  ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (P : Parser U) (sub : Sub ω U), InnerE W P sub (parseInner W P sub) ∧ FilesE W P (readFiles W P)
theorem parseRow_proven : ParseRow := ⟨lettersE, fun _ => plan_iff, fun _ P w ts l r => optionPiece_iff P w ts l r, fun _ _ _ W P sub => ⟨innerE W P sub, filesE W P⟩⟩
def P2 : Parser Nat := { P1 with acts := P1.acts ++ [{ posA with id := 7, dest := cs "p", required := true }] }
abbrev Inner := Parser Nat → Nat → Bool → List PStr → M Log Nat (List PStr)
def wrongInner (check : Seen → Parser Nat → M Log Nat Unit) (f : List PStr → List PStr) (g : Plan Nat × List PStr → Plan Nat × List PStr) : Inner := fun P _ b args => match classify T P (f args) with
  | .error e => raise e
  | .ok l => do
    let r ← execute T P subT (g (plan P b l)).1
    check r P
    pure (g (plan P b l)).2
def checks (r : Seen) (P : Parser Nat) : M Log Nat Unit := do
  requireAll T P r
  requireGroups T r P.mutex
def group2 : Parser Nat := { P1 with mutex := [⟨true, P1.acts⟩] }
/-- Wrong: the required actions are not checked; nor the required groups; a `--` is dropped before the options are read; the error of the plan comes before the actions in front of it; the extras are lost; no exclusive groups; positionals between options as without `intermixed`. -/
theorem innerWrong : (¬ ∀ P, InnerE T P subT (wrongInner (fun _ _ => pure ()) id id P)) ∧ (¬ ∀ P, InnerE T P subT (wrongInner (fun r P => requireAll T P r) id id P)) ∧
    (¬ ∀ P, InnerE T P subT (wrongInner checks (·.filter (· ≠ [45, 45])) id P)) ∧ (¬ ∀ P, InnerE T P subT (wrongInner checks id (fun p => if p.1.2.isSome then (([], p.1.2), p.2) else p) P)) ∧
    (¬ ∀ P, InnerE T P subT (wrongInner checks id (fun p => (p.1, [])) P)) ∧ (¬ ∀ P, InnerE T P subT (fun d b l => parseInner T { P with mutex := [] } subT d b l)) ∧
    (¬ ∀ P, InnerE T P subT (fun d _ l => parseInner T P subT d false l)) :=
  ⟨fun h => other (innerE T P2 subT 5 false []) e0 (see texts) (by decide +kernel) (h P2 _ _ _), fun h => other (innerE T group2 subT 5 false []) e0 (see texts) (by decide +kernel) (h group2 _ _ _),
   fun h => other (innerE T P2 subT 5 false [[45, 45], cs "-x"]) e0 (see texts) (by decide +kernel) (h P2 _ _ _), fun h => other (innerE T P2 subT 5 false [cs "-x", cs "1", cs "-x"]) e0 (see texts) (by decide +kernel) (h P2 _ _ _),
   fun h => other (innerE T P2 subT 5 false [cs "a", cs "b"]) e0 (see texts) (by decide +kernel) (h P2 _ _ _), fun h => other (innerE T group2 subT 5 false [cs "-x", cs "a", cs "-f", cs "b"]) e0 (see texts) (by decide +kernel) (h group2 _ _ _),
   fun h => other (innerE T { P2 with acts := [{ posA with id := 7, dest := cs "p", nargs := .star }, optA] } subT 5 true [cs "a", cs "-x", cs "1", cs "b"]) e0 (see texts) (by decide +kernel) (h _ _ _ _)⟩
/-- Wrong: the arguments stay as they are; the file is not closed; the arguments from a file are not read again; an OSError passes. -/
theorem filesWrong : ¬ FilesE T P1 (fun _ _ l => pure l) ∧ ¬ FilesE T P1 (fun c d l => match l with | [_ :: n] => run (T.openLines n) | _ => readFiles T P1 c d l) ∧
    ¬ FilesE T P1 (fun c d l => match l with
      | [_ :: n] => do
        let r ← run (T.openLines n)
        let r ← mapX (fun s => run (T.convert 0 s)) r
        run (T.close n)
        pure r.flatten
      | _ => readFiles T P1 c d l) ∧
    ¬ FilesE T P1 (fun c d l => match l with | [_ :: n] => (if n = cs "no" then raise (.py "OSError" (cs "gone")) else readFiles T P1 c d l) | _ => readFiles T P1 c d l) :=
  ⟨fun h => other (filesE T P1 [64] 2 [cs "@f"]) e0 (see texts) (by decide +kernel) (h _ _ _), fun h => other (filesE T P1 [64] 2 [cs "@f"]) e0 (see texts) (by decide +kernel) (h _ _ _),
   fun h => other (filesE T P1 [64] 2 [cs "@f"]) e0 (see texts) (by decide +kernel) (h _ _ _), fun h => other (filesE T P1 [64] 2 [cs "@no"]) e0 (see texts) (by decide +kernel) (h _ _ _)⟩

/-! ### The methods -/

def MethodRow : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (P : Parser U) (sub : Sub ω U), Known2E W P sub (parseKnown2 W P sub) ∧ KnownE W P sub (parseKnown W P sub) ∧ MixedE W P sub (parseKnownIntermixed W P sub) ∧
  ArgsE W P sub (parseArgs W P sub) ∧ MixedArgsE W P sub (parseIntermixed W P sub)
theorem methodRow_proven : MethodRow := fun _ _ _ W P sub => ⟨known2E W P sub, knownE W P sub, mixedE W P sub, argsE W P sub, mixedArgsE W P sub⟩
def P3 : Parser Nat := { P1 with defaults := [(cs "z", .int 1)], acts := P1.acts.map fun a => { a with dflt := .int 2 } }
def soft : Parser Nat := { P3 with exitOnError := false }
def restP : Parser Nat := { acts := [posN .rem] }
/-- A state in which a subparser has left extras. -/
def e2 : St Log Nat := { unrec := some [cs "u"], ext := [] }
abbrev Known := Parser Nat → Nat → Option (List PStr) → Bool → M Log Nat (List PStr)
def bare : Known := fun P d l b => parseInner T P subT d b (l.getD [])
def quiet : Known := fun P d l b => tryX (parseKnown2 T { P with exitOnError := false } subT d l b) fun _ => some (pure (l.getD []))
def keeps : Known := fun P d l b => do
  let s ← peek
  let r ← parseKnown2 T P subT d l b
  change fun t => { t with unrec := s.unrec }
  pure r
/-- Wrong: no defaults; no call of `error`; an ArgumentError although `exit_on_error` is set; the extras of the subparsers stay in the namespace; `sys.argv` is not asked for. -/
theorem known2Wrong : (¬ ∀ P, Known2E T P subT (bare P)) ∧ (¬ ∀ P, Known2E T P subT (quiet P)) ∧ (¬ ∀ P, Known2E T P subT (fun d l b => parseKnown2 T { P with exitOnError := false } subT d l b)) ∧
    (¬ ∀ P, Known2E T P subT (keeps P)) ∧ (¬ ∀ P, Known2E T P subT (fun d l b => parseKnown2 T P subT d (some (l.getD [])) b)) :=
  ⟨fun h => other (known2E T P3 subT 2 (some []) false) e0 (see texts) (by decide +kernel) (h P3 _ _ _), fun h => other (known2E T P3 subT 2 (some [cs "-x"]) false) e0 (see texts) (by decide +kernel) (h P3 _ _ _),
   fun h => other (known2E T P3 subT 2 (some [cs "-x"]) false) e0 (see texts) (by decide +kernel) (h P3 _ _ _), fun h => other (known2E T P3 subT 2 (some []) false) e2 (see texts) (by decide +kernel) (h P3 _ _ _),
   fun h => other (known2E T P3 subT 2 none false) e0 (see texts) (by decide +kernel) (h P3 _ _ _)⟩
theorem knownWrong : (¬ ∀ P, KnownE T P subT (fun d l => bare P d l false)) ∧ (¬ ∀ P, KnownE T P subT (fun d l => quiet P d l false)) ∧ (¬ ∀ P, KnownE T P subT (fun d l => parseKnown2 T P subT d l true)) :=
  ⟨fun h => other (knownE T P3 subT 2 (some [])) e0 (see texts) (by decide +kernel) (h P3 _ _), fun h => other (knownE T P3 subT 2 (some [cs "-x"])) e0 (see texts) (by decide +kernel) (h P3 _ _),
   fun h => other (knownE T { P2 with acts := [{ posA with id := 7, dest := cs "p", nargs := .star }, optA] } subT 2 (some [cs "a", cs "-x", cs "1", cs "b"])) e0 (see texts) (by decide +kernel) (h _ _ _)⟩
/-- Wrong: no TypeError for `'...'`; the TypeError after the defaults are set; the positionals as in `parse_known_args`. -/
theorem mixedWrong : (¬ ∀ P, MixedE T P subT (fun d l => parseKnown2 T P subT d l true)) ∧
    (¬ ∀ P, MixedE T P subT (fun d l => do
      change fun s => { s with ns := startNs P s.ns }
      parseKnownIntermixed T P subT d l)) ∧ (¬ ∀ P, MixedE T P subT (fun d l => parseKnown2 T P subT d l false)) :=
  ⟨fun h => other (mixedE T restP subT 2 (some [])) e0 (see texts) (by decide +kernel) (h restP _ _), fun h => other (mixedE T restP subT 2 (some [])) e0 (see texts) (by decide +kernel) (h restP _ _),
   fun h => other (mixedE T { P2 with acts := [{ posA with id := 7, dest := cs "p", nargs := .star }, optA] } subT 2 (some [cs "a", cs "-x", cs "1", cs "b"])) e0 (see texts) (by decide +kernel) (h _ _ _)⟩
/-- Wrong: extras are no error; they are an ArgumentError although `exit_on_error` is set; they go to `error` although it is not. -/
theorem argsWrong : (¬ ∀ P, ArgsE T P subT (fun d l => do let _ ← parseKnown T P subT d l)) ∧ (¬ ∀ P, ArgsE T P subT (fun d l => do noExtras T { P with exitOnError := false } (← parseKnown T P subT d l))) ∧
    (¬ ∀ P, ArgsE T P subT (fun d l => do noExtras T { P with exitOnError := true } (← parseKnown T P subT d l))) ∧ (¬ ∀ P, MixedArgsE T P subT (fun d l => do let _ ← parseKnownIntermixed T P subT d l)) ∧
    (¬ ∀ P, MixedArgsE T P subT (fun d l => do noExtras T { P with exitOnError := false } (← parseKnownIntermixed T P subT d l))) ∧
    (¬ ∀ P, MixedArgsE T P subT (fun d l => do noExtras T { P with exitOnError := true } (← parseKnownIntermixed T P subT d l))) ∧ ¬ ∀ P, MixedArgsE T P subT (fun d l => parseArgs T P subT d l) :=
  ⟨fun h => other (argsE T P3 subT 2 (some [cs "a"])) e0 (see unit) (by decide +kernel) (h P3 _ _), fun h => other (argsE T P3 subT 2 (some [cs "a"])) e0 (see unit) (by decide +kernel) (h P3 _ _),
   fun h => other (argsE T soft subT 2 (some [cs "a"])) e0 (see unit) (by decide +kernel) (h soft _ _), fun h => other (mixedArgsE T P3 subT 2 (some [cs "a"])) e0 (see unit) (by decide +kernel) (h P3 _ _),
   fun h => other (mixedArgsE T P3 subT 2 (some [cs "a"])) e0 (see unit) (by decide +kernel) (h P3 _ _), fun h => other (mixedArgsE T soft subT 2 (some [cs "a"])) e0 (see unit) (by decide +kernel) (h soft _ _),
   fun h => other (mixedArgsE T restP subT 2 (some [])) e0 (see unit) (by decide +kernel) (h restP _ _)⟩
end PyLean.CoreLibs.ArgMod
