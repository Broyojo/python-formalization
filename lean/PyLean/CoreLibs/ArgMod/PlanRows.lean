import PyLean.CoreLibs.ArgMod.PlanLaws

/-! The plan of `_parse_known_args`, said as rules: which piece comes next. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U : Type} (P : Parser U)

/-! ### `consume_optional` -/

/-- One option string with an explicit argument (or none), before the arguments `l`; `acc` are the actions from the same word before it. What an option takes is `OptionCount`. -/
inductive ChainIs (l : List (Tok U)) : List (Take U) → Act U → PStr → Bool → Option PStr → Except (Bad U) (Chain U) → Prop
  /-- No explicit argument: the arguments after the word, as many as the option takes. -/
  | follow (acc a os sep n) : matchArgument a (letters l) = some n → ChainIs l acc a os sep none (.ok ⟨acc ++ [⟨a, words (l.take n), some os⟩], none, n⟩)
  | followBad (acc a os sep) : matchArgument a (letters l) = none → ChainIs l acc a os sep none (.error (.act a (nargsError a.nargs)))
  /-- An option that takes one argument gets the explicit one; one that needs more is an error. -/
  | takes (acc a os sep e) : matchArgument a [.A] = some 1 → ChainIs l acc a os sep (some e) (.ok ⟨acc ++ [⟨a, [e], some os⟩], none, 0⟩)
  | mismatch (acc a os sep e) : matchArgument a [.A] = none → ChainIs l acc a os sep (some e) (.error (.act a (nargsError a.nargs)))
  /-- An option that takes none: an error, if it is a long one, or the explicit argument is empty, or came after a `=`, or begins with a prefix character. -/
  | ignored (acc a o0 o1 os sep e) : matchArgument a [.A] = some 0 → o1 ∈ P.chars ∨ e = [] ∨ sep = true ∨ (∃ c ∈ e.head?, c ∈ P.chars) → ChainIs l acc a (o0 :: o1 :: os) sep (some e) (.error (ignored a e))
  /-- An option string of one character is an IndexError. -/
  | short (acc a os sep e) : matchArgument a [.A] = some 0 → os.length < 2 → ChainIs l acc a os sep (some e) (.error (.exc (.py "IndexError" (cs "string index out of range"))))
  /-- Else the explicit argument is more short options: the first is unknown and goes to the extras with all after it, -/
  | unknown (acc a o0 o1 os c e) : matchArgument a [.A] = some 0 → o1 ∉ P.chars → c ∉ P.chars → P.optMap.lookup [o0, c] = none →
      ChainIs l acc a (o0 :: o1 :: os) false (some (c :: e)) (.ok ⟨acc ++ [⟨a, [], some (o0 :: o1 :: os)⟩], some (o0 :: c :: e), 0⟩)
  /-- or it is an option `b`, with what comes after it as its explicit argument, without a `=` in front. -/
  | next (acc a o0 o1 os c e b r) : matchArgument a [.A] = some 0 → o1 ∉ P.chars → c ∉ P.chars → P.optMap.lookup [o0, c] = some b →
      ChainIs l (acc ++ [⟨a, [], some (o0 :: o1 :: os)⟩]) b [o0, c] (decide (e.head? = some 61)) (if e = [] then none else if e.head? = some 61 then some e.tail else some e) r →
      ChainIs l acc a (o0 :: o1 :: os) false (some (c :: e)) r
theorem matchOne (a : Act U) (n : Nat) (h : matchArgument a [.A] = some n) : n = 0 ∨ n = 1 := by
  have := matchArgument_le a _ n h; simp at this; omega
theorem chainEnd_iff (l : List (Tok U)) (acc : List (Take U)) (a : Act U) (os : PStr) (sep : Bool) (r : Except (Bad U) (Chain U)) : ChainIs P l acc a os sep none r ↔ r = chainEnd l acc a os := by
  unfold chainEnd
  constructor
  · intro h
    cases h with
    | follow _ _ _ _ n h => rw [h]
    | followBad _ _ _ _ h => rw [h]
  · rintro rfl
    cases h : matchArgument a (letters l) with
    | none => exact .followBad _ _ _ _ h
    | some n => exact .follow _ _ _ _ n h
/-- What `chain` does with the text after a short option. -/
def goOn (l : List (Tok U)) (acc : List (Take U)) (b : Act U) (os : PStr) : PStr → Except (Bad U) (Chain U)
  | [] => chainEnd l acc b os
  | d :: e => if d = 61 then chain P l acc b os true e else chain P l acc b os false (d :: e)
theorem goOn_eq (l : List (Tok U)) (acc : List (Take U)) (b : Act U) (os e : PStr) : goOn P l acc b os e = (match e with
    | [] => chainEnd l acc b os
    | d :: e'' => if d = 61 then chain P l acc b os true e'' else chain P l acc b os false (d :: e'')) := by cases e <;> rfl
theorem chain_iff (l : List (Tok U)) : ∀ (n : Nat) (acc : List (Take U)) (a : Act U) (os : PStr) (sep : Bool) (e : PStr) (r : Except (Bad U) (Chain U)), e.length ≤ n →
    (ChainIs P l acc a os sep (some e) r ↔ r = chain P l acc a os sep e) := by
  intro n
  induction n with
  | zero =>
    intro acc a os sep e r he
    have : e = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold chain
    constructor
    · intro h
      cases h with
      | takes _ _ _ _ _ h => rw [h]; rfl
      | mismatch _ _ _ _ _ h => rw [h]
      | ignored _ _ _ _ _ _ _ h g => rw [h]; dsimp only; rw [if_pos rfl]; split <;> rfl
      | short _ _ _ _ _ h g =>
        rw [h]; dsimp only; rw [if_pos rfl]
        split
        · simp only [List.length_cons] at g; omega
        · rfl
    · rintro rfl
      cases h : matchArgument a [.A] with
      | none => exact .mismatch _ _ _ _ _ h
      | some k =>
        dsimp only
        rcases matchOne a k h with rfl | rfl
        · rw [if_pos rfl]
          split
          · split
            · exact .ignored _ _ _ _ _ _ _ h (.inr (.inl rfl))
            · exact .ignored _ _ _ _ _ _ _ h (.inr (.inl rfl))
          · next hos =>
            refine .short _ _ _ _ _ h ?_
            rcases os with _ | ⟨x, _ | ⟨y, os⟩⟩
            · simp
            · simp
            · exact absurd rfl (hos x y os)
        · exact .takes _ _ _ _ _ h
  | succ n ih =>
    intro acc a os sep e r he
    cases e with
    | nil => exact (by
        have := ih acc a os sep [] r (by simp)
        exact this)
    | cons c e =>
      have step : ∀ acc b o0 r, (ChainIs P l acc b [o0, c] (decide (e.head? = some 61)) (if e = [] then none else if e.head? = some 61 then some e.tail else some e) r ↔
          r = goOn P l acc b [o0, c] e) := by
        intro acc b o0 r
        unfold goOn
        cases e with
        | nil => exact chainEnd_iff P l acc b _ _ r
        | cons d e =>
          simp only [List.length_cons] at he
          by_cases hd : d = 61
          · subst hd; simpa using ih acc b [o0, c] true e r (by omega)
          · have : ¬ some d = some 61 := by simpa using hd
            simp only [List.head?_cons, this, decide_false, reduceCtorEq, ite_false, if_neg hd]
            exact ih acc b [o0, c] false (d :: e) r (by simp only [List.length_cons]; omega)
      unfold chain
      constructor
      · intro h
        cases h with
        | takes _ _ _ _ _ h => rw [h]; rfl
        | mismatch _ _ _ _ _ h => rw [h]
        | ignored _ _ _ _ _ _ _ h g =>
          rw [h]; dsimp only; rw [if_pos rfl]
          split
          · rfl
          · next g1 =>
            rw [if_pos]
            rcases g with g | g | g | ⟨x, g, g2⟩
            · exact absurd g g1
            · cases g
            · exact .inl g
            · cases g; exact .inr g2
        | short _ _ _ _ _ h g =>
          rw [h]; dsimp only; rw [if_pos rfl]
          split
          · simp only [List.length_cons] at g; omega
          · rfl
        | unknown _ _ _ _ _ _ _ h h1 h2 h3 =>
          rw [h]; dsimp only; rw [if_pos rfl, if_neg h1, if_neg (by simpa using h2), h3]
        | next _ _ _ _ _ _ _ b _ h h1 h2 h3 h4 =>
          rw [h]; dsimp only; rw [if_pos rfl, if_neg h1, if_neg (by simpa using h2), h3]
          dsimp only; exact ((step ..).1 h4).trans (goOn_eq ..)
      · rintro rfl
        cases h : matchArgument a [.A] with
        | none => exact .mismatch _ _ _ _ _ h
        | some k =>
          dsimp only
          rcases matchOne a k h with rfl | rfl
          · rw [if_pos rfl]
            split
            · next o0 o1 os' =>
              split
              · next g => exact .ignored _ _ _ _ _ _ _ h (.inl g)
              · next g =>
                split
                · next g2 => exact .ignored _ _ _ _ _ _ _ h (g2.elim (fun x => .inr (.inr (.inl x))) fun x => .inr (.inr (.inr ⟨c, rfl, x⟩)))
                · next g2 =>
                  have hs : sep = false := by simpa using fun x => g2 (.inl x)
                  have hc : c ∉ P.chars := fun x => g2 (.inr x)
                  subst hs
                  cases h3 : P.optMap.lookup [o0, c] with
                  | none => exact .unknown _ _ _ _ _ _ _ h g hc h3
                  | some b => exact .next _ _ _ _ _ _ _ b _ h g hc h3 ((step ..).2 (goOn_eq ..).symm)
            · next hos =>
              refine .short _ _ _ _ _ h ?_
              rcases os with _ | ⟨x, _ | ⟨y, os⟩⟩
              · simp
              · simp
              · exact absurd rfl (hos x y os)
          · exact .takes _ _ _ _ _ h

/-- `consume_optional` for the word `w` with its interpretations: more than one is the error 'ambiguous option', with the word and all option strings; an unknown option goes to the extras; else the actions of
the word, with the arguments after it that they take. -/
def OptionPieceIs (w : PStr) (ts : List (Tup U)) (l : List (Tok U)) (r : Except (Bad U) (Piece U × Nat)) : Prop :=
  match ts with
  | [⟨none, _, _, _⟩] => r = .ok (.opt w [] [] (some w), 0)
  | [⟨some a, os, sep, ex⟩] => ∃ c, ChainIs P l [] a os (decide (sep = some [61])) ex c ∧ r = match c with
    | .error e => .error e
    | .ok c => .ok (.opt w (l.take c.used) c.takes c.extra, c.used)
  | ts => r = .error (.none (cs "ambiguous option: " ++ w ++ cs " could match " ++ join (cs ", ") (ts.map (·.os))))
theorem optionPiece_iff (w : PStr) (ts : List (Tup U)) (l : List (Tok U)) (r : Except (Bad U) (Piece U × Nat)) : OptionPieceIs P w ts l r ↔ r = planOptional P w ts l := by
  unfold OptionPieceIs planOptional
  split
  · exact Iff.rfl
  · next a os sep ex =>
    dsimp only
    cases ex with
    | none =>
      dsimp only
      constructor
      · rintro ⟨c, h, rfl⟩; rw [chainEnd_iff] at h; subst h; rfl
      · rintro rfl; exact ⟨_, (chainEnd_iff ..).2 rfl, rfl⟩
    | some e =>
      dsimp only
      constructor
      · rintro ⟨c, h, rfl⟩; rw [chain_iff P l _ _ _ _ _ _ _ (Nat.le_refl _)] at h; subst h; rfl
      · rintro rfl; exact ⟨_, (chain_iff P l _ _ _ _ _ _ _ (Nat.le_refl _)).2 rfl, rfl⟩
  · next h1 h2 =>
    split
    · exact absurd rfl (h1 _ _ _)
    · exact absurd rfl (h2 _ _ _ _)
    · exact Iff.rfl

/-! ### The loop -/

/-- The plain arguments in front of the next option. -/
def Front (l front : List (Tok U)) (t : Tok U) (rest : List (Tok U)) : Prop := l = front ++ t :: rest ∧ (∀ x ∈ front, x.l ≠ .O) ∧ t.l = .O
/-- The rules of the loop: `acts` are the positionals that are left, `l` the arguments that are left. -/
inductive LoopIs (mixed : Bool) : List (Act U) → List (Tok U) → Plan U → Prop
  /-- No option is left: the positionals take what they can, and the rest is extra; with `intermixed` all is kept for later. -/
  | last (acts l) : (∀ t ∈ l, t.l ≠ .O) → mixed = false → LoopIs mixed acts l ((planPositionals acts l).1 ++ [.loose (planPositionals acts l).2.1], none)
  | lastMixed (acts l) : (∀ t ∈ l, t.l ≠ .O) → mixed = true → LoopIs mixed acts l ([.loose l], none)
  /-- Plain arguments are in front of the next option, and the positionals take some: they may take options too. -/
  | front (acts l front t rest q) : Front l front t rest → front ≠ [] → mixed = false → (planPositionals acts l).2.1.length < l.length →
      LoopIs mixed (planPositionals acts l).2.2 (planPositionals acts l).2.1 q → LoopIs mixed acts l (before (planPositionals acts l).1 q)
  /-- There are none, or no positional takes any of them: they are extra, and the option is next. A positional that matched without an argument is done, also then. -/
  | option (acts l front t rest p n q) : Front l front t rest → front = [] ∨ mixed = true ∨ ¬ (planPositionals acts l).2.1.length < l.length →
      planOptional P t.str t.tups rest = .ok (p, n) → LoopIs mixed (if front ≠ [] ∧ mixed = false then (planPositionals acts l).2.2 else acts) (rest.drop n) q →
      LoopIs mixed acts l (before ((if front ≠ [] ∧ mixed = false then (planPositionals acts l).1 else []) ++ (if front ≠ [] then [.loose front] else []) ++ [p]) q)
  | bad (acts l front t rest e) : Front l front t rest → front = [] ∨ mixed = true ∨ ¬ (planPositionals acts l).2.1.length < l.length →
      planOptional P t.str t.tups rest = .error e →
      LoopIs mixed acts l ((if front ≠ [] ∧ mixed = false then (planPositionals acts l).1 else []) ++ (if front ≠ [] then [.loose front] else []), some e)
theorem takeWhile_true {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), x ∈ l.takeWhile p → p x = true
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · next e =>
      rcases List.mem_cons.1 h with rfl | h
      · exact e
      · exact takeWhile_true p l x h
    · cases h
theorem dropWhile_nil {α : Type} (p : α → Bool) : ∀ (l : List α), l.dropWhile p = [] ↔ ∀ x ∈ l, p x = true
  | [] => by simp
  | a :: l => by
    rw [List.dropWhile_cons]
    split
    · next e => rw [dropWhile_nil p l]; simp [e]
    · next e => simp [e]
theorem front_iff (l front : List (Tok U)) (t : Tok U) (rest : List (Tok U)) :
    Front l front t rest ↔ (l.dropWhile fun t => decide (t.l ≠ .O)) = t :: rest ∧ (l.takeWhile fun t => decide (t.l ≠ .O)) = front := by
  constructor
  · rintro ⟨rfl, h1, h2⟩
    have hf : ∀ x ∈ front, decide (x.l ≠ .O) = true := fun x hx => by simpa using h1 x hx
    rw [List.dropWhile_append_of_pos hf, List.takeWhile_append_of_pos hf]
    simp [h2]
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, fun x hx => by simpa using takeWhile_true _ _ _ hx, ?_⟩
    · rw [← h1]; exact List.takeWhile_append_dropWhile.symm
    · have := List.head?_dropWhile_not (fun t : Tok U => decide (t.l ≠ .O)) l
      rw [h1] at this; simpa using this
theorem noOption_iff (l : List (Tok U)) : (∀ t ∈ l, t.l ≠ .O) ↔ (l.dropWhile fun t => decide (t.l ≠ .O)) = [] := by
  rw [dropWhile_nil]; simp
/-- The loop follows the rules, and nothing else does; how much fuel there is does not matter, if there is more than there are arguments. -/
theorem loop_iff (mixed : Bool) : ∀ (fuel : Nat) (acts : List (Act U)) (l : List (Tok U)) (p : Plan U), l.length < fuel → (LoopIs P mixed acts l p ↔ p = loop P mixed fuel acts l) := by
  intro fuel
  induction fuel with
  | zero => intro acts l p h; omega
  | succ fuel ih =>
    intro acts l p hl
    have cond : ∀ front : List (Tok U), (¬ (¬ mixed = true ∧ front ≠ [] ∧ (planPositionals acts l).2.1.length < l.length)) ↔ (front = [] ∨ mixed = true ∨ ¬ (planPositionals acts l).2.1.length < l.length) := by
      intro front
      by_cases h1 : front = [] <;> by_cases h2 : mixed = true <;> simp [h1, h2]
    have ifs : ∀ (front : List (Tok U)) {α : Type} (x y : α), (if ¬ mixed = true ∧ front ≠ [] then x else y) = (if front ≠ [] ∧ mixed = false then x else y) := by
      intro front α x y; cases mixed <;> simp
    unfold loop
    cases hd : l.dropWhile fun t => decide (t.l ≠ .O) with
    | nil =>
      have hno := (noOption_iff l).2 hd
      have nof : ∀ front t rest, ¬ Front l front t rest := by intro front t rest h; rw [front_iff, hd] at h; cases h.1
      dsimp only
      constructor
      · intro h
        cases h with
        | last _ _ _ h => rw [h]; rfl
        | lastMixed _ _ _ h => rw [h]; rfl
        | front _ _ _ _ _ _ h => exact absurd h (nof _ _ _)
        | option _ _ _ _ _ _ _ _ h => exact absurd h (nof _ _ _)
        | bad _ _ _ _ _ _ h => exact absurd h (nof _ _ _)
      · rintro rfl
        cases mixed with
        | true => exact .lastMixed _ _ hno rfl
        | false => exact .last _ _ hno rfl
    | cons t rest =>
      have hfr : Front l (l.takeWhile fun t => decide (t.l ≠ .O)) t rest := (front_iff ..).2 ⟨hd, rfl⟩
      have uniq : ∀ f t' r', Front l f t' r' → f = (l.takeWhile fun t => decide (t.l ≠ .O)) ∧ t' = t ∧ r' = rest := by
        intro f t' r' h; rw [front_iff, hd] at h; obtain ⟨h1, h2⟩ := h; cases h1; exact ⟨h2.symm, rfl, rfl⟩
      have nno : ¬ ∀ t ∈ l, t.l ≠ .O := by rw [noOption_iff, hd]; simp
      dsimp only
      generalize (l.takeWhile fun t => decide (t.l ≠ .O)) = front at hfr uniq ⊢
      have hlen := congrArg List.length hfr.1
      simp only [List.length_append, List.length_cons] at hlen
      have ihn : ∀ acts n p, (LoopIs P mixed acts (rest.drop n) p ↔ p = loop P mixed fuel acts (rest.drop n)) := fun acts n p => ih acts _ p (by simp only [List.length_drop]; omega)
      constructor
      · intro h
        cases h with
        | last _ _ h => exact absurd h nno
        | lastMixed _ _ h => exact absurd h nno
        | front _ _ f t' r' q h1 h2 h3 h4 h5 =>
          obtain ⟨rfl, rfl, rfl⟩ := uniq _ _ _ h1
          rw [if_pos ⟨by simp [h3], h2, h4⟩, ← (ih _ _ _ (by omega)).1 h5]
        | option _ _ f t' r' p n q h1 h2 h3 h4 =>
          obtain ⟨rfl, rfl, rfl⟩ := uniq _ _ _ h1
          rw [if_neg ((cond _).2 h2), h3]; dsimp only
          rw [ifs, ifs, ← (ihn _ _ _).1 h4]
        | bad _ _ f t' r' e h1 h2 h3 =>
          obtain ⟨rfl, rfl, rfl⟩ := uniq _ _ _ h1
          rw [if_neg ((cond _).2 h2), h3]; dsimp only; rw [ifs]
      · rintro rfl
        split
        · next h => exact .front _ _ _ _ _ _ hfr h.2.1 (by simpa using h.1) h.2.2 ((ih _ _ _ (by omega)).2 rfl)
        · next h =>
          rw [cond] at h
          cases hpo : planOptional P t.str t.tups rest with
          | error e => dsimp only; rw [ifs]; exact .bad _ _ _ _ _ _ hfr h hpo
          | ok q => obtain ⟨p, n⟩ := q; dsimp only; rw [ifs, ifs]; exact .option _ _ _ _ _ p n _ hfr h hpo ((ihn _ _ _).2 rfl)

/-! ### `-xyz` is `-x -y -z` -/

def Chain.after (acc : List (Take U)) (c : Chain U) : Chain U := { c with takes := acc ++ c.takes }
theorem chainEnd_acc (l : List (Tok U)) (acc : List (Take U)) (a : Act U) (os : PStr) : chainEnd l acc a os = (chainEnd l [] a os).map (Chain.after acc) := by
  unfold chainEnd; cases matchArgument a (letters l) <;> rfl
theorem chain_acc (l : List (Tok U)) : ∀ (n : Nat) (acc : List (Take U)) (a : Act U) (os : PStr) (sep : Bool) (e : PStr), e.length ≤ n → chain P l acc a os sep e = (chain P l [] a os sep e).map (Chain.after acc) := by
  have comp : ∀ (a b : List (Take U)) (x : Except (Bad U) (Chain U)), x.map (Chain.after (a ++ b)) = (x.map (Chain.after b)).map (Chain.after a) := by
    intro a b x; cases x <;> simp [Except.map, Chain.after]
  intro n
  induction n with
  | zero =>
    intro acc a os sep e he
    have : e = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold chain
    split
    · rfl
    · split
      · split
        · split <;> rfl
        · rfl
      · split <;> rfl
  | succ n ih =>
    intro acc a os sep e he
    unfold chain
    split
    · rfl
    · split
      · split
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · dsimp only
                split
                · simp [Except.map, Chain.after]
                · split
                  · rw [chainEnd_acc, chainEnd_acc l ([] ++ _), comp]; simp
                  · simp only [List.length_cons] at he
                    split
                    · rw [ih _ _ _ _ _ (by omega), ih ([] ++ _) _ _ _ _ (by omega), comp]; simp
                    · rw [ih _ _ _ _ _ (by simp only [List.length_cons]; omega), ih ([] ++ _) _ _ _ _ (by simp only [List.length_cons]; omega), comp]; simp
        · rfl
      · split <;> rfl
/-- What a short option gives with the text `v` right after it in the same word. -/
def shortOption (l : List (Tok U)) (b : Act U) (os v : PStr) : Except (Bad U) (Chain U) := match v with
  | [] => chainEnd l [] b os
  | d :: x => if d = 61 then chain P l [] b os true x else chain P l [] b os false (d :: x)
/-- Short options in one word: `-xyzV` gives the actions of `-x` and `-y`, which take no argument, and then exactly what `-zV` gives, errors too. `p` is the prefix character; no letter is a prefix character or, but for the
last, followed by a `=`. -/
def BundleLaw : Prop := ∀ (U : Type) (P : Parser U) (l : List (Tok U)) (p z : Nat) (b : Act U) (v : PStr) (x : Nat × Act U) (flags : List (Nat × Act U)),
  (∀ q ∈ x :: flags, q.1 ∉ P.chars ∧ q.1 ≠ 61 ∧ P.optMap.lookup [p, q.1] = some q.2 ∧ q.2.nargs = .num 0 ∧ q.2.opts ≠ []) → z ∉ P.chars → z ≠ 61 → P.optMap.lookup [p, z] = some b →
  chain P l [] x.2 [p, x.1] false (flags.map (·.1) ++ z :: v) = (shortOption P l b [p, z] v).map (Chain.after ((x :: flags).map fun q => ⟨q.2, [], some [p, q.1]⟩))
theorem bundleLaw : BundleLaw := by
  intro U P l p z b v x flags
  have zero : ∀ a : Act U, a.nargs = .num 0 → a.opts ≠ [] → matchArgument a [.A] = some 0 := by
    intro a h1 h2; have := optionCount U a [.A] h2; dsimp only at this; rw [this, h1]; simp
  have comp : ∀ (a b : List (Take U)) (x : Except (Bad U) (Chain U)), (x.map (Chain.after b)).map (Chain.after a) = x.map (Chain.after (a ++ b)) := by
    intro a b x; cases x <;> simp [Except.map, Chain.after]
  induction flags generalizing x with
  | nil =>
    intro h hz hz2 hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := h x (by simp)
    simp only [List.map_nil, List.nil_append]
    unfold chain
    rw [zero _ h4 h5]; dsimp only
    rw [if_pos rfl, if_neg h1, if_neg (by simpa using hz), hb]; dsimp only
    unfold shortOption
    cases v with
    | nil => dsimp only; rw [chainEnd_acc]; simp
    | cons d v =>
      dsimp only
      split
      · rw [chain_acc P l _ _ _ _ _ _ (Nat.le_refl _)]; simp
      · rw [chain_acc P l _ _ _ _ _ _ (Nat.le_refl _)]; simp
  | cons y flags ih =>
    intro h hz hz2 hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := h x (by simp)
    obtain ⟨g1, g2, g3, g4, g5⟩ := h y (by simp)
    have ih := ih y (fun q hq => h q (List.mem_cons_of_mem _ hq)) hz hz2 hb
    simp only [List.map_cons, List.cons_append]
    unfold chain
    rw [zero _ h4 h5]; dsimp only
    rw [if_pos rfl, if_neg h1, if_neg (by simpa using g1), g3]; dsimp only
    have hne : ∃ d r, flags.map (·.1) ++ z :: v = d :: r ∧ d ≠ 61 := by
      cases flags with
      | nil => exact ⟨z, v, rfl, hz2⟩
      | cons w fl => exact ⟨w.1, _, rfl, (h w (by simp)).2.1⟩
    obtain ⟨d, r, hr, hd⟩ := hne
    rw [hr] at ih ⊢
    dsimp only
    rw [if_neg hd, chain_acc P l _ _ _ _ _ _ (Nat.le_refl _), ih, comp]; simp

/-! ### The extras, and the two ways to parse -/

/-- The extras of an intermixed parse: the unknown options stay, and of the loose arguments the first `n` are gone. `n` ends in the piece `u`, at its place `k`. -/
theorem extrasMixed_cut : ∀ (a b : List (Piece U)) (u : List (Tok U)) (k : Nat), k ≤ u.length → (∀ p ∈ a, ∀ w t, p ≠ .pos w t) → (∀ p ∈ b, ∀ w t, p ≠ .pos w t) →
    extrasMixed (a ++ .loose u :: b) ((looseOf a).length + k) = (a.filterMap fun p => match p with | .opt _ _ _ e => e | _ => none) ++ words (u.drop k) ++ extras b := by
  have zero : ∀ b : List (Piece U), extrasMixed b 0 = extras b := by
    intro b
    induction b with
    | nil => rfl
    | cons p b ih => cases p <;> simp [extrasMixed, extras, ih]
  intro a b u k hk
  induction a with
  | nil =>
    intro _ _
    have : 0 + k - u.length = 0 := by omega
    simp only [List.nil_append, looseOf, List.length_nil, extrasMixed, this, zero, List.filterMap_nil]
    simp
  | cons p a ih =>
    intro ha hb
    have ih := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq)) hb
    cases p with
    | opt w x t e => cases e <;> simp [extrasMixed, looseOf, ih]
    | pos w t => exact absurd rfl (ha _ (by simp) w t)
    | loose x =>
      have e1 : (x ++ looseOf a).length + k - x.length = (looseOf a).length + k := by simp; omega
      have e2 : x.drop ((x ++ looseOf a).length + k) = [] := List.drop_eq_nil_of_le (by simp; omega)
      simp only [List.cons_append, looseOf, extrasMixed, e1, e2, ih]
      simp
/-- Every argument is used exactly once and in order: the pieces of a plan without an error are the arguments, cut in parts; each part belongs to one option with what it takes, to one positional, or to the extras.
With an error the parts before it are the arguments up to there. An intermixed parse has two rounds, and the second one cuts the loose arguments in the same way: positionals first, and then the extras. -/
def UseLaw : Prop := ∀ (U : Type) (P : Parser U) (l : List (Tok U)),
  (∃ rest, usedAll (plan P false l).1.1 ++ rest = words l ∧ ((plan P false l).1.2.isNone = true → rest = [])) ∧
  (∃ first second left, (plan P true l).1.1 = first ++ second ∧ (∃ rest, usedAll first ++ rest = words l ∧ ((plan P true l).1.2.isNone = true → rest = [])) ∧
    ((plan P true l).1.2.isNone = true → usedAll second ++ words left = words (looseOf first) ∧ left = (looseOf first).drop ((looseOf first).length - left.length) ∧
      (plan P true l).2 = extrasMixed first ((looseOf first).length - left.length))) ∧
  ∀ e m, (plan P m l).1.2 = some (.exc e) → e ≠ .py "~fuel" []
theorem useLaw : UseLaw := by
  intro U P l
  have h (m) := loop_law P m (l.length + 1) (positionals P) l (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have : (plan P false l).1 = loop P false (l.length + 1) (positionals P) l := by unfold plan; simp
    rw [this]; exact (h false).1
  · obtain ⟨⟨rest, h1, h2⟩, _⟩ := h true
    unfold plan
    cases e : (loop P true (l.length + 1) (positionals P) l).2.isNone with
    | true =>
      simp only [e, and_self, ite_true]
      obtain ⟨p1, p2⟩ := planPositionals_used (positionals P) (looseOf (loop P true (l.length + 1) (positionals P) l).1)
      exact ⟨_, _, _, rfl, ⟨rest, h1, fun _ => h2 e⟩, fun _ => ⟨p1, p2, rfl⟩⟩
    | false =>
      simp only [e, Bool.false_eq_true, and_false, ite_false]
      exact ⟨_, [], [], (List.append_nil _).symm, ⟨rest, h1, fun h => by cases h⟩, fun h => by cases h⟩
  · intro e m he
    unfold plan at he
    dsimp only at he
    split at he
    · cases he
    · exact (h m).2 e he
end
end PyLean.CoreLibs.ArgMod
