import PyLean.TextLibs.CsvGuess

/-! What `Sniffer._guess_quote_and_delimiter` gives, for every sample and every engine of regular expressions. -/

namespace PyLean.TextLibs.Csv

open PyLean PyLean.TextLibs

/-! ### Counting -/

section
variable {α : Type} [BEq α] [LawfulBEq α]

def keysOfD (d : List (α × Nat)) : List α := d.map (·.1)

theorem bump_new (k : α) : ∀ d : List (α × Nat), k ∉ keysOfD d → bump d k = d ++ [(k, 1)]
  | [], _ => rfl
  | (x, n) :: r, h => by
    have hx : (x == k) = false := by simp only [beq_eq_false_iff_ne]; rintro rfl; exact h (by simp [keysOfD])
    simp only [bump, hx, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    rw [bump_new k r fun hk => h (List.mem_cons_of_mem _ hk)]

theorem bump_same (k : α) : ∀ d : List (α × Nat), k ∈ keysOfD d → keysOfD (bump d k) = keysOfD d
  | (x, n) :: r, h => by
    cases hx : x == k
    · simp only [bump, hx, Bool.false_eq_true, ↓reduceIte, keysOfD, List.map_cons]
      have : k ∈ keysOfD r := by
        rcases List.mem_cons.1 h with rfl | h
        · simp at hx
        · exact h
      exact congrArg (x :: ·) (bump_same k r this)
    · simp only [bump, hx, ↓reduceIte, keysOfD, List.map_cons]

theorem bump_mem (k : α) : ∀ d : List (α × Nat), (keysOfD d).Nodup → ∀ y m, (y, m) ∈ bump d k → k ∈ keysOfD d →
    (y ≠ k ∧ (y, m) ∈ d) ∨ (y = k ∧ ∃ n, m = n + 1 ∧ (k, n) ∈ d)
  | (x, n) :: r, hd, y, m, hm, h => by
    simp only [keysOfD, List.map_cons, List.nodup_cons] at hd
    cases hx : x == k
    · simp only [bump, hx, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
      have hx' : x ≠ k := by simpa using hx
      rcases hm with hm | hm
      · cases hm; exact .inl ⟨hx', by simp⟩
      · have hk : k ∈ keysOfD r := by
          rcases List.mem_cons.1 h with rfl | h
          · exact absurd rfl hx'
          · exact h
        rcases bump_mem k r hd.2 y m hm hk with ⟨h1, h2⟩ | ⟨h1, n', h2, h3⟩
        · exact .inl ⟨h1, List.mem_cons_of_mem _ h2⟩
        · exact .inr ⟨h1, n', h2, List.mem_cons_of_mem _ h3⟩
    · have hx' : x = k := by simpa using hx
      subst hx'
      simp only [bump, hx, ↓reduceIte, List.mem_cons] at hm
      rcases hm with hm | hm
      · cases hm; exact .inr ⟨rfl, n, rfl, by simp⟩
      · refine .inl ⟨?_, List.mem_cons_of_mem _ hm⟩
        rintro rfl
        exact hd.1 (List.mem_map.2 ⟨_, hm, rfl⟩)

/-- `d` counts the items of `l`, with the keys in the order in which they were first seen. -/
structure Counts (l : List α) (d : List (α × Nat)) : Prop where
  nodup : (keysOfD d).Nodup
  mem : ∀ k, k ∈ keysOfD d ↔ k ∈ l
  count : ∀ k n, (k, n) ∈ d → n = l.count k
  order : ∀ a q b, keysOfD d = a ++ q :: b → ∃ a' b', l = a' ++ q :: b' ∧ q ∉ a' ∧ ∀ x ∈ a', x ∈ a

theorem append_split {K : List α} {x q : α} {a b : List α} (h : K ++ [x] = a ++ q :: b) :
    (∃ b', b = b' ++ [x] ∧ K = a ++ q :: b') ∨ (b = [] ∧ q = x ∧ a = K) := by
  rcases List.eq_nil_or_concat b with rfl | ⟨b', y, rfl⟩
  · have := List.append_inj' h rfl
    exact .inr ⟨rfl, (List.cons.inj this.2).1.symm, this.1.symm⟩
  · have h : K ++ [x] = (a ++ q :: b') ++ [y] := by simpa using h
    have := List.append_inj' h rfl
    exact .inl ⟨b', by rw [(List.cons.inj this.2).1]; simp, this.1⟩

theorem counts_snoc {l : List α} {d : List (α × Nat)} (h : Counts l d) (x : α) : Counts (l ++ [x]) (bump d x) := by
  by_cases hx : x ∈ keysOfD d
  · refine ⟨by rw [bump_same x d hx]; exact h.nodup, fun k => ?_, fun k n hk => ?_, fun a q b hs => ?_⟩
    · rw [bump_same x d hx, h.mem]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨.inl, fun hk => hk.elim id fun e => e ▸ (h.mem x).1 hx⟩
    · rcases bump_mem x d h.nodup k n hk hx with ⟨h1, h2⟩ | ⟨rfl, m, rfl, h2⟩
      · rw [List.count_append, ← h.count k n h2, List.count_eq_zero.2 (by simpa using h1)]; rfl
      · rw [List.count_append, ← h.count k m h2]; simp
    · rw [bump_same x d hx] at hs
      obtain ⟨a', b', h1, h2, h3⟩ := h.order a q b hs
      exact ⟨a', b' ++ [x], by rw [h1]; simp, h2, h3⟩
  · have hl : x ∉ l := fun hl => hx ((h.mem x).2 hl)
    rw [bump_new x d hx]
    have hk : keysOfD (d ++ [(x, 1)]) = keysOfD d ++ [x] := by simp [keysOfD]
    refine ⟨?_, fun k => ?_, fun k n hm => ?_, fun a q b hs => ?_⟩
    · rw [hk, List.nodup_append]
      exact ⟨h.nodup, by simp, fun a ha b hb e => hx (by rw [List.mem_singleton.1 hb] at e; exact e ▸ ha)⟩
    · rw [hk]; simp [h.mem k]
    · rcases List.mem_append.1 hm with hm | hm
      · clear hk
        have : k ≠ x := fun e => hx (e ▸ List.mem_map.2 ⟨(k, n), hm, rfl⟩)
        rw [List.count_append, ← h.count k n hm, List.count_eq_zero.2 (by simpa using this)]; rfl
      · cases List.mem_singleton.1 hm
        rw [List.count_append, List.count_eq_zero.2 hl]; simp
    · rw [hk] at hs
      rcases append_split hs with ⟨b', rfl, hs2⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨a', b'', h1, h2, h3⟩ := h.order a q b' hs2
        exact ⟨a', b'' ++ [x], by rw [h1]; simp, h2, h3⟩
      · exact ⟨l, [], rfl, hl, fun y hy => (h.mem y).2 hy⟩

theorem counts_nil : Counts ([] : List α) [] :=
  ⟨List.nodup_nil, fun _ => by simp [keysOfD], (fun _ _ h => nomatch h), fun a _ _ h => by cases a <;> cases h⟩

theorem counts_foldl : ∀ (l l0 : List α) (d : List (α × Nat)), Counts l0 d → Counts (l0 ++ l) (l.foldl bump d)
  | [], l0, d, h => by simpa using h
  | x :: r, l0, d, h => by
    have := counts_foldl r (l0 ++ [x]) (bump d x) (counts_snoc h x)
    simpa using this

theorem counts_all (l : List α) : Counts l (l.foldl bump []) := by simpa using counts_foldl l [] [] counts_nil

/-- The first of the pairs with the largest second part. -/
theorem maxFold : ∀ (r p : List (α × Nat)) (b : α × Nat),
    (∃ a c, p = a ++ b :: c ∧ ∀ y ∈ a, y.2 < b.2) → (∀ y ∈ p, y.2 ≤ b.2) →
    let q := r.foldl (fun b y => if y.2 > b.2 then y else b) b
    (∃ a c, p ++ r = a ++ q :: c ∧ ∀ y ∈ a, y.2 < q.2) ∧ ∀ y ∈ p ++ r, y.2 ≤ q.2
  | [], p, b, h1, h2 => by simp only [List.append_nil, List.foldl_nil]; exact ⟨h1, h2⟩
  | x :: r, p, b, ⟨a, c, h1, h3⟩, h2 => by
    have := maxFold r (p ++ [x]) (if x.2 > b.2 then x else b) ?_ ?_
    · simpa using this
    · split
      · next hx => exact ⟨p, [], rfl, fun y hy => Nat.lt_of_le_of_lt (h2 y hy) hx⟩
      · exact ⟨a, c ++ [x], by rw [h1]; simp, h3⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · split
        · next hx => exact Nat.le_of_lt (Nat.lt_of_le_of_lt (h2 y hy) hx)
        · exact h2 y hy
      · rw [List.mem_singleton.1 hy]
        split
        · exact Nat.le_refl _
        · next hx => exact Nat.le_of_not_lt hx

end

/-- `q` is the most frequent item of `l`, and the one seen first among several: each item seen before it is less frequent. This
is `max(counts, key=counts.get)`. -/
def ModeOf (l : List (List Nat)) (q : List Nat) : Prop :=
  ∃ a b, l = a ++ q :: b ∧ q ∉ a ∧ (∀ x ∈ a, l.count x < l.count q) ∧ ∀ x ∈ l, l.count x ≤ l.count q

theorem modeOf_maxKey (l : List (List Nat)) (hl : l ≠ []) :
    ModeOf l (maxKey (l.foldl bump [])) ∧ (l.foldl bump []).lookup (maxKey (l.foldl bump [])) = some (l.count (maxKey (l.foldl bump []))) := by
  have hc := counts_all l
  generalize l.foldl bump [] = d at hc ⊢
  rcases d with _ | ⟨x, r⟩
  · rcases l with _ | ⟨y, _⟩
    · exact absurd rfl hl
    · exact nomatch (hc.mem y).2 (by simp)
  have h := maxFold r [x] x ⟨[], [], rfl, fun _ h => nomatch h⟩ (by simp)
  simp only [maxKey]
  simp only [List.singleton_append] at h
  generalize r.foldl (fun b y => if y.2 > b.2 then y else b) x = q at h
  obtain ⟨⟨a, c, h1, h2⟩, h3⟩ := h
  have hq : q ∈ x :: r := by rw [h1]; simp
  have hn : q.2 = l.count q.1 := hc.count q.1 q.2 hq
  have cnt : ∀ k, k ∈ l → ∃ y ∈ x :: r, y.1 = k ∧ y.2 = l.count k := fun k hk => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((hc.mem k).2 hk)
    exact ⟨y, hy, rfl, hc.count _ _ hy⟩
  obtain ⟨a', b', e1, e2, e3⟩ := hc.order (keysOfD a) q.1 (keysOfD c) (by rw [h1]; simp [keysOfD])
  refine ⟨⟨a', b', e1, e2, fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (e3 k hk)
    rw [← hn, ← hc.count y.1 y.2 (by rw [h1]; exact List.mem_append_left _ hy)]
    exact h2 y hy
  · obtain ⟨y, hy, rfl, hy'⟩ := cnt k hk
    rw [← hn, ← hy']; exact h3 y hy
  · rw [← hn, h1]
    have hnd := hc.nodup
    rw [h1] at hnd
    have : ∀ a : List (List Nat × Nat), (keysOfD (a ++ q :: c)).Nodup → (a ++ q :: c).lookup q.1 = some q.2 := by
      intro a
      induction a with
      | nil => intro _; simp [List.lookup]
      | cons z a ih =>
        intro hz
        simp only [keysOfD, List.cons_append, List.map_cons, List.nodup_cons] at hz
        have : (q.1 == z.1) = false := by
          simp only [beq_eq_false_iff_ne]
          intro e; exact hz.1 (by rw [← e]; simp)
        simp only [List.cons_append, List.lookup, this]
        exact ih hz.2
    exact this a hnd

theorem modeOf_unique {l : List (List Nat)} {q q' : List Nat} (h : ModeOf l q) (h' : ModeOf l q') : q = q' := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h
  obtain ⟨a', b', h1', h2', h3', h4'⟩ := h'
  have m : q ∈ l := by rw [h1]; simp
  have m' : q' ∈ l := by rw [h1']; simp
  rcases List.append_eq_append_iff.1 (h1.symm.trans h1') with ⟨c, e1, e2⟩ | ⟨c, e1, e2⟩
  · rcases c with _ | ⟨x, c⟩
    · exact (List.cons.inj e2).1
    · obtain ⟨rfl, _⟩ := List.cons.inj e2
      have := h3' q (by rw [e1]; simp)
      have := h4 q' m'
      omega
  · rcases c with _ | ⟨x, c⟩
    · exact (List.cons.inj e2).1.symm
    · obtain ⟨rfl, _⟩ := List.cons.inj e2
      have := h3 q' (by rw [e1]; simp)
      have := h4' q m
      omega

/-! ### `_guess_quote_and_delimiter` -/

/-- The quotes of the matches, in order. -/
def quotesOf (qi : Nat) (ms : List Re.FindItem) : List (List Nat) := (ms.map (itemAt · qi)).filter (!·.isEmpty)
/-- Their delimiters, those in `delimiters` only. -/
def delimsOf (delimiters : Option (List Nat)) (di : Option Nat) (ms : List Re.FindItem) : List (List Nat) :=
  match di with
  | none => []
  | some d => (ms.map (itemAt · d)).filter fun k => !k.isEmpty && inDelims delimiters k
/-- How many matches have a space after the delimiter, one that is not in `delimiters` included. -/
def spacesOf (di si : Option Nat) (ms : List Re.FindItem) : Nat :=
  match di, si with
  | some _, some s => (ms.filter fun m => !(itemAt m s).isEmpty).length
  | _, _ => 0

theorem tally_run (ds : Option (List Nat)) (qi : Nat) (di si : Option Nat) : ∀ (ms : List Re.FindItem) (g : GQ),
    tally ds qi di si ms g = ⟨(quotesOf qi ms).foldl bump g.quotes, (delimsOf ds di ms).foldl bump g.delims,
      g.spaces + spacesOf di si ms⟩
  | [], g => by cases di <;> cases si <;> rfl
  | m :: ms, g => by
    rcases di with _ | d
    · simp only [tally, tally_run ds qi none si ms, quotesOf, delimsOf, spacesOf, List.map_cons, List.filter_cons]
      cases (itemAt m qi).isEmpty <;> simp
    · rcases si with _ | s
      · simp only [tally, tally_run ds qi (some d) none ms, quotesOf, delimsOf, spacesOf, List.map_cons, List.filter_cons]
        cases (itemAt m qi).isEmpty <;> cases (itemAt m d).isEmpty <;> cases inDelims ds (itemAt m d) <;> simp
      · simp only [tally, tally_run ds qi (some d) (some s) ms, quotesOf, delimsOf, spacesOf, List.map_cons, List.filter_cons]
        cases (itemAt m qi).isEmpty <;> cases (itemAt m d).isEmpty <;> cases inDelims ds (itemAt m d) <;>
          cases (itemAt m s).isEmpty <;> simp <;> omega

/-- What `R` is, given the matches `ms` of the first pattern that finds any. The quote is the most frequent one. Without an
allowed delimiter the result is `(quote, False, '', 0)`. Otherwise the delimiter is the most frequent one, and
`skipinitialspace` says that it was found as often as a space was; and `doublequote` that a whole field, a match of
`fieldPattern`, holds two quotes in a row. -/
def QuoteFrom (E : Engine) (data : List Nat) (R : Py Guess) (quotes delims : List (List Nat)) (spaces : Nat) : Prop :=
  (quotes = [] → R = .error (.valueError "max() iterable argument is empty")) ∧
  ∀ q, ModeOf quotes q →
    (delims = [] → R = .ok ⟨q, false, some [], .zero⟩) ∧
    ∀ d, ModeOf delims d →
      (d = cps "\n" → R = .ok ⟨q, false, some [], .bool (delims.count d == spaces)⟩) ∧
      (d ≠ cps "\n" → (∀ e, E.group1 (fieldPattern d q) data = .error e → R = .error e) ∧
        ∀ ms, E.group1 (fieldPattern d q) data = .ok ms →
          R = .ok ⟨q, ms.any (isInfix (q ++ q)), some d, .bool (delims.count d == spaces)⟩)

/-- The patterns are tried in this order, and the first that finds anything decides. When none does, the result is
`('', False, None, 0)`. -/
def QuoteSpec (E : Engine) (data : List Nat) (ds : Option (List Nat)) (R : Py Guess) :
    List (List Nat × Nat × Option Nat × Option Nat) → Prop
  | [] => R = .ok ⟨[], false, none, .zero⟩
  | (r, qi, di, si) :: rest =>
    (∀ e, E.findall r data = .error e → R = .error e) ∧
    (E.findall r data = .ok [] → QuoteSpec E data ds R rest) ∧
    ∀ ms, E.findall r data = .ok ms → ms ≠ [] → QuoteFrom E data R (quotesOf qi ms) (delimsOf ds di ms) (spacesOf di si ms)

/-- `f` is `_guess_quote_and_delimiter`, whatever `re` finds. -/
def GuessQuoteIs (f : Engine → List Nat → Option (List Nat) → Py Guess) : Prop :=
  ∀ E data ds, QuoteSpec E data ds (f E data ds) quotePatterns

theorem foldl_bump_nil {l : List (List Nat)} : (l.foldl bump []).isEmpty = l.isEmpty := by
  have hc := counts_all l
  generalize l.foldl bump [] = d at hc
  rcases l with _ | ⟨x, l⟩
  · rcases d with _ | ⟨y, d⟩
    · rfl
    · exact nomatch (hc.mem y.1).1 (by simp [keysOfD])
  · rcases d with _ | ⟨y, d⟩
    · exact nomatch (hc.mem x).2 (by simp)
    · rfl

theorem finish_spec (E : Engine) (data : List Nat) (quotes delims : List (List Nat)) (spaces : Nat)
    (hd0 : ∀ d ∈ delims, d ≠ []) :
    QuoteFrom E data (guessFinish E data ⟨quotes.foldl bump [], delims.foldl bump [], spaces⟩) quotes delims spaces := by
  unfold guessFinish
  refine ⟨fun h => by subst h; rfl, fun q hq => ?_⟩
  have hqn : quotes ≠ [] := by rintro rfl; obtain ⟨a, b, h, _⟩ := hq; cases a <;> cases h
  obtain ⟨m1, _⟩ := modeOf_maxKey quotes hqn
  have e1 : (quotes.foldl bump []).isEmpty = false := by rw [foldl_bump_nil]; simpa using hqn
  rw [← modeOf_unique m1 hq]
  simp only [e1, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun h => by subst h; rfl, fun d hd => ?_⟩
  have hdn : delims ≠ [] := by rintro rfl; obtain ⟨a, b, h, _⟩ := hd; cases a <;> cases h
  obtain ⟨m2, l2⟩ := modeOf_maxKey delims hdn
  have e2 : (delims.foldl bump []).isEmpty = false := by rw [foldl_bump_nil]; simpa using hdn
  rw [modeOf_unique m2 hd] at l2 ⊢
  have hde : d.isEmpty = false := by
    have := hd0 d (by obtain ⟨a, b, h, _⟩ := hd; rw [h]; simp)
    simpa using this
  simp only [e2, l2, Bool.not_false, ↓reduceIte, Option.getD_some]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte, hde, Bool.not_false]
    exact ⟨fun e he => by rw [he]; rfl, fun ms hm => by rw [hm]; rfl⟩

theorem from_spec (E : Engine) (data : List Nat) (ds : Option (List Nat)) :
    ∀ l, QuoteSpec E data ds (guessFrom E data ds l) l
  | [] => rfl
  | (r, qi, di, si) :: rest => by
    refine ⟨fun e he => ?_, fun h => ?_, fun ms hm hne => ?_⟩
    · simp only [guessFrom, he]; rfl
    · have : guessFrom E data ds ((r, qi, di, si) :: rest) = guessFrom E data ds rest := by simp only [guessFrom, h]; rfl
      rw [this]; exact from_spec E data ds rest
    · have hne' : ms.isEmpty = false := by simpa using hne
      have : guessFrom E data ds ((r, qi, di, si) :: rest) =
          guessFinish E data ⟨(quotesOf qi ms).foldl bump [], (delimsOf ds di ms).foldl bump [], spacesOf di si ms⟩ := by
        simp only [guessFrom, hm]
        show (if ms.isEmpty = true then _ else _) = _
        rw [hne', tally_run]; simp
      rw [this]
      refine finish_spec E data _ _ _ fun d hd => ?_
      unfold delimsOf at hd
      split at hd
      · exact nomatch hd
      · have := (List.mem_filter.1 hd).2
        rintro rfl; simp at this

theorem guessQuote_is : GuessQuoteIs guessQuoteAndDelimiter := fun E data ds => from_spec E data ds _

theorem quoteFrom_det {E : Engine} {data : List Nat} {R R' : Py Guess} {quotes delims : List (List Nat)} {spaces : Nat}
    (h : QuoteFrom E data R quotes delims spaces) (h' : QuoteFrom E data R' quotes delims spaces) : R = R' := by
  by_cases hq : quotes = []
  · rw [h.1 hq, h'.1 hq]
  obtain ⟨m1, _⟩ := modeOf_maxKey quotes hq
  obtain ⟨a, b⟩ := h.2 _ m1
  obtain ⟨a', b'⟩ := h'.2 _ m1
  by_cases hd : delims = []
  · rw [a hd, a' hd]
  obtain ⟨m2, _⟩ := modeOf_maxKey delims hd
  generalize maxKey (delims.foldl bump []) = d at m2
  by_cases hn : d = cps "\n"
  · rw [(b d m2).1 hn, (b' d m2).1 hn]
  · obtain ⟨c1, c2⟩ := (b d m2).2 hn
    obtain ⟨c1', c2'⟩ := (b' d m2).2 hn
    cases hg : E.group1 (fieldPattern d (maxKey (quotes.foldl bump []))) data with
    | error e => rw [c1 e hg, c1' e hg]
    | ok ms => rw [c2 ms hg, c2' ms hg]

theorem quoteSpec_det {E : Engine} {data : List Nat} {ds : Option (List Nat)} {R R' : Py Guess} :
    ∀ l, QuoteSpec E data ds R l → QuoteSpec E data ds R' l → R = R'
  | [], h, h' => Eq.trans h (Eq.symm h')
  | (r, _, _, _) :: rest, ⟨a, b, c⟩, ⟨a', b', c'⟩ => by
    cases hr : E.findall r data with
    | error e => rw [a e hr, a' e hr]
    | ok ms =>
      by_cases hm : ms = []
      · subst hm; exact quoteSpec_det rest (b hr) (b' hr)
      · exact quoteFrom_det (c ms hr hm) (c' ms hr hm)

theorem guessQuote_unique {f : Engine → List Nat → Option (List Nat) → Py Guess} (h : GuessQuoteIs f) : f = guessQuoteAndDelimiter :=
  funext fun E => funext fun data => funext fun ds => quoteSpec_det _ (h E data ds) (guessQuote_is E data ds)

end PyLean.TextLibs.Csv
