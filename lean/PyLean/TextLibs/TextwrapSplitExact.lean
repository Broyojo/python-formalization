import PyLean.TextLibs.TextwrapSplit

/-!
`_split` (`Lib/textwrap.py:157-177`) exactly: for every text, where the chunks of each regex begin and
end. A list of non-empty chunks that spells the text is fixed by the set of its cut positions, so the
statement `SplitExact` determines `_split`'s result for every input.

`wordsep_re` (`Lib/textwrap.py:78-95`) cuts between two characters exactly when
* one is whitespace and the other is not (`ws+` at :80 takes whole runs, `(?=ws|\z)` at :89 ends a word), or
* both are not whitespace and one of the three non-whitespace cuts holds:
  - the hyphenated-word alternative (:86-87): the character before is a hyphen, with letters before it
    (`(?<=lt{2}-)` or `(?<=lt-lt-)`) and `lt -? lt` after it;
  - the em-dash, at its start (:82 as a chunk of its own, :91 as the end of the word before it): a
    `word_punct` character before, `-{2,}\w` after;
  - the em-dash, at its end (:82): a run of two or more hyphens after a `word_punct` character before,
    a `\w` character after.
`wordsep_simple_re` (:102) cuts exactly where whitespace and non-whitespace meet.

The end-of-word alternative (:89) is not separately visible: without it a word that reaches whitespace
fails to match, and `re.split` keeps the same text as the unmatched piece before the whitespace match.
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-- The three non-whitespace cuts of `wordsep_re` at a position: `bk` is the text before it, reversed,
`v` the text after it. -/
def CutH (bk v : List Nat) : Prop :=
  (∃ bk', bk = 45 :: bk' ∧ hyphBreak bk' v = true) ∨
  (bk.head?.map isWp = some true ∧ dashesWord v = true) ∨
  (v.head?.map isW = some true ∧ ∃ k p rest, 2 ≤ k ∧ bk = List.replicate k 45 ++ p :: rest ∧ isWp p = true)

/-- A cut of `wordsep_re` between the last character of `bk` (reversed) and the first of `v`. -/
def BndH (bk v : List Nat) : Prop :=
  match bk, v with
  | a :: _, d :: _ => isTwWs a ≠ isTwWs d ∨ (isTwWs a = false ∧ isTwWs d = false ∧ CutH bk v)
  | _, _ => True

/-- A cut of `wordsep_simple_re`. -/
def BndS (bk v : List Nat) : Prop :=
  match bk, v with
  | a :: _, d :: _ => isTwWs a ≠ isTwWs d
  | _, _ => True

/-! ### Cuts of a list of tokens -/

/-- Every token is non-empty, `B` fails strictly inside it and holds at its end. -/
def Toks (B : List Nat → List Nat → Prop) : List Nat → List (List Nat) → Prop
  | _, [] => True
  | back, t :: ts => t ≠ [] ∧
      (∀ u t'', t = u ++ t'' → u ≠ [] → t'' ≠ [] → ¬ B (u.reverse ++ back) (t'' ++ ts.flatten)) ∧
      B (t.reverse ++ back) ts.flatten ∧ Toks B (t.reverse ++ back) ts

theorem toks_ne (B : List Nat → List Nat → Prop) : ∀ (ts : List (List Nat)) back, Toks B back ts → ∀ x ∈ ts, x ≠ []
  | [], _, _ => by simp
  | t :: ts, back, ⟨h1, _, _, h4⟩ => by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h1
    · exact toks_ne B ts _ h4 x hx

theorem take_flatten_len (t : List Nat) (ts : List (List Nat)) (k : Nat) (hk : k ≠ 0) :
    ((t :: ts).take k).flatten = t ++ (ts.take (k - 1)).flatten := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp

theorem toks_iff (B : List Nat → List Nat → Prop) : ∀ (ts : List (List Nat)) back, Toks B back ts →
    ∀ u v, ts.flatten = u ++ v → u ≠ [] → ((∃ k, (ts.take k).flatten = u) ↔ B (u.reverse ++ back) v) := by
  intro ts
  induction ts with
  | nil => intro back _ u v h hu; simp at h; exact absurd h.1 hu
  | cons t ts ih =>
    intro back ⟨tne, tin, tend, trest⟩ u v h hu
    simp only [List.flatten_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · -- u = t ++ a'
      by_cases ha : a' = []
      · subst ha
        simp only [List.append_nil] at h1 h2
        subst h1; subst h2
        exact ⟨fun _ => tend, fun _ => ⟨1, by simp⟩⟩
      · subst h1
        have hih := ih (t.reverse ++ back) trest a' v h2 ha
        rw [List.reverse_append, List.append_assoc, ← hih]
        constructor
        · rintro ⟨k, hk⟩
          have hk0 : k ≠ 0 := by intro e; subst e; simp at hk; exact tne hk.1
          rw [take_flatten_len t ts k hk0] at hk
          exact ⟨k - 1, List.append_cancel_left hk⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by simp [hk]⟩
    · -- t = u ++ c'
      by_cases hc : c' = []
      · subst hc
        simp only [List.append_nil] at h1 h2
        subst h1; subst h2
        exact ⟨fun _ => tend, fun _ => ⟨1, by simp⟩⟩
      · subst h1; subst h2
        constructor
        · rintro ⟨k, hk⟩
          have hk0 : k ≠ 0 := by intro e; subst e; simp at hk; exact hu hk
          rw [take_flatten_len _ ts k hk0] at hk
          have := congrArg List.length hk
          simp only [List.length_append] at this
          have : 0 < c'.length := List.length_pos_iff.mpr hc
          omega
        · intro hb
          exact absurd hb (tin u c' rfl hu hc)

/-! ### Small facts about the character classes -/

theorem isW_not_ws (c : Nat) (h : isW c = true) : isTwWs c = false := by
  cases hw : isTwWs c
  · rfl
  · rcases isTwWs_cases c hw with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem isWp_not_ws (c : Nat) (h : isWp c = true) : isTwWs c = false := by
  cases hw : isTwWs c
  · rfl
  · rcases isTwWs_cases c hw with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem isLt_not_ws (c : Nat) (h : isLt c = true) : isTwWs c = false := by
  cases hw : isTwWs c
  · rfl
  · rw [isLt_ws c hw] at h; exact absurd h (by decide)

theorem isW_hyphen : isW 45 = false := by decide
theorem isWp_hyphen : isWp 45 = false := by decide

/-- The hyphenated-word lookahead `lt -? lt` fails at a hyphen. -/
theorem hyphBreak_dash (bk r : List Nat) : hyphBreak bk (45 :: r) = false := by
  rcases r with _ | ⟨y, _ | ⟨z, w⟩⟩
  · simp [hyphBreak]
  · simp [hyphBreak, isLt_hyphen]
  · by_cases hy : y = 45
    · subst hy; simp [hyphBreak, isLt_hyphen]
    · simp [hyphBreak, isLt_hyphen, hy]

/-- What `hyphBreak` needs of the text after the hyphen: a letter first. -/
theorem hyphBreak_head (bk r : List Nat) (h : hyphBreak bk r = true) : ∃ x z, r = x :: z ∧ isLt x = true := by
  unfold hyphBreak at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i x y z; simp only [Bool.and_eq_true] at h; exact ⟨x, _, rfl, h.1⟩
  · rename_i x y z _; simp only [Bool.and_eq_true] at h; exact ⟨x, _, rfl, h.1⟩
  · simp at h

/-- What `hyphBreak` needs of the text before the hyphen: a letter last. -/
theorem hyphBreak_back (bk r : List Nat) (h : hyphBreak bk r = true) : ∃ a z, bk = a :: z ∧ isLt a = true := by
  unfold hyphBreak at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h, -⟩ := h
  rcases h with h | h
  · split at h
    · rename_i a b z; simp only [Bool.and_eq_true] at h; exact ⟨a, _, rfl, h.1⟩
    · simp at h
  · split at h
    · rename_i a b z; simp only [Bool.and_eq_true] at h; exact ⟨a, _, rfl, h.1⟩
    · simp at h

theorem dashesWord_dash1 (x : Nat) (z : List Nat) (hx : x ≠ 45) : dashesWord (45 :: x :: z) = false := by
  unfold dashesWord
  simp [List.takeWhile_cons, hx]

theorem mem_takeWhile_p {p : Nat → Bool} {l : List Nat} {y : Nat} (h : y ∈ l.takeWhile p) : p y = true :=
  List.all_eq_true.mp (all_takeWhile p l) y h

theorem rep_takeWhile (k x : Nat) (z : List Nat) (hx : x ≠ 45) :
    (List.replicate k 45 ++ x :: z).takeWhile (· == 45) = List.replicate k 45 := by
  induction k with
  | zero => simp [List.takeWhile_cons, hx]
  | succ k ih => simp [List.replicate_succ, List.takeWhile_cons, ih]

theorem rep_dropWhile (k x : Nat) (z : List Nat) (hx : x ≠ 45) :
    (List.replicate k 45 ++ x :: z).dropWhile (· == 45) = x :: z := by
  induction k with
  | zero => simp [List.dropWhile_cons, hx]
  | succ k ih => simp [List.replicate_succ, List.dropWhile_cons, ih]

theorem dashesWord_rep (k : Nat) (hk : 2 ≤ k) (x : Nat) (z : List Nat) (hx : isW x = true) :
    dashesWord (List.replicate k 45 ++ x :: z) = true := by
  have hx45 : x ≠ 45 := by intro e; subst e; simp [isW_hyphen] at hx
  unfold dashesWord
  rw [rep_takeWhile k x z hx45, rep_dropWhile k x z hx45]
  simp [hk, hx]

/-- `dashesWord` spelled out: two or more hyphens, then a word character. -/
theorem dashesWord_spec (v : List Nat) (h : dashesWord v = true) :
    ∃ k x z, 2 ≤ k ∧ v = List.replicate k 45 ++ x :: z ∧ isW x = true := by
  unfold dashesWord at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i x z hd
    refine ⟨(v.takeWhile (· == 45)).length, x, z, h1, ?_, h2⟩
    have hall : ∀ y ∈ v.takeWhile (· == 45), y = 45 := by
      intro y hy; have := mem_takeWhile_p hy; simpa using this
    have : v.takeWhile (· == 45) = List.replicate (v.takeWhile (· == 45)).length 45 :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    rw [← this, ← hd, List.takeWhile_append_dropWhile]
  · simp at h2

/-! ### `wordsep_simple_re` -/

theorem tokS_toks : ∀ n (rest back : List Nat), rest.length ≤ n → Toks BndS back (tokS rest) := by
  intro n
  induction n with
  | zero =>
    intro rest back hl
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [tokS, Toks]
  | succ n ih =>
    intro rest back hl
    cases rest with
    | nil => simp [tokS, Toks]
    | cons c r =>
      -- both branches: a maximal run of one class
      have key : ∀ (p : Nat → Bool), (p c = true) → (∀ x, p x = true ↔ isTwWs x = isTwWs c) →
          tokS (c :: r) = (c :: r.takeWhile p) :: tokS (r.dropWhile p) →
          Toks BndS back (tokS (c :: r)) := by
        intro p hpc hp e
        have hlen : (r.dropWhile p).length ≤ n := by
          have := StrSearch.dropWhile_length_le p r; simp at hl; omega
        have hfl := (tokS_props (r.dropWhile p).length (r.dropWhile p) (Nat.le_refl _)).1
        rw [e]
        have hallp : ∀ y ∈ c :: r.takeWhile p, isTwWs y = isTwWs c := by
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · rfl
          · exact (hp y).mp (mem_takeWhile_p hy)
        refine ⟨by simp, ?_, ?_, ih _ _ hlen⟩
        · intro u t'' h hu ht
          rw [hfl]
          obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hu)
          obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ht
          rw [ha, hd]
          simp only [BndS, List.cons_append, ne_eq, Decidable.not_not]
          have hamem : a ∈ c :: r.takeWhile p := by
            rw [h, List.mem_append]; left; rw [← List.mem_reverse, ha]; simp
          have hdmem : d ∈ c :: r.takeWhile p := by
            rw [h, List.mem_append]; right; rw [hd]; simp
          rw [hallp a hamem, hallp d hdmem]
        · rw [hfl]
          cases hd : r.dropWhile p with
          | nil => simp only [BndS]; split <;> trivial
          | cons d ds =>
            have hdn := dropWhile_head_not hd
            have hrev : (c :: r.takeWhile p).reverse ≠ [] := by simp
            obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hrev
            have hamem : a ∈ c :: r.takeWhile p := by rw [← List.mem_reverse, ha]; simp
            rw [ha]
            simp only [BndS, List.cons_append]
            rw [hallp a hamem]
            intro e
            have := (hp d).mpr e.symm
            rw [this] at hdn; simp at hdn
      by_cases hw : isTwWs c = true
      · refine key isTwWs hw (fun x => by rw [hw]) (by rw [tokS]; simp [hw])
      · have hw' : isTwWs c = false := by simpa using hw
        refine key (fun x => !isTwWs x) (by simp [hw']) (fun x => by rw [hw']; cases isTwWs x <;> simp)
          (by rw [tokS]; simp [hw'])

/-! ### `wordsep_re` -/

/-- A character the lazy word loop looked at and went past: no hyphen cut after it, not whitespace,
no em-dash at it. `bk` is the text before it, reversed, `z` the text after it. -/
def Passed (bk : List Nat) (x : Nat) (z : List Nat) : Prop :=
  ¬ (x = 45 ∧ hyphBreak bk z = true) ∧ isTwWs x = false ∧
    ¬ (bk.head?.map isWp = some true ∧ dashesWord (x :: z) = true)

/-- One word: what `nws+?` took (`m`), which characters it looked at and went past (`m'`), and why it
stopped: after a hyphen of a hyphenated word (:86-87), or before whitespace or the end (:89), or before
an em-dash (:91). -/
theorem scan_exact (back acc rest : List Nat) :
    ∃ m m', (scanWord back acc rest).1 = acc ++ m ∧ rest = m ++ (scanWord back acc rest).2 ∧
      (∀ x ∈ m, isTwWs x = false) ∧ m' <+: m ∧
      (∀ m1 x z, rest = m1 ++ x :: z → m1.length < m'.length → Passed (m1.reverse ++ back) x z) ∧
      ((m = m' ++ [45] ∧ hyphBreak (m'.reverse ++ back) (scanWord back acc rest).2 = true) ∨
       (m = m' ∧ ((scanWord back acc rest).2 = [] ∨
         (∃ d z, (scanWord back acc rest).2 = d :: z ∧ isTwWs d = true) ∨
         ((m.reverse ++ back).head?.map isWp = some true ∧ dashesWord (scanWord back acc rest).2 = true)))) := by
  induction rest generalizing back acc with
  | nil =>
    refine ⟨[], [], by simp [scanWord], by simp [scanWord], by simp, List.prefix_refl _, ?_, ?_⟩
    · intro m1 x z h; simp at h
    · right; exact ⟨rfl, .inl (by simp [scanWord])⟩
  | cons c r ih =>
    by_cases hA : (c == 45 && hyphBreak back r) = true
    · have hs : scanWord back acc (c :: r) = (acc ++ [45], r) := by simp [scanWord, hA]
      have hc : c = 45 := by simp at hA; exact hA.1
      subst hc
      rw [hs]
      refine ⟨[45], [], rfl, rfl, by simp [isTwWs_hyphen], List.nil_prefix, ?_, ?_⟩
      · intro m1 x z _ hl; simp at hl
      · left; simp at hA; exact ⟨rfl, by simpa using hA⟩
    · by_cases hB : isTwWs c = true
      · have hs : scanWord back acc (c :: r) = (acc, c :: r) := by simp [scanWord, hA, hB]
        rw [hs]
        refine ⟨[], [], by simp, by simp, by simp, List.prefix_refl _, ?_, ?_⟩
        · intro m1 x z _ hl; simp at hl
        · right; exact ⟨rfl, .inr (.inl ⟨c, r, rfl, hB⟩)⟩
      · by_cases hC : ((back.head?.map isWp == some true) && dashesWord (c :: r)) = true
        · have hs : scanWord back acc (c :: r) = (acc, c :: r) := by simp [scanWord, hA, hB, hC]
          rw [hs]
          refine ⟨[], [], by simp, by simp, by simp, List.prefix_refl _, ?_, ?_⟩
          · intro m1 x z _ hl; simp at hl
          · right; refine ⟨rfl, .inr (.inr ?_)⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hC
            simpa using hC
        · have hs : scanWord back acc (c :: r) = scanWord (c :: back) (acc ++ [c]) r := by
            simp [scanWord, hA, hB, hC]
          rw [hs]
          obtain ⟨m, m', e1, e2, e3, e4, e5, e6⟩ := ih (c :: back) (acc ++ [c])
          have hBf : isTwWs c = false := by simpa using hB
          refine ⟨c :: m, c :: m', by rw [e1]; simp, by rw [List.cons_append, ← e2], ?_, ?_, ?_, ?_⟩
          · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
            · exact hBf
            · exact e3 x hx
          · exact (List.prefix_cons_inj c).mpr e4
          · intro m1 x z h hl
            cases m1 with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨?_, hBf, ?_⟩
              · rintro ⟨rfl, h2⟩; simp at h2; exact hA (by simp [h2])
              · rintro ⟨h1, h2⟩; simp at h1; exact hC (by simp [h2, h1])
            | cons y m1' =>
              simp only [List.cons_append, List.cons.injEq] at h
              obtain ⟨rfl, h⟩ := h
              have := e5 m1' x z h (by simpa using hl)
              simpa using this
          · rcases e6 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨by rw [h1]; simp, by simpa using h2⟩
            · right; refine ⟨by rw [h1], ?_⟩
              rcases h2 with h2 | h2 | h2
              · exact .inl h2
              · exact .inr (.inl h2)
              · exact .inr (.inr (by simpa using h2))

/-- `BndH` fails between two hyphens. -/
theorem not_bndH_dashes (bk v : List Nat) : ¬ BndH (45 :: bk) (45 :: v) := by
  intro h
  simp only [BndH] at h
  rcases h with h | ⟨-, -, h⟩
  · exact h rfl
  · rcases h with ⟨bk', e, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [List.cons.injEq, true_and] at e; subst e; rw [hyphBreak_dash] at h2; exact absurd h2 (by decide)
    · simp [isWp_hyphen] at h1
    · simp [isW_hyphen] at h1

/-- At a chunk start after `back`, the word loop starting with a hyphen does not cut after it. -/
theorem start_no_hyph (back r : List Nat) (hs : BndH back (45 :: r)) : hyphBreak back r = false := by
  cases h : hyphBreak back r
  · rfl
  · exfalso
    obtain ⟨a, z, rfl, ha⟩ := hyphBreak_back back r h
    obtain ⟨x, z', rfl, hx⟩ := hyphBreak_head _ _ h
    have haw := isLt_not_ws a ha
    have hx45 : x ≠ 45 := by intro e; subst e; simp [isLt_hyphen] at hx
    simp only [BndH, haw, isTwWs_hyphen, ne_eq, not_true_eq_false, true_and, false_or] at hs
    rcases hs with ⟨bk', e, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · simp only [List.cons.injEq] at e; rw [e.1] at ha; simp [isLt_hyphen] at ha
    · rw [dashesWord_dash1 x z' hx45] at h2; simp at h2
    · simp [isW_hyphen] at h1

theorem rev_cons_head (u : List Nat) (hu : u ≠ []) : ∃ a as, u.reverse = a :: as ∧ a ∈ u := by
  obtain ⟨a, as, h⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hu)
  exact ⟨a, as, h, by rw [← List.mem_reverse, h]; simp⟩

/-- `tokH` spells the text, from any position. -/
theorem tokH_flat : ∀ n (back rest : List Nat), rest.length ≤ n → (tokH back rest).flatten = rest := by
  intro n
  induction n with
  | zero =>
    intro back rest hl
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [tokH]
  | succ n ih =>
    intro back rest hl
    cases rest with
    | nil => simp [tokH]
    | cons c r =>
      have hl' : r.length ≤ n := by simp at hl; omega
      by_cases hw : isTwWs c = true
      · rw [tokH]; simp only [hw, if_true, List.flatten_cons]
        rw [ih _ _ (Nat.le_trans (StrSearch.dropWhile_length_le _ r) hl')]
        simp
      · by_cases he : ((back.head?.map isWp == some true) && dashesWord (c :: r)) = true
        · rw [tokH]; simp only [hw, he, if_true, if_false, Bool.false_eq_true, List.flatten_cons]
          rw [ih _ _ (Nat.le_trans (StrSearch.dropWhile_length_le _ r) hl')]
          simp
        · rw [tokH]; simp only [hw, he, if_false, Bool.false_eq_true, List.flatten_cons]
          obtain ⟨m, _, e1, e2, -⟩ := scan_exact (c :: back) [c] r
          have hlen : (scanWord (c :: back) [c] r).2.length ≤ n := by
            have := congrArg List.length e2; simp at this; omega
          rw [ih _ _ hlen, e1, List.singleton_append, List.cons_append, ← e2]

/-- The tokens of `wordsep_re` from a chunk start: each one ends where `BndH` holds and nowhere
inside. -/
theorem tokH_toks : ∀ n (back rest : List Nat), rest.length ≤ n → BndH back rest →
    Toks BndH back (tokH back rest) := by
  intro n
  induction n with
  | zero =>
    intro back rest hl _
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [tokH, Toks]
  | succ n ih =>
    intro back rest hl hst
    cases rest with
    | nil => simp [tokH, Toks]
    | cons c r =>
      have hl' : r.length ≤ n := by simp at hl; omega
      have bnil : ∀ bk : List Nat, BndH bk [] := by intro bk; cases bk <;> simp [BndH]
      by_cases hw : isTwWs c = true
      · -- whitespace, :80
        have e : tokH back (c :: r) = (c :: r.takeWhile isTwWs) ::
            tokH ((c :: r.takeWhile isTwWs).reverse ++ back) (r.dropWhile isTwWs) := by rw [tokH]; simp [hw]
        have hlen : (r.dropWhile isTwWs).length ≤ n := Nat.le_trans (StrSearch.dropWhile_length_le _ r) hl'
        rw [e]
        have hall : ∀ y ∈ c :: r.takeWhile isTwWs, isTwWs y = true := by
          intro y hy; simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hw
          · exact mem_takeWhile_p hy
        have hend : BndH ((c :: r.takeWhile isTwWs).reverse ++ back) (r.dropWhile isTwWs) := by
          cases hd : r.dropWhile isTwWs with
          | nil => exact bnil _
          | cons d ds =>
            have hdn := dropWhile_head_not hd
            obtain ⟨a, as, ha, ham⟩ := rev_cons_head (c :: r.takeWhile isTwWs) (by simp)
            rw [ha]; simp only [BndH, List.cons_append]
            left; rw [hall a ham, hdn]; simp
        refine ⟨by simp, ?_, by rw [tokH_flat _ _ _ (Nat.le_refl _)]; exact hend, ih _ _ hlen hend⟩
        intro u t'' h hu ht
        obtain ⟨a, as, ha, ham⟩ := rev_cons_head u hu
        obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ht
        have haw : isTwWs a = true := hall a (by rw [h]; simp [ham])
        have hdw : isTwWs d = true := hall d (by rw [h, hd]; simp)
        rw [ha, hd]
        simp only [BndH, List.cons_append, haw, hdw, ne_eq, not_true_eq_false, false_or]
        simp
      · have hwf : isTwWs c = false := by simpa using hw
        by_cases he : ((back.head?.map isWp == some true) && dashesWord (c :: r)) = true
        · -- em-dash between words, :82
          have he' := he
          simp only [Bool.and_eq_true, beq_iff_eq] at he'
          obtain ⟨hp, hdw⟩ := he'
          obtain ⟨k, x, z, hk, hcr, hx⟩ := dashesWord_spec _ hdw
          have hx45 : x ≠ 45 := by intro e; subst e; simp [isW_hyphen] at hx
          have hc : c = 45 := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp [List.replicate_succ] at hcr; exact hcr.1
          subst hc
          have ht : (45 :: r.takeWhile (· == 45)) = List.replicate k 45 := by
            have := rep_takeWhile k x z hx45
            rw [← hcr] at this; simpa [List.takeWhile_cons] using this
          have hr' : r.dropWhile (· == 45) = x :: z := by
            have := rep_dropWhile k x z hx45
            rw [← hcr] at this; simpa [List.dropWhile_cons] using this
          have e : tokH back (45 :: r) = List.replicate k 45 :: tokH ((List.replicate k 45).reverse ++ back) (x :: z) := by
            rw [tokH]; simp only [isTwWs_hyphen, Bool.false_eq_true, if_false]
            rw [if_pos he, ht, hr']
          rw [e]
          obtain ⟨p, rest, hb, hpw⟩ : ∃ p rest, back = p :: rest ∧ isWp p = true := by
            cases back with
            | nil => simp at hp
            | cons p rest => exact ⟨p, rest, rfl, by simpa using hp⟩
          have hend : BndH ((List.replicate k 45).reverse ++ back) (x :: z) := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [List.reverse_replicate]
            simp only [List.replicate_succ, List.cons_append, BndH]
            right
            refine ⟨isTwWs_hyphen, isW_not_ws x hx, .inr (.inr ⟨by simp [hx], k' + 1, p, rest, hk, ?_, hpw⟩)⟩
            simp [List.replicate_succ, hb]
          have hlen : (x :: z).length ≤ n := by
            have := congrArg List.length hcr; simp at this ⊢; omega
          refine ⟨by obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; simp [List.replicate_succ], ?_,
            by rw [tokH_flat _ _ _ (Nat.le_refl _)]; exact hend, ih _ _ hlen hend⟩
          intro u t'' h hu ht'
          obtain ⟨a, as, ha, ham⟩ := rev_cons_head u hu
          obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ht'
          have ha45 : a = 45 := List.eq_of_mem_replicate (by rw [h]; simp [ham])
          have hd45 : d = 45 := List.eq_of_mem_replicate (by rw [h, hd]; simp)
          rw [ha, hd, ha45, hd45]
          exact not_bndH_dashes _ _
        · -- a word, :84-92
          have e : tokH back (c :: r) = (scanWord (c :: back) [c] r).1 ::
              tokH ((scanWord (c :: back) [c] r).1.reverse ++ back) (scanWord (c :: back) [c] r).2 := by
            rw [tokH]; simp [hw, he]
          rw [e]
          obtain ⟨m, m', e1, e2, e3, e4, e5, e6⟩ := scan_exact (c :: back) [c] r
          generalize hR : (scanWord (c :: back) [c] r).2 = rest' at e2 e6
          rw [e1]
          simp only [List.singleton_append]
          have hlen : rest'.length ≤ n := by
            have := congrArg List.length e2; simp at this; omega
          have hnw : ∀ y ∈ c :: m, isTwWs y = false := by
            intro y hy; simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact hwf
            · exact e3 y hy
          -- the end of the word
          have hend : BndH ((c :: m).reverse ++ back) rest' := by
            rcases e6 with ⟨hm, hh⟩ | ⟨hm, hs⟩
            · obtain ⟨x, z, rfl, hx⟩ := hyphBreak_head _ _ hh
              subst hm
              have hrv : (c :: (m' ++ [45])).reverse ++ back = 45 :: (m'.reverse ++ c :: back) := by simp
              rw [hrv]
              simp only [BndH]
              right
              exact ⟨isTwWs_hyphen, isLt_not_ws x hx, .inl ⟨_, rfl, hh⟩⟩
            · subst hm
              rcases hs with hs | ⟨d, z, rfl, hd⟩ | ⟨h1, h2⟩
              · subst hs; exact bnil _
              · obtain ⟨a, as, ha, ham⟩ := rev_cons_head (c :: m) (by simp)
                rw [ha]; simp only [List.cons_append, BndH]
                left; rw [hnw a ham, hd]; simp
              · obtain ⟨k, x, z, hk, hr, hx⟩ := dashesWord_spec _ h2
                obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                subst hr
                have hrev : (c :: m).reverse ++ back = m.reverse ++ c :: back := by simp
                rw [hrev]
                cases hmb : m.reverse ++ c :: back with
                | nil => simp at hmb
                | cons a as =>
                  rw [hmb] at h1
                  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h1
                  simp only [List.replicate_succ, List.cons_append, BndH]
                  right
                  refine ⟨isWp_not_ws a h1, isTwWs_hyphen, .inr (.inl ⟨by simp [h1], ?_⟩)⟩
                  rw [← List.cons_append, ← List.replicate_succ]
                  exact dashesWord_rep _ hk x z hx
          refine ⟨by simp, ?_, by rw [tokH_flat _ _ _ (Nat.le_refl _)]; exact hend, ih _ _ hlen hend⟩
          -- inside the word
          intro u t'' h hu ht
          rw [tokH_flat _ _ _ (Nat.le_refl _)]
          obtain ⟨x, y, rfl⟩ := List.exists_cons_of_ne_nil ht
          obtain ⟨m1, rfl⟩ : ∃ m1, u = c :: m1 := by
            cases u with
            | nil => exact absurd rfl hu
            | cons c' m1 => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨m1, by rw [h.1]⟩
          simp only [List.cons_append, List.cons.injEq, true_and] at h
          -- h : m = m1 ++ x :: y
          have hr : r = m1 ++ x :: (y ++ rest') := by rw [e2, h]; simp
          have hxw : isTwWs x = false := e3 x (by rw [h]; simp)
          obtain ⟨a, as, ha, ham⟩ := rev_cons_head (c :: m1) (by simp)
          have haw : isTwWs a = false := hnw a (by
            rw [h]; simp only [List.mem_cons, List.mem_append] at ham ⊢
            rcases ham with h' | h'
            · exact .inl h'
            · exact .inr (.inl h'))
          have hbk : (c :: m1).reverse ++ back = m1.reverse ++ c :: back := by simp
          rw [ha]
          simp only [List.cons_append, BndH, haw, hxw, ne_eq, not_true_eq_false, true_and, false_or]
          rw [← List.cons_append, ← ha, hbk]
          intro hcut
          by_cases hpass : m1.length < m'.length
          · obtain ⟨p1, p2, p3⟩ := e5 m1 x (y ++ rest') hr hpass
            rcases hcut with ⟨bk', hbk', hh⟩ | ⟨h1, h2⟩ | ⟨h1, k, p, rest, hk, hrep, hpw⟩
            · -- hyphen cut after the previous character
              rcases List.eq_nil_or_concat m1 with hm0 | ⟨m0, y0, hm0⟩
              · subst hm0
                simp only [List.reverse_nil, List.nil_append, List.cons.injEq] at hbk'
                obtain ⟨rfl, rfl⟩ := hbk'
                have := start_no_hyph back r hst
                rw [hr] at this; simp at this; rw [this] at hh; simp at hh
              · subst hm0
                simp only [List.concat_eq_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
                  List.nil_append, List.singleton_append, List.cons_append, List.cons.injEq] at hbk'
                obtain ⟨rfl, rfl⟩ := hbk'
                have := e5 m0 45 (x :: y ++ rest') (by rw [hr]; simp) (by simp at hpass; omega)
                exact this.1 ⟨rfl, by simpa using hh⟩
            · exact p3 ⟨h1, h2⟩
            · -- em-dash end: the run started inside this word, at its start, or before it
              have hrep' : (c :: m1).reverse ++ back = List.replicate k 45 ++ p :: rest := by rw [hbk]; exact hrep
              have hxW : isW x = true := by simpa using h1
              -- the run is all of c :: m1, and starts at the chunk start or before it
              have allcase : ∀ a', List.replicate k 45 = (c :: m1).reverse ++ a' → back = a' ++ p :: rest → False := by
                intro a' h1' h2'
                have hall : ∀ q ∈ c :: m1, q = 45 := by
                  intro q hq
                  have : q ∈ List.replicate k 45 := by
                    rw [h1']; exact List.mem_append_left _ (List.mem_reverse.mpr hq)
                  exact List.eq_of_mem_replicate this
                have hc45 : c = 45 := hall c (by simp)
                subst hc45
                by_cases ha' : a' = []
                · subst ha'
                  simp only [List.append_nil] at h1' h2'
                  apply he
                  have hm1r : m1 = List.replicate m1.length 45 :=
                    List.eq_replicate_iff.mpr ⟨rfl, fun q hq => hall q (by simp [hq])⟩
                  have hkl : k = m1.length + 1 := by
                    have := congrArg List.length h1'; simp at this; omega
                  have hdw : dashesWord (45 :: r) = true := by
                    rw [hr, hm1r, ← List.cons_append, ← List.replicate_succ, ← hkl]
                    exact dashesWord_rep k hk x _ hxW
                  simp [h2', hpw, hdw]
                · obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil ha'
                  have hq45 : q = 45 := List.eq_of_mem_replicate (by rw [h1', hq]; simp)
                  rw [h2', hq, hq45] at hst
                  exact not_bndH_dashes _ _ hst
              rcases List.append_eq_append_iff.mp hrep' with ⟨a', h1', h2'⟩ | ⟨c', h1', h2'⟩
              · exact allcase a' h1' h2'
              · by_cases hc' : c' = []
                · subst hc'
                  simp only [List.append_nil] at h1' h2'
                  exact allcase [] (by simpa using h1'.symm) (by simpa using h2'.symm)
                · obtain ⟨q, c'', hq⟩ := List.exists_cons_of_ne_nil hc'
                  rw [hq] at h2' h1'
                  simp only [List.cons_append, List.cons.injEq] at h2'
                  obtain ⟨rfl, -⟩ := h2'
                  have hu : c :: m1 = (c''.reverse ++ [p]) ++ List.replicate k 45 := by
                    have := congrArg List.reverse h1'
                    rw [List.reverse_reverse] at this
                    rw [this]; simp
                  obtain ⟨W, hW⟩ : ∃ W, c''.reverse ++ [p] = c :: W := by
                    cases hcq : c''.reverse ++ [p] with
                    | nil => simp at hcq
                    | cons c0 W =>
                      rw [hcq] at hu; simp only [List.cons_append, List.cons.injEq] at hu
                      exact ⟨W, by rw [hu.1]⟩
                  rw [hW] at hu
                  simp only [List.cons_append, List.cons.injEq, true_and] at hu
                  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                  have hrW : r = W ++ 45 :: (List.replicate k' 45 ++ x :: (y ++ rest')) := by
                    rw [hr, hu]; simp [List.replicate_succ]
                  have hWl : W.length < m'.length := by
                    have := congrArg List.length hu; simp at this; omega
                  apply (e5 W 45 _ hrW hWl).2.2
                  constructor
                  · have hWr : W.reverse ++ c :: back = p :: (c'' ++ back) := by
                      have h3 := congrArg List.reverse hW
                      simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
                        List.reverse_nil, List.nil_append, List.singleton_append] at h3
                      -- h3 : p :: c'' = W.reverse ++ [c]
                      rw [← List.singleton_append, ← List.append_assoc, ← h3]; simp
                    rw [hWr]; simpa using hpw
                  · rw [← List.cons_append, ← List.replicate_succ]
                    exact dashesWord_rep _ hk x _ hxW
          · -- the hyphen the word loop took last (:86)
            rcases e6 with ⟨hm, hh⟩ | ⟨hm, _⟩
            · have hm2 : m1 ++ x :: y = m' ++ [45] := by rw [← h, hm]
              have hlen1 : m1.length = m'.length := by
                have := congrArg List.length hm2; simp at this hpass; omega
              have hm1 : m1 = m' := (List.append_inj hm2 hlen1).1
              subst hm1
              have hxy : x :: y = [45] := List.append_cancel_left hm2
              simp only [List.cons.injEq] at hxy
              obtain ⟨rfl, rfl⟩ := hxy
              obtain ⟨x', z', hrest, hx'⟩ := hyphBreak_head _ _ hh
              have hx45 : x' ≠ 45 := by intro e; subst e; simp [isLt_hyphen] at hx'
              simp only [List.nil_append] at hcut
              rcases hcut with ⟨bk', _, hh2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
              · rw [hyphBreak_dash] at hh2; simp at hh2
              · rw [hrest, dashesWord_dash1 x' z' hx45] at h2; simp at h2
              · simp [isW_hyphen] at h1
            · have : m1.length < m.length := by rw [h]; simp
              rw [hm] at this; exact absurd this hpass

/-- `_split`, `Lib/textwrap.py:157-177`, exactly, for every text: the chunks are non-empty, spell the
text, and a chunk ends after `u` (the text is `u ++ v`) exactly when the regex chosen by
`break_on_hyphens is True` (:172) cuts there: `BndH` for `wordsep_re`, `BndS` for `wordsep_simple_re`.
This fixes the list of chunks. -/
def SplitExact : Prop :=
  ∀ (c : Cfg) (text : List Nat),
    (split c text).flatten = text ∧ (∀ x ∈ split c text, x ≠ []) ∧
    ∀ u v, text = u ++ v → u ≠ [] →
      ((∃ k, ((split c text).take k).flatten = u) ↔
        (if c.bohIsTrue = true then BndH u.reverse v else BndS u.reverse v))

theorem splitExact_proven : SplitExact := by
  intro c text
  by_cases hb : c.bohIsTrue = true
  · have ht := tokH_toks text.length [] text (Nat.le_refl _) (by cases text <;> simp [BndH])
    have hne := toks_ne BndH _ _ ht
    have hs : split c text = tokH [] text := by
      simp only [split, hb, ite_true]; exact filter_nonempty _ hne
    have hf := tokH_flat text.length [] text (Nat.le_refl _)
    rw [hs]; simp only [hb, ↓reduceIte]
    refine ⟨hf, hne, ?_⟩
    intro u v h hu
    have := toks_iff BndH _ [] ht u v (by rw [hf, h]) hu
    simpa using this
  · have hb' : c.bohIsTrue = false := by simpa using hb
    have ht := tokS_toks text.length text [] (Nat.le_refl _)
    have hne := toks_ne BndS _ _ ht
    have hs : split c text = tokS text := by
      simp only [split, hb', Bool.false_eq_true, ite_false]; exact filter_nonempty _ hne
    have hf := (tokS_props text.length text (Nat.le_refl _)).1
    rw [hs]; simp only [hb', Bool.false_eq_true, ↓reduceIte]
    refine ⟨hf, hne, ?_⟩
    intro u v h hu
    have := toks_iff BndS _ [] ht u v (by rw [hf, h]) hu
    simpa using this

/-- The em-dash and hyphen cases, run on 3.15.2: `ab--cd` is three chunks, `-b` one. -/
example : split {} ("ab--cd -b x---y z--. a.--b".toList.map Char.toNat) =
    ["ab", "--", "cd", " ", "-b", " ", "x", "---", "y", " ", "z--.", " ", "a.", "--", "b"].map
      (fun s => s.toList.map Char.toNat) := by decide +kernel


end PyLean.TextLibs.Textwrap
