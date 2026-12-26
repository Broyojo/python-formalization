import PyLean.CoreLibs.EnumDC.DcEffSpec

/-!
The dotted name at the start of an annotation: what `_MODULE_IDENTIFIER_RE.prefixmatch(annotation)`, `match[1].split(".")` and
`strip()` of `_get_type_from_annotation` give, stated by the shape of the text, for every text.
-/

namespace PyLean.CoreLibs.EnumDC.Eff

open PyLean

/-- White space only, and a word: letters, digits, `_`, at least one. -/
def Blank (s : List Char) : Prop := ∀ c ∈ s, isS c = true
def Word (s : List Char) : Prop := s ≠ [] ∧ ∀ c ∈ s, isW c = true
/-- The text does not go on with a word character. -/
def WordEnds (s : List Char) : Prop := ∀ c r, s = c :: r → isW c = false

/-- After a word: as long as there is a dot, with white space before and after it allowed, and then a word, that word is the
next name. -/
inductive Names : List Char → List String → Prop where
  | stop (s : List Char)
      (h : ¬∃ sp1 sp2 w r, s = sp1 ++ '.' :: (sp2 ++ (w ++ r)) ∧ Blank sp1 ∧ Blank sp2 ∧ Word w) : Names s []
  | more (sp1 sp2 w r : List Char) (ps : List String) (h1 : Blank sp1) (h2 : Blank sp2) (hw : Word w) (hr : WordEnds r)
      (h : Names r ps) : Names (sp1 ++ '.' :: (sp2 ++ (w ++ r))) (String.ofList w :: ps)

/-- The names of the annotation `s`: white space, a word that is taken whole, and `Names`. -/
def PathIs (s : List Char) (path : List String) : Prop :=
  ∃ sp w r ps, s = sp ++ (w ++ r) ∧ Blank sp ∧ Word w ∧ WordEnds r ∧ Names r ps ∧ path = String.ofList w :: ps

theorem spaces_iff (ch : Nat) (h : UnicodeObj.isSpace ch = true) :
    ch ∈ [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201,
      8202, 8232, 8233, 8239, 8287, 12288] := by
  unfold UnicodeObj.isSpace UnicodeObj.isWhitespaceDb UnicodeObj.Tables.whitespace UnicodeObj.asciiWhitespace at h
  split at h <;>
    simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> omega

theorem space_not_word (c : Char) (h : isS c = true) : isW c = false := by
  have := spaces_iff _ h
  have key : ∀ n ∈ [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200,
      8201, 8202, 8232, 8233, 8239, 8287, 12288], (UnicodeObj.isAlnum n || n == 95) = false := by decide +kernel
  have h2 := key _ this
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2
  simp only [isW, Bool.or_eq_false_iff, beq_eq_false_iff_ne, h2.1, true_and]
  intro hc; subst hc; exact h2.2 rfl

theorem blank_nil : Blank [] := by intro c h; cases h

theorem dot_space : isS '.' = false := by decide +kernel
theorem dot_word : isW '.' = false := by decide +kernel

theorem takeWhile_app {p : Char → Bool} {a b : List Char} (ha : ∀ c ∈ a, p c = true) (hb : ∀ c r, b = c :: r → p c = false) :
    (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b := by
  induction a with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, rfl⟩
    | cons c r => simp [hb c r rfl]
  | cons c a ih =>
    have h1 := ha c (by simp)
    obtain ⟨h2, h3⟩ := ih (fun x hx => ha x (by simp [hx]))
    simp [h1, h2, h3]

theorem word_no_space {w r : List Char} (hw : Word w) : ∀ c x, w ++ r = c :: x → isS c = false := by
  intro c x h
  rcases w with _ | ⟨d, w⟩
  · exact absurd rfl hw.1
  · have : d = c := (List.cons.inj h).1
    subst this
    by_cases hs : isS d = true
    · exact absurd (hw.2 d (by simp)) (by simp [space_not_word d hs])
    · simpa using hs

/-- The names that `moreE` finds. -/
def namesE : Nat → List Char → List String
  | 0, _ => []
  | n + 1, s =>
    match s.dropWhile isS with
    | '.' :: r =>
      match (r.dropWhile isS).takeWhile isW with
      | [] => []
      | w => String.ofList w :: namesE n ((r.dropWhile isS).dropWhile isW)
    | _ => []

theorem splitDot_app : ∀ (x y : List Char), (∀ c ∈ x, c ≠ '.') → splitDot (x ++ '.' :: y) = x :: splitDot y
  | [], y, _ => by simp [splitDot]
  | c :: x, y, h => by
    have h1 := h c (by simp)
    have ih := splitDot_app x y (fun d hd => h d (by simp [hd]))
    show splitDot (c :: (x ++ '.' :: y)) = _
    simp [splitDot, h1, ih]

theorem splitDot_one : ∀ (x : List Char), (∀ c ∈ x, c ≠ '.') → splitDot x = [x]
  | [], _ => rfl
  | c :: x, h => by
    simp [splitDot, h c (by simp), splitDot_one x (fun d hd => h d (by simp [hd]))]

theorem blank_dot {s : List Char} (h : Blank s) : ∀ c ∈ s, c ≠ '.' := by
  intro c hc e; subst e; exact absurd (h _ hc) (by simp [dot_space])
theorem word_dot {s : List Char} (h : ∀ c ∈ s, isW c = true) : ∀ c ∈ s, c ≠ '.' := by
  intro c hc e; subst e; exact absurd (h _ hc) (by simp [dot_word])

theorem strip_word {a w b : List Char} (ha : Blank a) (hw : Word w) (hb : Blank b) : stripE (a ++ (w ++ b)) = w := by
  unfold stripE
  rw [(takeWhile_app ha (word_no_space (r := b) hw)).2, List.reverse_append]
  have hw' : Word w.reverse := ⟨by simpa using hw.1, by simpa using hw.2⟩
  have := (takeWhile_app (a := b.reverse) (b := w.reverse) (p := isS) (by simpa [Blank] using hb)
    (by simpa using word_no_space (r := []) hw')).2
  rw [this, List.reverse_reverse]

theorem takeWhile_all (p : Char → Bool) (s : List Char) : ∀ c ∈ s.takeWhile p, p c = true := by
  induction s with
  | nil => simp
  | cons d s ih =>
    by_cases h : p d
    · simpa [h] using ih
    · simp [h]

theorem dropWhile_head (p : Char → Bool) (s : List Char) : ∀ c r, s.dropWhile p = c :: r → p c = false := by
  induction s with
  | nil => simp
  | cons d s ih =>
    by_cases h : p d
    · simpa [h] using ih
    · intro c r e
      simp only [List.dropWhile_cons, h] at e
      cases e; simpa using h

/-- One pass of the two: no dot, or no word after it; or a dot and a word. -/
theorem more_cases (n : Nat) (s : List Char) :
    (moreE (n + 1) s = [] ∧ namesE (n + 1) s = [] ∧
      ∀ r, s.dropWhile isS = '.' :: r → (r.dropWhile isS).takeWhile isW = []) ∨
    ∃ r, s.dropWhile isS = '.' :: r ∧ (r.dropWhile isS).takeWhile isW ≠ [] ∧
      moreE (n + 1) s = s.takeWhile isS ++ '.' :: (r.takeWhile isS ++ (r.dropWhile isS).takeWhile isW ++
        moreE n ((r.dropWhile isS).dropWhile isW)) ∧
      namesE (n + 1) s = String.ofList ((r.dropWhile isS).takeWhile isW) :: namesE n ((r.dropWhile isS).dropWhile isW) := by
  unfold moreE namesE
  rcases hd : s.dropWhile isS with _ | ⟨c, r⟩
  · exact .inl ⟨rfl, rfl, fun _ h => nomatch h⟩
  · by_cases hc : c = '.'
    · subst hc
      rcases hw : (r.dropWhile isS).takeWhile isW with _ | ⟨d, w⟩
      · exact .inl ⟨by simp only [hw], by simp only [hw], fun r' h => by cases h; exact hw⟩
      · exact .inr ⟨r, rfl, by simp [hw], by simp only [hw]; cases n <;> rfl, by simp only [hw]; cases n <;> rfl⟩
    · refine .inl ⟨?_, ?_, fun r' h => absurd (List.cons.inj h).1 hc⟩
      · split
        · rename_i h; exact absurd (List.cons.inj h).1 hc
        · rfl
      · split
        · rename_i h; exact absurd (List.cons.inj h).1 hc
        · rfl

/-- `split(".")` of a word, white space and what `moreE` took, and `strip()` of each piece: the word and the names. -/
theorem split_more : ∀ (n : Nat) (s a w : List Char), Blank a → Word w →
    (splitDot (a ++ (w ++ moreE n s))).map (fun p => String.ofList (stripE p)) = String.ofList w :: namesE n s := by
  intro n
  induction n with
  | zero =>
    intro s a w ha hw
    simp only [moreE, namesE]
    rw [splitDot_one _ (by intro c hc; simp only [List.append_nil, List.mem_append] at hc
                           rcases hc with hc | hc
                           · exact blank_dot ha c hc
                           · exact word_dot hw.2 c hc)]
    simp only [List.map_cons, List.map_nil, strip_word ha hw blank_nil]
  | succ n ih =>
    intro s a w ha hw
    have stop : (splitDot (a ++ (w ++ []))).map (fun p => String.ofList (stripE p)) = [String.ofList w] := by
      rw [splitDot_one _ (by intro c hc; simp only [List.append_nil, List.mem_append] at hc
                             rcases hc with hc | hc
                             · exact blank_dot ha c hc
                             · exact word_dot hw.2 c hc)]
      simp only [List.map_cons, List.map_nil, strip_word ha hw blank_nil]
    rcases more_cases n s with ⟨h1, h2, _⟩ | ⟨r, hr, hw', h1, h2⟩
    · rw [h1, h2]; exact stop
    · have hwd : Word ((r.dropWhile isS).takeWhile isW) := ⟨hw', takeWhile_all _ _⟩
      have e : a ++ (w ++ moreE (n + 1) s) =
          (a ++ (w ++ s.takeWhile isS)) ++ '.' :: (r.takeWhile isS ++ ((r.dropWhile isS).takeWhile isW ++
            moreE n ((r.dropWhile isS).dropWhile isW))) := by rw [h1]; simp [List.append_assoc]
      rw [e, h2, splitDot_app _ _ (by
        intro c hc
        simp only [List.mem_append] at hc
        rcases hc with hc | hc | hc
        · exact blank_dot ha c hc
        · exact word_dot hw.2 c hc
        · exact blank_dot (takeWhile_all _ _) c hc)]
      simp only [List.map_cons, strip_word ha hw (takeWhile_all isS s), ih _ _ _ (takeWhile_all _ _) hwd]

theorem names_unique : ∀ {s : List Char} {ps : List String}, Names s ps → ∀ n, s.length ≤ n → ps = namesE n s := by
  intro s ps h
  induction h with
  | stop s h =>
    intro n _
    cases n with
    | zero => rfl
    | succ n =>
      unfold namesE
      split
      · rename_i r hr
        split
        · rfl
        · rename_i w hw
          refine absurd ⟨s.takeWhile isS, r.takeWhile isS, (r.dropWhile isS).takeWhile isW, (r.dropWhile isS).dropWhile isW,
            ?_, takeWhile_all _ _, takeWhile_all _ _, hw, takeWhile_all _ _⟩ h
          rw [List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile, ← hr, List.takeWhile_append_dropWhile]
      · rfl
  | more sp1 sp2 w r ps h1 h2 hw hr h ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      unfold namesE
      have e1 := (takeWhile_app (b := '.' :: (sp2 ++ (w ++ r))) h1 (by intro c x e; cases e; exact dot_space)).2
      have e2 := (takeWhile_app (b := w ++ r) h2 (word_no_space hw)).2
      obtain ⟨e3, e4⟩ := takeWhile_app (b := r) hw.2 hr
      rw [e1]
      simp only [e2, e3, e4]
      split
      · exact absurd rfl hw.1
      · rw [← ih n (by simp at hn; omega)]

theorem names_exist : ∀ (n : Nat) (s : List Char), s.length ≤ n → Names s (namesE n s)
  | 0, s, h => by
    have : s = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    subst this
    refine .stop _ ?_
    rintro ⟨sp1, sp2, w, r, e, _⟩
    simp at e
  | n + 1, s, h => by
    unfold namesE
    have hs := List.takeWhile_append_dropWhile (p := isS) (l := s)
    split
    · rename_i r hr
      have hrs := List.takeWhile_append_dropWhile (p := isS) (l := r)
      have hrw := List.takeWhile_append_dropWhile (p := isW) (l := r.dropWhile isS)
      have es : s = s.takeWhile isS ++ '.' :: (r.takeWhile isS ++ ((r.dropWhile isS).takeWhile isW ++
          (r.dropWhile isS).dropWhile isW)) := by rw [hrw, hrs, ← hr, hs]
      split
      · rename_i hw
        refine .stop _ ?_
        rintro ⟨sp1, sp2, w, r', e, h1, h2, h3⟩
        have e1 := (takeWhile_app (b := '.' :: (sp2 ++ (w ++ r'))) h1 (by intro c x e; cases e; exact dot_space)).2
        rw [← e, hr] at e1
        have e2 := (List.cons.inj e1).2
        have e3 := (takeWhile_app (b := w ++ r') h2 (word_no_space h3)).2
        rw [← e2] at e3
        rw [e3] at hw
        rcases w with _ | ⟨c, w⟩
        · exact h3.1 rfl
        · simp [h3.2 c (by simp)] at hw
      · rename_i w hw
        have := Names.more (s.takeWhile isS) (r.takeWhile isS) ((r.dropWhile isS).takeWhile isW) _ _ (takeWhile_all _ _)
          (takeWhile_all _ _) ⟨hw, takeWhile_all _ _⟩ (dropWhile_head _ _)
          (names_exist n ((r.dropWhile isS).dropWhile isW) (by
            have := congrArg List.length es
            simp only [List.length_append, List.length_cons] at this
            omega))
        rw [← es] at this
        exact this
    · rename_i hn
      refine .stop _ ?_
      rintro ⟨sp1, sp2, w, r', e, h1, _⟩
      have e1 := (takeWhile_app (b := '.' :: (sp2 ++ (w ++ r'))) h1 (by intro c x e; cases e; exact dot_space)).2
      rw [← e] at e1
      exact hn _ e1

/-- `pathE` finds exactly the names of the shape `PathIs`, so that shape fixes them, for every text. -/
theorem pathE_iff (s : List Char) (path : List String) : pathE s = some path ↔ PathIs s path := by
  have hs := List.takeWhile_append_dropWhile (p := isS) (l := s)
  have hw := List.takeWhile_append_dropWhile (p := isW) (l := s.dropWhile isS)
  have hlen : ((s.dropWhile isS).dropWhile isW).length ≤ s.length := by
    have h1 := congrArg List.length hs
    have h2 := congrArg List.length hw
    simp only [List.length_append] at h1 h2
    omega
  have some_case (hne : (s.dropWhile isS).takeWhile isW ≠ []) : pathE s =
      some (String.ofList ((s.dropWhile isS).takeWhile isW) :: namesE s.length ((s.dropWhile isS).dropWhile isW)) := by
    have : identE s = some ((s.dropWhile isS).takeWhile isW ++ moreE s.length ((s.dropWhile isS).dropWhile isW)) := by
      unfold identE; split
      · rename_i h; exact absurd h hne
      · rfl
    simp only [pathE, this, Option.map_some]
    exact congrArg some (split_more s.length _ [] _ blank_nil ⟨hne, takeWhile_all _ _⟩)
  constructor
  · intro h
    by_cases hne : (s.dropWhile isS).takeWhile isW = []
    · have : identE s = none := by unfold identE; rw [hne]
      simp [pathE, this] at h
    · rw [some_case hne] at h
      refine ⟨_, _, _, _, ?_, takeWhile_all isS s, ⟨hne, takeWhile_all _ _⟩, dropWhile_head _ _, names_exist _ _ hlen,
        (Option.some.inj h).symm⟩
      rw [hw, hs]
  · rintro ⟨sp, w, r, ps, rfl, h1, h2, h3, h4, rfl⟩
    have e1 := (takeWhile_app (b := w ++ r) h1 (word_no_space h2)).2
    obtain ⟨e2, e3⟩ := takeWhile_app (b := r) h2.2 h3
    rw [e1, e2, e3] at some_case
    rw [e1, e3] at hlen
    rw [some_case h2.1, ← names_unique h4 _ hlen]

end PyLean.CoreLibs.EnumDC.Eff
