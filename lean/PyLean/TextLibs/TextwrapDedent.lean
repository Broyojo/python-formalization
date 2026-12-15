import PyLean.TextLibs.TextwrapFull

/-!
`textwrap.dedent` and `textwrap.indent`, for every input.

`dedent` compares only the smallest and the largest non-blank line (`min`, `max`); the theorem says that
this finds the longest run of spaces and tabs that starts every non-blank line, since in the
lexicographic order a common prefix of the two ends is common to everything between them.
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-! ## The order on `str` -/

theorem strLt_irrefl (a : List Nat) : strLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [strLt, ih]

theorem strLt_trans : ∀ (a b c : List Nat), strLt a b = true → strLt b c = true → strLt a c = true := by
  intro a
  induction a with
  | nil =>
    intro b c h1 h2
    cases c with
    | nil => cases b <;> simp [strLt] at h1 h2
    | cons _ _ => rfl
  | cons x xs ih =>
    intro b c h1 h2
    cases b with
    | nil => simp [strLt] at h1
    | cons y ys =>
      cases c with
      | nil => simp [strLt] at h2
      | cons z zs =>
        simp only [strLt] at h1 h2 ⊢
        by_cases hxy : x = y
        · subst hxy
          by_cases hxz : x = z
          · subst hxz; simp at h1 h2 ⊢; exact ih _ _ h1 h2
          · simp [hxz] at h2 ⊢; exact h2
        · simp [hxy] at h1
          by_cases hyz : y = z
          · subst hyz; simp [hxy]; exact h1
          · simp [hyz] at h2
            have : x ≠ z := by omega
            simp [this]; omega

theorem strLt_total : ∀ (a b : List Nat), strLt a b = false → a = b ∨ strLt b a = true := by
  intro a
  induction a with
  | nil => intro b h; cases b with
    | nil => exact .inl rfl
    | cons _ _ => simp [strLt] at h
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => exact .inr rfl
    | cons y ys =>
      simp only [strLt] at h ⊢
      by_cases hxy : x = y
      · subst hxy
        simp at h ⊢
        rcases ih ys h with h' | h'
        · exact .inl h'
        · exact .inr h'
      · simp [hxy] at h
        have : y ≠ x := fun e => hxy e.symm
        simp [this]; omega

theorem foldl_min (l : List (List Nat)) : ∀ m, (l.foldl (fun m y => if strLt y m then y else m) m = m ∨
      l.foldl (fun m y => if strLt y m then y else m) m ∈ l) ∧
    ∀ y ∈ m :: l, strLt y (l.foldl (fun m y => if strLt y m then y else m) m) = false := by
  induction l with
  | nil => intro m; simp [strLt_irrefl]
  | cons y ys ih =>
    intro m
    simp only [List.foldl_cons]
    by_cases hy : strLt y m = true
    · simp only [hy, if_true]
      obtain ⟨h1, h2⟩ := ih y
      refine ⟨.inr (by rcases h1 with h | h <;> simp [h]), ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · cases hm : strLt z (ys.foldl (fun m y => if strLt y m then y else m) y) with
        | false => rfl
        | true => have := strLt_trans _ _ _ hy hm; rw [h2 y (by simp)] at this; exact this.symm
      · exact h2 z (by simp)
      · exact h2 z (by simp [hz])
    · simp only [hy, Bool.false_eq_true, if_false]
      obtain ⟨h1, h2⟩ := ih m
      refine ⟨by rcases h1 with h | h <;> simp [h], ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact h2 z (by simp)
      · rcases strLt_total _ _ (h2 m (by simp)) with he | he
        · rw [← he]; simpa using hy
        · cases hm : strLt z (ys.foldl (fun m y => if strLt y m then y else m) m) with
          | false => rfl
          | true => have := strLt_trans _ _ _ hm he; simp [this] at hy
      · exact h2 z (by simp [hz])

theorem foldl_max (l : List (List Nat)) : ∀ m, (l.foldl (fun m y => if strLt m y then y else m) m = m ∨
      l.foldl (fun m y => if strLt m y then y else m) m ∈ l) ∧
    ∀ y ∈ m :: l, strLt (l.foldl (fun m y => if strLt m y then y else m) m) y = false := by
  induction l with
  | nil => intro m; simp [strLt_irrefl]
  | cons y ys ih =>
    intro m
    simp only [List.foldl_cons]
    by_cases hy : strLt m y = true
    · simp only [hy, if_true]
      obtain ⟨h1, h2⟩ := ih y
      refine ⟨.inr (by rcases h1 with h | h <;> simp [h]), ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · cases hm : strLt (ys.foldl (fun m y => if strLt m y then y else m) y) z with
        | false => rfl
        | true => have := strLt_trans _ _ _ hm hy; rw [h2 y (by simp)] at this; exact this.symm
      · exact h2 z (by simp)
      · exact h2 z (by simp [hz])
    · simp only [hy, Bool.false_eq_true, if_false]
      obtain ⟨h1, h2⟩ := ih m
      refine ⟨by rcases h1 with h | h <;> simp [h], ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact h2 z (by simp)
      · rcases strLt_total _ _ (h2 m (by simp)) with he | he
        · rw [he]; simpa using hy
        · cases hm : strLt (ys.foldl (fun m y => if strLt m y then y else m) m) z with
          | false => rfl
          | true => have := strLt_trans _ _ _ he hm; simp [this] at hy
      · exact h2 z (by simp [hz])

theorem strMin_spec (l : List (List Nat)) (h : l ≠ []) : strMin l ∈ l ∧ ∀ y ∈ l, strLt y (strMin l) = false := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs =>
    obtain ⟨h1, h2⟩ := foldl_min xs x
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1
    · simp [strMin, h1]
    · simp [strMin, h1]

theorem strMax_spec (l : List (List Nat)) (h : l ≠ []) : strMax l ∈ l ∧ ∀ y ∈ l, strLt (strMax l) y = false := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs =>
    obtain ⟨h1, h2⟩ := foldl_max xs x
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1
    · simp [strMax, h1]
    · simp [strMax, h1]

/-! ## The margin -/

/-- The common leading run of spaces and tabs of two lines. -/
def wsLcp : List Nat → List Nat → Nat
  | a :: as, b :: bs => if a = b ∧ (a = 32 ∨ a = 9) then wsLcp as bs + 1 else 0
  | _, _ => 0

theorem marginLoop_eq : ∀ (l1 pfx l2' : List Nat), (∃ c ∈ l1, ¬(c = 32 ∨ c = 9)) → strLt l2' l1 = false →
    marginLoop (pfx ++ l2') l1 pfx.length = .ok (pfx.length + wsLcp l1 l2') := by
  intro l1
  induction l1 with
  | nil => intro _ _ h; simp at h
  | cons c r ih =>
    intro pfx l2' hc hlt
    cases l2' with
    | nil => simp [strLt] at hlt
    | cons d r2 =>
      have hget : (pfx ++ d :: r2)[pfx.length]? = some d := by simp
      simp only [marginLoop, hget]
      by_cases hs : c = d ∧ (c = 32 ∨ c = 9)
      · obtain ⟨rfl, hw⟩ := hs
        have hn : ¬(c ≠ c ∨ ¬(c = 32 ∨ c = 9)) := by simp [hw]
        rw [if_neg hn]
        have hc' : ∃ x ∈ r, ¬(x = 32 ∨ x = 9) := by
          obtain ⟨x, hx, hx'⟩ := hc
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact absurd hw hx'
          · exact ⟨x, hx, hx'⟩
        have hlt' : strLt r2 r = false := by simpa [strLt] using hlt
        have := ih (pfx ++ [c]) r2 hc' hlt'
        simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at this
        rw [this]
        simp [wsLcp, hw]; omega
      · have hn : (c ≠ d ∨ ¬(c = 32 ∨ c = 9)) := by
          by_cases h1 : c = d
          · exact .inr (fun h2 => hs ⟨h1, h2⟩)
          · exact .inl h1
        rw [if_pos hn]
        simp [wsLcp, hs]

theorem wsLcp_le (a b : List Nat) : wsLcp a b ≤ a.length ∧ wsLcp a b ≤ b.length := by
  induction a generalizing b with
  | nil => simp [wsLcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [wsLcp]
    | cons y ys =>
      simp only [wsLcp]
      split
      · have := ih ys; simp; omega
      · simp

theorem wsLcp_take (a b : List Nat) : a.take (wsLcp a b) = b.take (wsLcp a b) ∧
    ∀ c ∈ a.take (wsLcp a b), c = 32 ∨ c = 9 := by
  induction a generalizing b with
  | nil => simp [wsLcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [wsLcp]
    | cons y ys =>
      simp only [wsLcp]
      split
      · rename_i h
        obtain ⟨rfl, hw⟩ := h
        obtain ⟨h1, h2⟩ := ih ys
        refine ⟨by simp [h1], ?_⟩
        intro c hc
        simp only [List.take_succ_cons, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hw
        · exact h2 c hc
      · simp

theorem wsLcp_stop (a b : List Nat) :
    a[wsLcp a b]? = none ∨ b[wsLcp a b]? = none ∨
      ∃ c d, a[wsLcp a b]? = some c ∧ b[wsLcp a b]? = some d ∧ (c ≠ d ∨ ¬(c = 32 ∨ c = 9)) := by
  induction a generalizing b with
  | nil => simp [wsLcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [wsLcp]
    | cons y ys =>
      simp only [wsLcp]
      split
      · simpa using ih ys
      · rename_i h
        right; right
        refine ⟨x, y, by simp, by simp, ?_⟩
        by_cases hxy : x = y
        · exact .inr (fun hw => h ⟨hxy, hw⟩)
        · exact .inl hxy

/-- Between two lines in the order, a line starts with what they share. -/
theorem sandwich : ∀ (a b x : List Nat), strLt x a = false → strLt b x = false →
    x.take (wsLcp a b) = a.take (wsLcp a b) := by
  intro a
  induction a with
  | nil => intro b x _ _; simp [wsLcp]
  | cons p as ih =>
    intro b x h1 h2
    cases b with
    | nil => simp [wsLcp]
    | cons q bs =>
      simp only [wsLcp]
      split
      · rename_i h
        obtain ⟨rfl, -⟩ := h
        cases x with
        | nil => simp [strLt] at h1
        | cons y xs =>
          simp only [strLt] at h1 h2
          by_cases hy : y = p
          · subst hy
            simp at h1 h2
            simp [ih bs xs h1 h2]
          · have hy' : p ≠ y := fun e => hy e.symm
            simp [hy] at h1; simp [hy'] at h2; omega
      · simp

/-- The margin `dedent` removes: the longest run of spaces and tabs that starts every line in `nb`, and
`0` without lines. -/
def Margin (nb : List (List Nat)) (m : Nat) : Prop :=
  (∀ l ∈ nb, m ≤ l.length) ∧ (∀ l ∈ nb, ∀ l' ∈ nb, l.take m = l'.take m) ∧
  (∀ l ∈ nb, ∀ c ∈ l.take m, c = 32 ∨ c = 9) ∧
  (nb ≠ [] → ¬ ∃ c, (c = 32 ∨ c = 9) ∧ ∀ l ∈ nb, l[m]? = some c) ∧
  (nb = [] → m = 0)

theorem isSpace_32 : PyLean.UnicodeObj.isSpace 32 = true := by decide
theorem isSpace_9 : PyLean.UnicodeObj.isSpace 9 = true := by decide

/-- `textwrap.dedent`, `Lib/textwrap.py:416-444`, for every argument: an object whose `split('\n')`
raises an exception whose class has `AttributeError` or `TypeError` in its MRO (a subclass included,
`except (AttributeError, TypeError)` at :431) gives the documented `TypeError`; any other exception
passes through unchanged; a `str` has every line cut by the margin of its non-blank lines (`Margin`),
and a line of only whitespace becomes empty. -/
def DedentExact : Prop :=
  (∀ q e mro, (ExcCls.typeError ∈ mro ∨ ExcCls.attributeError ∈ mro) →
    dedentM (.other q e mro) = .error (.typeError s!"~expected str object, not '{q}'")) ∧
  (∀ q e mro, ExcCls.typeError ∉ mro → ExcCls.attributeError ∉ mro → dedentM (.other q e mro) = .error e) ∧
  ∀ s : List Nat, ∃ m, Margin ((s.splitOn 10).filter (fun l => !l.isEmpty && !isspace l)) m ∧
    dedentM (.str s) = .ok ([10].intercalate ((s.splitOn 10).map fun l => if !isspace l then l.drop m else []))

theorem dedentExact_proven : DedentExact := by
  refine ⟨?_, ?_, ?_⟩
  · intro q e mro h
    have : dedentCatches mro = true := by
      rcases h with h | h <;> simp [dedentCatches, List.contains_iff_mem, h]
    simp [dedentM, this]
  · intro q e mro h1 h2
    have : dedentCatches mro = false := by
      simp [dedentCatches, List.contains_iff_mem, h1, h2]
    simp [dedentM, this]
  · intro s
    generalize hnb : (s.splitOn 10).filter (fun l => !l.isEmpty && !isspace l) = nb
    by_cases hne : nb = []
    · refine ⟨0, ⟨by simp [hne], by simp [hne], by simp [hne], fun h => absurd hne h, fun _ => rfl⟩, ?_⟩
      have hmin : strMin ((s.splitOn 10).filter (fun l => !l.isEmpty && !isspace l)) = [] := by rw [hnb, hne]; rfl
      simp only [dedentM, hmin]
      rfl
    · obtain ⟨m1, m2⟩ := strMin_spec nb hne
      obtain ⟨x1, x2⟩ := strMax_spec nb hne
      have hmem : ∀ l ∈ nb, l ≠ [] ∧ isspace l = false := by
        intro l hl; rw [← hnb] at hl; simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hl
        exact ⟨by simpa using hl.2.1, hl.2.2⟩
      have hl1 := hmem _ m1
      have hc : ∃ c ∈ strMin nb, ¬(c = 32 ∨ c = 9) := by
        have : (strMin nb).all PyLean.UnicodeObj.isSpace = false := by
          cases h : (strMin nb).all PyLean.UnicodeObj.isSpace with
          | false => rfl
          | true => have := hl1.2; simp [isspace, h, hl1.1] at this
        obtain ⟨c, hc, hc'⟩ := List.all_eq_false.mp this
        refine ⟨c, hc, ?_⟩
        rintro (rfl | rfl)
        · exact hc' isSpace_32
        · exact hc' isSpace_9
      have hloop := marginLoop_eq (strMin nb) [] (strMax nb) hc (m2 _ x1)
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at hloop
      refine ⟨wsLcp (strMin nb) (strMax nb), ⟨?_, ?_, ?_, ?_, fun h => absurd h hne⟩, ?_⟩
      · intro l hl
        have e := sandwich (strMin nb) (strMax nb) l (m2 l hl) (x2 l hl)
        have := congrArg List.length e
        have hle := (wsLcp_le (strMin nb) (strMax nb)).1
        simp at this; omega
      · intro l hl l' hl'
        rw [sandwich _ _ l (m2 l hl) (x2 l hl), sandwich _ _ l' (m2 l' hl') (x2 l' hl')]
      · intro l hl c hc
        rw [sandwich _ _ l (m2 l hl) (x2 l hl)] at hc
        exact (wsLcp_take _ _).2 c hc
      · intro _ ⟨c, hw, hall⟩
        have h1 := hall _ m1
        have h2 := hall _ x1
        rcases wsLcp_stop (strMin nb) (strMax nb) with h | h | ⟨c', d', e1, e2, h⟩
        · rw [h] at h1; simp at h1
        · rw [h] at h2; simp at h2
        · rw [e1] at h1; rw [e2] at h2; simp at h1 h2; subst h1; subst h2
          rcases h with h | h
          · exact h rfl
          · exact h hw
      · have hne' : (strMin nb).isEmpty = false := by simp [hl1.1]
        subst hnb
        simp only [dedentM, hne', hloop]
        rfl

/-! ## `indent` -/

theorem lineBreak_ne (isLB : Nat → Bool) (s : List Nat) (hs : s ≠ []) : (StrSearch.lineBreak isLB true s).1 ≠ [] := by
  unfold StrSearch.lineBreak
  split
  · rename_i h
    intro h2
    simp only at h2
    apply hs
    have := List.takeWhile_append_dropWhile (p := fun x => !isLB x) (l := s)
    rw [h, h2] at this; simpa using this.symm
  · split <;> simp

theorem splitlines_ne (isLB : Nat → Bool) : ∀ s : List Nat, ∀ l ∈ StrSearch.splitlines isLB true s, l ≠ [] := by
  intro s
  induction s using (measure List.length).wf.induction with
  | _ s ih =>
    intro l hl
    rw [StrSearch.splitlines] at hl
    by_cases hs : s = []
    · simp [hs] at hl
    · simp only [hs, ↓reduceDIte, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact lineBreak_ne isLB s hs
      · exact ih _ (StrSearch.lineBreak_snd_len isLB true hs) l hl

theorem indentLoop_cases (p : Nat → List Nat → Py Bool) (pre : List Nat) : ∀ (ls : List (List Nat)) (k : Nat),
    (∃ bs : List Bool, bs.length = ls.length ∧ (∀ i (h : i < ls.length) (h' : i < bs.length), p (k + i) ls[i] = .ok bs[i]) ∧
      indentLoop p pre k ls = .ok (List.zipWith (fun b l => if b then [pre, l] else [l]) bs ls).flatten) ∨
    (∃ i e, ∃ h : i < ls.length, (∀ j (hj : j < i), ∃ b, p (k + j) (ls[j]'(by omega)) = .ok b) ∧
      p (k + i) ls[i] = .error e ∧ indentLoop p pre k ls = .error e) := by
  intro ls
  induction ls with
  | nil => intro k; exact .inl ⟨[], rfl, by simp, rfl⟩
  | cons l ls ih =>
    intro k
    cases hp : p k l with
    | error e =>
      refine .inr ⟨0, e, by simp, by simp, by simpa using hp, ?_⟩
      simp [indentLoop, hp]; rfl
    | ok b =>
      rcases ih (k + 1) with ⟨bs, h1, h2, h3⟩ | ⟨i, e, hi, h1, h2, h3⟩
      · refine .inl ⟨b :: bs, by simp [h1], ?_, ?_⟩
        · intro i h h'
          cases i with
          | zero => simpa using hp
          | succ j => have := h2 j (by simpa using h) (by simpa using h'); simpa [Nat.add_assoc, Nat.add_comm 1] using this
        · simp only [indentLoop, hp, h3]
          cases b <;> rfl
      · refine .inr ⟨i + 1, e, by simpa using hi, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2, ?_⟩
        · intro j hj
          cases j with
          | zero => exact ⟨b, by simpa using hp⟩
          | succ j' => obtain ⟨b', hb⟩ := h1 j' (by omega); exact ⟨b', by simpa [Nat.add_assoc, Nat.add_comm 1] using hb⟩
        · simp only [indentLoop, hp, h3]; rfl

/-- `textwrap.indent`, `Lib/textwrap.py:447-469`, for every text and prefix: the lines of
`text.splitlines(True)` (non-empty, and together the text) each get the prefix in front when selected.
Without a predicate a line is selected unless it is all whitespace. With one, it is called on each line
in order and selects by its truth value; its first exception propagates, with no later call. -/
def IndentExact : Prop :=
  ∀ (text pre : List Nat),
    (StrSearch.strSplitlines text true).flatten = text ∧ (∀ l ∈ StrSearch.strSplitlines text true, l ≠ []) ∧
    indentM text pre none =
      .ok ((StrSearch.strSplitlines text true).map
        (fun l => (if l.all PyLean.UnicodeObj.isSpace then [] else pre) ++ l)).flatten ∧
    ∀ p : Nat → List Nat → Py Bool,
      (∃ bs : List Bool, bs.length = (StrSearch.strSplitlines text true).length ∧
        (∀ i (h : i < (StrSearch.strSplitlines text true).length) (h' : i < bs.length),
          p i (StrSearch.strSplitlines text true)[i] = .ok bs[i]) ∧
        indentM text pre (some p) = .ok (List.zipWith (fun b l => (if b then pre else []) ++ l) bs
          (StrSearch.strSplitlines text true)).flatten) ∨
      (∃ i e, ∃ h : i < (StrSearch.strSplitlines text true).length,
        (∀ j (hj : j < i), ∃ b, p j ((StrSearch.strSplitlines text true)[j]'(by omega)) = .ok b) ∧
        p i (StrSearch.strSplitlines text true)[i] = .error e ∧ indentM text pre (some p) = .error e)

theorem zipWith_flatten (pre : List Nat) : ∀ (bs : List Bool) (ls : List (List Nat)),
    (List.zipWith (fun b l => if b then [pre, l] else [l]) bs ls).flatten.flatten =
      (List.zipWith (fun b l => (if b then pre else []) ++ l) bs ls).flatten
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, l :: ls => by cases b <;> simp [zipWith_flatten pre bs ls]

theorem indentExact_proven : IndentExact := by
  intro text pre
  have hne := splitlines_ne StrSearch.uniLinebreak text
  refine ⟨StrSearch.splitlines_flatten _ text, hne, ?_, ?_⟩
  · simp only [indentM]
    congr 2
    apply List.map_congr_left
    intro l hl
    have := hne l hl
    cases h : l.all PyLean.UnicodeObj.isSpace <;> simp [isspace, this, h]
  · intro p
    rcases indentLoop_cases p pre (StrSearch.strSplitlines text true) 0 with ⟨bs, h1, h2, h3⟩ | ⟨i, e, hi, h1, h2, h3⟩
    · refine .inl ⟨bs, h1, fun i h h' => by simpa using h2 i h h', ?_⟩
      simp only [indentM, h3]
      show Except.ok _ = _
      rw [zipWith_flatten]
    · refine .inr ⟨i, e, hi, fun j hj => by simpa using h1 j hj, by simpa using h2, ?_⟩
      simp only [indentM, h3]; rfl

end PyLean.TextLibs.Textwrap
