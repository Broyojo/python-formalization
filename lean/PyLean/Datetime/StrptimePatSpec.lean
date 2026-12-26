import PyLean.Datetime.StrptimeWhole

/-!
What `TimeRE.pattern`, `TimeRE.__init__` and `TimeRE.compile` do (Lib/_strptime.py:343-504), over any world. Each statement
is about a function `f` of the same type, holds of the mirror (`_is`), and holds of nothing else (`_unique`).
-/

namespace PyLean.Datetime

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {α β σ Rx : Type}

theorem next_det {m : Py α × σ} {R R' : Py β × σ} {k k' : α → σ → Prop} (h : Then m R k) (h' : Then m R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hm : m with ⟨e | a, s⟩
  · exact (h.1 e s hm).trans (h'.1 e s hm).symm
  · exact hk a s (h.2 a s hm) (h'.2 a s hm)

theorem next_step {m : EM σ α} {f : α → EM σ β} {s : σ} {R : Py β × σ} {k : α → σ → Prop} (hR : R = (m >>= f) s)
    (h : ∀ a s', R = f a s' → k a s') : Then (m s) R k := then_run hR fun a s' _ => h a s'

/-! ### `TimeRE.pattern` -/

/-- `re_sub(r'\s+', r'\\s+', s)`: each longest run of white space is the three characters `\s+`. -/
inductive Spaced : List Char → List Char → Prop where
  | nil : Spaced [] []
  | run (ws rest out : List Char) : ws ≠ [] → (∀ c ∈ ws, isReSpace c = true) → (∀ c ∈ rest.head?, isReSpace c = false) →
      Spaced rest out → Spaced (ws ++ rest) ("\\s+".toList ++ out)
  | other (c : Char) (rest out : List Char) : isReSpace c = false → Spaced rest out → Spaced (c :: rest) (c :: out)

/-- The text after a `%` is `directive ++ rest`, where `directive` is what `[-_0^#]*[0-9]*([OE]?[:\\]?.?)` matches: flags,
then a width, then `O` or `E`, then `:` or a backslash, then one character that is no newline, each as long as it can be and
each possibly empty. -/
def DirectiveOf (s directive rest : List Char) : Prop :=
  ∃ flags width oe colon last : List Char,
    s = flags ++ (width ++ (oe ++ (colon ++ (last ++ rest)))) ∧ directive = flags ++ width ++ oe ++ colon ++ last ∧
    (∀ c ∈ flags, c ∈ "-_0^#".toList) ∧ (∀ c ∈ (width ++ (oe ++ (colon ++ (last ++ rest)))).head?, c ∉ "-_0^#".toList) ∧
    (∀ c ∈ width, '0' ≤ c ∧ c ≤ '9') ∧ (∀ c ∈ (oe ++ (colon ++ (last ++ rest))).head?, ¬('0' ≤ c ∧ c ≤ '9')) ∧
    ((∃ c, oe = [c] ∧ (c = 'O' ∨ c = 'E')) ∨ oe = [] ∧ ∀ c ∈ (colon ++ (last ++ rest)).head?, ¬(c = 'O' ∨ c = 'E')) ∧
    ((∃ c, colon = [c] ∧ (c = ':' ∨ c = '\\')) ∨ colon = [] ∧ ∀ c ∈ (last ++ rest).head?, ¬(c = ':' ∨ c = '\\')) ∧
    ((∃ c, last = [c] ∧ c ≠ '\n') ∨ last = [] ∧ ∀ c ∈ rest.head?, c = '\n')

/-- `re_sub` with `repl` over `s`, from left to right: `found` are the directives, each without its `%`, and the text has the
entry of the dict in place of each. The first one that is no key ends it, with that key as the error. -/
inductive Directives (map : String → Option String) : List Char → List String → Except String (List Char) → Prop where
  | nil : Directives map [] [] (.ok [])
  | char (c : Char) (s : List Char) (found : List String) (r : Except String (List Char)) : c ≠ '%' →
      Directives map s found r → Directives map (c :: s) found (r.map (c :: ·))
  | entry (s d rest : List Char) (v : String) (found : List String) (r : Except String (List Char)) : DirectiveOf s d rest →
      map (String.ofList d) = some v → Directives map rest found r →
      Directives map ('%' :: s) (String.ofList d :: found) (r.map (v.toList ++ ·))
  | bad (s d rest : List Char) : DirectiveOf s d rest → map (String.ofList d) = none →
      Directives map ('%' :: s) [String.ofList d] (.error (String.ofList d))

/-- `pattern(format)`. First each of `\ . ^ $ * + ? ( ) { } [ ] |` gets a backslash, then each run of white space becomes
`\s+`, then each apostrophe becomes `['ʼ]`. Then the directives are replaced: one that is no key is its `KeyError`. After that,
a format with none of the directives `Y`, `y` and `G` is a `ValueError` if it has `d`, and otherwise gives the
`DeprecationWarning` if it has `e`: an exception of `warnings.warn` is the outcome. -/
def PatternIs (f : {σ Rx : Type} → SWorld σ Rx → (String → Option String) → String → EM σ String) : Prop :=
  ∀ {σ Rx : Type} (w : SWorld σ Rx) (map : String → Option String) (format : String) (s : σ) (spaced : List Char)
    (found : List String) (r : Except String (List Char)),
    Spaced (format.toList.flatMap fun c => if c ∈ "\\.^$*+?(){}[]|".toList then ['\\', c] else [c]) spaced →
    Directives map (spaced.flatMap fun c => if c = '\'' then ['[', '\'', 'ʼ', ']'] else [c]) found r →
    match r with
    | .error k => f w map format s = (.error (.keyError k), s)
    | .ok t =>
      if "Y" ∈ found ∨ "y" ∈ found ∨ "G" ∈ found then f w map format s = (.ok (String.ofList t), s)
      else if "d" ∈ found then f w map format s = (.error (.valueError dayWithoutYearMsg), s)
      else if "e" ∈ found then
        Then (w.warn eWithoutYearMsg s) (f w map format s) fun _ s' => f w map format s = (.ok (String.ofList t), s')
      else f w map format s = (.ok (String.ofList t), s)

theorem dropWhile_run (p : Char → Bool) (ws rest : List Char) (h : ∀ c ∈ ws, p c = true) (hr : ∀ c ∈ rest.head?, p c = false) :
    (ws ++ rest).dropWhile p = rest ∧ (ws ++ rest).takeWhile p = ws := by
  induction ws with
  | nil =>
    cases rest with
    | nil => simp
    | cons c r => simp [hr c rfl]
  | cons c ws ih =>
    obtain ⟨a, b⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp [h c List.mem_cons_self, a, b]

theorem head_dropWhile (p : Char → Bool) (l : List Char) : ∀ c ∈ (l.dropWhile p).head?, p c = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · rw [List.dropWhile_cons_of_pos h]; exact ih
    · rw [List.dropWhile_cons_of_neg h]
      intro c hc
      cases hc
      exact Bool.eq_false_iff.mpr h

theorem spaced_eq {a b : List Char} (h : Spaced a b) : ∀ n, a.length ≤ n → spaceFormatF n a = b := by
  induction h with
  | nil => intro n _; cases n <;> rfl
  | run ws rest out hne hws hr _ ih =>
    intro n hn
    cases ws with
    | nil => exact absurd rfl hne
    | cons c ws =>
      cases n with
      | zero => simp at hn
      | succ n =>
        rw [List.cons_append]
        unfold spaceFormatF
        rw [if_pos (hws c List.mem_cons_self),
          (dropWhile_run isReSpace ws rest (fun c hc => hws c (List.mem_cons_of_mem _ hc)) hr).1,
          ih n (by simp at hn; omega)]
  | other c rest out hc _ ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      unfold spaceFormatF
      rw [if_neg (by simp [hc]), ih n (by simpa using hn)]

theorem spaced_exists (n : Nat) (a : List Char) (h : a.length ≤ n) : ∃ b, Spaced a b := by
  induction n generalizing a with
  | zero => cases a with
    | nil => exact ⟨_, .nil⟩
    | cons => simp at h
  | succ n ih =>
    cases a with
    | nil => exact ⟨_, .nil⟩
    | cons c a =>
      by_cases hc : isReSpace c = true
      · obtain ⟨b, hb⟩ := ih (a.dropWhile isReSpace) (by
          have := (List.dropWhile_sublist (l := a) isReSpace).length_le
          simp at h; omega)
        refine ⟨"\\s+".toList ++ b, ?_⟩
        rw [← List.takeWhile_append_dropWhile (p := isReSpace) (l := a), ← List.cons_append]
        refine .run (c :: a.takeWhile isReSpace) _ b (by simp) (fun x hx => ?_) (head_dropWhile _ a) hb
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact (List.all_eq_true.mp (List.all_takeWhile (p := isReSpace) (l := a))) x hx
      · obtain ⟨b, hb⟩ := ih a (by simpa using h)
        exact ⟨_, .other c a b (by simpa using hc) hb⟩

theorem directiveOf_eq {s d rest : List Char} (h : DirectiveOf s d rest) : directiveAt s = (d, rest) := by
  obtain ⟨fl, wd, oe, co, la, hs, hd, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have a := dropWhile_run (fun c => "-_0^#".toList.contains c) fl _ (fun c hc => by simpa using h1 c hc)
    (fun c hc => by simpa using h2 c hc)
  have b := dropWhile_run (fun c => '0' ≤ c && c ≤ '9') wd _ (fun c hc => by simpa using h3 c hc)
    (fun c hc => by have := h4 c hc; simpa using this)
  subst hs hd
  unfold directiveAt
  simp only [a.1, a.2, b.1, b.2]
  rcases h5 with ⟨c1, rfl, k1⟩ | ⟨rfl, k1⟩ <;> rcases h6 with ⟨c2, rfl, k2⟩ | ⟨rfl, k2⟩ <;>
    rcases h7 with ⟨c3, rfl, k3⟩ | ⟨rfl, k3⟩ <;> cases rest <;> simp_all

theorem optional_exists (p : Char → Prop) (x : List Char) :
    ∃ a b, x = a ++ b ∧ ((∃ c, a = [c] ∧ p c) ∨ a = [] ∧ ∀ c ∈ b.head?, ¬p c) := by
  cases x with
  | nil => exact ⟨[], [], rfl, .inr ⟨rfl, by simp⟩⟩
  | cons c x =>
    by_cases h : p c
    · exact ⟨[c], x, rfl, .inl ⟨c, rfl, h⟩⟩
    · exact ⟨[], c :: x, rfl, .inr ⟨rfl, by simpa using h⟩⟩

theorem takeWhile_all (p : Char → Bool) (l : List Char) : ∀ c ∈ l.takeWhile p, p c = true :=
  List.all_eq_true.mp (List.all_takeWhile (p := p) (l := l))

theorem directiveOf_exists (s : List Char) : ∃ d rest, DirectiveOf s d rest := by
  let p : Char → Bool := fun c => "-_0^#".toList.contains c
  let q : Char → Bool := fun c => '0' ≤ c && c ≤ '9'
  obtain ⟨oe, x, h1, h2⟩ := optional_exists (fun c => c = 'O' ∨ c = 'E') ((s.dropWhile p).dropWhile q)
  obtain ⟨co, y, h3, h4⟩ := optional_exists (fun c => c = ':' ∨ c = '\\') x
  obtain ⟨la, z, h5, h6⟩ := optional_exists (fun c => c ≠ '\n') y
  have e2 : s.dropWhile p = (s.dropWhile p).takeWhile q ++ (oe ++ (co ++ (la ++ z))) := by
    rw [← h5, ← h3, ← h1, List.takeWhile_append_dropWhile]
  refine ⟨_, z, s.takeWhile p, (s.dropWhile p).takeWhile q, oe, co, la, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e2, List.takeWhile_append_dropWhile]
  · intro c hc; simpa [p] using takeWhile_all p s c hc
  · rw [← e2]; intro c hc; simpa [p] using head_dropWhile p s c hc
  · intro c hc; simpa [q] using takeWhile_all q _ c hc
  · rw [← h5, ← h3, ← h1]; intro c hc; simpa [q] using head_dropWhile q _ c hc
  · rw [← h5, ← h3]; exact h2
  · rw [← h5]; exact h4
  · rcases h6 with h6 | ⟨h6, h7⟩
    · exact .inl h6
    · exact .inr ⟨h6, fun c hc => Classical.byContradiction (h7 c hc)⟩

theorem directiveOf_len {s d rest : List Char} (h : DirectiveOf s d rest) : rest.length ≤ s.length := by
  obtain ⟨fl, wd, oe, co, la, hs, _⟩ := h
  rw [hs]
  simp only [List.length_append]
  omega

theorem directives_exists (map : String → Option String) (n : Nat) (s : List Char) (h : s.length ≤ n) :
    ∃ found r, Directives map s found r := by
  induction n generalizing s with
  | zero => cases s with
    | nil => exact ⟨_, _, .nil⟩
    | cons => simp at h
  | succ n ih =>
    cases s with
    | nil => exact ⟨_, _, .nil⟩
    | cons c s =>
      have hl : s.length ≤ n := by simpa using h
      by_cases hc : c = '%'
      · subst hc
        obtain ⟨d, rest, hd⟩ := directiveOf_exists s
        cases hm : map (String.ofList d) with
        | none => exact ⟨_, _, .bad s d rest hd hm⟩
        | some v =>
          obtain ⟨found, r, hr⟩ := ih rest (Nat.le_trans (directiveOf_len hd) hl)
          exact ⟨_, _, .entry s d rest v found r hd hm hr⟩
      · obtain ⟨found, r, hr⟩ := ih s hl
        exact ⟨_, _, .char c s found r hc hr⟩

theorem directives_eq {map : String → Option String} {s : List Char} {found : List String} {r : Except String (List Char)}
    (h : Directives map s found r) : ∀ n f, s.length ≤ n →
      replaceDirectives map n f s = r.map fun t => (t, found.foldl PatFlags.note f) := by
  induction h with
  | nil => intro n f _; cases n <;> rfl
  | char c s found r hc _ ih =>
    intro n f hn
    cases n with
    | zero => simp at hn
    | succ n =>
      unfold replaceDirectives
      split
      · contradiction
      · rename_i heq; exact absurd (List.cons.inj heq).1 hc
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        rw [ih n f (by simpa using hn)]
        cases r <;> rfl
  | entry s d rest v found r hd hm _ ih =>
    intro n f hn
    cases n with
    | zero => simp at hn
    | succ n =>
      unfold replaceDirectives
      simp only [directiveOf_eq hd, hm]
      rw [ih n _ (Nat.le_trans (directiveOf_len hd) (by simpa using hn))]
      cases r <;> rfl
  | bad s d rest hd hm =>
    intro n f hn
    cases n with
    | zero => simp at hn
    | succ n =>
      unfold replaceDirectives
      simp only [directiveOf_eq hd, hm]
      rfl

theorem note_flags (found : List String) (f : PatFlags) :
    ((found.foldl PatFlags.note f).year = true ↔ f.year = true ∨ "Y" ∈ found ∨ "y" ∈ found ∨ "G" ∈ found) ∧
    ((found.foldl PatFlags.note f).dayD = true ↔ f.dayD = true ∨ "d" ∈ found) ∧
    ((found.foldl PatFlags.note f).dayE = true ↔ f.dayE = true ∨ "e" ∈ found) := by
  induction found generalizing f with
  | nil => simp
  | cons d found ih =>
    obtain ⟨a, b, c⟩ := ih (f.note d)
    rw [List.foldl_cons, a, b, c]
    unfold PatFlags.note
    split
    · simp
    · simp
    · simp
    · simp
    · simp
    · rename_i h1 h2 h3 h4 h5
      have n1 : ("Y" = d) = False := eq_false fun h => h1 h.symm
      have n2 : ("y" = d) = False := eq_false fun h => h2 h.symm
      have n3 : ("G" = d) = False := eq_false fun h => h3 h.symm
      have n4 : ("d" = d) = False := eq_false fun h => h4 h.symm
      have n5 : ("e" = d) = False := eq_false fun h => h5 h.symm
      simp only [List.mem_cons, n1, n2, n3, n4, n5, false_or, and_self]

theorem pattern_is : PatternIs patternE := by
  intro σ Rx w map format s sp found r h1 h2
  have e1 : (format.toList.flatMap fun c => if c ∈ "\\.^$*+?(){}[]|".toList then ['\\', c] else [c]) = escapeFormat format.toList := by
    unfold escapeFormat; simp
  rw [e1] at h1
  have e2 : spaceFormat (escapeFormat format.toList) = sp := spaced_eq h1 _ (Nat.le_refl _)
  have e3 : (sp.flatMap fun c => if c = '\'' then ['[', '\'', 'ʼ', ']'] else [c]) = quoteFormat sp := rfl
  rw [e3] at h2
  have e4 := directives_eq h2 _ {} (Nat.le_refl _)
  have hp : patternE w map format = match r.map fun t => (t, found.foldl PatFlags.note {}) with
      | .error k => raise (.keyError k)
      | .ok (t, f) =>
        if f.year then pure (String.ofList t)
        else if f.dayD then raise (.valueError dayWithoutYearMsg)
        else if f.dayE then do
          w.warn eWithoutYearMsg
          pure (String.ofList t)
        else pure (String.ofList t) := by
    unfold patternE
    simp only [e2, e4]
    rfl
  obtain ⟨a, b, c⟩ := note_flags found {}
  simp only [Bool.false_eq_true, false_or] at a b c
  cases r with
  | error k => show patternE w map format s = _; rw [hp]; rfl
  | ok t =>
    simp only [Except.map] at hp ⊢
    by_cases hy : "Y" ∈ found ∨ "y" ∈ found ∨ "G" ∈ found
    · simp only [if_pos hy]
      rw [hp, if_pos (a.mpr hy)]; rfl
    · have ha := mt a.mp hy
      by_cases hd : "d" ∈ found
      · simp only [if_neg hy, if_pos hd]
        rw [hp, if_neg ha, if_pos (b.mpr hd)]; rfl
      · have hb := mt b.mp hd
        by_cases he : "e" ∈ found
        · simp only [if_neg hy, if_neg hd, if_pos he]
          rw [hp, if_neg ha, if_neg hb, if_pos (c.mpr he)]
          exact next_step rfl fun _ _ h => h
        · have hc := mt c.mp he
          simp only [if_neg hy, if_neg hd, if_neg he]
          rw [hp, if_neg ha, if_neg hb, if_neg hc]; rfl

theorem pattern_unique {f : {σ Rx : Type} → SWorld σ Rx → (String → Option String) → String → EM σ String} (h : PatternIs f)
    (w : SWorld σ Rx) (map : String → Option String) (format : String) (s : σ) : f w map format s = patternE w map format s := by
  obtain ⟨sp, h1⟩ := spaced_exists _ (format.toList.flatMap fun c => if c ∈ "\\.^$*+?(){}[]|".toList then ['\\', c] else [c])
    (Nat.le_refl _)
  obtain ⟨found, r, h2⟩ := directives_exists map _ (sp.flatMap fun c => if c = '\'' then ['[', '\'', 'ʼ', ']'] else [c])
    (Nat.le_refl _)
  have a := h w map format s sp found r h1 h2
  have b := pattern_is w map format s sp found r h1 h2
  cases r with
  | error k => exact Eq.trans a (Eq.symm b)
  | ok t =>
    simp only at a b
    split at a
    · rename_i hy; rw [if_pos hy] at b; exact a.trans b.symm
    · rename_i hy
      rw [if_neg hy] at b
      split at a
      · rename_i hy; rw [if_pos hy] at b; exact a.trans b.symm
      · rename_i hy
        rw [if_neg hy] at b
        split at a
        · rename_i hy; rw [if_pos hy] at b; exact next_det a b fun _ _ h h' => h.trans h'.symm
        · rename_i hy; rw [if_neg hy] at b; exact a.trans b.symm

/-! ### `TimeRE.__init__` -/

/-- The entries of the dict before the eight formats are added (Lib/_strptime.py:354-421), for a `LocaleTime` `lt`: the keys and
their regular expressions. The names of a locale go through `__seqToRE`, the months without the empty name of month 0
and with the names `_fixmonths` adds. The entries `O` and a letter have the alternative digits of the locale before the usual numbers, when it has a
list of them, even an empty one. -/
def baseEntry (lt : LocaleTimeV) : String → Option String
  | "d" | "e" => some "(?P<d>3[0-1]|[1-2]\\d|0[1-9]|[1-9]| [1-9])"
  | "f" => some "(?P<f>[0-9]{1,6})"
  | "H" | "k" => some "(?P<H>2[0-3]|[0-1]\\d|\\d| \\d)"
  | "I" | "l" => some "(?P<I>1[0-2]|0[1-9]|[1-9]| [1-9])"
  | "G" => some "(?P<G>\\d\\d\\d\\d)"
  | "j" => some "(?P<j>36[0-6]|3[0-5]\\d|[1-2]\\d\\d|0[1-9]\\d|00[1-9]|[1-9]\\d|0[1-9]|[1-9])"
  | "m" => some "(?P<m>1[0-2]|0[1-9]|[1-9])"
  | "M" => some "(?P<M>[0-5]\\d|\\d)"
  | "S" => some "(?P<S>6[0-1]|[0-5]\\d|\\d)"
  | "U" => some "(?P<U>5[0-3]|[0-4]\\d|\\d)"
  | "W" => some "(?P<W>5[0-3]|[0-4]\\d|\\d)"
  | "w" => some "(?P<w>[0-6])"
  | "u" => some "(?P<u>[1-7])"
  | "V" => some "(?P<V>5[0-3]|0[1-9]|[1-4]\\d|\\d)"
  | "y" => some "(?P<y>\\d\\d)"
  | "Y" => some "(?P<Y>\\d\\d\\d\\d)"
  | "z" => some "(?P<z>([+-]\\d\\d:?[0-5]\\d(:?[0-5]\\d(\\.\\d{1,6})?)?)|(?-i:Z))?"
  | ":z" => some "(?P<colon_z>([+-]\\d\\d:[0-5]\\d(:[0-5]\\d(\\.\\d{1,6})?)?)|(?-i:Z))?"
  | "A" => some (seqToRE lt.fWeekday "A")
  | "a" => some (seqToRE lt.aWeekday "a")
  | "B" => some (seqToRE (fixMonths (lt.fMonth.drop 1)) "B")
  | "b" => some (seqToRE (fixMonths (lt.aMonth.drop 1)) "b")
  | "p" | "P" | "Op" => some (seqToRE lt.amPm "p")
  | "Z" => some (seqToRE lt.timezone.flatten "Z")
  | "n" | "t" => some "\\s*"
  | "%" => some "%"
  | "Od" | "Oe" => some (match lt.altDigits with
    | none => "(?P<d>\\d\\d|\\d| \\d)"
    | some ds => seqToRE ((ds.drop 1).take 31) "d" (some "3[0-1]|[1-2][0-9]|0[1-9]|[1-9]"))
  | "Om" => some (match lt.altDigits with
    | none => "(?P<m>\\d\\d|\\d| \\d)"
    | some ds => seqToRE ((ds.drop 1).take 12) "m" (some "1[0-2]|0[1-9]|[1-9]"))
  | "Ow" => some (match lt.altDigits with
    | none => "(?P<w>\\d)"
    | some ds => seqToRE (ds.take 7) "w" (some "[0-6]"))
  | "Oy" => some (match lt.altDigits with
    | none => "(?P<y>\\d\\d|\\d| \\d)"
    | some ds => seqToRE ds "y" (some "[0-9][0-9]"))
  | "OC" => some (match lt.altDigits with
    | none => "(?P<C>\\d\\d|\\d| \\d)"
    | some ds => seqToRE ds "C" (some "[0-9][0-9]"))
  | "OH" => some (match lt.altDigits with
    | none => "(?P<H>\\d\\d|\\d| \\d)"
    | some ds => seqToRE (ds.take 24) "H" (some "2[0-3]|[0-1][0-9]|[0-9]"))
  | "OI" => some (match lt.altDigits with
    | none => "(?P<I>\\d\\d|\\d| \\d)"
    | some ds => seqToRE ((ds.drop 1).take 12) "I" (some "1[0-2]|0[1-9]|[1-9]"))
  | "OM" => some (match lt.altDigits with
    | none => "(?P<M>\\d\\d|\\d| \\d)"
    | some ds => seqToRE (ds.take 60) "M" (some "[0-5][0-9]|[0-9]"))
  | "OS" => some (match lt.altDigits with
    | none => "(?P<S>\\d\\d|\\d| \\d)"
    | some ds => seqToRE (ds.take 62) "S" (some "6[0-1]|[0-5][0-9]|[0-9]"))
  | _ => none

/-- `map` with the entry `key`. -/
def withEntry (map : String → Option String) (key value : String) : String → Option String :=
  fun k => if k = key then some value else map k

/-- The next steps set `self[key] = self.pattern(format)` for each pair, in order; `pattern` sees the entries set so far, and
an exception of it is the outcome. Then `k` holds of all the entries. -/
def EntriesThen (w : SWorld σ Rx) (R : Py β × σ) (k : (String → Option String) → σ → Prop) :
    List (String × String) → (String → Option String) → σ → Prop
  | [], map, s => k map s
  | (key, format) :: rest, map, s =>
    Then (patternE w map format s) R fun p s => EntriesThen w R k rest (withEntry map key p) s

/-- `TimeRE(locale_time)`. The argument is used if it is true; for a false one, and for none, it is a new `LocaleTime()`. Its
exception, and the one of the truth test, is the outcome. Then the dict is `baseEntry` and the eight formats, in this
order: a format of the locale with an unknown directive is a `KeyError`, one with `%d` and no year a `ValueError`. -/
def InitIs (f : {σ Rx : Type} → SWorld σ Rx → EM σ Bool × LocaleObj → EM σ TimeREObj) : Prop :=
  ∀ {σ Rx : Type} (w : SWorld σ Rx) (truth : EM σ Bool) (given' : LocaleObj) (s : σ) (R : Py TimeREObj × σ),
    R = f w (truth, given') s →
    Then (truth s) R fun t s =>
      let rest (lt : LocaleObj) (s : σ) : Prop :=
        EntriesThen w R (fun map s => R = (.ok ⟨lt, map⟩, s))
          [("D", "%m/%d/%y"), ("F", "%Y-%m-%d"), ("T", "%H:%M:%S"), ("R", "%H:%M"), ("r", lt.v.lcTimeAmpm),
            ("X", lt.v.lcTime), ("x", lt.v.lcDate), ("c", lt.v.lcDateTime)] (baseEntry lt.v) s
      if t then rest given' s else Then (w.newLocale s) R rest

theorem w_entry : strReplace "(?P<U>5[0-3]|[0-4]\\d|\\d)" "U" "W" = "(?P<W>5[0-3]|[0-4]\\d|\\d)" := by decide +kernel

set_option maxRecDepth 100000 in
theorem base_keys (lt : LocaleTimeV) : (timeREBase lt).map (·.1) =
    ["d", "f", "H", "k", "I", "l", "G", "j", "m", "M", "S", "U", "w", "u", "V", "y", "Y", "z", ":z", "A", "a", "B", "b", "p",
      "Z", "n", "t", "%"] ++
    (if lt.altDigits = none then ["Od", "Om", "Oy", "OC", "OH", "OI", "OM", "OS", "Ow"]
      else ["Od", "Om", "Ow", "Oy", "OC", "OH", "OI", "OM", "OS"]) ++ ["e", "Oe", "P", "Op", "W"] := by
  unfold timeREBase
  cases lt.altDigits <;> rfl

set_option maxRecDepth 100000 in
theorem base_lookup (lt : LocaleTimeV) : (fun k => (timeREBase lt).lookup k) = baseEntry lt := by
  funext k
  unfold baseEntry
  split
  all_goals first
    | rfl
    | (unfold timeREBase; cases lt.altDigits <;> rfl)
    | (rw [← w_entry]; unfold timeREBase; cases lt.altDigits <;> rfl)
    | skip
  rw [List.lookup_eq_none_iff]
  intro p hp
  have hk := List.mem_map_of_mem (f := (·.1)) hp
  rw [base_keys] at hk
  have : k ≠ p.1 := by
    intro e
    rw [← e] at hk
    split at hk <;> simp_all
  simpa using this

theorem entries_step {w : SWorld σ Rx} {R : Py β × σ} {k : (String → Option String) → σ → Prop}
    {g : (String → Option String) → EM σ β} (hk : ∀ m s, R = g m s → k m s) :
    ∀ (l : List (String × String)) (map : String → Option String) (s : σ),
      R = (setPatterns w l map >>= g) s → EntriesThen w R k l map s
  | [], _, _, hR => hk _ _ hR
  | (key, format) :: l, map, s, hR => by
    refine next_step (f := fun p => setPatterns w l (withEntry map key p) >>= g) (hR.trans ?_)
      fun p s hR => entries_step hk l _ _ hR
    simp only [setPatterns, bind_run]
    rcases patternE w map format s with ⟨_ | _, _⟩ <;> rfl

theorem init_is : InitIs timeREInit := by
  intro σ Rx w truth lt s R hR
  refine next_step hR fun t s hR => ?_
  cases t with
  | true =>
    refine entries_step (fun _ _ h => h) _ _ _ ?_
    rw [← base_lookup]
    exact hR
  | false =>
    refine next_step hR fun lt s hR => ?_
    refine entries_step (fun _ _ h => h) _ _ _ ?_
    rw [← base_lookup]
    exact hR

theorem entries_det {w : SWorld σ Rx} {R R' : Py β × σ} {k k' : (String → Option String) → σ → Prop}
    (hk : ∀ m s, k m s → k' m s → R = R') : ∀ (l : List (String × String)) (map : String → Option String) (s : σ),
    EntriesThen w R k l map s → EntriesThen w R' k' l map s → R = R'
  | [], _, _, h, h' => hk _ _ h h'
  | _ :: l, _, _, h, h' => next_det h h' fun _ _ h h' => entries_det hk l _ _ h h'

theorem init_unique {f : {σ Rx : Type} → SWorld σ Rx → EM σ Bool × LocaleObj → EM σ TimeREObj} (h : InitIs f)
    (w : SWorld σ Rx) (a : EM σ Bool × LocaleObj) (s : σ) : f w a s = timeREInit w a s := by
  refine next_det (h w a.1 a.2 s _ rfl) (init_is w a.1 a.2 s _ rfl) fun t s h h' => ?_
  cases t with
  | true => exact entries_det (fun _ _ h h' => h.trans h'.symm) _ _ _ h h'
  | false => exact next_det h h' fun _ _ h h' => entries_det (fun _ _ h h' => h.trans h'.symm) _ _ _ h h'

/-! ### `TimeRE.compile` -/

/-- `compile(format)`: the outcome of `pattern(format)` when that raises, so the `KeyError` of an unknown directive too; otherwise
the outcome of `re.compile` for that pattern and `re.IGNORECASE`, whatever it is, and nothing else happens. -/
def CompileIs (f : {σ Rx : Type} → SWorld σ Rx → (String → Option String) → String → EM σ Rx) : Prop :=
  ∀ {σ Rx : Type} (w : SWorld σ Rx) (map : String → Option String) (format : String) (s : σ) (R : Py Rx × σ),
    R = f w map format s → Then (patternE w map format s) R fun p s => R = w.reCompile p 2 s

theorem compile_is : CompileIs compileE := fun _ _ _ _ _ hR => next_step hR fun _ _ h => h

theorem compile_unique {f : {σ Rx : Type} → SWorld σ Rx → (String → Option String) → String → EM σ Rx} (h : CompileIs f)
    (w : SWorld σ Rx) (map : String → Option String) (format : String) (s : σ) :
    f w map format s = compileE w map format s :=
  next_det (h w map format s _ rfl) (compile_is w map format s _ rfl) fun _ _ h h' => h.trans h'.symm

end

end PyLean.Datetime
