import PyLean.TextLibs.Dt.ParseLaw

/-! Lib/doctest.py: the laws of _parse_example, parse, get_examples and get_doctest -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _parse_example -/
/-- The line begins with a letter, a digit or _. -/
def WordStart (l : T) : Prop := ∃ c r, l = c :: r ∧ (UnicodeObj.isAlnum c = true ∨ c = 95)
/-- The first line of want is one of the two headers and white space, and m begins at the first line below it that begins with a word character, and goes to the end. -/
def Message (want m : T) : Prop := ∃ h blanks mid l r, (h = cs "Traceback (most recent call last):" ∨ h = cs "Traceback (innermost last):") ∧ (∀ c ∈ blanks, UnicodeObj.isSpace c = true) ∧
  Parts 10 want ((h ++ blanks) :: (mid ++ l :: r)) ∧ (∀ x ∈ mid, ¬WordStart x) ∧ WordStart l ∧ m = joinC 10 (l :: r)
theorem wordStart_iff (l : T) : wordStart l = true ↔ WordStart l := by
  unfold wordStart WordStart
  cases l with
  | nil => simp
  | cons c r => simp only [Bool.or_eq_true, beq_iff_eq]; exact ⟨fun h => ⟨c, r, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩
theorem drop_first {α : Type} {p : α → Bool} : ∀ {l : List α} {a r}, l.dropWhile p = a :: r → p a = false ∧ ∃ m, l = m ++ a :: r ∧ ∀ x ∈ m, p x = true
  | [], _, _, h => by simp at h
  | x :: l, a, r, h => by
    by_cases hx : p x = true
    · rw [List.dropWhile_cons_of_pos hx] at h
      obtain ⟨h1, m, rfl, h2⟩ := drop_first h
      exact ⟨h1, x :: m, rfl, fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exact hx; exact h2 z hz⟩
    · rw [List.dropWhile_cons_of_neg hx] at h; cases h; exact ⟨by simpa using hx, [], rfl, by simp⟩
theorem drop_pass {α : Type} {p : α → Bool} : ∀ {m : List α} {r : List α}, (∀ x ∈ m, p x = true) → (∀ x, r.head? = some x → p x = false) → (m ++ r).takeWhile p = m ∧ (m ++ r).dropWhile p = r
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], x :: r, _, h => by have := h x rfl; exact ⟨List.takeWhile_cons_of_neg (by simp [this]), List.dropWhile_cons_of_neg (by simp [this])⟩
  | x :: m, r, h1, h2 => by
    have hx := h1 x (List.mem_cons_self ..)
    obtain ⟨a, b⟩ := drop_pass (m := m) (r := r) (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) h2
    rw [List.cons_append, List.takeWhile_cons_of_pos hx, List.dropWhile_cons_of_pos hx, a, b]; exact ⟨rfl, rfl⟩
theorem message_iff (want m : T) : excMsgOf want = some m ↔ Message want m := by
  constructor
  · intro h; unfold excMsgOf at h
    split at h
    · cases h
    · rename_i l r hs
      split at h
      · rename_i hh
        obtain ⟨hd, hm, hp⟩ := List.any_eq_true.1 hh
        rw [Bool.and_eq_true] at hp
        obtain ⟨q, hq⟩ := List.isPrefixOf_iff_prefix.1 hp.1
        split at h
        · cases h
        · rename_i x hne
          cases h
          cases hd' : r.dropWhile (fun l => !wordStart l) with
          | nil => exact absurd hd' hne
          | cons a b =>
            obtain ⟨h1, mid, h2, h3⟩ := drop_first hd'
            refine ⟨hd, q, mid, a, b, by simpa [headers] using hm, ?_, ?_, fun x hx => ?_, (wordStart_iff a).1 (by simpa using h1), rfl⟩
            · have := hp.2; rw [← hq, List.drop_left, List.all_eq_true] at this; exact this
            · rw [hq, ← h2]; exact parts_iff.2 hs.symm
            · have := h3 x hx; rw [← wordStart_iff]; simpa using this
      · cases h
  · rintro ⟨hd, q, mid, a, b, hh, hb, hp, hm, ha, rfl⟩
    unfold excMsgOf; rw [← parts_iff.1 hp]; simp only
    rw [if_pos (List.any_eq_true.2 ⟨hd, by simpa [headers] using hh, by rw [Bool.and_eq_true, List.drop_left, List.all_eq_true]; exact ⟨List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩, hb⟩⟩),
      (drop_pass (m := mid) (r := a :: b) (fun x hx => by have := hm x hx; rw [← wordStart_iff] at this; simpa using this) (fun x hx => by cases hx; have := (wordStart_iff a).2 ha; simpa using this)).2]
/-- A last line of spaces only goes away when it is not the only line. -/
def LastOff (l r : List T) : Prop := (∀ a x, l = a ++ [x] → a ≠ [] → (∀ c ∈ x, c = 32) → r = a) ∧ ((¬∃ a x, l = a ++ [x] ∧ a ≠ [] ∧ ∀ c ∈ x, c = 32) → r = l)
theorem lastOff_iff {l r : List T} : LastOff l r ↔ r = if l.length > 1 ∧ (l.getLast?.getD []).all (· == 32) = true then l.dropLast else l := by
  unfold LastOff
  rcases List.eq_nil_or_concat l with rfl | ⟨a, x, rfl⟩
  · simp
  · rw [List.concat_eq_append]
    have hx : ((a ++ [x]).getLast?.getD []).all (· == 32) = true ↔ ∀ c ∈ x, c = 32 := by simp
    have hl : (a ++ [x]).length > 1 ↔ a ≠ [] := by cases a <;> simp
    by_cases h : a ≠ [] ∧ ∀ c ∈ x, c = 32
    · rw [if_pos ⟨hl.2 h.1, hx.2 h.2⟩, List.dropLast_concat]
      exact ⟨fun k => k.1 a x rfl h.1 h.2, fun k => ⟨fun a' x' e _ _ => by rw [k]; exact (List.append_inj' e rfl).1, fun q => absurd ⟨a, x, rfl, h⟩ q⟩⟩
    · rw [if_neg fun q => h ⟨hl.1 q.1, hx.1 q.2⟩]
      refine ⟨fun k => k.2 fun ⟨a', x', e, h'⟩ => h ?_, fun k => ⟨fun a' x' e h1 h2 => absurd ?_ h, fun _ => k⟩⟩
      · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl; cases e'; exact h'
      · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl; cases e'; exact ⟨h1, h2⟩
/-- indent, source and want are the texts of the three groups. The lines of source must have a blank behind the prompt, and those below the first one the indent and a dot; those of want the indent. What is left of a line stands behind the indent, in source also behind the prompt and its blank. -/
def ParsedAt (flags : Flags) (indent source want : T) (name : V) (lineno : Int) (w : World) (s : S) (y : R Parsed) : Prop := ∃ first more wants wants', Parts 10 source (first :: more) ∧ Parts 10 want wants ∧ LastOff wants wants' ∧
  Step (PromptAt (first :: more) indent.length name lineno w s) y fun _ s => Step (PrefixAt more (List.replicate indent.length 32 ++ cs ".") name lineno w s) y fun _ s =>
  Step (PrefixAt wants' (List.replicate indent.length 32) name (lineno + (more.length + 1 : Nat)) w s) y fun _ s =>
  ∃ src wnt exc, src = joinC 10 ((first :: more).map (·.drop (indent.length + 4))) ∧ wnt = joinC 10 (wants'.map (·.drop indent.length)) ∧ (∀ m, exc = some m ↔ Message wnt m) ∧
    Step (FindOptionsAt flags src name lineno w s) y fun options s => y = (.ok ⟨src, options, wnt, exc⟩, s)
theorem option_ext {a b : Option T} (h : ∀ m, a = some m ↔ b = some m) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some x => cases (h x).2 rfl
  | some x => exact ((h x).1 rfl).symm
theorem parsed_iff {flags indent source want name lineno w s y} : ParsedAt flags indent source want name lineno w s y ↔ y = parseExample flags indent source want name lineno w s := by
  have k : ∀ first more wants', (Step (PromptAt (first :: more) indent.length name lineno w s) y fun _ s => Step (PrefixAt more (List.replicate indent.length 32 ++ cs ".") name lineno w s) y fun _ s =>
      Step (PrefixAt wants' (List.replicate indent.length 32) name (lineno + (more.length + 1 : Nat)) w s) y fun _ s =>
      ∃ src wnt exc, src = joinC 10 ((first :: more).map (·.drop (indent.length + 4))) ∧ wnt = joinC 10 (wants'.map (·.drop indent.length)) ∧ (∀ m, exc = some m ↔ Message wnt m) ∧
        Step (FindOptionsAt flags src name lineno w s) y fun options s => y = (.ok ⟨src, options, wnt, exc⟩, s)) ↔
      y = (do let _ ← checkPromptBlank (first :: more) indent.length name lineno
              let _ ← checkPrefix more (spaces indent.length ++ cs ".") name lineno
              let _ ← checkPrefix wants' (spaces indent.length) name (lineno + (more.length + 1 : Nat))
              let options ← findOptions flags (joinC 10 ((first :: more).map (·.drop (indent.length + 4)))) name lineno
              return ⟨joinC 10 ((first :: more).map (·.drop (indent.length + 4))), options, joinC 10 (wants'.map (·.drop indent.length)), excMsgOf (joinC 10 (wants'.map (·.drop indent.length)))⟩ : M Parsed) w s := fun first more wants' => by
    refine step_iff (fun _ => prompt_iff) fun _ _ => step_iff (fun _ => prefix_iff) fun _ _ => step_iff (fun _ => prefix_iff) fun _ _ => ?_
    constructor
    · rintro ⟨_, _, exc, rfl, rfl, he, h⟩
      have : exc = excMsgOf (joinC 10 (wants'.map (·.drop indent.length))) := option_ext fun m => (he m).trans (message_iff _ m).symm
      subst this
      exact (step_iff (fun _ => findOptions_iff) fun _ _ => Iff.rfl).1 h
    · intro h
      exact ⟨_, _, _, rfl, rfl, fun m => message_iff _ m, (step_iff (fun _ => findOptions_iff) fun _ _ => Iff.rfl).2 h⟩
  unfold ParsedAt parseExample
  simp only
  cases hs : splitC 10 source with
  | nil => exact absurd hs (splitC_ne _ _)
  | cons first more =>
    simp only [parts_iff, lastOff_iff, hs, List.cons.injEq]
    constructor
    · rintro ⟨_, _, _, _, ⟨rfl, rfl⟩, rfl, rfl, h⟩; exact (k _ _ _).1 h
    · intro h; exact ⟨_, _, _, _, ⟨rfl, rfl⟩, rfl, rfl, (k _ _ _).2 h⟩

/-! ### parse -/
/-- u is t with each tab changed into the one to eight spaces that lead to the next column that 8 divides; col is the column at the start, and a line feed or carriage return begins at 0. -/
inductive Tabs : Nat → T → T → Prop
  | nil {col} : Tabs col [] []
  | tab {col n r u} : 0 < n → n ≤ 8 → (col + n) % 8 = 0 → Tabs (col + n) r u → Tabs col (9 :: r) (List.replicate n 32 ++ u)
  | line {col c r u} : c = 10 ∨ c = 13 → Tabs 0 r u → Tabs col (c :: r) (c :: u)
  | other {col c r u} : c ≠ 9 → c ≠ 10 → c ≠ 13 → Tabs (col + 1) r u → Tabs col (c :: r) (c :: u)
theorem tabs_iff {col t u} : Tabs col t u ↔ u = expandTabs col t := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | @tab col n r u h1 h2 h3 _ ih =>
      have : n = 8 - col % 8 := by omega
      subst this; rw [expandTabs, if_pos rfl, ih]; rfl
    | line hc _ ih => rw [expandTabs, if_neg (by omega), if_pos hc, ih]
    | other h1 h2 h3 _ ih => rw [expandTabs, if_neg h1, if_neg (by omega), ih]
  · rintro rfl
    induction t generalizing col with
    | nil => exact .nil
    | cons c r ih =>
      rw [expandTabs]
      by_cases h : c = 9
      · subst h; rw [if_pos rfl]; exact .tab (by omega) (by omega) (by omega) ih
      · rw [if_neg h]
        by_cases h' : c = 10 ∨ c = 13
        · rw [if_pos h']; exact .line h' ih
        · rw [if_neg h']; exact .other h (by omega) (by omega) ih
/-- A line with the first prompt behind i spaces -/
def PS1 (l : T) (i : Nat) : Prop := ∃ r, l = List.replicate i 32 ++ (cs ">>>" ++ r)
/-- A line with the second prompt behind spaces -/
def PS2 (l : T) : Prop := ∃ i r, l = List.replicate i 32 ++ (cs "..." ++ r)
/-- A line that is not only spaces, and has no first prompt -/
def WantLine (l : T) : Prop := (∃ c ∈ l, c ≠ 32) ∧ ∀ i, ¬PS1 l i
theorem ps1_iff (l : T) (i : Nat) : ps1 l = some i ↔ PS1 l i := by
  unfold ps1
  constructor
  · intro h; split at h
    · rename_i hp; cases h
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 hp
      exact ⟨r, by rw [hr]; exact take_spaces l⟩
    · cases h
  · rintro ⟨r, rfl⟩
    have h := spaces_off i (cs ">>>" ++ r) (by simp [cs])
    rw [h.1, h.2, if_pos (List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩), List.length_replicate]
theorem ps2_iff (l : T) : ps2 l = true ↔ PS2 l := by
  unfold ps2
  constructor
  · intro h
    obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h
    exact ⟨_, r, by rw [hr]; exact take_spaces l⟩
  · rintro ⟨i, r, rfl⟩
    rw [(spaces_off i (cs "..." ++ r) (by simp [cs])).2]; exact List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩
theorem none_iff (l : T) : ps1 l = none ↔ ∀ i, ¬PS1 l i := by
  constructor
  · intro h i q; rw [(ps1_iff l i).2 q] at h; cases h
  · intro h; cases hp : ps1 l with
    | none => rfl
    | some i => exact absurd ((ps1_iff l i).1 hp) (h i)
theorem wantLine_iff (l : T) : wantLine l = true ↔ WantLine l := by
  unfold wantLine WantLine; rw [Bool.and_eq_true, Option.isNone_iff_eq_none, none_iff]
  refine and_congr ?_ Iff.rfl
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true]; simp
/-- The examples in the lines of a text: each begins at the first line with a first prompt; then come all lines with a second prompt, and then all lines of want. The lines behind the last example are left. -/
inductive Blocks : List T → List Block → List T → Prop
  | tail {ls} : (∀ l ∈ ls, ∀ i, ¬PS1 l i) → Blocks ls [] ls
  | block {before l i more want rest bs t} : (∀ x ∈ before, ∀ i, ¬PS1 x i) → PS1 l i → (∀ x ∈ more, PS2 x) → (∀ x, (want ++ rest).head? = some x → ¬PS2 x) → (∀ x ∈ want, WantLine x) → (∀ x, rest.head? = some x → ¬WantLine x) →
      Blocks rest bs t → Blocks (before ++ l :: (more ++ (want ++ rest))) (⟨before, i, l :: more, want, rest != []⟩ :: bs) t
theorem blocks_pass : ∀ (pre : List T) (n) (acc rest : List T), (∀ l ∈ pre, ∀ i, ¬PS1 l i) → blocks (n + pre.length) acc (pre ++ rest) = blocks n (acc ++ pre) rest
  | [], n, acc, rest, _ => by simp
  | l :: pre, n, acc, rest, h => by
    rw [List.length_cons, ← Nat.add_assoc, List.cons_append, blocks, (none_iff l).2 (h l (List.mem_cons_self ..))]; simp only
    rw [blocks_pass pre n _ rest fun x hx => h x (List.mem_cons_of_mem _ hx), List.append_assoc]; rfl
theorem blocks_nil (n acc) : blocks n acc [] = ([], acc) := by cases n <;> rfl
theorem blocks_of {ls bs t} (h : Blocks ls bs t) : ∀ n, ls.length ≤ n → blocks n [] ls = (bs, t) := by
  induction h with
  | @tail ls h =>
    intro n hn
    have := blocks_pass ls (n - ls.length) [] [] h
    rw [Nat.sub_add_cancel hn, List.append_nil, blocks_nil] at this; exact this
  | @block before l i more want rest bs t h1 h2 h3 h4 h5 h6 _ ih =>
    intro n hn
    simp only [List.length_append, List.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + before.length := ⟨n - 1 - before.length, by omega⟩
    rw [blocks_pass before _ [] _ h1, blocks, (ps1_iff l i).2 h2]; simp only
    have a := drop_pass (p := ps2) (m := more) (r := want ++ rest) (fun x hx => (ps2_iff x).2 (h3 x hx)) fun x hx => by have := h4 x hx; rw [← ps2_iff] at this; simpa using this
    have b := drop_pass (p := wantLine) (m := want) (r := rest) (fun x hx => (wantLine_iff x).2 (h5 x hx)) fun x hx => by have := h6 x hx; rw [← wantLine_iff] at this; simpa using this
    rw [a.1, a.2, b.1, b.2, ih m (by omega)]; rfl
theorem head_drop {α : Type} {p : α → Bool} {l : List α} {x} (h : (l.dropWhile p).head? = some x) : p x = false := by
  cases hd : l.dropWhile p with
  | nil => rw [hd] at h; cases h
  | cons a r => rw [hd] at h; cases h; exact (drop_first hd).1
theorem all_take {α : Type} {p : α → Bool} : ∀ {l : List α}, ∀ x ∈ l.takeWhile p, p x = true
  | [], x, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h; rcases List.mem_cons.1 h with rfl | h; exact ha; exact all_take x h
    · rw [List.takeWhile_cons_of_neg ha] at h; cases h
theorem blocks_run : ∀ n (acc ls : List T), ls.length ≤ n → (∀ l ∈ acc, ∀ i, ¬PS1 l i) → Blocks (acc ++ ls) (blocks n acc ls).1 (blocks n acc ls).2
  | n, acc, [], _, h => by rw [blocks_nil, List.append_nil]; exact .tail h
  | 0, _, _ :: _, h, _ => by simp at h
  | n + 1, acc, l :: r, hn, h => by
    rw [blocks]
    cases hp : ps1 l with
    | none =>
      have := blocks_run n (acc ++ [l]) r (by simp at hn; omega) fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact h x hx
        · rw [List.mem_singleton.1 hx]; exact (none_iff l).1 hp
      rwa [List.append_assoc] at this
    | some i =>
      simp only
      have e : r = r.takeWhile ps2 ++ ((r.dropWhile ps2).takeWhile wantLine ++ (r.dropWhile ps2).dropWhile wantLine) := by rw [List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]
      have hl : ((r.dropWhile ps2).dropWhile wantLine).length ≤ n := by have := congrArg List.length e; simp only [List.length_append] at this; simp at hn; omega
      have ih := blocks_run n [] _ hl (by simp)
      rw [List.nil_append] at ih
      have b := Blocks.block (before := acc) (more := r.takeWhile ps2) (want := (r.dropWhile ps2).takeWhile wantLine) h ((ps1_iff l i).1 hp) (fun x hx => (ps2_iff x).1 (all_take x hx))
        (fun x hx => by rw [List.takeWhile_append_dropWhile] at hx; have := head_drop hx; rw [← ps2_iff]; simp [this])
        (fun x hx => (wantLine_iff x).1 (all_take x hx)) (fun x hx => by have := head_drop hx; rw [← wantLine_iff]; simp [this]) ih
      rw [← e] at b; exact b
theorem blocks_iff {ls bs t} : Blocks ls bs t ↔ (bs, t) = blocks ls.length [] ls := by
  constructor
  · intro h; exact (blocks_of h _ (Nat.le_refl _)).symm
  · intro h; have := blocks_run ls.length [] ls (Nat.le_refl _) (by simp); rw [← h] at this; exact this
/-- The Example that Example.__init__ makes of p: source, want and the message end in a line end; an empty want stays empty. -/
def ExampleOf (p : Parsed) (lineno : Int) (indent : Nat) (e : Item) : Prop := ∃ src wnt exc, Ended p.source src ∧ (p.want = [] → wnt = []) ∧ (p.want ≠ [] → Ended p.want wnt) ∧
  (p.excMsg = none → exc = none) ∧ (∀ t, p.excMsg = some t → ∃ u, Ended t u ∧ exc = some u) ∧ e = .example src wnt exc lineno indent p.options
theorem exampleOf_iff {p n i e} : ExampleOf p n i e ↔ e = .example (ended p.source) (if p.want = [] then [] else ended p.want) (p.excMsg.map ended) n i p.options := by
  unfold ExampleOf; simp only [endedT_iff]
  constructor
  · rintro ⟨_, wnt, exc, rfl, h1, h2, h3, h4, rfl⟩
    have a : wnt = if p.want = [] then [] else ended p.want := by split; exact h1 ‹_›; exact h2 ‹_›
    have b : exc = p.excMsg.map ended := by
      cases hx : p.excMsg with
      | none => exact h3 hx
      | some t => obtain ⟨_, rfl, h⟩ := h4 t hx; exact h
    rw [a, b]
  · rintro rfl
    exact ⟨_, _, _, rfl, fun h => if_pos h, fun h => if_neg h, fun h => by rw [h]; rfl, fun t h => ⟨_, rfl, by rw [h]; rfl⟩, rfl⟩
/-- For each block the text before it, and the Example unless its source is blank or one comment; at the end the text that is left. lineno counts the lines above the block; m is the indent that was taken off all lines. -/
def ItemsAt (flags : Flags) (name : V) (m : Nat) (left : List T) (w : World) : List Block → Int → S → R (List Item) → Prop
  | [], _, s, y => y = (.ok [.text (joinC 10 left)], s)
  | b :: r, above, s, y => ∃ wnt, (b.more = true → wnt = b.want.flatMap (· ++ [10])) ∧ (b.more = false → wnt = joinC 10 b.want) ∧
    Step (ParsedAt flags (List.replicate b.indent 32) (joinC 10 b.source) wnt name (above + b.before.length) w s) y fun p s =>
    Step (ItemsAt flags name m left w r (above + b.before.length + b.source.length + b.want.length) s) y fun items s =>
      (Blank p.source → y = (.ok (.text (b.before.flatMap (· ++ [10])) :: items), s)) ∧
      (¬Blank p.source → ∃ e, ExampleOf p (above + b.before.length) (m + b.indent) e ∧ y = (.ok (.text (b.before.flatMap (· ++ [10])) :: e :: items), s))
theorem items_iff {flags name m left w} : ∀ bs n s y, ItemsAt flags name m left w bs n s y ↔ y = parseLoop flags name m (joinC 10 left) bs n w s
  | [], _, _, _ => Iff.rfl
  | b :: r, n, s, y => by
    have k : ∀ wnt, (Step (ParsedAt flags (List.replicate b.indent 32) (joinC 10 b.source) wnt name (n + b.before.length) w s) y fun p s =>
        Step (ItemsAt flags name m left w r (n + b.before.length + b.source.length + b.want.length) s) y fun items s =>
          (Blank p.source → y = (.ok (.text (b.before.flatMap (· ++ [10])) :: items), s)) ∧
          (¬Blank p.source → ∃ e, ExampleOf p (n + b.before.length) (m + b.indent) e ∧ y = (.ok (.text (b.before.flatMap (· ++ [10])) :: e :: items), s))) ↔
        y = Then (parseExample flags (spaces b.indent) (joinC 10 b.source) wnt name (n + b.before.length) w s) fun p s => Then (parseLoop flags name m (joinC 10 left) r (n + b.before.length + b.source.length + b.want.length) w s) fun items s =>
          (.ok (.text (ended10 b.before) :: ((if blankOrComment p.source = true then [] else [.example (ended p.source) (if p.want = [] then [] else ended p.want) (p.excMsg.map ended) (n + b.before.length) (m + b.indent) p.options]) ++ items)), s) := fun wnt => by
      refine step_iff (fun _ => parsed_iff) fun p _ => step_iff (fun _ => items_iff r _ _ _) fun items s => ?_
      simp only [exampleOf_iff, exists_eq_left, ← blank_iff]
      by_cases h : blankOrComment p.source = true <;> simp [h, ended10]
    unfold ItemsAt parseLoop
    cases hb : b.more with
    | true => simp only [exists_eq_left, true_implies, Bool.true_eq_false, Bool.false_eq_true, false_implies, true_and, and_true, if_true]; exact k _
    | false => simp only [exists_eq_left, true_implies, Bool.true_eq_false, Bool.false_eq_true, false_implies, true_and, and_true, if_false]; exact k _
/-- The tabs are spaces, the least indent is taken off each line, and then the blocks are read. -/
def ParseAt (flags : Flags) (string : T) (name : V) (w : World) (s : S) (y : R (List Item)) : Prop := ∃ u m ls bs left, Tabs 0 string u ∧ MinIndentAt u m ∧ Parts 10 u ls ∧ Blocks (ls.map (·.drop m)) bs left ∧ ItemsAt flags name m left w bs 0 s y
theorem parse_iff {flags string name w s y} : ParseAt flags string name w s y ↔ y = parse flags string name w s := by
  have e : ∀ (ls : List T) m, (if m > 0 then ls.map (·.drop m) else ls) = ls.map (·.drop m) := fun ls m => by
    split
    · rfl
    · have : m = 0 := by omega
      subst this; simp
  have k : ∀ {ls : List T} {bs left}, Blocks ls bs left ↔ bs = (blocks ls.length [] ls).1 ∧ left = (blocks ls.length [] ls).2 := blocks_iff.trans Prod.ext_iff
  unfold ParseAt parse; simp only [tabs_iff, minIndent_iff, parts_iff, k, items_iff, e]
  constructor
  · rintro ⟨_, _, _, _, _, rfl, rfl, rfl, ⟨rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨_, _, _, _, _, rfl, rfl, rfl, ⟨rfl, rfl⟩, h⟩
/-- The Examples of parse, in order, without the texts -/
def GetExamplesAt (flags : Flags) (string : T) (name : V) (w : World) (s : S) (y : R (List Item)) : Prop := Step (ParseAt flags string name w s) y fun items s =>
  y = (.ok (items.filter fun | .example .. => true | .text _ => false), s)
theorem getExamples_iff {flags string name w s y} : GetExamplesAt flags string name w s y ↔ y = getExamples flags string name w s := step_iff (fun _ => parse_iff) fun _ _ => Iff.rfl
/-- DocTest(the Examples, globs, name, filename, lineno, string), which is the answer -/
def GetDoctestAt (flags : Flags) (string : T) (globs name filename lineno : V) (w : World) (s : S) (y : R V) : Prop := Step (GetExamplesAt flags string name w s) y fun l s =>
  Step (DocTestInitAt (V.list (l.map Item.v)) globs name filename lineno (.str string) w s) y fun _ s => y = (.ok (.meth (cs "self")), s)
theorem getDoctest_iff {flags string globs name filename lineno w s y} : GetDoctestAt flags string globs name filename lineno w s y ↔ y = getDoctest flags string globs name filename lineno w s :=
  step_iff (fun _ => getExamples_iff) fun _ _ => step_iff (fun _ => docTestInit_iff) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt
