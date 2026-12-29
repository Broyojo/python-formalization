import PyLean.TextLibs.Dt.Parse
import PyLean.TextLibs.Pdb.InitLaw

/-! Lib/doctest.py: the laws of DocTestParser. They speak of the lines and the shapes of the text; each has one result (x_iff). -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _check_prompt_blank, _check_prefix -/
/-- A ValueError 'line n of the docstring for name ...', where n and name become text first -/
def Told {β : Type} (kind : String) (n : Int) (name : V) (rest : T) (w : World) (s : S) (y : R β) : Prop :=
  IsNumT n s y fun n => Str name w s y fun name s => y = (.error (builtinX "ValueError" [] (cs "line " ++ n ++ cs (" of the " ++ kind ++ " for ") ++ name ++ rest)), s)
def told {β : Type} (kind : String) (n : Int) (name : V) (rest : T) : M β := do
  let n ← numT n
  let name ← strM name
  raise (valueX (cs "line " ++ n ++ cs (" of the " ++ kind ++ " for ") ++ name ++ rest))
theorem told_iff {β : Type} {kind n name rest w s} {y : R β} : Told kind n name rest w s y ↔ y = told kind n name rest w s := by
  unfold told; exact isNumT_iff fun _ => str_iff fun _ _ => Iff.rfl
/-- None when no line is bad, and else the error for the first one that is; lines are counted from lineno + 1. -/
def FirstBad (Bad : T → Prop) (Tell : T → Int → R V → Prop) (lines : List T) (lineno : Int) (s : S) (y : R V) : Prop :=
  ((∀ l ∈ lines, ¬Bad l) → y = (.ok .none, s)) ∧ ∀ a l b, lines = a ++ l :: b → (∀ x ∈ a, ¬Bad x) → Bad l → Tell l (lineno + a.length + 1) y
theorem firstBad_iff {bad : T → Bool} {Bad : T → Prop} {Tell} {tell : T → Int → M V} {w s y} (h : ∀ l, bad l = true ↔ Bad l) (ht : ∀ l n, Tell l n y ↔ y = tell l n w s) :
    ∀ lines n, FirstBad Bad Tell lines n s y ↔ y = firstBad bad tell lines n w s
  | [], n => ⟨fun k => k.1 (by simp), fun k => ⟨fun _ => k, fun a l b e => by simp at e⟩⟩
  | l :: r, n => by
    unfold firstBad; rw [ite_run]
    by_cases hb : Bad l
    · rw [if_pos ((h l).2 hb), ← ht]
      have e : n + ((([] : List T).length : Nat) : Int) + 1 = n + 1 := by simp
      refine ⟨fun k => e ▸ k.2 [] l r rfl (by simp) hb, fun k => ⟨fun q => absurd hb (q l (List.mem_cons_self ..)), fun a x b e' ha hx => ?_⟩⟩
      cases a with
      | nil => cases e'; rw [e]; exact k
      | cons z a => cases e'; exact absurd hb (ha _ (List.mem_cons_self ..))
    · rw [if_neg fun q => hb ((h l).1 q), ← firstBad_iff h ht r (n + 1)]
      have e : ∀ a : List T, n + (((l :: a).length : Nat) : Int) + 1 = n + 1 + (a.length : Int) + 1 := fun a => by simp only [List.length_cons]; omega
      constructor
      · intro k
        refine ⟨fun q => k.1 fun x hx => ?_, fun a x b e' ha hx => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hb
          · exact q x hx
        · rw [← e a]; exact k.2 (l :: a) x b (by rw [e']; rfl) (fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exact hb; exact ha z hz) hx
      · intro k
        refine ⟨fun q => k.1 fun x hx => q x (List.mem_cons_of_mem _ hx), fun a x b e' ha hx => ?_⟩
        cases a with
        | nil => cases e'; exact absurd hx hb
        | cons z a => cases e'; rw [e a]; exact k.2 a x b rfl (fun z hz => ha z (List.mem_cons_of_mem _ hz)) hx
/-- Behind the indent and three characters stands something, and no space. -/
def NoBlank (indent : Nat) (line : T) : Prop := ∃ a p c r, line = a ++ (p ++ c :: r) ∧ a.length = indent ∧ p.length = 3 ∧ c ≠ 32
def PromptAt (lines : List T) (indent : Nat) (name : V) (lineno : Int) (w : World) (s : S) (y : R V) : Prop :=
  FirstBad (NoBlank indent) (fun line n y => ∀ a p r, line = a ++ (p ++ r) → a.length = indent → p.length = 3 → Told "docstring" n name (cs " lacks blank after " ++ p ++ cs ": " ++ UnicodeObj.unicodeRepr line) w s y) lines lineno s y
def PrefixAt (lines : List T) (pre : T) (name : V) (lineno : Int) (w : World) (s : S) (y : R V) : Prop :=
  FirstBad (fun line => line ≠ [] ∧ ¬∃ r, line = pre ++ r) (fun line n y => Told "docstring" n name (cs " has inconsistent leading whitespace: " ++ UnicodeObj.unicodeRepr line) w s y) lines lineno s y
theorem noBlank_iff (indent : Nat) (line : T) : (decide (line.length ≥ indent + 4) && line[indent + 3]? != some 32) = true ↔ NoBlank indent line := by
  rw [Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨line.take indent, (line.drop indent).take 3, line[indent + 3]'(by omega), line.drop (indent + 4), ?_, by simp; omega, by simp; omega, fun e => h2 (by rw [List.getElem?_eq_getElem (by omega), e])⟩
    have e : line.drop (indent + 3) = line[indent + 3]'(by omega) :: line.drop (indent + 4) := List.drop_eq_getElem_cons (by omega)
    rw [← e, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · rintro ⟨a, p, c, r, rfl, rfl, h2, h3⟩
    refine ⟨by simp; omega, ?_⟩
    rw [List.getElem?_append_right (by omega), show a.length + 3 - a.length = p.length by omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    simpa using h3
theorem prompt_iff {lines indent name lineno w s y} : PromptAt lines indent name lineno w s y ↔ y = checkPromptBlank lines indent name lineno w s := by
  -- the three characters are asked for a line that is long enough only
  have k : PromptAt lines indent name lineno w s y ↔ FirstBad (NoBlank indent) (fun line n y => y = told "docstring" n name (cs " lacks blank after " ++ (line.drop indent).take 3 ++ cs ": " ++ UnicodeObj.unicodeRepr line) w s) lines lineno s y := by
    refine and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun l => forall_congr' fun b => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb => ?_)
    obtain ⟨a', p', c', r', rfl, h1, h2, _⟩ := hb
    have cut : ∀ (a p r : T), a.length = indent → p.length = 3 → ((a ++ (p ++ r)).drop indent).take 3 = p := fun a p r h1 h2 => by rw [← h1, List.drop_left, ← h2, List.take_left]
    constructor
    · intro q; show y = _; rw [cut a' p' _ h1 h2]; exact told_iff.1 (q a' p' _ rfl h1 h2)
    · intro q a p r e h1 h2; replace q : y = _ := q; rw [e, cut a p r h1 h2] at q; rw [e]; exact told_iff.2 q
  rw [k]
  have e : checkPromptBlank lines indent name lineno = firstBad (fun line => decide (line.length ≥ indent + 4) && line[indent + 3]? != some 32) (fun line n => told "docstring" n name (cs " lacks blank after " ++ (line.drop indent).take 3 ++ cs ": " ++ UnicodeObj.unicodeRepr line)) lines lineno := by
    unfold checkPromptBlank told; simp only [List.append_assoc]; rfl
  rw [e]; exact firstBad_iff (noBlank_iff indent) (fun _ _ => Iff.rfl) _ _
theorem prefix_iff {lines pre name lineno w s y} : PrefixAt lines pre name lineno w s y ↔ y = checkPrefix lines pre name lineno w s := by
  have e : checkPrefix lines pre name lineno = firstBad (fun line => line != [] && !pre.isPrefixOf line) (fun line n => told "docstring" n name (cs " has inconsistent leading whitespace: " ++ UnicodeObj.unicodeRepr line)) lines lineno := by
    unfold checkPrefix told; simp only [List.append_assoc]; rfl
  rw [e]; refine firstBad_iff (fun l => ?_) (fun _ _ => told_iff) _ _
  rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, List.isPrefixOf_iff_prefix]
  exact and_congr Iff.rfl (not_congr ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩)

/-! ### _min_indent -/
/-- The line begins with n spaces, and then there is a character that is no white space. -/
def Indented (l : T) (n : Nat) : Prop := ∃ c r, l = List.replicate n 32 ++ c :: r ∧ UnicodeObj.isSpace c = false
/-- m is the least number of spaces before such a character, and 0 when no line has one. -/
def MinIndentAt (s : T) (m : Nat) : Prop := ∃ ls, Parts 10 s ls ∧ (((∃ l ∈ ls, Indented l m) ∧ ∀ l ∈ ls, ∀ n, Indented l n → m ≤ n) ∨ (m = 0 ∧ ∀ l ∈ ls, ∀ n, ¬Indented l n))
theorem take_spaces : ∀ l : T, l = List.replicate (l.takeWhile (· == 32)).length 32 ++ l.dropWhile (· == 32)
  | [] => rfl
  | c :: r => by
    by_cases h : (c == 32) = true
    · rw [List.takeWhile_cons_of_pos (p := (· == 32)) h, List.dropWhile_cons_of_pos (p := (· == 32)) h, List.length_cons, List.replicate_succ, List.cons_append, ← take_spaces r, eq_of_beq h]
    · rw [List.takeWhile_cons_of_neg (p := (· == 32)) h, List.dropWhile_cons_of_neg (p := (· == 32)) h]; rfl
/-- What stands behind n spaces, when it does not begin with one -/
theorem spaces_off (n : Nat) (r : T) (h : r.head? ≠ some 32) : (List.replicate n 32 ++ r).takeWhile (· == 32) = List.replicate n 32 ∧ (List.replicate n 32 ++ r).dropWhile (· == 32) = r :=
  Pdb.takeWhile_stop (fun c hc => by rw [List.eq_of_mem_replicate hc]; rfl) fun c hc => by
    have : c ≠ 32 := fun e => h (e ▸ hc)
    simpa using this
theorem indentOf_iff (l : T) (n : Nat) : indentOf l = some n ↔ Indented l n := by
  constructor
  · intro h; unfold indentOf at h
    cases hd : l.dropWhile (· == 32) with
    | nil => rw [hd] at h; cases h
    | cons c r =>
      rw [hd] at h; simp only at h
      by_cases hc : UnicodeObj.isSpace c = true
      · rw [if_pos hc] at h; cases h
      · rw [if_neg hc] at h; cases h; exact ⟨c, r, by rw [← hd]; exact take_spaces l, by simpa using hc⟩
  · rintro ⟨c, r, rfl, hc⟩
    have h := spaces_off n (c :: r) (fun e => by cases e; exact absurd hc (by decide))
    unfold indentOf; rw [h.1, h.2]; simp [hc]
theorem foldl_min : ∀ (l : List Nat) (a : Nat), (l.foldl min a = a ∨ l.foldl min a ∈ l) ∧ l.foldl min a ≤ a ∧ ∀ n ∈ l, l.foldl min a ≤ n
  | [], a => ⟨.inl rfl, Nat.le_refl _, by simp⟩
  | b :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_min l (min a b)
    simp only [List.foldl_cons]
    refine ⟨?_, by omega, fun n hn => ?_⟩
    · rcases h1 with h | h
      · rw [h]; rcases Nat.le_total a b with q | q
        · exact .inl (Nat.min_eq_left q)
        · exact .inr (by rw [Nat.min_eq_right q]; exact List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hn with rfl | hn
      · omega
      · exact h3 n hn
theorem minIndent_holds (s : T) : MinIndentAt s (minIndent s) := by
  refine ⟨splitC 10 s, parts_iff.2 rfl, ?_⟩
  have hm : ∀ n, n ∈ (splitC 10 s).filterMap indentOf ↔ ∃ l ∈ splitC 10 s, Indented l n := fun n => by simp only [List.mem_filterMap, indentOf_iff]
  unfold minIndent
  cases h : (splitC 10 s).filterMap indentOf with
  | nil => exact .inr ⟨rfl, fun l hl n hn => by have := (hm n).2 ⟨l, hl, hn⟩; rw [h] at this; simp at this⟩
  | cons a l =>
    rw [h] at hm
    obtain ⟨h1, h2, h3⟩ := foldl_min l a
    refine .inl ⟨(hm _).1 ?_, fun x hx n hn => ?_⟩
    · rcases h1 with q | q
      · simp only; rw [q]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ q
    · rcases List.mem_cons.1 ((hm n).2 ⟨x, hx, hn⟩) with rfl | q
      · exact h2
      · exact h3 n q
theorem minIndent_iff {s m} : MinIndentAt s m ↔ m = minIndent s := by
  refine ⟨fun ⟨ls, a1, a2⟩ => ?_, fun h => h ▸ minIndent_holds s⟩
  obtain ⟨ls', b1, b2⟩ := minIndent_holds s
  rw [parts_iff.1 b1, ← parts_iff.1 a1] at b2
  rcases a2 with ⟨⟨l, hl, q⟩, a⟩ | ⟨q, a⟩ <;> rcases b2 with ⟨⟨l', hl', q'⟩, b⟩ | ⟨q', b⟩
  · exact Nat.le_antisymm (a l' hl' _ q') (b l hl _ q)
  · exact absurd q (b l hl _)
  · exact absurd q' (a l' hl' _)
  · rw [q, q']

/-! ### _find_options -/
/-- `^[ ]*(#.*)?$` from the start of the text: spaces, a comment or none, and a line end or none -/
def Blank (s : T) : Prop := ∃ n c e, s = List.replicate n 32 ++ (c ++ e) ∧ (c = [] ∨ ∃ r, c = 35 :: r ∧ 10 ∉ r) ∧ (e = [] ∨ e = [10])
theorem blank_iff (s : T) : blankOrComment s = true ↔ Blank s := by
  constructor
  · intro h
    have hs := take_spaces s
    unfold blankOrComment at h
    cases hd : s.dropWhile (· == 32) with
    | nil => rw [hd] at hs; exact ⟨_, [], [], hs, .inl rfl, .inl rfl⟩
    | cons c r =>
      rw [hd] at hs h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
      · exact ⟨_, [], [10], hs, .inl rfl, .inr rfl⟩
      · replace h : 10 ∉ r.dropLast := fun q => by rw [List.contains_iff_mem.2 q] at h; cases h
        rcases List.eq_nil_or_concat r with rfl | ⟨a, x, rfl⟩
        · exact ⟨_, [35], [], hs, .inr ⟨[], rfl, by simp⟩, .inl rfl⟩
        · rw [List.concat_eq_append, List.dropLast_concat] at h
          rw [List.concat_eq_append] at hs
          by_cases hx : x = 10
          · subst hx; exact ⟨_, 35 :: a, [10], hs, .inr ⟨a, rfl, h⟩, .inr rfl⟩
          · exact ⟨_, 35 :: (a ++ [x]), [], by rw [List.append_nil]; exact hs, .inr ⟨_, rfl, by simp [h, Ne.symm hx]⟩, .inl rfl⟩
  · rintro ⟨n, c, e, rfl, hc, he⟩
    have hh : (c ++ e).head? ≠ some 32 := by rcases hc with rfl | ⟨r, rfl, _⟩ <;> rcases he with rfl | rfl <;> simp
    unfold blankOrComment; rw [(spaces_off n _ hh).2]
    rcases hc with rfl | ⟨r, rfl, hr⟩ <;> rcases he with rfl | rfl
    · rfl
    · rfl
    · simp only [List.append_nil]; simp; intro h; exact hr (List.dropLast_subset _ h)
    · simp [List.dropLast_concat, hr]
/-- t begins with a directive: # and doctest:, with white space around the word that may go over line ends, and then a body up to the end of the line or of the text, in which there is no quote. rest is what is behind it. -/
def IsDirective (t body rest : T) : Prop := ∃ a b, t = 35 :: (a ++ (cs "doctest:" ++ (b ++ (body ++ rest)))) ∧ (∀ c ∈ a, UnicodeObj.isSpace c = true) ∧ (∀ c ∈ b, UnicodeObj.isSpace c = true) ∧
  (∀ c, (body ++ rest).head? = some c → UnicodeObj.isSpace c = false) ∧ (∀ c ∈ body, c ≠ 10 ∧ c ≠ 39 ∧ c ≠ 34) ∧ (rest = [] ∨ rest.head? = some 10)
theorem noQuote_iff (c : Nat) : (!quoteOrEnd c) = true ↔ c ≠ 10 ∧ c ≠ 39 ∧ c ≠ 34 := by unfold quoteOrEnd; simp [and_assoc]
theorem while_split {p : Nat → Bool} (l : T) : l = l.takeWhile p ++ l.dropWhile p := (List.takeWhile_append_dropWhile ..).symm
theorem while_all {p : Nat → Bool} {l : T} : ∀ c ∈ l.takeWhile p, p c = true := fun _ h => Pdb.mem_takeWhile h
theorem while_head {p : Nat → Bool} : ∀ {l : T} {c}, (l.dropWhile p).head? = some c → p c = false
  | [], c, h => by simp at h
  | x :: r, c, h => by
    by_cases hx : p x = true
    · rw [List.dropWhile_cons_of_pos hx] at h; exact while_head h
    · rw [List.dropWhile_cons_of_neg hx] at h; cases h; simpa using hx
theorem directive_iff (t body rest : T) : directive t = some (body, rest) ↔ IsDirective t body rest := by
  constructor
  · intro h; unfold directive at h
    split at h
    · rename_i r
      simp only at h
      split at h
      · rename_i hp
        split at h
        · rename_i hr
          cases h
          obtain ⟨q, hq⟩ := List.isPrefixOf_iff_prefix.1 hp
          have hd : (r.dropWhile UnicodeObj.isSpace).drop 8 = q := by rw [← hq]; exact List.drop_left (l₁ := cs "doctest:")
          rw [hd] at hr ⊢
          refine ⟨r.takeWhile UnicodeObj.isSpace, q.takeWhile UnicodeObj.isSpace, ?_, while_all, while_all, ?_, fun c hc => (noQuote_iff c).1 (while_all (p := fun c => !quoteOrEnd c) c hc), hr⟩
          · rw [← while_split, ← while_split, hq, ← while_split]
          · intro c hc; rw [← while_split] at hc; exact while_head hc
        · cases h
      · cases h
    · cases h
  · rintro ⟨a, b, rfl, ha, hb, h1, h2, h3⟩
    have e1 : (a ++ (cs "doctest:" ++ (b ++ (body ++ rest)))).dropWhile UnicodeObj.isSpace = cs "doctest:" ++ (b ++ (body ++ rest)) := by
      rw [Pdb.dropWhile_all ha]; rfl
    have e2 : (b ++ (body ++ rest)).dropWhile UnicodeObj.isSpace = body ++ rest := by
      rw [Pdb.dropWhile_all hb]
      cases hq : body ++ rest with
      | nil => rfl
      | cons c r => exact List.dropWhile_cons_of_neg (by rw [h1 c (by rw [hq]; rfl)]; simp)
    have e3 := Pdb.takeWhile_stop (p := fun c => !quoteOrEnd c) (w := body) (r := rest) (fun c hc => (noQuote_iff c).2 (h2 c hc)) fun c hc => by
      rcases h3 with rfl | h3
      · cases hc
      · rw [h3] at hc; cases hc; rfl
    unfold directive; simp only
    have e4 : (cs "doctest:" ++ (b ++ (body ++ rest))).drop 8 = b ++ (body ++ rest) := List.drop_left (l₁ := cs "doctest:")
    rw [e1, if_pos (List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩), e4, e2, e3.1, e3.2, if_pos h3]
/-- The bodies of the directives in t, from left to right; the search goes on behind a directive, and else at the next character. -/
inductive Directives : T → List T → Prop
  | nil : Directives [] []
  | hit {t body rest bs} : IsDirective t body rest → Directives rest bs → Directives t (body :: bs)
  | miss {c r bs} : (∀ body rest, ¬IsDirective (c :: r) body rest) → Directives r bs → Directives (c :: r) bs
theorem directive_less {t body rest} (h : IsDirective t body rest) : rest.length < t.length := by obtain ⟨a, b, rfl, _⟩ := h; simp; omega
theorem directives_run : ∀ n t, t.length ≤ n → Directives t (directives n t)
  | 0, t, h => by have : t = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; exact .nil
  | n + 1, t, h => by
    unfold directives
    cases hd : directive t with
    | some x => obtain ⟨body, rest⟩ := x; have hi := (directive_iff ..).1 hd; have := directive_less hi; exact .hit hi (directives_run n rest (by omega))
    | none => cases t with
      | nil => exact .nil
      | cons c r => exact .miss (fun b r' hi => by rw [(directive_iff ..).2 hi] at hd; cases hd) (directives_run n r (by simp at h; omega))
theorem directives_of {t bs} (h : Directives t bs) : ∀ n, t.length ≤ n → bs = directives n t := by
  induction h with
  | nil => intro n _; cases n <;> rfl
  | hit hi _ ih =>
    intro n hn; have := directive_less hi
    cases n with
    | zero => omega
    | succ n => unfold directives; rw [(directive_iff ..).2 hi]; simp only; rw [← ih n (by omega)]
  | @miss c r bs hi _ ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have : directive (c :: r) = none := by cases hd : directive (c :: r) with | none => rfl | some x => exact absurd ((directive_iff ..).1 hd) (hi _ _)
      unfold directives; rw [this]; exact ih n (by simp at hn; omega)
theorem directives_iff {t bs} : Directives t bs ↔ bs = directives t.length t := ⟨fun h => directives_of h _ (Nat.le_refl _), fun h => h ▸ directives_run _ _ (Nat.le_refl _)⟩

/-- +name or -name, for a name in the table with this flag -/
def IsOption (flags : Flags) (o : T) (x : Nat × Bool) : Prop := ∃ n, flags.lookup n = some x.1 ∧ ((o = 43 :: n ∧ x.2 = true) ∨ (o = 45 :: n ∧ x.2 = false))
/-- The dict after `d[k] = v` for the pairs of l in order: each key stands where it came first, with its last value. -/
def Settings {α β : Type} [DecidableEq α] (l d : List (α × β)) : Prop := d.map (·.1) = (l.map (·.1)).foldl (fun ks k => if k ∈ ks then ks else ks ++ [k]) [] ∧ ∀ k, d.lookup k = l.reverse.lookup k
def step {α β : Type} [DecidableEq α] (d : List (α × β)) (x : α × β) := setOption d x.1 x.2
theorem lookup_app {α β : Type} [DecidableEq α] (k : α) : ∀ (a b : List (α × β)), (a ++ b).lookup k = (a.lookup k).or (b.lookup k)
  | [], b => by simp
  | x :: a, b => by rw [List.cons_append, List.lookup_cons, List.lookup_cons]; cases k == x.1 <;> simp [lookup_app k a b]
theorem lookup_not {α β : Type} [DecidableEq α] {k : α} : ∀ {d : List (α × β)}, k ∉ d.map (·.1) → d.lookup k = none
  | [], _ => rfl
  | x :: d, h => by simp only [List.map_cons, List.mem_cons, not_or] at h; rw [List.lookup_cons, beq_false_of_ne h.1]; exact lookup_not h.2
theorem set_keys {α β : Type} [DecidableEq α] (d : List (α × β)) (k v) : (setOption d k v).map (·.1) = if k ∈ d.map (·.1) then d.map (·.1) else d.map (·.1) ++ [k] := by
  unfold setOption; split
  · rw [List.map_map]; refine List.map_congr_left fun x _ => ?_; simp only [Function.comp]; split <;> simp_all
  · simp
theorem set_lookup {α β : Type} [DecidableEq α] (d : List (α × β)) (k v q) : (setOption d k v).lookup q = if q = k then some v else d.lookup q := by
  unfold setOption; split
  · rename_i h
    induction d with
    | nil => simp at h
    | cons x d ih =>
      rw [List.map_cons, List.lookup_cons, List.lookup_cons]
      by_cases hx : x.1 = k
      · simp only [if_pos hx]
        by_cases hq : q = k
        · simp [hq]
        · have : (q == x.1) = false := beq_false_of_ne (hx ▸ hq)
          simp only [beq_false_of_ne hq, this, if_neg hq]
          by_cases hm : k ∈ d.map (·.1)
          · rw [ih hm, if_neg hq]
          · congr 1; exact (List.map_congr_left (g := id) fun y hy => by rw [if_neg]; rfl; exact fun e => hm (List.mem_map.2 ⟨y, hy, e⟩)).trans (List.map_id _)
      · simp only [if_neg hx]
        have hm : k ∈ d.map (·.1) := by rcases List.mem_cons.1 h with e | e; exact absurd e.symm hx; exact e
        rw [ih hm]
        by_cases hq : q = k
        · have : (q == x.1) = false := beq_false_of_ne fun e => hx (e ▸ hq)
          rw [this]
        · simp [hq]
  · rename_i h
    rw [lookup_app]
    by_cases hq : q = k
    · subst hq; rw [lookup_not h]; simp
    · have : (q == k) = false := beq_false_of_ne hq
      simp [List.lookup_cons, this, hq]
theorem settings_from {α β : Type} [DecidableEq α] : ∀ (l d : List (α × β)), (l.foldl step d).map (·.1) = (l.map (·.1)).foldl (fun ks k => if k ∈ ks then ks else ks ++ [k]) (d.map (·.1)) ∧ ∀ k, (l.foldl step d).lookup k = (l.reverse ++ d).lookup k
  | [], d => ⟨rfl, fun _ => rfl⟩
  | x :: l, d => by
    obtain ⟨h1, h2⟩ := settings_from l (step d x)
    refine ⟨by rw [List.foldl_cons, h1, List.map_cons, List.foldl_cons]; unfold step; rw [set_keys], fun k => ?_⟩
    rw [List.foldl_cons, h2, List.reverse_cons, List.append_assoc, lookup_app, lookup_app k l.reverse]; congr 1
    unfold step; rw [set_lookup, List.singleton_append, List.lookup_cons]
    by_cases hk : k = x.1
    · simp [hk]
    · rw [if_neg hk, beq_false_of_ne hk]
theorem keys_nodup {α : Type} [DecidableEq α] : ∀ (l ks : List α), ks.Nodup → (l.foldl (fun ks k => if k ∈ ks then ks else ks ++ [k]) ks).Nodup
  | [], _, h => h
  | k :: l, ks, h => by
    rw [List.foldl_cons]; refine keys_nodup l _ ?_
    split
    · exact h
    · rename_i hk; exact List.nodup_append.2 ⟨h, by simp, fun a ha b hb e => hk (by simp at hb; rw [← hb, ← e]; exact ha)⟩
theorem same_dict {α β : Type} [DecidableEq α] : ∀ (a b : List (α × β)), a.map (·.1) = b.map (·.1) → (a.map (·.1)).Nodup → (∀ k, a.lookup k = b.lookup k) → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (k, v) :: a, (k', v') :: b, h, hn, hl => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hv := hl k; simp at hv; subst hv
    rw [List.map_cons, List.nodup_cons] at hn
    rw [same_dict a b h hn.2 fun q => ?_]
    by_cases hq : q = k
    · subst hq; rw [lookup_not hn.1, lookup_not (h ▸ hn.1)]
    · have := hl q; simpa [List.lookup_cons, beq_false_of_ne hq] using this
theorem settings_iff {α β : Type} [DecidableEq α] {l d : List (α × β)} : Settings l d ↔ d = l.foldl step [] := by
  obtain ⟨h1, h2⟩ := settings_from l []
  simp only [List.append_nil] at h2
  constructor
  · rintro ⟨k1, k2⟩
    exact same_dict _ _ (k1.trans h1.symm) (by rw [k1]; exact keys_nodup _ _ (by simp)) fun k => (k2 k).trans (h2 k).symm
  · rintro rfl; exact ⟨h1, h2⟩
/-- All words are options: their dict. Else a ValueError for the first that is none. -/
def OptionsAt (flags : Flags) (name : V) (lineno : Int) (words : List T) (w : World) (s : S) (y : R (List (Nat × Bool))) : Prop :=
  (∀ l : List (T × Nat × Bool), words = l.map (·.1) → (∀ x ∈ l, IsOption flags x.1 x.2) → ∃ d, Settings (l.map (·.2)) d ∧ y = (.ok d, s)) ∧
  ∀ a o b, words = a ++ o :: b → (∀ x ∈ a, ∃ v, IsOption flags x v) → (¬∃ v, IsOption flags o v) → Told "doctest" (lineno + 1) name (cs " has an invalid option: " ++ UnicodeObj.unicodeRepr o) w s y
def optionOf (flags : Flags) (o : T) : Option (Nat × Bool) := (if o.head? = some 43 ∨ o.head? = some 45 then flags.lookup (o.drop 1) else none).map fun f => (f, o.head? == some 43)
theorem optionOf_iff {flags o x} : optionOf flags o = some x ↔ IsOption flags o x := by
  unfold optionOf IsOption
  constructor
  · intro h
    obtain ⟨f, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    split at h1
    · rename_i hh
      cases o with
      | nil => simp at hh
      | cons c r => simp only [List.head?_cons, Option.some.injEq] at hh; rcases hh with rfl | rfl <;> exact ⟨r, h1, by simp⟩
    · cases h1
  · rintro ⟨n, h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ <;> obtain ⟨f, v⟩ := x <;> simp_all
theorem loop_step (flags name lineno o r d) : optionLoop flags name lineno (o :: r) d = match optionOf flags o with
    | some x => optionLoop flags name lineno r (step d x)
    | none => told "doctest" (lineno + 1) name (cs " has an invalid option: " ++ UnicodeObj.unicodeRepr o) := by
  rw [optionLoop]; unfold optionOf
  cases (if o.head? = some 43 ∨ o.head? = some 45 then flags.lookup (o.drop 1) else none) with
  | some f => rfl
  | none => simp only [Option.map_none]; unfold told; simp only [List.append_assoc]; rfl
theorem loop_good {flags name lineno w s} : ∀ (l : List (T × Nat × Bool)) d, (∀ x ∈ l, IsOption flags x.1 x.2) → optionLoop flags name lineno (l.map (·.1)) d w s = (.ok ((l.map (·.2)).foldl step d), s)
  | [], _, _ => rfl
  | x :: l, d, h => by rw [List.map_cons, loop_step, optionOf_iff.2 (h x (List.mem_cons_self ..))]; exact loop_good l _ fun z hz => h z (List.mem_cons_of_mem _ hz)
theorem loop_bad {flags name lineno w s o b} (ho : ¬∃ v, IsOption flags o v) : ∀ (a : List T) d, (∀ x ∈ a, ∃ v, IsOption flags x v) → optionLoop flags name lineno (a ++ o :: b) d w s = told "doctest" (lineno + 1) name (cs " has an invalid option: " ++ UnicodeObj.unicodeRepr o) w s
  | [], d, _ => by
    rw [List.nil_append, loop_step]
    cases h : optionOf flags o with
    | none => rfl
    | some x => exact absurd ⟨x, optionOf_iff.1 h⟩ ho
  | x :: a, d, h => by
    obtain ⟨v, hv⟩ := h x (List.mem_cons_self ..)
    rw [List.cons_append, loop_step, optionOf_iff.2 hv]; exact loop_bad ho a _ fun z hz => h z (List.mem_cons_of_mem _ hz)
theorem good_or_bad (flags) : ∀ ws : List T, (∃ l : List (T × Nat × Bool), ws = l.map (·.1) ∧ ∀ x ∈ l, IsOption flags x.1 x.2) ∨ ∃ a o b, ws = a ++ o :: b ∧ (∀ x ∈ a, ∃ v, IsOption flags x v) ∧ ¬∃ v, IsOption flags o v
  | [] => .inl ⟨[], rfl, by simp⟩
  | o :: ws => by
    cases h : optionOf flags o with
    | none => exact .inr ⟨[], o, ws, rfl, by simp, fun ⟨v, hv⟩ => by rw [optionOf_iff.2 hv] at h; cases h⟩
    | some v =>
      have hv := optionOf_iff.1 h
      rcases good_or_bad flags ws with ⟨l, rfl, hl⟩ | ⟨a, x, b, rfl, ha, hx⟩
      · exact .inl ⟨(o, v) :: l, rfl, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact hv; exact hl x hx⟩
      · exact .inr ⟨o :: a, x, b, rfl, fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exact ⟨v, hv⟩; exact ha z hz, hx⟩
theorem options_iff {flags name lineno ws w s y} : OptionsAt flags name lineno ws w s y ↔ y = optionLoop flags name lineno ws [] w s := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases good_or_bad flags ws with ⟨l, e, hl⟩ | ⟨a, o, b, e, ha, ho⟩
    · obtain ⟨d, hd, hy⟩ := h1 l e hl; rw [hy, e, loop_good l [] hl, settings_iff.1 hd]
    · rw [e, loop_bad ho a [] ha]; exact told_iff.1 (h2 a o b e ha ho)
  · rintro rfl
    refine ⟨fun l e hl => ⟨_, settings_iff.2 rfl, by rw [e, loop_good l [] hl]⟩, fun a o b e ha ho => ?_⟩
    rw [e, loop_bad ho a [] ha]; exact told_iff.2 rfl
/-- The words of the bodies, with a comma as a space, are the options. When there are some, the source must not be blank or one comment; the line in this error is lineno, and not lineno + 1 as in the other. -/
def FindOptionsAt (flags : Flags) (source : T) (name : V) (lineno : Int) (w : World) (s : S) (y : R (List (Nat × Bool))) : Prop :=
  ∃ bodies, Directives source bodies ∧ ∃ words : T → List T, (∀ b ∈ bodies, Pdb.Words (b.map fun c => if c = 44 then 32 else c) (words b)) ∧
    Step (OptionsAt flags name lineno (bodies.flatMap words) w s) y fun d s =>
      (d ≠ [] ∧ Blank source → Told "doctest" lineno name (cs " has an option directive on a line with no example: " ++ UnicodeObj.unicodeRepr source) w s y) ∧ (¬(d ≠ [] ∧ Blank source) → y = (.ok d, s))
theorem flat_same {f g : T → List T} : ∀ l : List T, (∀ b ∈ l, f b = g b) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | b :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h b (List.mem_cons_self ..), flat_same l fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem findOptions_iff {flags source name lineno w s y} : FindOptionsAt flags source name lineno w s y ↔ y = findOptions flags source name lineno w s := by
  have e : findOptions flags source name lineno = (do
      let options ← optionLoop flags name lineno ((directives source.length source).flatMap fun b => Pdb.words (commas b)) []
      if options ≠ [] ∧ blankOrComment source = true then told "doctest" lineno name (cs " has an option directive on a line with no example: " ++ UnicodeObj.unicodeRepr source) else return options) := by
    unfold findOptions told; simp only [List.append_assoc]; rfl
  have k : ∀ ws, Step (OptionsAt flags name lineno ws w s) y (fun d s => (d ≠ [] ∧ Blank source → Told "doctest" lineno name (cs " has an option directive on a line with no example: " ++ UnicodeObj.unicodeRepr source) w s y) ∧ (¬(d ≠ [] ∧ Blank source) → y = (.ok d, s))) ↔
      y = Then (optionLoop flags name lineno ws [] w s) fun options s => (if options ≠ [] ∧ blankOrComment source = true then told "doctest" lineno name (cs " has an option directive on a line with no example: " ++ UnicodeObj.unicodeRepr source) else return options : M _) w s := fun ws =>
    step_iff (fun _ => options_iff) fun d s => by rw [← blank_iff, ite_run]; exact if_iff told_iff Iff.rfl
  rw [e]
  constructor
  · rintro ⟨bs, hb, words, hw, h⟩
    have e2 : bs.flatMap words = bs.flatMap fun b => Pdb.words (commas b) := flat_same bs fun b hm => (Pdb.words_iff.1 (hw b hm)).symm
    rw [k, e2] at h
    rw [directives_iff.1 hb] at h; exact h
  · intro h
    exact ⟨_, directives_iff.2 rfl, fun b => Pdb.words (commas b), fun b _ => Pdb.words_iff.2 rfl, (k _).2 h⟩
end PyLean.TextLibs.Pdb.Out.Dt
