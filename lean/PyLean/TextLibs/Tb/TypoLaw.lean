import PyLean.TextLibs.Tb.Typos

/-!
What `TracebackException._find_keyword_typos` does, Lib/traceback.py:1416-1518, said without the definitions of the body in Typos.lean, but for `firstHit`, which takes the first of a list of
outcomes that is no failure.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

/-- The text that is searched, the numbers of the first and the last line of it that count, and whether it is the text of the file: the source in the metadata; without one, the text of the file, if
there is a name and the file can be read; the lines 0 to 1 of `self.text`, if it cannot; `self.text`, if there is no name. -/
inductive Origin (w : Tools) (x : TypoIn) : T → Int → Int → Bool → Prop
  | given (line o : Int) (s : T) : x.info = some (line, o, some s) → Origin w x s line (x.lineno.getD 0) false
  | file (line o : Int) (f t : T) : x.info = some (line, o, none) → x.filename = some f → f ≠ [] → w.read f = some t → Origin w x t line (x.lineno.getD 0) true
  | broken (line o : Int) (f t : T) : x.info = some (line, o, none) → x.filename = some f → f ≠ [] → w.read f = none → x.text = some t → Origin w x t 0 1 false
  | own (line o : Int) (t : T) : x.info = some (line, o, none) → (∀ f, x.filename = some f → f = []) → x.text = some t → Origin w x t line (x.lineno.getD 0) false
/-- The lines of `t` whose numbers, from 1, are from `first` to `last`; a negative `last` counts from the end. -/
def linesFrom (t : T) (first last : Int) : List T :=
  (((lines t).zipIdx 1).filter fun p => decide (first ≤ (p.2 : Int) ∧ (p.2 : Int) ≤ if last < 0 then (lines t).length + last else last)).map (·.1)
/-- A name that is no keyword; in the text of a file, only in the line of the error -/
def Wanted (w : Tools) (line last : Int) (file : Bool) (t : Tok) : Prop := t.isName = true ∧ t.string ∉ w.keywords ∧ (file = true → t.line0 + line = if line = 0 then last else last + 1)
/-- The words for a name: that of `_suggestions`, if there is that module and it has one that is not empty, and then those of `difflib`; three at most -/
def WordsFor (w : Tools) (name : T) (r : Py (List T)) : Prop :=
  let rest (first : List T) : Prop := On (w.close name) r fun l => r = .ok ((first ++ l).take 3)
  (w.suggest = none → rest []) ∧ ∀ f, w.suggest = some f → On (f name) r fun o => ((o = none ∨ o = some []) → rest []) ∧ ∀ s, o = some s → s ≠ [] → rest [s]
/-- `code` with `x` in the place of the token: in the line with its number (0 is the last one), the characters from its first column to before its last one are replaced. IndexError if there is no such
line. -/
def PutIs (code : T) (t : Tok) (x : T) (r : Py T) : Prop :=
  let k := if t.line0 < 1 then t.line0 - 1 + (lines code).length else t.line0 - 1
  ((¬∃ a l b, lines code = a ++ l :: b ∧ (a.length : Int) = k) → r = .error (.indexError "list index out of range")) ∧
  ∀ a l b, lines code = a ++ l :: b → (a.length : Int) = k → ∀ p old q, l = p ++ old ++ q → p.length = min t.col0 l.length → (p ++ old).length = max p.length (min t.col1 l.length) →
    r = .ok (join (a ++ (p ++ x ++ q) :: b))
/-- One trial: a failure if the new source still has a SyntaxError; else the attributes get the line, the columns (counted from 1) and the lines of the token, and the message names the word. -/
def TrialIs (w : Tools) (code : T) (t : Tok) (x : T) (r : Py (Option Fix)) : Prop := ∃ new, PutIs code t x new ∧ On new r fun new =>
  (∀ u, w.compile new = .ok u → r = .ok (some { text := t.line, offset := t.col0 + 1, endOffset := t.col1 + 1, lineno := t.line0, endLineno := t.line1, msg := cs "invalid syntax. Did you mean '" ++ x ++ cs "'?" })) ∧
  ∀ e, w.compile new = .error e → r = if isA "SyntaxError" e = true then .ok none else .error e
/-- The whole method. `r` is what the attributes are set to, none if they stay. -/
def TypoIs (w : Tools) (x : TypoIn) (r : Py (Option Fix)) : Prop :=
  let improvable := x.msg = cs "invalid syntax" ∨ ∃ a b, x.msg = a ++ cs "Perhaps you forgot a comma" ++ b
  (x.isSyntax = false → r = .error (.assertionError "")) ∧ (x.isSyntax = true → (¬improvable ∨ x.info = none) → r = .ok none) ∧
  (x.isSyntax = true → improvable → x.info ≠ none → (¬∃ s a b f, Origin w x s a b f) → r = .error (.named "AttributeError" "'NoneType' object has no attribute 'splitlines'")) ∧
  (x.isSyntax = true → improvable → ∀ s line last file, Origin w x s line last file → On (dedent (join (linesFrom s line last))) r fun code =>
    (1024 < code.length → r = .ok none) ∧ (code.length ≤ 1024 → (∀ u, w.compile code = .ok u → r = .ok none) ∧ ∀ e, w.compile code = .error e →
      (isA "SyntaxError" e = false → r = .error e) ∧ (isA "SyntaxError" e = true →
        ∃ (names : List Tok) (words : T → Py (List T)) (trial : Tok → T → Py (Option Fix)),
          names.Sublist (w.tokens code).1 ∧ (∀ p : Tok → Bool, (∀ t, p t = true ↔ Wanted w line last file t) → names = (w.tokens code).1.filter p) ∧ (∀ n, WordsFor w n (words n)) ∧ (∀ t x, TrialIs w code t x (trial t x)) ∧
          r = firstHit ((names.take 10).flatMap (fun t => match words t.string with
            | .error e => [.error e]
            | .ok l => (l.filter fun x => x ≠ [] ∧ x ≠ t.string).map (trial t)) ++ if names.length ≤ 10 then (w.tokens code).2.toList.map .error else []))))
def TypoExact : Prop := ∀ w x r, TypoIs w x r ↔ r = findTypos w x

/-! ### Proofs -/

theorem contains_iff (p t : T) : contains p t = true ↔ ∃ a b, t = a ++ p ++ b := by
  unfold contains
  simp only [List.any_eq_true, List.mem_range, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨i, _, b, h⟩; exact ⟨t.take i, b, by rw [List.append_assoc, h, List.take_append_drop]⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨a.length, by simp only [List.length_append]; omega, b, by rw [List.append_assoc, List.drop_left']; rfl⟩
theorem zip_slice (a b : Nat) : ∀ (l : List T) (k : Nat), ((l.zipIdx k).filter fun p => decide (a ≤ p.2 ∧ p.2 < b)).map (·.1) = (l.take (b - k)).drop (a - k)
  | [], k => by simp
  | x :: l, k => by
    have ih := zip_slice a b l (k + 1)
    rw [List.zipIdx_cons]
    by_cases h : a ≤ k ∧ k < b
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, ih, show b - k = (b - (k + 1)) + 1 by omega, show a - k = 0 by omega, show a - (k + 1) = 0 by omega]; rfl
    · rw [List.filter_cons_of_neg (by simpa using h), ih]
      by_cases hb : k < b
      · rw [show b - k = (b - (k + 1)) + 1 by omega, show a - k = (a - (k + 1)) + 1 by omega]; rfl
      · rw [show b - k = 0 by omega, show b - (k + 1) = 0 by omega]; simp
theorem linesFrom_eq (t : T) (line last : Int) : linesFrom t line last = (before (lines t) last).drop (if line > 0 then line - 1 else 0 : Int).toNat := by
  unfold linesFrom
  generalize lines t = ls
  let n : Nat := (if last < 0 then ls.length + last else last).toNat
  have hb : before ls last = ls.take n := by
    unfold before; show _ = ls.take ((if last < 0 then ls.length + last else last).toNat)
    split
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega)]; congr 1; omega
  have := zip_slice line.toNat (n + 1) ls 1
  rw [hb, show (if line > 0 then line - 1 else 0 : Int).toNat = line.toNat - 1 by split <;> omega, show n = n + 1 - 1 by omega, ← this]
  congr 1
  refine List.filter_congr fun p hp => ?_
  have hp1 : 1 ≤ p.2 := (List.mem_zipIdx (x := p.1) (i := p.2) hp).1
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  show _ ∧ _ ≤ (if last < 0 then (ls.length : Int) + last else last) ↔ _ ∧ _ < (if last < 0 then (ls.length : Int) + last else last).toNat + 1
  generalize (if last < 0 then (ls.length : Int) + last else last) = m
  omega
theorem origin_one {w : Tools} {x : TypoIn} {s s' : T} {a a' b b' : Int} {f f' : Bool} (h : Origin w x s a b f) (h' : Origin w x s' a' b' f') : s = s' ∧ a = a' ∧ b = b' ∧ f = f' := by
  cases h <;> cases h' <;> simp_all
/-- The part of the body up to the source -/
theorem begin_eq (w : Tools) (x : TypoIn) (h1 : x.isSyntax = true) (h2 : x.msg = cs "invalid syntax" ∨ contains (cs "Perhaps you forgot a comma") x.msg = true) (h3 : x.info ≠ none) :
    (∃ s a b f, Origin w x s a b f ∧ begin_ w x = (dedent (join (linesFrom s a b)) >>= fun code => .ok (some ⟨code, a, b, f⟩))) ∨
    ((¬∃ s a b f, Origin w x s a b f) ∧ begin_ w x = .error (.named "AttributeError" "'NoneType' object has no attribute 'splitlines'")) := by
  have h2' : ¬(x.msg ≠ cs "invalid syntax" ∧ contains (cs "Perhaps you forgot a comma") x.msg = false) := by
    rintro ⟨g1, g2⟩; rcases h2 with h | h
    · exact g1 h
    · rw [h] at g2; cases g2
  unfold begin_
  rw [if_neg (by rw [h1]; decide), if_neg h2']
  simp only [linesFrom_eq]
  rcases hi : x.info with _ | ⟨line, o, _ | s⟩
  · exact absurd hi h3
  · dsimp only
    rcases hf : x.filename with _ | f
    · rcases ht : x.text with _ | t
      · exact .inr ⟨by rintro ⟨s, a, b, f, h⟩; cases h <;> simp_all, rfl⟩
      · exact .inl ⟨t, _, _, _, .own line o t hi (by simp [hf]) ht, rfl⟩
    · by_cases he : f = []
      · subst he
        rcases ht : x.text with _ | t
        · exact .inr ⟨by rintro ⟨s, a, b, f, h⟩; cases h <;> simp_all, rfl⟩
        · exact .inl ⟨t, _, _, _, .own line o t hi (by simp [hf]) ht, rfl⟩
      · rcases hr : w.read f with _ | t'
        · rcases ht : x.text with _ | t
          · refine .inr ⟨by rintro ⟨s, a, b, f, h⟩; cases h <;> simp_all, ?_⟩
            cases f with
            | nil => exact absurd rfl he
            | cons c f => dsimp only; rw [hr]; rfl
          · refine .inl ⟨t, _, _, _, .broken line o f t hi hf he hr ht, ?_⟩
            cases f with
            | nil => exact absurd rfl he
            | cons c f => dsimp only; rw [hr]; rfl
        · refine .inl ⟨t', _, _, _, .file line o f t' hi hf he hr, ?_⟩
          cases f with
          | nil => exact absurd rfl he
          | cons c f => dsimp only; rw [hr]; rfl
  · exact .inl ⟨s, _, _, _, .given line o s hi, rfl⟩
theorem counts_iff (w : Tools) (s : Start) (t : Tok) : counts w s t = true ↔ Wanted w s.line s.endLine s.fromFile t := by
  unfold counts Wanted
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq, List.contains_eq_mem, decide_eq_false_iff_not]
  cases s.fromFile <;> simp <;> grind
theorem words_iff (w : Tools) (n : T) (r : Py (List T)) : WordsFor w n r ↔ r = matchesOf w n := by
  unfold WordsFor matchesOf
  cases w.suggest with
  | none => simp [On, bind, Except.bind, pure, Except.pure]; cases w.close n <;> exact Iff.rfl
  | some f =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', on_iff]
    rcases f n with e | _ | s
    · exact Iff.rfl
    · simp only [On, bind, Except.bind, pure, Except.pure, true_or, true_implies, reduceCtorEq, false_implies, implies_true, and_true, List.nil_append]; cases w.close n <;> exact Iff.rfl
    · cases s <;> simp [On, bind, Except.bind, pure, Except.pure] <;> cases w.close n <;> exact Iff.rfl
/-- The new source -/
def putB (code : T) (t : Tok) (x : T) : Py T := do
  let l ← getI (lines code) (t.line0 - 1)
  return join ((lines code).set (if t.line0 - 1 < 0 then t.line0 - 1 + (lines code).length else t.line0 - 1).toNat (l.take t.col0 ++ x ++ l.drop (max t.col0 t.col1)))
theorem getI_at {α : Type} (a : List α) (l : α) (b : List α) (i : Int) (h : (a.length : Int) = if i < 0 then i + (a ++ l :: b).length else i) : getI (a ++ l :: b) i = .ok l := by
  unfold getI; dsimp only; rw [← h, if_neg (by omega)]; simp
theorem getI_no {α : Type} (ls : List α) (i : Int) (h : ¬∃ a l b, ls = a ++ l :: b ∧ (a.length : Int) = if i < 0 then i + ls.length else i) : getI ls i = .error (.indexError "list index out of range") := by
  unfold getI; revert h; generalize (if i < 0 then i + (ls.length : Int) else i) = k; intro hk; dsimp only
  split
  · rfl
  · next h0 =>
    cases hg : ls[k.toNat]? with
    | none => rfl
    | some l =>
      obtain ⟨hlt, hl⟩ := List.getElem?_eq_some_iff.1 hg
      refine absurd ⟨ls.take k.toNat, l, ls.drop (k.toNat + 1), ?_, ?_⟩ hk
      · rw [← hl, List.getElem_cons_drop, List.take_append_drop]
      · rw [List.length_take]; omega
theorem ends_at {n a b p o : Nat} (h4 : p = min a n) (h5 : o = max p (min b n)) : (max a b ≤ n → max a b = o) ∧ (¬max a b ≤ n → n ≤ o) := by omega
theorem put_iff (code : T) (t : Tok) (x : T) (r : Py T) : PutIs code t x r ↔ r = putB code t x := by
  unfold PutIs putB
  generalize lines code = ls
  dsimp only
  rw [show (if t.line0 < 1 then t.line0 - 1 + (ls.length : Int) else t.line0 - 1) = if t.line0 - 1 < 0 then t.line0 - 1 + (ls.length : Int) else t.line0 - 1 by split <;> split <;> omega]
  have hat := fun a l b (h : ls = a ++ l :: b) => getI_at a l b (t.line0 - 1)
  have hno := getI_no ls (t.line0 - 1)
  generalize hgk : (if t.line0 - 1 < 0 then t.line0 - 1 + (ls.length : Int) else t.line0 - 1) = k at hno ⊢
  by_cases hk : ∃ a l b, ls = a ++ l :: b ∧ (a.length : Int) = k
  · simp only [hk, not_true, false_implies, true_and]
    obtain ⟨a, l, b, rfl, rfl⟩ := hk
    rw [hat a l b rfl hgk.symm]
    have hs : ∀ v, (a ++ l :: b).set ((a.length : Nat) : Int).toNat v = a ++ v :: b := by intro v; simp
    change _ ↔ r = .ok (join ((a ++ l :: b).set ((a.length : Nat) : Int).toNat (l.take t.col0 ++ x ++ l.drop (max t.col0 t.col1))))
    rw [hs]
    constructor
    · intro h
      refine h a l b rfl rfl (l.take t.col0) ((l.drop t.col0).take (t.col1 - t.col0)) (l.drop (max t.col0 t.col1)) ?_ (by simp) (by simp; omega)
      rw [List.append_assoc, show l.drop (max t.col0 t.col1) = (l.drop t.col0).drop (t.col1 - t.col0) by rw [List.drop_drop]; congr 1; omega, List.take_append_drop, List.take_append_drop]
    · rintro rfl a' l' b' h1 h2 p old q rfl h4 h5
      have ha : a = a' := (List.append_inj h1 (by omega)).1
      have hl := (List.append_inj h1 (by omega)).2
      simp only [List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl; subst ha
      have e1 : (p ++ old ++ q).take t.col0 = p := by
        have : (p ++ old ++ q).take t.col0 = (p ++ old ++ q).take p.length := by
          rw [h4]; simp only [List.take_eq_take_iff]; omega
        rw [this, List.append_assoc, List.take_left']; rfl
      have e2 : (p ++ old ++ q).drop (max t.col0 t.col1) = q := by
        have : (p ++ old ++ q).drop (max t.col0 t.col1) = (p ++ old ++ q).drop (p ++ old).length := by
          by_cases hm : max t.col0 t.col1 ≤ (p ++ old ++ q).length
          · rw [(ends_at h4 h5).1 hm]
          · rw [List.drop_eq_nil_of_le (Nat.le_of_not_le hm), List.drop_eq_nil_of_le ((ends_at h4 h5).2 hm)]
        rw [this, List.drop_left']; rfl
      rw [e1, e2]
  · simp only [hk, not_false_eq_true, true_implies]
    rw [hno hk]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun a l b h1 h2 => absurd ⟨a, l, b, h1, h2⟩ hk⟩
theorem trial_iff (w : Tools) (code : T) (t : Tok) (x : T) (r : Py (Option Fix)) : TrialIs w code t x r ↔ r = attempt w (lines code) t x := by
  unfold TrialIs
  simp only [put_iff, exists_eq_left]
  unfold putB attempt
  cases getI (lines code) (t.line0 - 1) with
  | error e => exact Iff.rfl
  | ok l =>
    simp only [On, bind, Except.bind, pure, Except.pure]
    cases w.compile _ with
    | ok u => simp
    | error e => simp
theorem typo_proven : TypoExact := by
  intro w x r
  unfold TypoIs; dsimp only
  rw [← contains_iff]
  cases h1 : x.isSyntax with
  | false => simp [findTypos, begin_, h1, bind, Except.bind]
  | true =>
    simp only [Bool.true_eq_false, false_implies, true_implies, true_and]
    by_cases h2 : x.msg = cs "invalid syntax" ∨ contains (cs "Perhaps you forgot a comma") x.msg = true
    · by_cases h3 : x.info = none
      · have no : ∀ s a b f, ¬Origin w x s a b f := by intro s a b f h; cases h <;> simp_all
        have hb : begin_ w x = .ok none := by
          unfold begin_; rw [if_neg (by rw [h1]; decide), h3]
          split <;> rfl
        have : findTypos w x = .ok none := by unfold findTypos; rw [hb]; rfl
        simp only [h2, h3, no, not_true, false_or, true_implies, ne_eq, false_implies, implies_true, and_true, this]
      · have h2' : ¬(¬(x.msg = cs "invalid syntax" ∨ contains (cs "Perhaps you forgot a comma") x.msg = true) ∨ x.info = none) := by simp [h2, h3]
        simp only [h2', h2, h3, not_true, or_self, false_implies, true_implies, ne_eq, not_false_eq_true, true_and]
        rcases begin_eq w x h1 h2 h3 with ⟨s, a, b, f, ho, hb⟩ | ⟨no, hb⟩
        · have ex : ∃ s a b f, Origin w x s a b f := ⟨s, a, b, f, ho⟩
          simp only [ex, not_true, false_implies, true_and]
          have one : ∀ P : T → Int → Int → Bool → Prop, (∀ s a b f, Origin w x s a b f → P s a b f) ↔ P s a b f := fun P =>
            ⟨fun h => h s a b f ho, fun h s' a' b' f' h' => by obtain ⟨rfl, rfl, rfl, rfl⟩ := origin_one ho h'; exact h⟩
          rw [one (fun s line last file => On (dedent (join (linesFrom s line last))) r fun code => _)]
          unfold findTypos; rw [hb]
          cases dedent (join (linesFrom s a b)) with
          | error e => exact Iff.rfl
          | ok code =>
            simp only [On, bind, Except.bind]
            by_cases hl : code.length > 1024
            · have : ¬code.length ≤ 1024 := by omega
              simp only [hl, this, false_implies, true_implies, and_true, if_true]; exact Iff.rfl
            · have : code.length ≤ 1024 := by omega
              simp only [hl, this, false_implies, true_implies, true_and, if_false]
              cases hc : w.compile code with
              | ok u => simp [pure, Except.pure]
              | error e =>
                simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.error.injEq, forall_eq']
                cases hs : isA "SyntaxError" e with
                | false => simp
                | true =>
                  simp only [Bool.true_eq_false, false_implies, true_implies, true_and, if_false]
                  rw [loop_hit]
                  have hn : ∀ names : List Tok, (∀ p : Tok → Bool, (∀ t, p t = true ↔ Wanted w a b f t) → names = (w.tokens code).1.filter p) ↔ names = (w.tokens code).1.filter (counts w ⟨code, a, b, f⟩) := by
                    intro names
                    constructor
                    · exact fun h => h _ fun t => counts_iff w ⟨code, a, b, f⟩ t
                    · rintro rfl p hp; congr 1; funext t; rw [Bool.eq_iff_iff, counts_iff, hp]
                  have hw : ∀ words : T → Py (List T), (∀ n, WordsFor w n (words n)) ↔ words = matchesOf w := fun words =>
                    ⟨fun h => funext fun n => (words_iff w n _).1 (h n), fun h n => (words_iff w n _).2 (by rw [h])⟩
                  have ht : ∀ trial : Tok → T → Py (Option Fix), (∀ t x, TrialIs w code t x (trial t x)) ↔ trial = attempt w (lines code) := fun trial =>
                    ⟨fun h => funext fun t => funext fun x => (trial_iff w code t x _).1 (h t x), fun h t x => (trial_iff w code t x _).2 (by rw [h])⟩
                  simp only [hn, hw, ht]
                  have tail : ∀ l : List Tok, (if l.length ≤ 10 then (w.tokens code).2.toList.map (.error : PyExc → Py (Option Fix)) else []) =
                      if l.length > 10 then [] else match (w.tokens code).2 with | some e => [.error e] | none => [] := by
                    intro l; by_cases h : l.length ≤ 10
                    · rw [if_pos h, if_neg (by omega)]; cases (w.tokens code).2 <;> rfl
                    · rw [if_neg h, if_pos (by omega)]
                  simp only [tail]
                  constructor
                  · rintro ⟨_, _, _, _, rfl, rfl, rfl, h⟩; exact h
                  · exact fun h => ⟨_, _, _, List.filter_sublist, rfl, rfl, rfl, h⟩
        · have no' : ∀ s a b f, ¬Origin w x s a b f := fun s a b f h => no ⟨s, a, b, f, h⟩
          have : findTypos w x = .error (.named "AttributeError" "'NoneType' object has no attribute 'splitlines'") := by unfold findTypos; rw [hb]; rfl
          simp only [no', exists_false, not_false_eq_true, true_implies, false_implies, implies_true, and_true, this]
    · have hb : begin_ w x = .ok none := by
        have h2' : x.msg ≠ cs "invalid syntax" ∧ contains (cs "Perhaps you forgot a comma") x.msg = false := by simpa [not_or] using h2
        unfold begin_; rw [if_neg (by rw [h1]; decide), if_pos h2']
      have : findTypos w x = .ok none := by unfold findTypos; rw [hb]; rfl
      simp only [h2, not_false_eq_true, true_or, true_implies, false_implies, and_true, this]

/-! ### Other functions -/

/-- `improt x`: the word import makes it compile. -/
def wT (words : List T) (good : T) : Tools :=
  { keywords := [cs "import", cs "for"], suggest := none, close := fun _ => .ok words, read := fun _ => none, compile := fun t => if t = good then .ok () else .error (.named "SyntaxError" "x"),
    tokens := fun _ => ([⟨true, cs "improt", 1, 0, 1, 6, cs "improt x"⟩, ⟨true, cs "x", 1, 7, 1, 8, cs "improt x"⟩], none) }
def xT : TypoIn := ⟨true, cs "invalid syntax", some (1, 0, some (cs "improt x")), some 1, none, none⟩
def TypoWrong (g : Tools → TypoIn → Py (Option Fix)) : Prop := ¬∀ w x, TypoIs w x (g w x)
theorem typo_no (g : Tools → TypoIn → Py (Option Fix)) (w : Tools) (x : TypoIn) (h : g w x ≠ findTypos w x) : TypoWrong g := fun h' => h ((typo_proven w x _).1 (h' w x))
def fixed (g : Fix → Fix) (w : Tools) (x : TypoIn) : Py (Option Fix) := (findTypos w x).map (Option.map g)
/-- Never a word; the first word without a look whether it compiles; also for another message; only the first name; the columns from 0; all lines of the source; keywords tried too; the word before the
name; the number of the line kept as it is; the message without the word. -/
theorem typos_wrong : TypoWrong (fun _ _ => .ok none) ∧ TypoWrong (fun w => findTypos { w with compile := fun t => if t = cs "improt x" then w.compile t else .ok () }) ∧
    TypoWrong (fun w x => findTypos w { x with msg := cs "invalid syntax" }) ∧ TypoWrong (fun w => findTypos { w with tokens := fun t => ((w.tokens t).1.take 1, none) }) ∧
    TypoWrong (fixed fun f => { f with offset := f.offset - 1, endOffset := f.endOffset - 1 }) ∧ TypoWrong (fun w x => findTypos w { x with lineno := some 99, info := x.info.map fun i => (1, i.2) }) ∧
    TypoWrong (fun w => findTypos { w with keywords := [] }) ∧ TypoWrong (fun w => findTypos { w with tokens := fun t => ((w.tokens t).1.map fun t => { t with col1 := t.col0 }, (w.tokens t).2) }) ∧
    TypoWrong (fixed fun f => { f with lineno := 0 }) ∧ TypoWrong (fixed fun f => { f with msg := cs "invalid syntax" }) :=
  ⟨typo_no _ (wT [cs "import"] (cs "import x")) xT (by decide +kernel), typo_no _ (wT [cs "for", cs "import"] (cs "import x")) xT (by decide +kernel),
    typo_no _ (wT [cs "import"] (cs "import x")) { xT with msg := cs "other" } (by decide +kernel), typo_no _ (wT [cs "for"] (cs "improt for")) xT (by decide +kernel),
    typo_no _ (wT [cs "import"] (cs "import x")) xT (by decide +kernel), typo_no _ (wT [cs "import"] (cs "import x")) { xT with info := some (1, 0, some (cs "improt x\ny")) } (by decide +kernel),
    typo_no _ { wT [cs "x"] (cs "x x") with tokens := fun _ => ([⟨true, cs "for", 1, 0, 1, 3, []⟩], none) } { xT with info := some (1, 0, some (cs "for x")) } (by decide +kernel),
    typo_no _ (wT [cs "import"] (cs "import x")) xT (by decide +kernel), typo_no _ (wT [cs "import"] (cs "import x")) xT (by decide +kernel), typo_no _ (wT [cs "import"] (cs "import x")) xT (by decide +kernel)⟩
end PyLean.TextLibs.Tb
