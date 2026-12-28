import PyLean.TextLibs.Mb.KeepLaw

/-! Which messages fulfil the hypothesis of the law for `mbox`: all bytes but those whose first line after the From line begins with "From " too. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

/-- No LF is followed by "From ". -/
def scan : B → Bool | [] => true | c :: r => (c ≠ 10 || !From r) && scan r
/-- No line begins with "From ". -/
def Clean (b : B) : Prop := From b = false ∧ scan b = true
theorem from_lines : ∀ (b : B), From b = From ((lines b).headD []) := by
  have g : ∀ (p : B), 10 ∉ p → p ≠ [] → ∀ r : B, p.isPrefixOf r = p.isPrefixOf ((lines r).headD []) := by
    intro p; induction p with
    | nil => intro _ h; exact absurd rfl h
    | cons a p ih =>
      intro h _ r; cases r with
      | nil => rfl
      | cons c r =>
        have ha : a ≠ 10 := fun e => h (e ▸ List.mem_cons_self)
        rw [lines_cons_eq]; split
        · rename_i e; subst e; simp only [List.headD_cons, List.isPrefixOf, beq_eq_false_iff_ne.2 ha, Bool.false_and]
        · by_cases hp : p = []
          · subst hp; split <;> simp [List.isPrefixOf]
          · have := ih (fun m => h (List.mem_cons_of_mem _ m)) hp r
            split <;> rename_i e <;> rw [e] at this <;> simp only [List.headD_cons, List.headD_nil, List.isPrefixOf] at this ⊢ <;> rw [this]
  exact g _ (by decide) (by decide)
theorem scan_tail : ∀ {b : B}, scan b = true → ∀ l ∈ (lines b).tail, From l = false
  | [], _, l, m => by simp [lines] at m
  | c :: r, h, l, m => by
    unfold scan at h; rw [Bool.and_eq_true] at h
    have ih := scan_tail h.2
    rw [lines_cons_eq] at m; split at m
    · rename_i hc
      have fr : From r = false := by simpa [hc] using h.1
      rw [from_lines] at fr
      cases e : lines r with
      | nil => rw [e] at m; simp at m
      | cons a t => rw [e] at m ih fr; simp at m; rcases m with m | m; subst m; exact fr; exact ih l m
    · split at m <;> rename_i e <;> rw [e] at ih
      · simp at m
      · exact ih l m
theorem clean_lines {b : B} (h : Clean b) : ∀ l ∈ lines b, From l = false := by
  intro l m; have := h.1; rw [from_lines] at this
  cases e : lines b with
  | nil => rw [e] at m; simp at m
  | cons a t => rw [e] at m this; rcases List.mem_cons.1 m with m | m; subst m; exact this; exact scan_tail h.2 l (by rw [e]; exact m)
section
variable {ls : B}
/-- A text without CR and LF begins `b` just if it begins `b` with other line ends, or with one more at the end, or mangled. -/
theorem pre_nl (hs : Sep ls) : ∀ {p b : B}, 10 ∉ p → 13 ∉ p → p.isPrefixOf (nl ls b) = p.isPrefixOf b
  | [], _, _, _ => by simp
  | a :: p, [], _, _ => rfl
  | a :: p, c :: b, h, g => by
    simp only [List.mem_cons, not_or] at h g
    by_cases hc : c = 10
    · subst hc; rcases hs with e | e <;> subst e <;> simp [nl, List.isPrefixOf, beq_eq_false_iff_ne.2 (Ne.symm h.1), beq_eq_false_iff_ne.2 (Ne.symm g.1)]
    · have := pre_nl hs (p := p) (b := b) h.2 g.2; simp [nl, List.isPrefixOf, hc] at this ⊢; rw [this]
theorem pre_app (hs : Sep ls) : ∀ {p b : B}, 10 ∉ p → 13 ∉ p → p ≠ [] → p.isPrefixOf (b ++ ls) = p.isPrefixOf b
  | [], _, _, _, n => absurd rfl n
  | a :: p, [], h, g, _ => by simp only [List.mem_cons, not_or] at h g; rcases hs with e | e <;> subst e <;> simp [List.isPrefixOf, Ne.symm h.1, Ne.symm g.1]
  | a :: p, c :: b, h, g, _ => by
    simp only [List.mem_cons, not_or] at h g
    by_cases hp : p = []
    · subst hp; simp [List.isPrefixOf]
    · have := pre_app hs (p := p) (b := b) h.2 g.2 hp; simp only [List.cons_append, List.isPrefixOf, this]
theorem pre_mangle : ∀ {p b : B}, 10 ∉ p → p.isPrefixOf (mangle b) = p.isPrefixOf b
  | [], _, _ => by simp
  | a :: p, [], _ => rfl
  | a :: p, c :: b, h => by
    simp only [List.mem_cons, not_or] at h
    unfold mangle; split
    · rename_i e; rw [e.1]; simp [List.isPrefixOf, beq_eq_false_iff_ne.2 (Ne.symm h.1)]
    · simp only [List.isPrefixOf, pre_mangle h.2]
theorem from_nl (hs : Sep ls) (b : B) : From (nl ls b) = From b := pre_nl hs (by decide) (by decide)
theorem from_app (hs : Sep ls) (b : B) : From (b ++ ls) = From b := pre_app hs (by decide) (by decide) (by decide)
theorem from_mangle (b : B) : From (mangle b) = From b := pre_mangle (by decide)
theorem scan_mangle : ∀ (b : B), scan (mangle b) = true
  | [] => rfl
  | c :: r => by
    have ih := scan_mangle r
    unfold mangle; split
    · simp only [scan, ih]; rfl
    · rename_i h
      simp only [scan, ih, Bool.and_true, from_mangle]
      by_cases hc : c = 10
      · have : From r = false := by cases e : From r with | false => rfl | true => exact absurd ⟨hc, e⟩ h
        simp [this]
      · simp [hc]
theorem scan_nl (hs : Sep ls) : ∀ {b : B}, scan b = true → scan (nl ls b) = true
  | [], _ => rfl
  | c :: r, h => by
    unfold scan at h; rw [Bool.and_eq_true] at h
    have ih := scan_nl hs h.2
    by_cases hc : c = 10
    · have fr : From (nl ls r) = false := by rw [from_nl hs]; simpa [hc] using h.1
      subst hc
      show scan (ls ++ nl ls r) = true
      rcases hs with e | e <;> subst e <;> simp [scan, ih, fr]
    · show scan ((if c = 10 then ls else [c]) ++ nl ls r) = true
      rw [ite_eq_right hc]; simp [scan, ih, hc]
theorem scan_app (hs : Sep ls) : ∀ {b : B}, scan b = true → scan (b ++ ls) = true
  | [], _ => by rcases hs with e | e <;> subst e <;> rfl
  | c :: r, h => by
    unfold scan at h; rw [Bool.and_eq_true] at h
    rw [List.cons_append, scan, scan_app hs h.2, from_app hs, h.1]; rfl
theorem clean_mangle {b : B} (h : From b = false) : Clean (mangle b) := ⟨by rw [from_mangle]; exact h, scan_mangle b⟩
theorem lines_one : ∀ {b : B}, 10 ∉ b → lines (b ++ [10]) = [b ++ [10]]
  | [], _ => rfl
  | c :: r, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, lines_cons_eq, ite_eq_right (Ne.symm h.1), lines_one h.2]
end
theorem from_first {l r : B} (h : 10 ∉ l) : From (l ++ 10 :: r) = From l := by
  rw [from_lines, lines_app, lines_one h]; exact from_app (.inl rfl) l
/-- One line "From ..." and any text without a line that begins so, as `_install_message` of `mbox` writes them: the scan finds it again. -/
theorem good_mbox {ls l b : B} (hs : Sep ls) (h1 : 10 ∉ l) (h2 : From l = true) (h3 : Clean b) :
    GoodMbox ls (l ++ ls ++ if ends ls (nl ls b) = false then nl ls b ++ ls else nl ls b) := by
  have c1 : Clean (nl ls b) := ⟨by rw [from_nl hs]; exact h3.1, scan_nl hs h3.2⟩
  have c2 : Clean (nl ls b ++ ls) := ⟨by rw [from_app hs]; exact c1.1, scan_app hs c1.2⟩
  have o : lines (l ++ ls) = [l ++ ls] := by
    rcases hs with e | e <;> subst e
    · exact lines_one h1
    · rw [show l ++ [13, 10] = (l ++ [13]) ++ [10] by simp]; exact lines_one (by simp [h1])
  refine ⟨l ++ ls, lines (if ends ls (nl ls b) = false then nl ls b ++ ls else nl ls b), by rw [hs.app, o]; rfl, by rw [from_app hs]; exact h2, ?_, ?_⟩
  · split; exact clean_lines c2; exact clean_lines c1
  · split
    · exact ⟨l ++ ls ++ nl ls b, by simp⟩
    · rename_i h
      have : ls <:+ nl ls b := by simpa [ends] using h
      obtain ⟨x, hx⟩ := this
      exact ⟨l ++ ls ++ x, by rw [← hx]; simp⟩
theorem fit_text {E : Env} {m : In} {l b : B} (h : text .mbox E m = some (l ++ E.ls ++ if ends E.ls (nl E.ls b) = false then nl E.ls b ++ E.ls else nl E.ls b)) (hs : Sep E.ls) (h1 : 10 ∉ l) (h2 : From l = true) (h3 : Clean b) :
    Fit .mbox E (.add m) := ⟨_, h, good_mbox hs h1 h2 h3⟩
theorem now_line {E : Env} (now : 10 ∉ E.now) : 10 ∉ cs "From MAILER-DAEMON " ++ E.now := by
  rw [List.mem_append]; intro m; rcases m with m | m; exact absurd m (by decide); exact now m
/-- Any bytes, if what is left of them after a first line "From ..." does not begin with "From " -/
theorem fit_bytes {E : Env} (hs : Sep E.ls) (now : 10 ∉ E.now) (b : B) (h : ∀ l r, fromLine.cut b = (l, .bytes r) → From r = false) : Fit .mbox E (.add (.bytes b)) := by
  by_cases hb : (cs "From ").isPrefixOf b = true
  · cases hk : b.findIdx? (· = 10) with
    | none =>
      have e : fromLine.cut b = (some b, .bytes []) := by unfold fromLine.cut; rw [ite_eq_left hb, hk]
      have n10 : 10 ∉ b := by intro m; have := List.findIdx?_eq_none_iff.1 hk 10 m; simp at this
      exact fit_text (l := b) (b := mangle []) (by simp only [text, fromLine, e]; simp) hs n10 hb (clean_mangle rfl)
    | some k =>
      have e : fromLine.cut b = (some (b.take k), .bytes (b.drop (k + 1))) := by unfold fromLine.cut; rw [ite_eq_left hb, hk]
      obtain ⟨hk1, hk2, hk3⟩ := List.findIdx?_eq_some_iff_getElem.1 hk
      have n10 : 10 ∉ b.take k := by
        intro m; obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 m
        have hj' : j < k := by simp at hj; omega
        have := hk3 j hj'; rw [List.getElem_take] at e; simp [e] at this
      have fp : From (b.take k) = true := by
        have e : b.take k ++ 10 :: b.drop (k + 1) = b := by
          have : b[k] = 10 := by simpa using hk2
          rw [← this, List.getElem_cons_drop, List.take_append_drop]
        rw [← from_first (r := b.drop (k + 1)) n10, e]; exact hb
      exact fit_text (l := b.take k) (b := mangle (b.drop (k + 1))) (by simp only [text, fromLine, e]; simp) hs n10 fp (clean_mangle (h _ _ e))
  · have e : fromLine.cut b = (none, .bytes b) := by unfold fromLine.cut; rw [ite_eq_right hb]
    exact fit_text (l := cs "From MAILER-DAEMON " ++ E.now) (b := mangle b) (by simp only [text, fromLine, e]; simp) hs (now_line now) rfl (clean_mangle (h _ _ e))
end PyLean.TextLibs.Mb.Law
