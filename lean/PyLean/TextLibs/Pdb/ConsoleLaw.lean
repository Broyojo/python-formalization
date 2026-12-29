import PyLean.TextLibs.Pdb.InitLaw

/-! The laws of gen_colors, of the console of interact, of curframe_locals and _colorize_code, and of `Pdb.__init__` -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def Blank (t : T) : Prop := ∀ c ∈ t, UnicodeObj.isSpace c = true
/-- t is blanks, a first word, and a rest that is empty or begins with a blank -/
def FirstWord (t pre lead rest : T) : Prop := t = pre ++ lead ++ rest ∧ Blank pre ∧ lead ≠ [] ∧ (∀ c ∈ lead, UnicodeObj.isSpace c = false) ∧ ∀ c, rest.head? = some c → UnicodeObj.isSpace c = true
/-- `gen_colors`: nothing for a text of blanks; when do_ and the first word is an attribute of pdb, a span over this word with the tag 'soft_keyword', and then the spans of _pyrepl for the text in which blanks stand for all up to the end of the word; else those for the text. -/
def ColorsAt (t : T) (w : World) (s : S) (y : R (List (Nat × Nat × T) × V)) : Prop :=
  (Blank t → y = (.ok ([], .nil), s)) ∧ ∀ pre lead rest, FirstWord t pre lead rest →
    (s.attrs (cs "pdb.do_" ++ lead) = none → On (w.ask "_pyrepl.utils.gen_colors" [.str t] s) y fun v s => y = (.ok ([], v), s)) ∧
    (¬s.attrs (cs "pdb.do_" ++ lead) = none → On (w.ask "_pyrepl.utils.gen_colors" [.str (List.replicate (pre.length + lead.length) 32 ++ rest)] s) y fun v s =>
      y = (.ok ([(pre.length, pre.length + lead.length - 1, cs "soft_keyword")], v), s))
theorem dropWhile_all {p : Nat → Bool} : ∀ {a b : T}, (∀ c ∈ a, p c = true) → (a ++ b).dropWhile p = b.dropWhile p
  | [], _, _ => rfl
  | c :: a, b, h => by rw [List.cons_append, List.dropWhile_cons, h c (by simp)]; exact dropWhile_all fun d hd => h d (by simp [hd])
theorem takeWhile_all {p : Nat → Bool} : ∀ {a b : T}, (∀ c ∈ a, p c = true) → (∀ c, b.head? = some c → p c = false) → (a ++ b).takeWhile p = a
  | [], [], _, _ => rfl
  | [], c :: b, _, h => by rw [List.nil_append, List.takeWhile_cons, h c rfl]; rfl
  | c :: a, b, h, k => by rw [List.cons_append, List.takeWhile_cons, h c (by simp)]; simp only [if_true]; rw [takeWhile_all (fun d hd => h d (by simp [hd])) k]
theorem first_strip {t pre lead rest} (h : FirstWord t pre lead rest) : lstrip t = lead ++ rest := by
  obtain ⟨rfl, h1, h2, h3, _⟩ := h
  unfold lstrip; rw [List.append_assoc, dropWhile_all h1]
  cases lead with
  | nil => exact absurd rfl h2
  | cons c l => rw [List.cons_append, List.dropWhile_cons, h3 c (by simp)]; rfl
theorem first_words {t pre lead rest} (h : FirstWord t pre lead rest) : ∃ l, words t = lead :: l := by
  have e := first_strip h
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h
  cases lead with
  | nil => exact absurd rfl h2
  | cons c l =>
    unfold words
    obtain ⟨n, hn⟩ : ∃ n, (pre ++ c :: l ++ rest).length = n + 1 := ⟨pre.length + l.length + rest.length, by simp; omega⟩
    rw [hn]; unfold wordsN; unfold lstrip at e; rw [e, List.cons_append]
    have := takeWhile_all (p := fun c => !UnicodeObj.isSpace c) (a := c :: l) (b := rest) (fun d hd => by rw [h3 d hd]; rfl) (fun d hd => by rw [h4 d hd]; rfl)
    rw [List.cons_append] at this
    refine ⟨wordsN n (List.dropWhile (fun c => !UnicodeObj.isSpace c) (c :: (l ++ rest))), ?_⟩
    show List.takeWhile _ (c :: (l ++ rest)) :: _ = _
    rw [this]
theorem blank_words {t} (h : Blank t) : words t = [] := by
  unfold words
  have : t.dropWhile UnicodeObj.isSpace = [] := by have := dropWhile_all (p := UnicodeObj.isSpace) (a := t) (b := []) h; simpa using this
  cases hn : t.length with | zero => rfl | succ n => unfold wordsN; rw [this]
theorem word_cases (t : T) : Blank t ∨ ∃ pre lead rest, FirstWord t pre lead rest := by
  by_cases h : t.dropWhile UnicodeObj.isSpace = []
  · exact .inl fun c hc => by
      have := List.takeWhile_append_dropWhile (p := UnicodeObj.isSpace) (l := t); rw [h, List.append_nil] at this
      rw [← this] at hc; exact List.all_takeWhile |> List.all_eq_true.1 |> fun k => k c hc
  · refine .inr ⟨t.takeWhile UnicodeObj.isSpace, (t.dropWhile UnicodeObj.isSpace).takeWhile (fun c => !UnicodeObj.isSpace c), (t.dropWhile UnicodeObj.isSpace).dropWhile (fun c => !UnicodeObj.isSpace c), ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]
    · exact fun c hc => List.all_eq_true.1 List.all_takeWhile c hc
    · cases hd : t.dropWhile UnicodeObj.isSpace with
      | nil => exact absurd hd h
      | cons c l =>
        have := List.head?_dropWhile_not (p := UnicodeObj.isSpace) (l := t); rw [hd] at this
        have hc : UnicodeObj.isSpace c = false := by simpa using this
        rw [List.takeWhile_cons, hc]; simp
    · exact fun c hc => by have := List.all_eq_true.1 List.all_takeWhile c hc; simpa using this
    · intro c hc
      have := List.head?_dropWhile_not (p := fun c => !UnicodeObj.isSpace c) (l := t.dropWhile UnicodeObj.isSpace); rw [hc] at this
      simpa using this
theorem colors_iff {t w s y} : ColorsAt t w s y ↔ y = genColors t w s := by
  have key : ∀ pre lead rest, FirstWord t pre lead rest → genColors t w s = if s.attrs (cs "pdb.do_" ++ lead) = none then Then (w.ask "_pyrepl.utils.gen_colors" [.str t] s) (fun v s => (.ok ([], v), s))
      else Then (w.ask "_pyrepl.utils.gen_colors" [.str (List.replicate (pre.length + lead.length) 32 ++ rest)] s) fun v s => (.ok ([(pre.length, pre.length + lead.length - 1, cs "soft_keyword")], v), s) := by
    intro pre lead rest h
    obtain ⟨l, hl⟩ := first_words h
    have e := first_strip h
    unfold genColors; rw [hl]
    have hn : t.length - (lstrip t).length = pre.length := by rw [e, h.1]; simp
    have hd : t.drop (pre.length + lead.length) = rest := by rw [h.1, ← List.length_append]; exact List.drop_left ..
    simp only [bind_run, attr_run, then_ok, ite_run, hn, hd]
    rfl
  constructor
  · intro l
    rcases word_cases t with h | ⟨pre, lead, rest, h⟩
    · rw [l.1 h]; unfold genColors; rw [blank_words h]; rfl
    · rw [key _ _ _ h]
      exact (if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)).1 (l.2 _ _ _ h)
  · intro l
    refine ⟨fun h => by rw [l]; unfold genColors; rw [blank_words h]; rfl, fun pre lead rest h => ?_⟩
    rw [key _ _ _ h] at l
    exact (if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)).2 l

/-! ### The console of interact -/
/-- `_PdbInteractiveConsole.__init__`, with ns and message left out or given; `write` -/
def MadeAt (ns message : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "InteractiveConsole.__init__" [] (s.put [(cs "self._message", message)]) [(cs "locals", ns), (cs "local_exit", .bool true)]) y fun _ s => y = (.ok .none, s)
theorem made_iff {a b w s y} : MadeAt a b w s y ↔ y = consoleInit a b w s := on_iff fun _ _ => Iff.rfl
/-- With each argument given or left out: None is the default of both. -/
def MadeArgs (p : Option V → Option V → M V) : Prop := ∀ ns message a b, Arg ns .none a → Arg message .none b → ∀ w s, MadeAt a b w s (p ns message w s)
theorem madeArgs_proven : MadeArgs consoleInitA := fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact made_iff.2 rfl
def WriteAt (data : V) (w : World) (s : S) (y : R V) : Prop := Get s "self._message" "_PdbInteractiveConsole" y fun m =>
  (m ≠ .none → On (w.ask "self._message" [data] s [(cs "end", .str [])]) y fun _ s => y = (.ok .none, s)) ∧ (¬m ≠ .none → On (w.ask "InteractiveConsole.write" [data] s) y fun _ s => y = (.ok .none, s))
theorem write_iff {d w s y} : WriteAt d w s y ↔ y = consoleWrite d w s := by
  unfold consoleWrite
  simp only [bind_run]
  refine get_iff fun m => ?_
  by_cases h : m ≠ .none
  · rw [if_pos h]; exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.1 h), fun l => ⟨fun _ => (on_iff fun _ _ => Iff.rfl).2 l, fun k => absurd h k⟩⟩
  · rw [if_neg h]; exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.2 h), fun l => ⟨fun k => absurd k h, fun _ => (on_iff fun _ _ => Iff.rfl).2 l⟩⟩
/-- What more_lines compiles: src is the text without the blanks and tabs at its end; it stands for the text when it ends in a line end, that is, when they were the indentation of a new line. -/
def Trimmed (t b : T) : Prop := ∀ src tail, t = src ++ tail → (∀ c ∈ tail, c = 32 ∨ c = 9) → (∀ c, src.getLast? = some c → c ≠ 32 ∧ c ≠ 9) → (src.getLast? = some 10 → b = src) ∧ (src.getLast? ≠ some 10 → b = t)
theorem rstrip_split (t : T) : ∃ tail, t = rstripBlank t ++ tail ∧ (∀ c ∈ tail, c = 32 ∨ c = 9) ∧ ∀ c, (rstripBlank t).getLast? = some c → c ≠ 32 ∧ c ≠ 9 := by
  refine ⟨(t.reverse.takeWhile fun c => decide (c = 32 ∨ c = 9)).reverse, ?_, ?_, ?_⟩
  · unfold rstripBlank; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro c hc; have := List.all_eq_true.1 List.all_takeWhile c (List.mem_reverse.1 hc); simpa using this
  · intro c hc
    unfold rstripBlank at hc; rw [List.getLast?_reverse] at hc
    have := List.head?_dropWhile_not (p := fun c => decide (c = 32 ∨ c = 9)) (l := t.reverse); rw [hc] at this
    simpa using this
theorem rstrip_one {t src tail : T} (e : t = src ++ tail) (h : ∀ c ∈ tail, c = 32 ∨ c = 9) (k : ∀ c, src.getLast? = some c → c ≠ 32 ∧ c ≠ 9) : rstripBlank t = src := by
  subst e
  unfold rstripBlank
  rw [List.reverse_append, dropWhile_all (fun c hc => by simpa using h c (List.mem_reverse.1 hc))]
  cases hs : src.reverse with
  | nil => simpa using hs
  | cons c l =>
    have : src.getLast? = some c := by rw [← List.head?_reverse, hs]; rfl
    have := k c this
    rw [List.dropWhile_cons, if_neg (by simpa using this), ← hs, List.reverse_reverse]
def trimmed (t : T) : T := if (rstripBlank t).length > 0 ∧ (rstripBlank t)[(rstripBlank t).length - 1]? = some 10 then rstripBlank t else t
theorem trimmed_iff {t b} : Trimmed t b ↔ b = trimmed t := by
  have last : ((rstripBlank t).length > 0 ∧ (rstripBlank t)[(rstripBlank t).length - 1]? = some 10) ↔ (rstripBlank t).getLast? = some 10 := by
    rw [List.getLast?_eq_getElem?]
    exact ⟨fun h => h.2, fun h => ⟨by cases hr : rstripBlank t with | nil => rw [hr] at h; simp at h | cons c l => simp, h⟩⟩
  obtain ⟨tail, e, h1, h2⟩ := rstrip_split t
  unfold trimmed
  constructor
  · intro l
    have l := l _ tail e h1 h2
    by_cases c : (rstripBlank t).getLast? = some 10
    · rw [if_pos (last.2 c)]; exact l.1 c
    · rw [if_neg fun q => c (last.1 q)]; exact l.2 c
  · intro l src tl e' h1' h2'
    have : rstripBlank t = src := rstrip_one e' h1' h2'
    rw [this] at l last
    exact ⟨fun c => by rw [l, if_pos (last.2 c)], fun c => by rw [l, if_neg fun q => c (last.1 q)]⟩
/-- `more_lines`: b is what is compiled. More is wanted when compile gives None. When it raises an OverflowError, a SyntaxError or a ValueError: never for one line; for more, when the last one has no line end and is not blank or begins with a blank or a tab; an IndexError for no line at all. -/
def WantsAt (t : T) (w : World) (s : S) (y : R V) : Prop := ∀ b, Trimmed t b → Or (w.ask "self.compile" [.str b, st "<stdin>", st "single"] s) ["OverflowError", "SyntaxError", "ValueError"] y
  (fun _ s => (StrSearch.strSplitlines b true = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)) ∧
    (∀ l, StrSearch.strSplitlines b true = [l] → y = (.ok (.bool false), s)) ∧
    ∀ a m l, StrSearch.strSplitlines b true = a :: m ++ [l] → ∃ v, y = (.ok (.bool v), s) ∧ (v = true ↔ ((l.head? = some 32 ∨ l.head? = some 9 ∨ Bd.strip l ≠ []) ∧ l.getLast? ≠ some 10)))
  fun v s => (v = .none → y = (.ok (.bool true), s)) ∧ (¬v = .none → y = (.ok (.bool false), s))
theorem raised_iff {ls : List T} {s : S} {y : R V} : ((ls = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)) ∧
    (∀ l, ls = [l] → y = (.ok (.bool false), s)) ∧
    ∀ a m l, ls = a :: m ++ [l] → ∃ v, y = (.ok (.bool v), s) ∧ (v = true ↔ ((l.head? = some 32 ∨ l.head? = some 9 ∨ Bd.strip l ≠ []) ∧ l.getLast? ≠ some 10))) ↔
    y = if ls.length = 1 then (.ok (.bool false), s) else match ls.getLast? with
      | none => (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)
      | some last => (.ok (.bool (decide ((last.head? = some 32 ∨ last.head? = some 9 ∨ Bd.strip last ≠ []) ∧ last.getLast? ≠ some 10))), s) := by
  constructor
  · intro ⟨h0, h1, h2⟩
    match ls with
    | [] => exact h0 rfl
    | [l] => exact h1 l rfl
    | a :: b :: r =>
      obtain ⟨m, l, hm⟩ : ∃ m l, b :: r = m ++ [l] := ⟨(b :: r).dropLast, (b :: r).getLast (by simp), (List.dropLast_concat_getLast (by simp)).symm⟩
      obtain ⟨v, hy, hv⟩ := h2 a m l (by rw [hm]; rfl)
      rw [if_neg (by simp), hy, hm, ← List.cons_append, List.getLast?_concat]
      simp only
      congr 3
      by_cases q : (l.head? = some 32 ∨ l.head? = some 9 ∨ Bd.strip l ≠ []) ∧ l.getLast? ≠ some 10
      · rw [hv.2 q, decide_eq_true q]
      · rw [decide_eq_false q]; cases v with | false => rfl | true => exact absurd (hv.1 rfl) q
  · intro h
    refine ⟨fun e => by subst e; exact h, fun l e => by subst e; exact h, fun a m l e => ?_⟩
    subst e
    rw [if_neg (by simp), List.getLast?_concat] at h
    exact ⟨_, h, by simp only [decide_eq_true_eq]⟩
theorem wants_iff {t w s y} : WantsAt t w s y ↔ y = consoleMore t w s := by
  have e : consoleMore t w s = Else (w.ask "self.compile" [.str (trimmed t), st "<stdin>", st "single"] s) ["OverflowError", "SyntaxError", "ValueError"] (fun _ s =>
      if (StrSearch.strSplitlines (trimmed t) true).length = 1 then (.ok (.bool false), s) else match (StrSearch.strSplitlines (trimmed t) true).getLast? with
      | none => (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)
      | some last => (.ok (.bool (decide ((last.head? = some 32 ∨ last.head? = some 9 ∨ Bd.strip last ≠ []) ∧ last.getLast? ≠ some 10))), s))
      fun v s => if v = .none then (.ok (.bool true), s) else (.ok (.bool false), s) := by
    show wants (trimmed t) w s = _
    unfold wants
    rw [try_run]
    simp only [bind_run, else_then, ask_run]
    congr 1
    · funext _ s; simp only [ite_run]; split
      · rfl
      · cases (StrSearch.strSplitlines (trimmed t) true).getLast? <;> rfl
    · funext v s; rw [ite_run]; split <;> rfl
  rw [e]
  exact ⟨fun l => (or_iff (fun _ _ => raised_iff) fun _ _ => if_iff Iff.rfl Iff.rfl).1 (l _ (trimmed_iff.2 rfl)), fun l b hb => by rw [trimmed_iff.1 hb]; exact (or_iff (fun _ _ => raised_iff) fun _ _ => if_iff Iff.rfl Iff.rfl).2 l⟩

/-! ### curframe_locals, _colorize_code -/
/-- The getter: the warning, whose exception goes on, and then f_locals of the frame; without a frame an AttributeError. The setter: the warning, and nothing else. -/
def LocalsAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "warn" [st "The frame locals reference is no longer cached. Use 'curframe.f_locals' instead."] s) y fun _ s => Get s "self.curframe" "Pdb" y fun f =>
  (f = .none → y = (.error (builtinX "AttributeError" [] (cs "'NoneType' object has no attribute 'f_locals'")), s)) ∧ (¬f = .none → y = w.ask "f_locals" [f] s)
theorem locals_iff {w s y} : LocalsAt w s y ↔ y = localsGet w s := by
  unfold localsGet
  simp only [bind_run, ask_run]
  refine on_iff fun _ s => get_iff fun f => ?_
  by_cases h : f = .none
  · subst h; exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun k => absurd rfl k⟩⟩
  · rw [if_neg h]; exact ⟨fun l => l.2 h, fun l => ⟨fun k => absurd k h, fun _ => l⟩⟩
def SetAt (_v : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warn" [st "Setting 'curframe_locals' no longer has any effect. Update the contents of 'curframe.f_locals' instead."] s) y fun _ s => y = (.ok .none, s)
theorem setter_iff {v w s y} : SetAt v w s y ↔ y = localsSet v w s := on_iff fun _ _ => Iff.rfl
/-- `_colorize_code`: the code itself, when colorize is not true or there is no _pyrepl; else the characters that disp_str gives for it and its colors, with force_color True, joined -/
def ColorizeAt (code : V) (w : World) (s : S) (y : R V) : Prop := Get s "self.colorize" "Pdb" y fun c =>
  (c.truth = true → (((s.attrs (cs "pdb._pyrepl")).getD .none).truth = true → On (w.ask "_pyrepl.utils.gen_colors" [code] s) y fun colors s =>
      On (w.ask "_pyrepl.utils.disp_str" [code] s [(cs "colors", colors), (cs "force_color", .bool true)]) y fun a s =>
        (∀ (l : List T) b, a = V.list [V.list (l.map .str), b] → y = (.ok (.str l.flatten), s)) ∧ ((∀ (l : List T) b, a ≠ V.list [V.list (l.map .str), b]) → y = (.error badShape, s))) ∧
    (¬((s.attrs (cs "pdb._pyrepl")).getD .none).truth = true → y = (.ok code, s))) ∧
  (¬c.truth = true → y = (.ok code, s))
theorem strs_of : ∀ {m : List V}, (m.all fun | .str _ => true | _ => false) = true → ∃ l : List T, m = l.map .str
  | [], _ => ⟨[], rfl⟩
  | v :: m, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨l, hl⟩ := strs_of h.2
    cases v with
    | str t => exact ⟨t :: l, by rw [hl]; rfl⟩
    | _ => cases h.1
theorem strs_inj : ∀ {l m : List T}, l.map V.str = m.map V.str → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: m, h => by
    have h := List.cons.inj h
    rw [strs_inj h.2]; have h1 := h.1; cases h1; rfl
theorem join_strs (l : List T) (w : World) (s) : joinV (V.list (l.map .str)) w s = (.ok l.flatten, s) := by
  unfold joinV; rw [members_list]; simp only
  rw [if_pos (by simp [List.all_map])]
  congr 2; induction l with | nil => rfl | cons a l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
theorem join_not {v} (h : ∀ l : List T, v ≠ V.list (l.map .str)) (w : World) (s) : joinV v w s = (.error badShape, s) := by
  unfold joinV
  cases hm : v.members with
  | none => rfl
  | some m =>
    simp only
    rw [if_neg]
    intro q; obtain ⟨l, hl⟩ := strs_of q; exact h l (by rw [members_some hm, hl])
theorem colorize_iff {c w s y} : ColorizeAt c w s y ↔ y = colorizeCode c w s := by
  unfold colorizeCode
  simp only [bind_run, ite_run, attr_run, then_ok, ask_run]
  refine get_iff fun v => ?_
  refine if_iff ?_ Iff.rfl
  refine if_iff ?_ Iff.rfl
  refine on_iff fun colors s => on_iff fun a s => ?_
  by_cases e : ∃ (l : List T) (b : V), a = V.list [V.list (List.map V.str l), b]
  · obtain ⟨l, b, rfl⟩ := e
    have hp : pair (V.list [V.list (l.map .str), b]) w s = (.ok (V.list (l.map .str), b), s) := rfl
    rw [hp]; simp only [then_ok, join_strs, pure_run]
    refine ⟨fun q => q.1 l b rfl, fun q => ⟨fun l' b' h => ?_, fun h => absurd rfl (h l b)⟩⟩
    have h := congrArg V.members h; rw [members_list, members_list] at h
    have h : V.list (l.map .str) = V.list (l'.map .str) := (List.cons.inj (Option.some.inj h)).1
    have h := congrArg V.members h; rw [members_list, members_list] at h
    rw [q, strs_inj (Option.some.inj h)]
  · have : (Then (pair a w s) fun a s => Then (joinV a.1 w s) fun a s => (pure (V.str a) : M V) w s) = (.error badShape, s) := by
      unfold pair; split
      · rename_i x b
        simp only [pure_run, then_ok]
        rw [join_not fun l h => e ⟨l, b, by rw [h]; rfl⟩]; rfl
      · rfl
    refine ⟨fun q => ?_, fun q => ⟨fun l b h => absurd ⟨l, b, h⟩ e, fun _ => ?_⟩⟩
    · rw [q.2 fun l b h => e ⟨l, b, h⟩]; exact this.symm
    · rw [q]; exact this
end PyLean.TextLibs.Pdb.Out
