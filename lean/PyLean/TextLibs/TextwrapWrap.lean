import PyLean.TextLibs.TextwrapProps
import PyLean.TextLibs.TextwrapSplit
import PyLean.TextLibs.TextwrapMunge
import PyLean.TextLibs.TextwrapBind

/-!
`_split_chunks`, `TextWrapper.wrap`, `TextWrapper.fill` and the module's `wrap` and `fill`, for every input,
put together from the theorems on `_munge_whitespace` (`MungeExact`), `_split` (`SplitChunks`),
`_fix_sentence_endings` (`FixSentences`) and `_wrap_chunks` (`TextwrapProps.lean`).
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-! ## Characters that survive -/

/-- Every character of every string satisfies `g`. -/
def Good (g : Nat → Bool) (l : L) : Prop := ∀ x ∈ l, ∀ c ∈ x, g c = true

theorem good_append (g : Nat → Bool) (a b : L) : Good g (a ++ b) ↔ Good g a ∧ Good g b := by
  simp only [Good, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

theorem good_cons (g : Nat → Bool) (x : List Nat) (r : L) : Good g (x :: r) ↔ (∀ c ∈ x, g c = true) ∧ Good g r := by
  simp only [Good, List.mem_cons]
  constructor
  · intro h; exact ⟨h x (.inl rfl), fun y hy => h y (.inr hy)⟩
  · rintro ⟨h1, h2⟩ y (rfl | hy)
    · exact h1
    · exact h2 y hy

theorem mem_lstrip {c : Nat} {s : List Nat} (h : c ∈ lstrip s) : c ∈ s := (List.dropWhile_suffix _).subset h

theorem mem_rstrip {c : Nat} {s : List Nat} (h : c ∈ rstrip s) : c ∈ s := by
  unfold rstrip at h
  have := mem_lstrip (List.mem_reverse.mp h)
  exact List.mem_reverse.mp this

theorem lineOf_good (g : Nat → Bool) (t : TW) (lines chunks : L) (h : Good g chunks) :
    Good g (lineOf t lines chunks).1 ∧ Good g (lineOf t lines chunks).2.2 := by
  have hs : Good g (startChunks t lines chunks) := by
    cases chunks with
    | nil => exact h
    | cons c r =>
      simp only [startChunks]; split
      · exact ((good_cons g c r).mp h).2
      · exact h
  obtain ⟨tk, rs, hf, he, -⟩ := fill_spec (widthOf t lines) (startChunks t lines chunks) [] 0
  rw [he, good_append] at hs
  have hl : lineOf t lines chunks =
      ((dropTail t (longStep t (widthOf t lines) tk (0 + lenOf tk) rs).2.1
          (longStep t (widthOf t lines) tk (0 + lenOf tk) rs).2.2).1,
       (dropTail t (longStep t (widthOf t lines) tk (0 + lenOf tk) rs).2.1
          (longStep t (widthOf t lines) tk (0 + lenOf tk) rs).2.2).2,
       (longStep t (widthOf t lines) tk (0 + lenOf tk) rs).1) := by
    simp only [lineOf, hf, List.nil_append]
  rw [hl]
  have hlong : Good g (longStep t (widthOf t lines) tk (0 + lenOf tk) rs).1 ∧
      Good g (longStep t (widthOf t lines) tk (0 + lenOf tk) rs).2.1 := by
    cases rs with
    | nil => exact ⟨by simp [longStep, Good], by simpa [longStep] using hs.1⟩
    | cons c r =>
      have hc := ((good_cons g c r).mp hs.2)
      simp only [longStep]
      split
      · simp only [handleLong]
        split
        · refine ⟨(good_cons g _ _).mpr ⟨fun x hx => hc.1 x (List.mem_of_mem_drop hx), hc.2⟩, ?_⟩
          rw [good_append]; exact ⟨hs.1, (good_cons g _ _).mpr ⟨fun x hx => hc.1 x (List.mem_of_mem_take hx), by simp [Good]⟩⟩
        · split
          · exact ⟨hc.2, (good_cons g _ _).mpr ⟨hc.1, by simp [Good]⟩⟩
          · exact ⟨hs.2, hs.1⟩
      · exact ⟨hs.2, hs.1⟩
  refine ⟨?_, hlong.1⟩
  unfold dropTail
  split
  · intro x hx; exact hlong.2 x (List.dropLast_subset _ hx)
  · exact hlong.2

theorem placeLoop_good (g : Nat → Bool) (t : TW) (ind : List Nat) (lines : L) (w : Int)
    (hl : Good g lines) (hi : ∀ c ∈ ind, g c = true) (hp : ∀ c ∈ t.placeholder, g c = true) :
    ∀ rcur n, Good g rcur → Good g (placeLoop t ind lines w rcur n) := by
  intro rcur
  induction rcur with
  | nil =>
    intro n _
    simp only [placeLoop]
    split
    · rename_i last hlast
      have hmem : last ∈ lines := List.mem_of_getLast? hlast
      split
      · rw [good_append]
        refine ⟨fun x hx => hl x (List.dropLast_subset _ hx), ?_⟩
        rw [good_cons]
        refine ⟨?_, by simp [Good]⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hl last hmem c (mem_rstrip hc)
        · exact hp c hc
      · rw [good_append]
        refine ⟨hl, (good_cons g _ _).mpr ⟨?_, by simp [Good]⟩⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hi c hc
        · exact hp c (mem_lstrip hc)
    · rw [good_append]
      refine ⟨hl, (good_cons g _ _).mpr ⟨?_, by simp [Good]⟩⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hi c hc
      · exact hp c (mem_lstrip hc)
  | cons x rest ih =>
    intro n hg
    simp only [placeLoop]
    split
    · rw [good_append]
      refine ⟨hl, (good_cons g _ _).mpr ⟨?_, by simp [Good]⟩⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hi c hc
      · simp only [List.mem_flatten, List.mem_append, List.mem_reverse, List.mem_singleton] at hc
        obtain ⟨y, hy, hcy⟩ := hc
        rcases hy with hy | rfl
        · exact hg y hy c hcy
        · exact hp c hcy
    · exact ih _ ((good_cons g x rest).mp hg).2

/-- `_wrap_chunks` only uses characters of the chunks, the indents and the placeholder. -/
theorem wrapChunks_good (g : Nat → Bool) (t : TW) (chunks ls : L) (hc : Good g chunks)
    (hi : ∀ c ∈ t.initial, g c = true) (hs : ∀ c ∈ t.subsequent, g c = true) (hp : ∀ c ∈ t.placeholder, g c = true)
    (h : wrapChunks t chunks = .ok ls) : Good g ls := by
  unfold wrapChunks at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · have hind : ∀ lines, ∀ c ∈ indentOf t lines, g c = true := by
        intro lines; unfold indentOf; split
        · exact hi
        · exact hs
      refine loop_ind t (fun lines ch => Good g lines ∧ Good g ch) (Good g) (fun _ h => h.1) ?_ ?_ ?_ _ [] chunks ls
        ⟨by simp [Good], hc⟩ h
      · intro lines c r n ch hp1 hl
        have := (lineOf_good g t lines (c :: r) hp1.2).2
        rw [hl] at this; exact ⟨hp1.1, this⟩
      · intro lines c r cur n ch _ hp1 hl _
        have hlg := lineOf_good g t lines (c :: r) hp1.2
        rw [hl] at hlg
        refine ⟨?_, hlg.2⟩
        rw [good_append]
        refine ⟨hp1.1, (good_cons g _ _).mpr ⟨?_, by simp [Good]⟩⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hind lines x hx
        · obtain ⟨y, hy, hxy⟩ := List.mem_flatten.mp hx
          exact hlg.1 y hy x hxy
      · intro lines c r cur n ch _ hp1 hl _
        have hlg := lineOf_good g t lines (c :: r) hp1.2
        rw [hl] at hlg
        exact placeLoop_good g t _ lines _ hp1.1 (hind lines) hp _ _ (fun y hy => hlg.1 y (List.mem_reverse.mp hy))

/-! ## `_split_chunks` -/

theorem fixFrom_good (g : Nat → Bool) (h32 : g 32 = true) : ∀ (p : Option (List Nat)) (l : L), Good g l → Good g (fixFrom p l) := by
  intro p l
  induction l generalizing p with
  | nil => intro _; simp [fixFrom, Good]
  | cons x r ih =>
    intro h
    obtain ⟨h1, h2⟩ := (good_cons g x r).mp h
    simp only [fixFrom]
    rw [good_cons]
    refine ⟨?_, ih _ h2⟩
    split
    · intro c hc; simp at hc; rw [hc]; exact h32
    · exact h1

theorem fixFrom_filter (q : Nat → Bool) (h32 : q 32 = false) : ∀ (p : Option (List Nat)) (l : L),
    (fixFrom p l).flatten.filter q = l.flatten.filter q := by
  intro p l
  induction l generalizing p with
  | nil => rfl
  | cons x r ih =>
    simp only [fixFrom, List.flatten_cons, List.filter_append, ih]
    split
    · rename_i h; rw [h.1]; simp [h32]
    · rfl

/-- `_split_chunks`, `Lib/textwrap.py:341-343`: `_split` (`SplitChunks`) of the munged text
(`MungeExact`), so chunks that spell it, each non-empty and either all whitespace or without any; with
`replace_whitespace` the whitespace chunks are spaces. An error of `_munge_whitespace` propagates. -/
def SplitChunksWhole : Prop :=
  ∀ (c : Cfg) (text : List Nat),
    (∀ e, munge c text = .error e → splitChunks c text = .error e) ∧
    ∀ m, munge c text = .ok m → ∃ ch, splitChunks c text = .ok ch ∧ ch = split c m ∧ ch.flatten = m ∧
      (∀ x ∈ ch, x ≠ [] ∧ (allWs x = true ∨ noWs x = true)) ∧
      (c.replaceWs = true → ∀ x ∈ ch, allWs x = true → ∀ y ∈ x, y = 32)

theorem munge_replace (c : Cfg) (text m : List Nat) (hr : c.replaceWs = true) (h : munge c text = .ok m) :
    ∀ y ∈ m, isTwWs y = true → y = 32 := by
  rw [mungeExact_proven] at h
  have key : ∀ (s : List Nat), ∀ y ∈ s.map (fun x => if x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32 then 32 else x),
      isTwWs y = true → y = 32 := by
    intro s y hy hw
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    split
    · rfl
    · rename_i hx; exact absurd ((isTwWs_iff _).mp hw) (by simp_all)
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [hr, if_true, Except.ok.injEq] at h; subst h; exact key _
  · simp only [hr, if_true, Except.ok.injEq] at h; subst h; exact key _

theorem splitChunksWhole_proven : SplitChunksWhole := by
  intro c text
  refine ⟨fun e he => by simp [splitChunks, he]; rfl, ?_⟩
  intro m hm
  obtain ⟨s1, s2, -⟩ := splitChunks_proven c m
  refine ⟨split c m, by simp [splitChunks, hm]; rfl, rfl, s1, s2, ?_⟩
  intro hr x hx hw y hy
  apply munge_replace c text m hr hm y
  · rw [← s1]; exact List.mem_flatten.mpr ⟨x, hx, hy⟩
  · simp only [allWs, List.all_eq_true] at hw; exact hw y hy

/-! ## `TextWrapper.wrap` -/

theorem wrapM_eq (c : Cfg) (text m : List Nat) (hm : munge c text = .ok m) :
    wrapM c text = wrapChunks c.toTW (if c.fixSE then fixSentenceEndings (split c m) else split c m) := by
  simp only [wrapM, splitChunks, hm]; rfl

theorem wrapM_err (c : Cfg) (text : List Nat) (e : PyExc) (hm : munge c text = .error e) : wrapM c text = .error e := by
  simp only [wrapM, splitChunks, hm]; rfl

/-- `TextWrapper.wrap`, `Lib/textwrap.py:347-359`, for every text and every attribute. Errors of
`_munge_whitespace` come first; otherwise it is `_wrap_chunks` of the chunks of `_split_chunks`, put
through `_fix_sentence_endings` when `fix_sentence_endings` is set, so the two checks of `_wrap_chunks`
come next. With indents of at most
`width` (the narrowing of `textlibs-textwrap-terminates`) it returns; without `max_lines` the lines hold
the munged text (all of it, or all but whitespace under `drop_whitespace`, or all but spaces when the
sentence fix doubled some); with `max_lines` there are at most `max(max_lines, 1)` lines; with
`break_long_words` and indents shorter than `width` every line fits. -/
def WrapWhole : Prop :=
  ∀ (c : Cfg) (text : List Nat),
    (∀ e, munge c text = .error e → wrapM c text = .error e) ∧
    ∀ m, munge c text = .ok m →
      wrapM c text = wrapChunks c.toTW (if c.fixSE then fixSentenceEndings (split c m) else split c m) ∧
      (c.width ≤ 0 → wrapM c text = .error (.valueError s!"invalid width {c.width} (must be > 0)")) ∧
      (0 < c.width → tooBig c.toTW = true → wrapM c text = .error (.valueError "placeholder too large for max width")) ∧
      ((c.initial.length : Int) ≤ c.width → (c.subsequent.length : Int) ≤ c.width → 0 < c.width →
        tooBig c.toTW = false →
        ∃ ls, wrapM c text = .ok ls ∧
          (c.maxLines = none → c.dropWs = true →
            (bodies c.toTW ls).flatten.filter (fun x => !PyLean.UnicodeObj.isSpace x) =
              m.filter (fun x => !PyLean.UnicodeObj.isSpace x)) ∧
          (c.maxLines = none → c.dropWs = false → c.fixSE = false → (bodies c.toTW ls).flatten = m) ∧
          (c.maxLines = none → c.dropWs = false → c.fixSE = true →
            (bodies c.toTW ls).flatten.filter (· != 32) = m.filter (· != 32)) ∧
          (∀ k, c.maxLines = some k → (ls.length : Int) ≤ max k 1) ∧
          (c.breakLong = true → (c.initial.length : Int) < c.width → (c.subsequent.length : Int) < c.width →
            ∀ l ∈ ls, (l.length : Int) ≤ c.width))

theorem isSpace_32' : PyLean.UnicodeObj.isSpace 32 = true := by decide

theorem wrapWhole_proven : WrapWhole := by
  intro c text
  refine ⟨fun e he => wrapM_err c text e he, ?_⟩
  intro m hm
  refine ⟨wrapM_eq c text m hm, ?_⟩
  rw [wrapM_eq c text m hm]
  generalize hch : (if c.fixSE then fixSentenceEndings (split c m) else split c m) = ch
  have herr := wrapErrors_proven c.toTW ch
  refine ⟨herr.1, herr.2, ?_⟩
  intro h1 h2 h3 h4
  obtain ⟨ls, hls⟩ := (wrapSucceeds_proven c.toTW ch h1 h2).mpr ⟨h3, h4⟩
  have hsplit := (splitChunks_proven c m).1
  refine ⟨ls, hls, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmx hd
    have := wrapKeepsText_proven c.toTW ch ls hmx hls
    have hd' : c.toTW.dropWs = true := hd
    simp only [vw, hd', if_true] at this
    rw [this, ← hch]
    split
    · rw [fixSE_eq, fixFrom_filter _ (by simp [isSpace_32']), hsplit]
    · rw [hsplit]
  · intro hmx hd hf
    have := wrapKeepsText_proven c.toTW ch ls hmx hls
    have hd' : c.toTW.dropWs = false := hd
    simp only [vw, hd', Bool.false_eq_true, if_false] at this
    rw [this, ← hch, hf]; simpa using hsplit
  · intro hmx hd hf
    have := wrapKeepsText_proven c.toTW ch ls hmx hls
    have hd' : c.toTW.dropWs = false := hd
    simp only [vw, hd', Bool.false_eq_true, if_false] at this
    rw [this, ← hch, hf]
    simp only [if_true]
    rw [fixSE_eq, fixFrom_filter _ (by simp), hsplit]
  · intro k hk
    exact (wrapMaxLines_proven c.toTW k ch ls hk hls).1
  · intro hb hi hs
    exact wrapWidthNarrow_proven c.toTW ch ls hb hi hs hls

/-! ## `TextWrapper.fill` -/

/-- `TextWrapper.fill`, `Lib/textwrap.py:361-368`: the lines of `wrap` joined by `\n`, and its errors.
With `replace_whitespace`, and indents and placeholder without `\n`, no line holds a `\n`, so the
newlines of the result are exactly the line breaks. -/
def FillLines : Prop :=
  ∀ (c : Cfg) (text : List Nat),
    (∀ e, wrapM c text = .error e → fillM c text = .error e) ∧
    ∀ ls, wrapM c text = .ok ls → fillM c text = .ok ([10].intercalate ls) ∧
      (c.replaceWs = true → 10 ∉ c.initial → 10 ∉ c.subsequent → 10 ∉ c.placeholder → ∀ l ∈ ls, 10 ∉ l)

theorem fillLines_proven : FillLines := by
  intro c text
  refine ⟨fun e he => by simp only [fillM, he]; rfl, ?_⟩
  intro ls hls
  refine ⟨by simp only [fillM, hls]; rfl, ?_⟩
  intro hr hi hs hp
  cases hm : munge c text with
  | error e => rw [wrapM_err c text e hm] at hls; simp at hls
  | ok m =>
    rw [wrapM_eq c text m hm] at hls
    have hm10 : ∀ y ∈ m, y ≠ 10 := by
      intro y hy he
      have := munge_replace c text m hr hm y hy (by rw [he]; decide)
      omega
    have hsplit := (splitChunks_proven c m).1
    have hgs : Good (· != 10) (split c m) := by
      intro x hx y hy
      have : y ∈ m := by rw [← hsplit]; exact List.mem_flatten.mpr ⟨x, hx, hy⟩
      simpa using hm10 y this
    have hg : Good (· != 10) (if c.fixSE then fixSentenceEndings (split c m) else split c m) := by
      split
      · rw [fixSE_eq]; exact fixFrom_good _ (by decide) _ _ hgs
      · exact hgs
    have := wrapChunks_good (· != 10) c.toTW _ ls hg
      (fun y hy => by simp; intro e; subst e; exact hi hy)
      (fun y hy => by simp; intro e; subst e; exact hs hy)
      (fun y hy => by simp; intro e; subst e; exact hp hy) hls
    intro l hl h10
    have := this l hl 10 h10
    simp at this

/-! ## The module's `wrap` and `fill` -/

theorem lastOr_width_cons {α : Type} (sel : Kw → Option α) (hs : ∀ v, sel (.width v) = none) (w : Int)
    (kws : List Kw) (d : α) : lastOr sel (.width w :: kws) d = lastOr sel kws d := by
  simp [lastOr, List.filterMap_cons, hs]

theorem lastOr_width (w : Int) (kws : List Kw) (h : ∀ k ∈ kws, k.name ≠ "width") :
    lastOr selWidth (.width w :: kws) 70 = w := by
  have : kws.filterMap selWidth = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro k hk
    cases k with
    | width v => exact absurd rfl (h _ hk)
    | _ => rfl
  simp [lastOr, List.filterMap_cons, selWidth, this]

/-- Keywords that pass the binding of `wrap`/`fill` itself: no `text`, and no `width` when `width` was
given positionally (`hasPos`), else at most one. -/
def ModPreOk (hasPos : Bool) (pre : List Kw) : Prop :=
  (∀ x ∈ pre, x ≠ .other "text") ∧ (pre.filter isWkw).length ≤ (if hasPos = true then 0 else 1)

/-- `textwrap.wrap(text, width=70, **kwargs)` and `textwrap.fill`, `Lib/textwrap.py:373-396`, called as
`f(text, *wpos, **kws)`, for every text, positional arguments and keywords, with CPython's binding
(Python/ceval.c:1738-1984): the first keyword (in order) that is `text`, or a second `width`, gives
"got multiple values"; then more than two positional arguments is the "takes from 1 to 2" error; then
the result is exactly `TextWrapper(width=W, **rest).wrap(text)` (`.fill`), with `W` the positional
`width`, else the keyword, else 70, and `rest` the other keywords in their order (bound as `InitBinds`
states). With no arguments at all the wrapper is the default one with width 70. With only a positive
`width`, every line fits in it and all non-whitespace text is kept, in order (or the text is over
`PY_SSIZE_T_MAX` characters once tabs are expanded). -/
def ModWrapFill : Prop :=
  ∀ (text : List Nat) (wpos : List PArg) (kws : List Kw),
    (∀ pre k post, kws = pre ++ k :: post → ModPreOk (!wpos.isEmpty) pre →
      (k = .other "text" →
        modWrap text wpos kws = .error (.typeError "wrap() got multiple values for argument 'text'") ∧
        modFill text wpos kws = .error (.typeError "fill() got multiple values for argument 'text'")) ∧
      (∀ v, k = .width v → (wpos ≠ [] ∨ ∃ v', Kw.width v' ∈ pre) →
        modWrap text wpos kws = .error (.typeError "wrap() got multiple values for argument 'width'") ∧
        modFill text wpos kws = .error (.typeError "fill() got multiple values for argument 'width'"))) ∧
    (ModPreOk (!wpos.isEmpty) kws → 1 < wpos.length →
      modWrap text wpos kws =
        .error (.typeError s!"wrap() takes from 1 to 2 positional arguments but {wpos.length + 1} were given") ∧
      modFill text wpos kws =
        .error (.typeError s!"fill() takes from 1 to 2 positional arguments but {wpos.length + 1} were given")) ∧
    (ModPreOk (!wpos.isEmpty) kws → wpos.length ≤ 1 → (∀ a, wpos[0]? = some a → ∃ v, a = .int v) →
      let W : Int := match wpos[0]? with | some (PArg.int v) => v | _ => lastOr selWidth kws 70
      let rest := kws.filter (fun k => !isWkw k)
      modWrap text wpos kws = (bindInit [] (.width W :: rest) >>= fun c => wrapM c text) ∧
      modFill text wpos kws = (bindInit [] (.width W :: rest) >>= fun c => fillM c text)) ∧
    (wpos = [] → kws = [] →
      modWrap text [] [] = wrapM (twInit 70 [] [] true true false true true ⟨true, true⟩ 8 none [32, 91, 46, 46, 46, 93]) text ∧
      modFill text [] [] = fillM (twInit 70 [] [] true true false true true ⟨true, true⟩ 8 none [32, 91, 46, 46, 46, 93]) text) ∧
    (∀ w, wpos = [.int w] → kws = [] → 0 < w →
      (∃ ls, modWrap text [.int w] [] = .ok ls ∧ modFill text [.int w] [] = .ok ([10].intercalate ls) ∧
        (∀ l ∈ ls, (l.length : Int) ≤ w) ∧ (∀ l ∈ ls, 10 ∉ l) ∧
        ls.flatten.filter (fun x => !PyLean.UnicodeObj.isSpace x) = text.filter (fun x => !PyLean.UnicodeObj.isSpace x)) ∨
      (modWrap text [.int w] [] = .error (.overflowError "new string is too long") ∧
        modFill text [.int w] [] = .error (.overflowError "new string is too long")))

theorem modKwCheck_pre (fname : String) (hasPos : Bool) : ∀ (pre rest : List Kw) (seenW : Bool),
    (∀ x ∈ pre, x ≠ .other "text") → (pre.filter isWkw).length ≤ (if (hasPos || seenW) = true then 0 else 1) →
    modKwCheck fname hasPos seenW (pre ++ rest) = modKwCheck fname hasPos (seenW || pre.any isWkw) rest := by
  intro pre
  induction pre with
  | nil => intro rest seenW _ _; simp
  | cons x pre ih =>
    intro rest seenW h1 h2
    have h1' : ∀ y ∈ pre, y ≠ .other "text" := fun y hy => h1 y (by simp [hy])
    cases x with
    | width v =>
      have hf : (hasPos || seenW) = false := by
        cases h : (hasPos || seenW) with
        | false => rfl
        | true => simp [h, isWkw] at h2
      have hl : (List.filter isWkw (Kw.width v :: pre)).length = (pre.filter isWkw).length + 1 := by
        simp [List.filter_cons, isWkw]
      rw [hf, hl] at h2
      simp only [Bool.false_eq_true, if_false] at h2
      simp only [List.cons_append, modKwCheck, hf, Bool.false_eq_true, if_false]
      rw [ih rest true h1' (by simp only [Bool.or_true, if_true]; omega)]
      have : seenW = false := by cases seenW <;> simp_all
      simp [this, isWkw]
    | other n hm =>
      have hn : n ≠ "text" := fun h => h1 (.other n hm) (by simp) (by subst h; rfl)
      simp only [List.cons_append, modKwCheck, hn, if_false]
      rw [ih rest seenW h1' (by simpa [isWkw] using h2)]
      simp [isWkw]
    | _ =>
      simp only [List.cons_append, modKwCheck]
      rw [ih rest seenW h1' (by simpa [isWkw] using h2)]
      simp [isWkw]

theorem modArgs_err (fname : String) (wpos : List PArg) (kws : List Kw) (e : PyExc)
    (h : modKwCheck fname (!wpos.isEmpty) false kws = .error e) : modArgs fname wpos kws = .error e := by
  unfold modArgs; rw [h]; rfl

theorem modArgs_eq (fname : String) (wpos : List PArg) (kws : List Kw) (h : ModPreOk (!wpos.isEmpty) kws) :
    modKwCheck fname (!wpos.isEmpty) false kws = .ok () := by
  have := modKwCheck_pre fname (!wpos.isEmpty) kws [] false h.1 (by simpa using h.2)
  rw [List.append_nil] at this; rw [this]; rfl

theorem kwWidth_eq (kws : List Kw) : kwWidth kws = lastOr selWidth kws 70 :=
  foldl_sel _ _ (by intro a k; cases k <;> rfl) _ _

theorem expSpec_filter (ts : Int) : ∀ (s out : List Nat),
    (expSpec ts out s).filter (fun x => !PyLean.UnicodeObj.isSpace x) =
      out.filter (fun x => !PyLean.UnicodeObj.isSpace x) ++ s.filter (fun x => !PyLean.UnicodeObj.isSpace x) := by
  intro s
  induction s with
  | nil => intro out; simp [expSpec]
  | cons c r ih =>
    intro out
    simp only [expSpec]
    rw [ih]
    by_cases hc : c = 9
    · subst hc
      have h9 : PyLean.UnicodeObj.isSpace 9 = true := by decide
      split <;> simp [List.filter_append, h9] <;> intro a _ _ h <;> subst h <;> exact isSpace_32'
    · simp only [hc, if_false, List.filter_append, List.filter_cons, List.filter_nil]
      cases h : PyLean.UnicodeObj.isSpace c <;> simp

theorem map_ws_filter (s : List Nat) :
    (s.map (fun x => if x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32 then 32 else x)).filter
      (fun x => !PyLean.UnicodeObj.isSpace x) = s.filter (fun x => !PyLean.UnicodeObj.isSpace x) := by
  induction s with
  | nil => rfl
  | cons x r ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    by_cases h : x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32
    · have hs : PyLean.UnicodeObj.isSpace x = true := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [h, hs, isSpace_32']
    · simp [h]

theorem modWrapFill_proven : ModWrapFill := by
  intro text wpos kws
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pre k post hk hp
    have hpre := modKwCheck_pre "wrap" (!wpos.isEmpty) pre (k :: post) false hp.1 (by simpa using hp.2)
    have hpre' := modKwCheck_pre "fill" (!wpos.isEmpty) pre (k :: post) false hp.1 (by simpa using hp.2)
    subst hk
    refine ⟨?_, ?_⟩
    · intro hk; subst hk
      exact ⟨by unfold modWrap; rw [modArgs_err _ _ _ (.typeError "wrap() got multiple values for argument 'text'")
          (by rw [hpre]; simp [modKwCheck] <;> rfl)]; rfl,
        by unfold modFill; rw [modArgs_err _ _ _ (.typeError "fill() got multiple values for argument 'text'")
          (by rw [hpre']; simp [modKwCheck] <;> rfl)]; rfl⟩
    · intro v hk hc; subst hk
      have hb : ((!wpos.isEmpty) || (false || pre.any isWkw)) = true := by
        rcases hc with hc | ⟨v', hv'⟩
        · cases wpos with
          | nil => exact absurd rfl hc
          | cons _ _ => rfl
        · have : pre.any isWkw = true := List.any_eq_true.mpr ⟨_, hv', rfl⟩
          simp [this]
      exact ⟨by unfold modWrap; rw [modArgs_err _ _ _ (.typeError "wrap() got multiple values for argument 'width'")
          (by rw [hpre]; simp only [modKwCheck, hb, if_true]; rfl)]; rfl,
        by unfold modFill; rw [modArgs_err _ _ _ (.typeError "fill() got multiple values for argument 'width'")
          (by rw [hpre']; simp only [modKwCheck, hb, if_true]; rfl)]; rfl⟩
  · intro hp hl
    have hl' : wpos.length > 1 := hl
    refine ⟨?_, ?_⟩
    · unfold modWrap modArgs; rw [modArgs_eq _ _ _ hp]; simp only [hl', if_true]; rfl
    · unfold modFill modArgs; rw [modArgs_eq _ _ _ hp]; simp only [hl', if_true]; rfl
  · intro hp hl t0
    have hl' : ¬ wpos.length > 1 := by omega
    have a0 := asInt_ok wpos[0]? (kwWidth kws) t0
    refine ⟨?_, ?_⟩
    · unfold modWrap modArgs; rw [modArgs_eq _ _ _ hp]; simp only [hl', if_false]
      rw [a0, kwWidth_eq]; rfl
    · unfold modFill modArgs; rw [modArgs_eq _ _ _ hp]; simp only [hl', if_false]
      rw [a0, kwWidth_eq]; rfl
  · intro _ _; exact ⟨rfl, rfl⟩
  · intro w hwpos hk hwp
    subst hwpos; subst hk
    let c : Cfg := twInit w [] [] true true false true true ⟨true, true⟩ 8 none [32, 91, 46, 46, 46, 93]
    have hW : modWrap text [.int w] [] = wrapM c text := rfl
    have hF : modFill text [.int w] [] = fillM c text := rfl
    cases hm : munge c text with
    | error e =>
      right
      have hm' := hm
      rw [mungeExact_proven] at hm'
      have he : e = .overflowError "new string is too long" := by
        simp only [c, twInit] at hm'
        split at hm'
        · split at hm'
          · rename_i h; simp at h
          · split at hm'
            · simp at hm'; exact hm'.symm
            · simp at hm'
        · simp at hm'
      subst he
      have hwe := wrapM_err c text _ hm
      exact ⟨by rw [hW, hwe], by rw [hF, (fillLines_proven c text).1 _ hwe]⟩
    | ok m =>
      left
      obtain ⟨-, -, -, hsucc⟩ := (wrapWhole_proven c text).2 m hm
      obtain ⟨ls, hls, k1, -, -, -, k5⟩ := hsucc (by simp [c, twInit]; omega) (by simp [c, twInit]; omega) hwp
        (by simp [c, twInit, tooBig])
      have hfl := (fillLines_proven c text).2 ls hls
      refine ⟨ls, by rw [hW, hls], by rw [hF, hfl.1], ?_, ?_, ?_⟩
      · exact k5 rfl (by simp [c, twInit]; omega) (by simp [c, twInit]; omega)
      · exact hfl.2 rfl (by simp [c, twInit]) (by simp [c, twInit]) (by simp [c, twInit])
      · have h1 := k1 rfl rfl
        have hb : bodies c.toTW ls = ls := by
          cases ls with
          | nil => rfl
          | cons a r => simp [bodies, c, twInit]
        rw [hb] at h1
        rw [h1]
        have hm' := hm
        rw [mungeExact_proven] at hm'
        simp only [c, twInit] at hm'
        split at hm'
        · split at hm'
          · simp at hm'
          · split at hm'
            · simp at hm'
            · simp only [if_true, Except.ok.injEq] at hm'
              rw [← hm', map_ws_filter, expSpec_filter]; simp
        · rename_i h; exact absurd trivial h

end PyLean.TextLibs.Textwrap
