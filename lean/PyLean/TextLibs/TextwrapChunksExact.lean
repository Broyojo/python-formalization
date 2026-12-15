import PyLean.TextLibs.TextwrapProps

/-!
`_handle_long_word` and `_wrap_chunks` (`Lib/textwrap.py:197-339`) stated exactly, for every input, in
terms of lists, lengths and indices:

* `HandleLongExact`: the three branches of `_handle_long_word` with the piece it cuts, including the
  hyphen-aware cut of :217-222 (the last hyphen before `space_left`, if it has a non-hyphen before it);
* `WrapChunksExact`: the two checks of :252-260, what one pass of the outer loop does (:266-337), what a
  line is (:274-308: the indent, the whitespace dropped at the start of every line but the first, the
  longest run of chunks that fits, the long-word step, the whitespace dropped at the end), and where the
  placeholder goes when `max_lines` stops the text (:321-336).
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-! ### `str.rfind('-', 0, space_left)` -/

/-- Induction from the end of a list. -/
theorem snoc_ind {α : Type} {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ (l : List α) (x : α), motive l → motive (l ++ [x])) (l : List α) : motive l := by
  have : ∀ r : List α, motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons x r ih => rw [List.reverse_cons]; exact append_singleton _ x ih
  have := this l.reverse
  rwa [List.reverse_reverse] at this

theorem getElem?_snoc (l : List Nat) (x j : Nat) :
    (l ++ [x])[j]? = if j < l.length then l[j]? else if j = l.length then some x else none := by
  by_cases h : j < l.length
  · rw [if_pos h, List.getElem?_append_left h]
  · rw [if_neg h, List.getElem?_append_right (by omega)]
    by_cases h2 : j = l.length
    · subst h2; simp
    · rw [if_neg h2]
      have : j - l.length ≠ 0 := by omega
      obtain ⟨i, hi⟩ : ∃ i, j - l.length = i + 1 := ⟨j - l.length - 1, by omega⟩
      rw [hi]; simp

theorem rfindHyphen_snoc (pre : List Nat) (x : Nat) :
    rfindHyphen (pre ++ [x]) = if x = 45 then some pre.length else rfindHyphen pre := by
  unfold rfindHyphen
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.findIdx?_cons,
    List.length_append, List.length_singleton]
  by_cases hx : x = 45
  · simp [hx]
  · have hx' : (x == 45) = false := by simpa using hx
    simp only [hx', Bool.false_eq_true, if_false, hx, Option.map_map]
    congr 1
    funext i
    simp only [Function.comp]
    omega

/-- `rfind`: `none` when there is no hyphen, else the index of the last one. -/
theorem rfindHyphen_spec : ∀ (pre : List Nat),
    (rfindHyphen pre = none ↔ ∀ j : Nat, pre[j]? ≠ some 45) ∧
    (∀ h : Nat, rfindHyphen pre = some h ↔ (pre[h]? = some 45 ∧ ∀ j : Nat, h < j → pre[j]? ≠ some 45)) := by
  intro pre
  induction pre using snoc_ind with
  | nil => simp [rfindHyphen]
  | append_singleton l x ih =>
    rw [rfindHyphen_snoc]
    by_cases hx : x = 45
    · subst hx
      simp only [if_true]
      constructor
      · constructor
        · intro h; simp at h
        · intro h; exact absurd (by simp) (h l.length)
      · intro h
        constructor
        · intro e
          simp only [Option.some.injEq] at e
          subst e
          refine ⟨by simp, ?_⟩
          intro j hj
          rw [getElem?_snoc, if_neg (by omega), if_neg (by omega)]; simp
        · rintro ⟨h1, h2⟩
          simp only [Option.some.injEq]
          refine Classical.byContradiction fun hne => ?_
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · rw [getElem?_snoc, if_neg (by omega), if_neg (by omega)] at h1; simp at h1
          · exact h2 l.length hgt (by simp)
    · simp only [hx, if_false]
      constructor
      · rw [ih.1]
        constructor
        · intro h j
          rw [getElem?_snoc]
          split
          · exact h j
          · split
            · simpa using hx
            · simp
        · intro h j hj
          have := h j
          have hjl : j < l.length := by
            refine Classical.byContradiction fun hc => ?_
            rw [List.getElem?_eq_none (by omega)] at hj; simp at hj
          rw [getElem?_snoc, if_pos hjl] at this
          exact this hj
      · intro h
        rw [ih.2 h]
        constructor
        · rintro ⟨h1, h2⟩
          have hl : h < l.length := by
            refine Classical.byContradiction fun hc => ?_
            rw [List.getElem?_eq_none (by omega)] at h1; simp at h1
          refine ⟨by rw [getElem?_snoc, if_pos hl]; exact h1, ?_⟩
          intro j hj
          rw [getElem?_snoc]
          split
          · exact h2 j hj
          · split
            · simpa using hx
            · simp
        · rintro ⟨h1, h2⟩
          have hl : h < l.length := by
            rw [getElem?_snoc] at h1
            split at h1
            · assumption
            · split at h1
              · simp at h1; exact absurd (by omega) hx
              · simp at h1
          refine ⟨by rw [getElem?_snoc, if_pos hl] at h1; exact h1, ?_⟩
          intro j hj
          have := h2 j hj
          by_cases hjl : j < l.length
          · rw [getElem?_snoc, if_pos hjl] at this; exact this
          · rw [List.getElem?_eq_none (by omega)]; simp

theorem any_take_ne (l : List Nat) (h : Nat) (hl : h ≤ l.length) :
    (l.take h).any (· != 45) = true ↔ ∃ j, j < h ∧ l[j]? ≠ some 45 := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hne⟩
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    simp only [List.length_take] at hj
    refine ⟨j, by omega, ?_⟩
    rw [List.getElem_take] at hjy
    rw [List.getElem?_eq_getElem (by omega), hjy]
    simpa using hne
  · rintro ⟨j, hj, hne⟩
    have hjl : j < l.length := by omega
    refine ⟨l[j], List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩, ?_⟩
    rw [List.getElem?_eq_getElem hjl] at hne
    simpa using hne

/-! ### `_handle_long_word` -/

/-- `_handle_long_word`, `Lib/textwrap.py:197-236`, for every argument. `s` is `space_left` (:207-210);
`rc` is `reversed_chunks` in reading order (its head is `reversed_chunks[-1]`). With
`break_long_words` and room left, the head chunk is cut at `space_left`, or, with `break_on_hyphens`
and a chunk longer than that, just after the last hyphen before `space_left` when one is there and has
a non-hyphen before it (:217-222); the piece goes on the line and the rest stays (:223-224). Otherwise an
empty line takes the whole chunk (:229-230) and a non-empty one is left alone. An empty `rc` raises
where the source indexes it. -/
def HandleLongExact : Prop :=
  ∀ (t : TW) (rc cur : L) (n : Nat) (w : Int),
    let s : Int := if w < 1 then 1 else w - n
    (t.breakLong = true → 0 < s →
      handleLongPy t [] cur n w = .error (.indexError "list index out of range") ∧
      ∀ chunk rest,
        ((t.breakHyph = false ∨ chunk.length ≤ s.toNat ∨ ∀ j, j < s.toNat → chunk[j]? ≠ some 45) →
          handleLongPy t (chunk :: rest) cur n w =
            .ok (chunk.drop s.toNat :: rest, cur ++ [chunk.take s.toNat])) ∧
        (t.breakHyph = true → s.toNat < chunk.length → ∀ h, h < s.toNat → chunk[h]? = some 45 →
          (∀ j, h < j → j < s.toNat → chunk[j]? ≠ some 45) →
          ((0 < h ∧ ∃ j, j < h ∧ chunk[j]? ≠ some 45) →
            handleLongPy t (chunk :: rest) cur n w = .ok (chunk.drop (h + 1) :: rest, cur ++ [chunk.take (h + 1)])) ∧
          (¬ (0 < h ∧ ∃ j, j < h ∧ chunk[j]? ≠ some 45) →
            handleLongPy t (chunk :: rest) cur n w =
              .ok (chunk.drop s.toNat :: rest, cur ++ [chunk.take s.toNat])))) ∧
    ((t.breakLong = false ∨ s ≤ 0) → cur = [] →
      handleLongPy t [] cur n w = .error (.indexError "pop from empty list") ∧
      ∀ chunk rest, handleLongPy t (chunk :: rest) cur n w = .ok (rest, [chunk])) ∧
    ((t.breakLong = false ∨ s ≤ 0) → cur ≠ [] → handleLongPy t rc cur n w = .ok (rc, cur))

theorem handleLongExact_proven : HandleLongExact := by
  intro t rc cur n w
  have hsl : spaceLeft n w = if w < 1 then 1 else w - n := rfl
  simp only
  refine ⟨?_, ?_, ?_⟩
  · intro hb hs
    have hs' : spaceLeft n w > 0 := by rw [hsl]; exact hs
    have hcond : (t.breakLong && decide (spaceLeft n w > 0)) = true := by simp [hb, hs']
    refine ⟨by simp [handleLongPy, hcond], ?_⟩
    intro chunk rest
    have hstep : ∀ e, cutEnd t chunk (spaceLeft n w).toNat = e →
        handleLongPy t (chunk :: rest) cur n w = .ok (chunk.drop e :: rest, cur ++ [chunk.take e]) := by
      intro e he
      simp [handleLongPy, handleLong, hb, hs', he]
    rw [← hsl]
    constructor
    · intro hc
      apply hstep
      unfold cutEnd
      by_cases hh : (t.breakHyph && decide (chunk.length > (spaceLeft n w).toNat)) = true
      · rw [if_pos hh]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        rcases hc with hc | hc | hc
        · rw [hh.1] at hc; simp at hc
        · omega
        · have : rfindHyphen (chunk.take (spaceLeft n w).toNat) = none := by
            rw [(rfindHyphen_spec _).1]
            intro j
            by_cases hj : j < (spaceLeft n w).toNat
            · rw [List.getElem?_take, if_pos hj]; exact hc j hj
            · rw [List.getElem?_take, if_neg hj]; simp
          rw [this]
      · rw [if_neg hh]
    · intro hbh hlt h hh h45 hafter
      have hr : rfindHyphen (chunk.take (spaceLeft n w).toNat) = some h := by
        rw [(rfindHyphen_spec _).2]
        refine ⟨by rw [List.getElem?_take, if_pos hh]; exact h45, ?_⟩
        intro j hj
        by_cases hjs : j < (spaceLeft n w).toNat
        · rw [List.getElem?_take, if_pos hjs]; exact hafter j hj hjs
        · rw [List.getElem?_take, if_neg hjs]; simp
      have hcut : cutEnd t chunk (spaceLeft n w).toNat =
          if h > 0 && (chunk.take h).any (· != 45) then h + 1 else (spaceLeft n w).toNat := by
        unfold cutEnd
        rw [if_pos (by simp [hbh, hlt])]
        rw [hr]
      have hany := any_take_ne chunk h (by omega)
      constructor
      · intro hc
        apply hstep
        rw [hcut, if_pos]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hc.1, hany.mpr hc.2⟩
      · intro hc
        apply hstep
        rw [hcut, if_neg]
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h0 hA
        exact hc ⟨h0, hany.mp hA⟩
  · intro hb hc
    subst hc
    have hcond : (t.breakLong && decide (spaceLeft n w > 0)) = false := by
      rcases hb with hb | hb
      · simp [hb]
      · rw [hsl]; simp; omega
    exact ⟨by simp [handleLongPy, hcond], fun chunk rest => by simp [handleLongPy, handleLong, hcond]⟩
  · intro hb hc
    have hcond : (t.breakLong && decide (spaceLeft n w > 0)) = false := by
      rcases hb with hb | hb
      · simp [hb]
      · rw [hsl]; simp; omega
    have hce : cur.isEmpty = false := by cases cur <;> simp_all
    cases rc with
    | nil => simp [handleLongPy, hcond, hce]
    | cons chunk rest => simp [handleLongPy, handleLong, hcond, hce]

/-- The hyphen cut, run on 3.15.2: `_handle_long_word(['goof-ball-xy'], [], 0, 8)` puts `goof-` on the
line (the last hyphen before index 8 is at 4); with `['--abc']` and width 3 the last hyphen is at 1 but
has only hyphens before it, so the cut is at 3. -/
example : handleLongPy {width := 8} [("goof-ball-xy".toList.map Char.toNat)] [] 0 8 =
    .ok ([("ball-xy".toList.map Char.toNat)], [("goof-".toList.map Char.toNat)]) := by decide +kernel
example : handleLongPy {width := 3} [("--abc".toList.map Char.toNat)] [] 0 3 =
    .ok ([("bc".toList.map Char.toNat)], [("--a".toList.map Char.toNat)]) := by decide +kernel

/-! ### `_wrap_chunks` -/

/-- The inner loop of :287-297 takes the longest run of chunks that fits. -/
theorem fill_exact (w : Int) : ∀ (tk rs cur : L) (n : Nat),
    (((n + lenOf tk : Nat) : Int) ≤ w ∨ tk = []) →
    (∀ c r, rs = c :: r → w < ((n + lenOf tk + c.length : Nat) : Int)) →
    fill w (tk ++ rs) cur n = (cur ++ tk, n + lenOf tk, rs) := by
  intro tk
  induction tk with
  | nil =>
    intro rs cur n _ hstop
    cases rs with
    | nil => simp [fill, lenOf]
    | cons c r =>
      have := hstop c r rfl
      simp only [List.nil_append, fill, lenOf, Nat.add_zero, List.append_nil]
      rw [if_neg (by simp [lenOf] at this; omega)]
  | cons x tk ih =>
    intro rs cur n hfit hstop
    have hfit' : ((n + lenOf (x :: tk) : Nat) : Int) ≤ w := by
      rcases hfit with h | h
      · exact h
      · simp at h
    simp only [lenOf] at hfit' hstop
    simp only [List.cons_append, fill]
    rw [if_pos (by omega)]
    rw [ih rs (cur ++ [x]) (n + x.length) (.inl (by omega)) (fun c r h => by have := hstop c r h; omega)]
    simp [lenOf, Nat.add_assoc]

/-- One line, `Lib/textwrap.py:274-308`, for every state: `ind` and `w` (:274-280); `s`, the chunks after
the whitespace drop of :284-285, which skips the first line; `tk`, the longest run of `s` that fits in
`w` (:287-297, any run with these three properties is that one); then the long-word step (:301-303,
`_handle_long_word` is `HandleLongExact`) and the drop of a whitespace chunk at the end (:306-308). The
pass gives the line, its length and the chunks left. -/
def LineExact : Prop :=
  ∀ (t : TW) (lines chunks tk rs : L),
    let ind := if lines = [] then t.initial else t.subsequent
    let w : Int := t.width - ind.length
    let s : L := match chunks with
      | c :: r => if t.dropWs = true ∧ c.all PyLean.UnicodeObj.isSpace = true ∧ lines ≠ [] then r else c :: r
      | [] => []
    s = tk ++ rs → (0 ≤ w → (lenOf tk : Int) ≤ w) → (w < 0 → tk = []) →
    (∀ c r, rs = c :: r → w < ((lenOf tk + c.length : Nat) : Int)) →
    let hl : L × L := match rs with
      | c :: r => if w < c.length then handleLong t c r tk (lenOf tk) w else (rs, tk)
      | [] => ([], tk)
    let cur := if t.dropWs = true ∧ hl.2 ≠ [] ∧ (hl.2.getLastD []).all PyLean.UnicodeObj.isSpace = true
      then hl.2.dropLast else hl.2
    lineOf t lines chunks = (cur, lenOf cur, hl.1)

theorem lineExact_proven : LineExact := by
  intro t lines chunks tk rs
  simp only
  intro hs hw hneg hstop
  have hind : indentOf t lines = if lines = [] then t.initial else t.subsequent := by
    unfold indentOf; cases lines <;> simp
  have hwid : widthOf t lines = t.width - (if lines = [] then t.initial else t.subsequent).length := by
    unfold widthOf; rw [hind]
  have hstart : startChunks t lines chunks = tk ++ rs := by
    rw [← hs]
    cases chunks with
    | nil => rfl
    | cons c r =>
      show startChunks t lines (c :: r) =
        (if t.dropWs = true ∧ c.all PyLean.UnicodeObj.isSpace = true ∧ lines ≠ [] then r else c :: r)
      simp only [startChunks]
      by_cases h : t.dropWs = true ∧ c.all PyLean.UnicodeObj.isSpace = true ∧ lines ≠ []
      · rw [if_pos h]
        have hl : lines.isEmpty = false := by cases lines <;> simp_all
        have : (t.dropWs && blank c && !lines.isEmpty) = true := by simp [blank, h.1, h.2.1, hl]
        rw [if_pos this]
      · rw [if_neg h]
        have : (t.dropWs && blank c && !lines.isEmpty) = false := by
          cases hd : t.dropWs <;> cases hb : blank c <;> cases hl : lines.isEmpty <;> simp_all [blank]
        rw [if_neg (by simp [this])]
  have hfill : fill (widthOf t lines) (startChunks t lines chunks) [] 0 = (tk, lenOf tk, rs) := by
    rw [hstart, hwid]
    have := fill_exact (t.width - (if lines = [] then t.initial else t.subsequent).length) tk rs [] 0
      (by by_cases h0 : (0 : Int) ≤ t.width - (if lines = [] then t.initial else t.subsequent).length
          · left; have := hw h0; simpa using this
          · right; exact hneg (by omega))
      (by intro c r h; have := hstop c r h; simpa using this)
    simpa using this
  unfold lineOf
  simp only []
  rw [hfill]
  simp only
  rw [← hwid]
  -- the long-word step
  have hlong : longStep t (widthOf t lines) tk (lenOf tk) rs =
      ((match rs with
        | c :: r => if widthOf t lines < c.length then handleLong t c r tk (lenOf tk) (widthOf t lines) else (rs, tk)
        | [] => ([], tk)).1,
       (match rs with
        | c :: r => if widthOf t lines < c.length then handleLong t c r tk (lenOf tk) (widthOf t lines) else (rs, tk)
        | [] => ([], tk)).2,
       lenOf (match rs with
        | c :: r => if widthOf t lines < c.length then handleLong t c r tk (lenOf tk) (widthOf t lines) else (rs, tk)
        | [] => ([], tk)).2) := by
    cases rs with
    | nil => rfl
    | cons c r =>
      simp only [longStep]
      by_cases hc : (c.length : Int) > widthOf t lines
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
  rw [hlong]
  generalize (match rs with
        | c :: r => if widthOf t lines < c.length then handleLong t c r tk (lenOf tk) (widthOf t lines) else (rs, tk)
        | [] => ([], tk)) = hl
  have hd := (dropTail_spec t hl.2 (lenOf hl.2) rfl).1
  have hd1 : (dropTail t hl.2 (lenOf hl.2)).1 =
      if t.dropWs = true ∧ hl.2 ≠ [] ∧ (hl.2.getLastD []).all PyLean.UnicodeObj.isSpace = true
      then hl.2.dropLast else hl.2 := by
    unfold dropTail blank
    by_cases h : t.dropWs = true ∧ hl.2 ≠ [] ∧ (hl.2.getLastD []).all PyLean.UnicodeObj.isSpace = true
    · rw [if_pos h, if_pos (by simp [h.1, h.2.2]; cases hh : hl.2 <;> simp_all)]
    · rw [if_neg h, if_neg]
      intro h'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
      exact h ⟨h'.1.1, by cases hh : hl.2 <;> simp_all, h'.2⟩
  rw [hd, hd1]

/-- The `while cur_line` loop and its `else`, `Lib/textwrap.py:321-336`: `k` chunks of the line can
take the placeholder when the last of them is not whitespace and they fit with it in `width`. -/
def PlaceOk (t : TW) (w : Int) (cur : L) (k : Nat) : Prop :=
  0 < k ∧ k ≤ cur.length ∧ (cur.getD (k - 1) []).all PyLean.UnicodeObj.isSpace = false ∧
    ((lenOf (cur.take k) + t.placeholder.length : Nat) : Int) ≤ w

/-- Where the placeholder goes: after the most chunks of the line that can take it (:321-326); if none
can, at the end of the previous line, right-stripped, when that fits in `self.width` (:330-335);
otherwise on a line of its own, `indent + placeholder.lstrip()` (:336). -/
def PlaceExact : Prop :=
  ∀ (t : TW) (ind : List Nat) (lines cur : L) (w : Int),
    (∀ k, PlaceOk t w cur k → (∀ j, PlaceOk t w cur j → j ≤ k) →
      placeLoop t ind lines w cur.reverse (lenOf cur) = lines ++ [ind ++ (cur.take k).flatten ++ t.placeholder]) ∧
    ((∀ k, ¬ PlaceOk t w cur k) →
      placeLoop t ind lines w cur.reverse (lenOf cur) =
        match lines.getLast? with
        | some last =>
          if (((rstrip last).length + t.placeholder.length : Nat) : Int) ≤ t.width
          then lines.dropLast ++ [rstrip last ++ t.placeholder]
          else lines ++ [ind ++ lstrip t.placeholder]
        | none => lines ++ [ind ++ lstrip t.placeholder])

theorem placeOk_snoc (t : TW) (w : Int) (pre : L) (x : List Nat) (k : Nat) (hk : k ≤ pre.length) :
    PlaceOk t w (pre ++ [x]) k ↔ PlaceOk t w pre k := by
  unfold PlaceOk
  have h1 : (pre ++ [x]).take k = pre.take k := List.take_append_of_le_length hk
  have h2 : 0 < k → (pre ++ [x]).getD (k - 1) [] = pre.getD (k - 1) [] := by
    intro h0
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, hk, by rw [← h2 a]; exact c, by rw [← h1]; exact d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, by simp; omega, by rw [h2 a]; exact c, by rw [h1]; exact d⟩

theorem placeExact_proven : PlaceExact := by
  intro t ind lines cur w
  induction cur using snoc_ind with
  | nil =>
    refine ⟨fun k hk _ => absurd hk.2.1 (by have := hk.1; simp; omega), fun _ => ?_⟩
    simp only [List.reverse_nil, placeLoop]
    cases lines.getLast? <;> rfl
  | append_singleton pre x ih =>
    have hrev : (pre ++ [x]).reverse = x :: pre.reverse := by simp
    have hlen : ((lenOf (pre ++ [x]) : Nat) : Int) - x.length = ((lenOf pre : Nat) : Int) := by
      simp [lenOf_append, lenOf]
    have hfull : PlaceOk t w (pre ++ [x]) (pre.length + 1) ↔
        (blank x = false ∧ ((lenOf (pre ++ [x]) : Int) + t.placeholder.length ≤ w)) := by
      have h1 : (pre ++ [x]).take (pre.length + 1) = pre ++ [x] := List.take_of_length_le (by simp)
      have h2 : (pre ++ [x]).getD (pre.length + 1 - 1) [] = x := by simp
      unfold PlaceOk
      rw [h1, h2]
      simp only [blank]
      constructor
      · rintro ⟨_, _, a, b⟩; exact ⟨a, by omega⟩
      · rintro ⟨a, b⟩; exact ⟨by omega, by simp, a, by omega⟩
    have hstep : placeLoop t ind lines w (pre ++ [x]).reverse (lenOf (pre ++ [x])) =
        if !blank x && decide ((lenOf (pre ++ [x]) : Int) + t.placeholder.length ≤ w)
        then lines ++ [ind ++ (pre ++ [x]).flatten ++ t.placeholder]
        else placeLoop t ind lines w pre.reverse (lenOf pre) := by
      rw [hrev, placeLoop]
      split
      · simp
      · rw [hlen]
    constructor
    · intro k hk hmax
      by_cases hf : PlaceOk t w (pre ++ [x]) (pre.length + 1)
      · have hk' : k = pre.length + 1 := by
          have h1 := hmax _ hf; have h2 := hk.2.1
          simp only [List.length_append, List.length_singleton] at h2; omega
        subst hk'
        have hc : (!blank x && decide ((lenOf (pre ++ [x]) : Int) + t.placeholder.length ≤ w)) = true := by
          rw [hfull] at hf; simp [hf.1, hf.2]
        rw [hstep, if_pos hc]
        have : (pre ++ [x]).take (pre.length + 1) = pre ++ [x] := List.take_of_length_le (by simp)
        rw [this]
      · have hkl : k ≤ pre.length := by
          have := hk.2.1; simp at this
          refine Classical.byContradiction fun hc => ?_
          have : k = pre.length + 1 := by omega
          subst this; exact hf hk
        rw [hstep, if_neg (by
          rw [hfull] at hf
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          exact fun h => hf h)]
        rw [(ih.1 k ((placeOk_snoc t w pre x k hkl).mp hk) (fun j hj => by
          have hjl : j ≤ pre.length := by have := hj.2.1; omega
          exact hmax j ((placeOk_snoc t w pre x j hjl).mpr hj)))]
        rw [List.take_append_of_le_length hkl]
    · intro hno
      have hf := hno (pre.length + 1)
      rw [hstep, if_neg (by
        rw [hfull] at hf
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        exact fun h => hf h)]
      exact ih.2 (fun k hk => by
        have hkl : k ≤ pre.length := hk.2.1
        exact hno k ((placeOk_snoc t w pre x k hkl).mpr hk))

/-- The condition of `Lib/textwrap.py:311-316`: no `max_lines`, or this line is not the last allowed, or
nothing is left but (under `drop_whitespace`) one whitespace chunk, and the line fits. -/
def FitsP (t : TW) (lines ch : L) (n : Nat) (w : Int) : Prop :=
  t.maxLines = none ∨ ∃ m, t.maxLines = some m ∧ ((lines.length + 1 : Int) < m ∨
    ((ch = [] ∨ (t.dropWs = true ∧ ∃ b, ch = [b] ∧ b.all PyLean.UnicodeObj.isSpace = true)) ∧ (n : Int) ≤ w))

theorem fits_iff (t : TW) (lines ch : L) (n : Nat) :
    fits t lines ch n = true ↔ FitsP t lines ch n (widthOf t lines) := by
  unfold fits FitsP
  cases hm : t.maxLines with
  | none => simp
  | some m =>
    simp only [reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, List.isEmpty_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · refine .inr ⟨?_, h2⟩
        rcases h1 with h1 | h1
        · exact .inl h1
        · right
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨⟨hd, hl⟩, hb⟩ := h1
          refine ⟨hd, ch.headD [], ?_, hb⟩
          cases ch with
          | nil => simp at hl
          | cons a r => cases r with
            | nil => rfl
            | cons b r => simp at hl
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · refine .inr ⟨?_, h2⟩
        rcases h1 with h1 | ⟨hd, b, rfl, hb⟩
        · exact .inl h1
        · right; simp [hd, blank, hb]

/-- One pass of the outer loop, `Lib/textwrap.py:266-337`, for every state: no chunks left returns the
lines; an empty line starts a new pass; a line that `FitsP` is added with its indent (:319); otherwise
the placeholder is placed (`PlaceExact`) and the loop ends. -/
def LoopStep : Prop :=
  ∀ (t : TW) (fuel : Nat) (lines : L),
    loop t (fuel + 1) lines [] = .ok lines ∧
    ∀ (c : List Nat) (r cur ch : L) (n : Nat),
      let ind := if lines = [] then t.initial else t.subsequent
      let w : Int := t.width - ind.length
      lineOf t lines (c :: r) = (cur, n, ch) →
      (cur = [] → loop t (fuel + 1) lines (c :: r) = loop t fuel lines ch) ∧
      (cur ≠ [] → FitsP t lines ch n w →
        loop t (fuel + 1) lines (c :: r) = loop t fuel (lines ++ [ind ++ cur.flatten]) ch) ∧
      (cur ≠ [] → ¬ FitsP t lines ch n w →
        loop t (fuel + 1) lines (c :: r) = .ok (placeLoop t ind lines w cur.reverse n))

theorem loopStep_proven : LoopStep := by
  intro t fuel lines
  refine ⟨rfl, ?_⟩
  intro c r cur ch n
  have hind : indentOf t lines = if lines = [] then t.initial else t.subsequent := by
    unfold indentOf; cases lines <;> simp
  have hwid : widthOf t lines = t.width - (if lines = [] then t.initial else t.subsequent).length := by
    unfold widthOf; rw [hind]
  simp only
  intro hl
  refine ⟨?_, ?_, ?_⟩
  · intro hc; subst hc; simp [loop, hl]
  · intro hc hf
    have hce : cur.isEmpty = false := by cases cur <;> simp_all
    have hft : fits t lines ch n = true := by rw [fits_iff, hwid]; exact hf
    simp [loop, hl, hce, hft, hind]
  · intro hc hf
    have hce : cur.isEmpty = false := by cases cur <;> simp_all
    have hft : fits t lines ch n = false := by
      cases h : fits t lines ch n
      · rfl
      · rw [fits_iff, hwid] at h; exact absurd h hf
    simp [loop, hl, hce, hft, hind, hwid]

/-- The two checks of `Lib/textwrap.py:252-260`, in order, then the loop on all the chunks. -/
def WrapChecks : Prop :=
  ∀ (t : TW) (chunks : L),
    (t.width ≤ 0 → wrapChunks t chunks = .error (.valueError s!"invalid width {t.width} (must be > 0)")) ∧
    (0 < t.width → (∃ m, t.maxLines = some m ∧
        (((if m > 1 then t.subsequent else t.initial).length + (lstrip t.placeholder).length : Nat) : Int) > t.width) →
      wrapChunks t chunks = .error (.valueError "placeholder too large for max width")) ∧
    (0 < t.width → (∀ m, t.maxLines = some m →
        (((if m > 1 then t.subsequent else t.initial).length + (lstrip t.placeholder).length : Nat) : Int) ≤ t.width) →
      wrapChunks t chunks = loop t (size chunks + 2) [] chunks)

theorem wrapChecks_proven : WrapChecks := by
  intro t chunks
  refine ⟨fun h => by simp [wrapChunks, h], ?_, ?_⟩
  · rintro h ⟨m, hm, hb⟩
    have : ¬ t.width ≤ 0 := by omega
    have htb : tooBig t = true := by unfold tooBig; rw [hm]; exact decide_eq_true hb
    simp [wrapChunks, this, htb]
  · intro h hall
    have : ¬ t.width ≤ 0 := by omega
    have htb : tooBig t = false := by
      unfold tooBig
      cases hm : t.maxLines with
      | none => rfl
      | some m => have := hall m hm; exact decide_eq_false (Int.not_lt.mpr this)
    simp [wrapChunks, this, htb]

/-- `_wrap_chunks`, `Lib/textwrap.py:238-339`, and `_handle_long_word`, exactly: the checks, every pass
of the loop, every line, every long-word step and the placeholder. Together these fix the result for
every input (the fuel `size chunks + 2` outlasts every input on which CPython returns, `WrapSucceeds`;
on the others CPython never returns, `WrapTerminates`). -/
def WrapChunksExact : Prop := WrapChecks ∧ LoopStep ∧ LineExact ∧ HandleLongExact ∧ PlaceExact

theorem wrapChunksExact_proven : WrapChunksExact :=
  ⟨wrapChecks_proven, loopStep_proven, lineExact_proven, handleLongExact_proven, placeExact_proven⟩

/-- Run on 3.15.2: the first line keeps a leading space (:284 `and lines`) while later lines drop it,
and with `max_lines=2` the placeholder goes after the most chunks of the second line that fit with it. -/
example : wrapChunks { width := 6 } [[32], [97, 98], [32], [99, 100, 101], [32], [102]] =
    .ok [[32, 97, 98], [99, 100, 101, 32, 102]] := by decide +kernel
example : wrapChunks { width := 8, maxLines := some 2, placeholder := [32, 46, 46] }
    [[97, 97, 97], [32], [98, 98, 98, 98], [32], [99, 99, 99], [32], [100, 100, 100, 100], [32], [101]] =
    .ok [[97, 97, 97, 32, 98, 98, 98, 98], [99, 99, 99, 32, 46, 46]] := by decide +kernel

end PyLean.TextLibs.Textwrap
