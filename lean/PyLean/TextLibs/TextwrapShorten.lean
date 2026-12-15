import PyLean.TextLibs.TextwrapWrap
import PyLean.TextLibs.TextwrapBind

/-!
`textwrap.shorten` (`Lib/textwrap.py:398-411`) for every input: `' '.join(text.strip().split())` with
the `str` models of `StrSearch`, then `fill` with `max_lines=1`.
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

theorem isSpace_eq_uniSpace (c : Nat) : PyLean.UnicodeObj.isSpace c = StrSearch.uniSpace c := by
  simp only [PyLean.UnicodeObj.isSpace, PyLean.UnicodeObj.asciiWhitespace, PyLean.UnicodeObj.isWhitespaceDb,
    PyLean.UnicodeObj.Tables.whitespace, StrSearch.uniSpace]
  rw [Bool.eq_iff_iff]
  split <;> simp only [List.contains_cons, List.contains_nil, Bool.or_eq_true, beq_iff_eq, Bool.or_false,
    decide_eq_true_eq, Bool.and_eq_true] <;> omega

/-- `str.split()` pieces have no whitespace, given the `maxcount` of `str.split()` (enough for every
word: `2 * maxcount` is at least the length). -/
theorem splitWs_pieces (isSp : Nat → Bool) : ∀ n (mc : Int) (rest : List Nat), rest.length ≤ n →
    2 * mc ≥ ((rest.dropWhile isSp).length : Int) →
    ∀ p ∈ StrSearch.splitWs isSp mc rest, p ≠ [] ∧ ∀ x ∈ p, isSp x = false := by
  intro n
  induction n with
  | zero =>
    intro mc rest hl _
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    intro p hp
    rw [StrSearch.splitWs] at hp
    split at hp
    · split at hp
      · simp at hp
      · rename_i h; simp at h
    · dsimp only at hp; split at hp
      · simp at hp
      · rename_i h; simp at h
  | succ n ih =>
    intro mc rest hl hinv p hp
    rw [StrSearch.splitWs] at hp
    split at hp
    · rename_i hmc
      split at hp
      · simp at hp
      · rename_i c cs h
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · refine ⟨by simp, ?_⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Bool.eq_false_iff.mpr (by have := dropWhile_head_not h; simpa using this)
          · have := List.all_eq_true.mp (List.all_takeWhile (p := fun x => !isSp x) (l := cs)) x hx
            simpa using this
        · have hlen := congrArg List.length h
          have h1 := StrSearch.dropWhile_length_le isSp rest
          refine ih (mc - 1) (cs.dropWhile (fun x => !isSp x)) ?_ ?_ p hp
          · have := StrSearch.dropWhile_length_le (fun x => !isSp x) cs
            simp at hlen; omega
          · rw [h] at hinv
            simp only [List.length_cons] at hinv
            cases hd : cs.dropWhile (fun x => !isSp x) with
            | nil => simp; omega
            | cons d ds =>
              have hdsp : isSp d = true := by have := dropWhile_head_not hd; simpa using this
              have e1 : (d :: ds).dropWhile isSp = ds.dropWhile isSp := by simp [List.dropWhile_cons, hdsp]
              rw [e1]
              have e2 := StrSearch.dropWhile_length_le isSp ds
              have e3 := congrArg List.length hd
              have e4 := StrSearch.dropWhile_length_le (fun x => !isSp x) cs
              simp at e3
              omega
    · rename_i hmc
      dsimp only at hp
      split at hp
      · simp at hp
      · rename_i hne
        exfalso
        have : (rest.dropWhile isSp).length > 0 := List.length_pos_iff.mpr hne
        omega

theorem mem_icat {x : Nat} : ∀ {parts : List (List Nat)}, x ∈ [32].intercalate parts → x = 32 ∨ ∃ p ∈ parts, x ∈ p
  | [], h => by simp at h
  | [p], h => .inr ⟨p, by simp, by simpa using h⟩
  | p :: q :: rs, h => by
    simp only [List.intercalate_cons_cons, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact .inr ⟨p, by simp, h⟩
    · exact .inl h
    · rcases mem_icat h with h' | ⟨p', hp', hx⟩
      · exact .inl h'
      · exact .inr ⟨p', by simp [hp'], hx⟩

theorem last_icat : ∀ (parts : List (List Nat)), parts ≠ [] → (∀ p ∈ parts, p ≠ []) →
    ∃ x, ([32].intercalate parts).getLast? = some x ∧ ∃ p ∈ parts, x ∈ p
  | [], h, _ => absurd rfl h
  | [p], _, hp => by
    have hne := hp p (by simp)
    exact ⟨p.getLast hne, by simp [List.getLast?_eq_some_getLast hne], p, by simp, List.getLast_mem hne⟩
  | p :: q :: rs, _, hp => by
    obtain ⟨x, hx, p', hp', hxp⟩ := last_icat (q :: rs) (by simp) (fun p hm => hp p (by simp [hm]))
    refine ⟨x, ?_, p', by simp_all, hxp⟩
    simp only [List.intercalate_cons_cons]
    rw [List.getLast?_append]
    simp [hx]

/-- `lstrip` of the default placeholder. -/
theorem lstrip_ph : lstrip [32, 91, 46, 46, 46, 93] = [91, 46, 46, 46, 93] := by decide

/-- One pass that takes every chunk, when the text fits and does not end in whitespace. -/
theorem fit_loop (T : TW) (chunks : L) (h0 : T.initial = []) (hm : T.maxLines = some 1)
    (hne : chunks ≠ []) (hlen : (lenOf chunks : Int) ≤ T.width) (hlast : blank (chunks.getLastD []) = false)
    (fuel : Nat) (hf : 2 ≤ fuel) : loop T fuel [] chunks = .ok [chunks.flatten] := by
  have hw : widthOf T [] = T.width := by simp [widthOf, indentOf, h0]
  have hs : startChunks T [] chunks = chunks := by cases chunks <;> simp [startChunks]
  obtain ⟨tk, rs, hfl, he, -, hstop, -⟩ := fill_spec (widthOf T []) chunks [] 0
  have hrs : rs = [] := by
    cases rs with
    | nil => rfl
    | cons c r =>
      have := hstop c r rfl
      rw [he, lenOf_append] at hlen
      simp [lenOf] at hlen this
      rw [hw] at this; omega
  subst hrs
  simp only [List.append_nil] at he
  subst he
  have hfl' : fill (widthOf T []) (startChunks T [] chunks) [] 0 = (chunks, lenOf chunks, []) := by
    rw [hs, hfl]; simp
  have hd : dropTail T chunks (lenOf chunks) = (chunks, lenOf chunks) := by
    unfold dropTail
    rw [if_neg]
    intro h; rw [hlast] at h; simp at h
  have hline : lineOf T [] chunks = (chunks, lenOf chunks, []) := by
    simp only [lineOf, hfl', longStep, hd]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by omega⟩
  obtain ⟨c, r, rfl⟩ : ∃ c r, chunks = c :: r := by
    cases chunks with
    | nil => exact absurd rfl hne
    | cons c r => exact ⟨c, r, rfl⟩
  have hfits : fits T [] [] (lenOf (c :: r)) = true := by
    simp [fits, hm, hw]; omega
  simp [loop, hline, hfits, indentOf, h0]

/-- The body of `textwrap.shorten`, `Lib/textwrap.py:410-411`, for every text, `width` and `**kwargs`
(`kws` is a dict, so its names are distinct, and has no `width`, which binds to the parameter; the
binding of the call itself is `ShortenCall`). A `max_lines` key collides with the one `shorten` passes;
then `TextWrapper.__init__` binds the keys in order: a `self` key is "got multiple values", an unknown
one "unexpected keyword"; otherwise the result is `fill` with `max_lines=1` of `t`, the text
with its whitespace collapsed (`' '.join(text.strip().split())`: words of non-whitespace joined by
single spaces). With the default keywords: a `width` of at most 0, or below the 5 characters of
`[...]`, is a `ValueError`; otherwise the result fits in `width`, is `t` itself when `t` fits, and
otherwise keeps the words of `t` or ends with `[...]`. `t` has at most `PY_SSIZE_T_MAX` characters,
as every `str`. -/
def ShortenWhole : Prop :=
  ∀ (text : List Nat) (w : Int) (kws : List Kw), (∀ k ∈ kws, k.name ≠ "width") → (kws.map Kw.name).Nodup →
    let s := StrSearch.strStrip text none .both
    let parts := StrSearch.splitWs StrSearch.uniSpace (StrSearch.strWsMaxcount s.length (-1)) s
    let t := [32].intercalate parts
    ((∃ k ∈ kws, k.name = "max_lines") →
      shortenM text w kws = .error (.typeError "textwrap.TextWrapper() got multiple values for keyword argument 'max_lines'")) ∧
    ((∀ k ∈ kws, k.name ≠ "max_lines") → ∀ pre n hn post, kws = pre ++ .other n hn :: post → (∀ k ∈ pre, ∀ m hm, k ≠ .other m hm) →
      (n = "self" →
        shortenM text w kws = .error (.typeError "TextWrapper.__init__() got multiple values for argument 'self'")) ∧
      (n ≠ "self" →
        shortenM text w kws = .error (.typeError s!"~TextWrapper.__init__() got an unexpected keyword argument '{n}'"))) ∧
    ((∀ k ∈ kws, k.name ≠ "max_lines") → (∀ k ∈ kws, ∀ m hm, k ≠ .other m hm) → ∃ c : Cfg,
      c.width = w ∧ c.maxLines = some 1 ∧ c.initial = lastOr selInitial kws [] ∧
      c.subsequent = lastOr selSubsequent kws [] ∧ c.expandTabs = lastOr selExpand kws true ∧
      c.replaceWs = lastOr selReplace kws true ∧ c.fixSE = lastOr selFix kws false ∧
      c.breakLong = lastOr selBreakLong kws true ∧ c.dropWs = lastOr selDrop kws true ∧
      c.breakHyph = (lastOr selBoh kws ⟨true, true⟩).truthy ∧ c.bohIsTrue = (lastOr selBoh kws ⟨true, true⟩).isTrue ∧
      c.tabsize = lastOr selTabsize kws 8 ∧ c.placeholder = lastOr selPlaceholder kws [32, 91, 46, 46, 46, 93] ∧
      shortenM text w kws = fillM c t) ∧
    (∀ p ∈ parts, p ≠ [] ∧ ∀ x ∈ p, StrSearch.uniSpace x = false) ∧
    (kws = [] → (t.length : Int) ≤ ssizeMax →
      (w ≤ 0 → shortenM text w [] = .error (.valueError s!"invalid width {w} (must be > 0)")) ∧
      (0 < w → w < 5 → shortenM text w [] = .error (.valueError "placeholder too large for max width")) ∧
      (5 ≤ w → ∃ r, shortenM text w [] = .ok r ∧ (r.length : Int) ≤ w ∧ ((t.length : Int) ≤ w → r = t) ∧
        (r.filter (fun x => !PyLean.UnicodeObj.isSpace x) = t.filter (fun x => !PyLean.UnicodeObj.isSpace x) ∨
          ∃ p, r = p ++ [91, 46, 46, 46, 93])))

theorem collapse_eq (text : List Nat) : collapse text =
    .ok ([32].intercalate (StrSearch.splitWs StrSearch.uniSpace
      (StrSearch.strWsMaxcount (StrSearch.strStrip text none .both).length (-1)) (StrSearch.strStrip text none .both))) := by
  have : StrSearch.argSsize (-1) = .ok (-1) := by decide
  simp only [collapse, StrSearch.strSplit, this]
  rfl

theorem shortenWhole_proven : ShortenWhole := by
  intro text w kws hw hnd
  intro s parts t
  have hcol : collapse text = .ok t := collapse_eq text
  have hparts : ∀ p ∈ parts, p ≠ [] ∧ ∀ x ∈ p, StrSearch.uniSpace x = false := by
    apply splitWs_pieces StrSearch.uniSpace s.length _ s (Nat.le_refl _)
    have h1 := StrSearch.dropWhile_length_le StrSearch.uniSpace s
    simp only [StrSearch.strWsMaxcount, show (-1 : Int) < 0 by decide, if_true]
    by_cases hn : s.length = 0
    · rw [hn] at h1 ⊢; simp at h1 ⊢; rw [h1]; decide
    · have : Int.tdiv ((s.length : Int) - 1) 2 = ((s.length - 1) / 2 : Nat) := by
        rw [show ((s.length : Int) - 1) = ((s.length - 1 : Nat) : Int) by omega]; rfl
      rw [this]; omega
  -- the keywords `shorten` passes, then the dict, are a valid keyword list for `__init__` up to any
  -- prefix of the dict with no unknown name
  have hok : ∀ pre post, kws = pre ++ post → (∀ k ∈ pre, ∀ m hm, k ≠ .other m hm) → (∀ k ∈ kws, k.name ≠ "max_lines") →
      KwsOk 0 (.width w :: .maxLines (some 1) :: pre) := by
    intro pre post hk hp hno
    subst hk
    refine ⟨?_, by simp, ?_⟩
    · intro k hk m; simp only [List.mem_cons] at hk; rcases hk with rfl | rfl | hk
      · simp
      · simp
      · exact hp k hk m
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map]
      refine ⟨?_, ?_, (List.nodup_append.mp (by simpa using hnd)).1⟩
      · rintro (h | ⟨k, hk, h⟩)
        · simp [Kw.name] at h
        · exact hw k (by simp [hk]) h
      · rintro ⟨k, hk, h⟩; exact hno k (by simp [hk]) h
  refine ⟨?_, ?_, ?_, hparts, ?_⟩
  · rintro ⟨k, hk, hn⟩
    have : kws.any (fun k => k.name == "max_lines") = true := List.any_eq_true.mpr ⟨k, hk, by simp [hn]⟩
    simp only [shortenM, this, if_true]; rfl
  · intro hno pre n hn post hk hp
    have hany : kws.any (fun k => k.name == "max_lines") = false := by
      rw [List.any_eq_false]; intro k hk'; simpa using hno k hk'
    have hb := (initBinds_proven [] (.width w :: .maxLines (some 1) :: kws)).1
      (.width w :: .maxLines (some 1) :: pre) (.other n hn) post (by simp [hk]) (hok pre _ hk hp hno)
    refine ⟨?_, ?_⟩
    · intro hs
      simp only [shortenM, hany, Bool.false_eq_true, if_false, hb.1 (by subst hs; rfl)]; rfl
    · intro hs
      simp only [shortenM, hany, Bool.false_eq_true, if_false, hb.2.1 n hn hs rfl]; rfl
  · intro hno hno2
    have hany : kws.any (fun k => k.name == "max_lines") = false := by
      rw [List.any_eq_false]; intro k hk'; simpa using hno k hk'
    obtain ⟨c, hc, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ :=
      (initBinds_proven [] (.width w :: .maxLines (some 1) :: kws)).2.2
        (by simpa using hok kws [] (by simp) hno2 hno) (by simp)
        ⟨by simp, by simp, by simp, by simp⟩
    simp only [List.getElem?_nil] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
    refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f1]
      have : kws.filterMap selWidth = [] := by
        rw [List.filterMap_eq_nil_iff]; intro k hk
        cases k with
        | width v => exact absurd rfl (hw _ hk)
        | _ => rfl
      simp [lastOr, List.filterMap_cons, selWidth, this]
    · rw [f12]
      have : kws.filterMap selMax = [] := by
        rw [List.filterMap_eq_nil_iff]; intro k hk
        cases k with
        | maxLines v => exact absurd rfl (hno _ hk)
        | _ => rfl
      simp [lastOr, List.filterMap_cons, selMax, this]
    all_goals first
      | (simp only [shortenM, hany, Bool.false_eq_true, if_false, hc, hcol]; rfl)
      | (rw [f2]; simp [lastOr, List.filterMap_cons, selInitial])
      | (rw [f3]; simp [lastOr, List.filterMap_cons, selSubsequent])
      | (rw [f4]; simp [lastOr, List.filterMap_cons, selExpand])
      | (rw [f5]; simp [lastOr, List.filterMap_cons, selReplace])
      | (rw [f6]; simp [lastOr, List.filterMap_cons, selFix])
      | (rw [f7]; simp [lastOr, List.filterMap_cons, selBreakLong])
      | (rw [f8]; simp [lastOr, List.filterMap_cons, selDrop])
      | (rw [f9]; simp [lastOr, List.filterMap_cons, selBoh])
      | (rw [f10]; simp [lastOr, List.filterMap_cons, selBoh])
      | (rw [f11]; simp [lastOr, List.filterMap_cons, selTabsize])
      | (rw [f13]; simp [lastOr, List.filterMap_cons, selPlaceholder])
  · intro hk htl
    subst hk
    let c : Cfg := twInit w [] [] true true false true true ⟨true, true⟩ 8 (some 1) [32, 91, 46, 46, 46, 93]
    have hS : shortenM text w [] = fillM c t := by
      simp only [shortenM, List.any_nil, Bool.false_eq_true, if_false]
      show (do let w ← bindInit [] [.width w, .maxLines (some 1)]; let t ← collapse text; fillM w t) = _
      rw [hcol]; rfl
    -- the collapsed text
    have htc : ∀ x ∈ t, x = 32 ∨ StrSearch.uniSpace x = false := by
      intro x hx
      rcases mem_icat hx with h | ⟨p, hp, hxp⟩
      · exact .inl h
      · exact .inr ((hparts p hp).2 x hxp)
    have hnotab : t.any (· == 9) = false := by
      rw [List.any_eq_false]; intro x hx h9
      simp at h9; subst h9
      rcases htc 9 hx with h | h
      · omega
      · simp [StrSearch.uniSpace] at h
    have hmunge : munge c t = .ok t := by
      rw [mungeExact_proven]
      have he := expSpec_noTab 8 t [] hnotab
      simp only [List.nil_append] at he
      simp only [c, twInit, if_true]
      rw [if_neg (by decide), he, if_neg (by omega)]
      congr 1
      conv => rhs; rw [← List.map_id t]
      apply List.map_congr_left
      intro x hx
      rcases htc x hx with h | h
      · subst h; simp
      · have : ¬(x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 32) := by
          rintro (h' | h' | h' | h' | h' | h') <;> subst h' <;> simp [StrSearch.uniSpace] at h
        simp [this]
    have hwrap : wrapM c t = wrapChunks c.toTW (split c t) := by
      rw [wrapM_eq c t t hmunge]; rfl
    have hsp := splitChunks_proven c t
    have herr := wrapErrors_proven c.toTW (split c t)
    have htoo : tooBig c.toTW = decide (5 > w) := by
      simp only [tooBig, c, twInit]
      rw [lstrip_ph]
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro hw0
      rw [hS, (fillLines_proven c t).1 _ (by rw [hwrap]; exact herr.1 hw0)]
      rfl
    · intro hw0 hw5
      have : tooBig c.toTW = true := by rw [htoo]; simp; omega
      rw [hS, (fillLines_proven c t).1 _ (by rw [hwrap]; exact herr.2 hw0 this)]
    · intro hw5
      have hfalse : tooBig c.toTW = false := by rw [htoo]; simp; omega
      obtain ⟨ls, hls⟩ := (wrapSucceeds_proven c.toTW (split c t) (by simp [c, twInit]; omega)
        (by simp [c, twInit]; omega)).mpr ⟨by simp [c, twInit]; omega, hfalse⟩
      have hml := wrapMaxLines_proven c.toTW 1 (split c t) ls rfl hls
      have hwid := wrapWidthNarrow_proven c.toTW (split c t) ls rfl (by simp [c, twInit]; omega)
        (by simp [c, twInit]; omega) hls
      have hfill := (fillLines_proven c t).2 ls (by rw [hwrap]; exact hls)
      have hb : bodies c.toTW ls = ls := by
        cases ls with
        | nil => rfl
        | cons a r => simp [bodies, c, twInit]
      have hlen1 : ls.length ≤ 1 := by have := hml.1; simp at this; omega
      refine ⟨[10].intercalate ls, by rw [hS, hfill.1], ?_, ?_, ?_⟩
      · match ls, hlen1, hwid with
        | [], _, _ => simp; omega
        | [l], _, hw' => have := hw' l (by simp); simp; exact this
      · intro hfit
        by_cases ht : t = []
        · have : split c t = [] := by
            cases h : split c t with
            | nil => rfl
            | cons x r =>
              have hx := (hsp.2.1 x (by rw [h]; simp)).1
              have := hsp.1; rw [h, ht] at this; simp at this; exact absurd this.1 hx
          rw [this] at hls
          have : wrapChunks c.toTW [] = .ok [] := by
            simp only [wrapChunks]
            rw [if_neg (by simp [c, twInit]; omega), hfalse]
            rfl
          rw [this] at hls; cases hls; simp [ht]
        · have hne : split c t ≠ [] := by intro h; apply ht; rw [← hsp.1, h]; rfl
          have hlen : (lenOf (split c t) : Int) ≤ c.toTW.width := by
            rw [← lenOf_flatten, hsp.1]; simpa [c, twInit] using hfit
          have hlast : blank ((split c t).getLastD []) = false := by
            obtain ⟨x, hx, p, hp, hxp⟩ := last_icat parts (by intro h; apply ht; show [32].intercalate parts = []; rw [h]; rfl)
              (fun p hp => (hparts p hp).1)
            have hxs : PyLean.UnicodeObj.isSpace x = false := by rw [isSpace_eq_uniSpace]; exact (hparts p hp).2 x hxp
            rcases List.eq_nil_or_concat (split c t) with h | ⟨cs, lc, h⟩
            · exact absurd h hne
            · rw [List.concat_eq_append] at h
              have hlc : lc ≠ [] := (hsp.2.1 lc (by rw [h]; simp)).1
              have : t.getLast? = lc.getLast? := by
                rw [← hsp.1, h]; simp [List.getLast?_append, List.getLast?_eq_some_getLast hlc]
              rw [show t = [32].intercalate parts from rfl, hx] at this
              rw [h]
              simp only [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton, Option.some_or,
                Option.getD_some, blank]
              rw [List.all_eq_false]
              refine ⟨x, ?_, by simp [hxs]⟩
              rw [List.getLast?_eq_some_getLast hlc] at this
              simp at this; rw [this]; exact List.getLast_mem hlc
          have hloop := fit_loop c.toTW (split c t) (by simp [c, twInit]) (by simp [c, twInit]) hne hlen hlast
            (size (split c t) + 2) (by omega)
          have : wrapChunks c.toTW (split c t) = .ok [(split c t).flatten] := by
            simp only [wrapChunks]
            rw [if_neg (by simp [c, twInit]; omega), hfalse]
            exact hloop
          rw [this] at hls; cases hls; simp [hsp.1]
      · rcases hml.2 with h | ⟨p, h⟩
        · left
          rw [hb] at h
          simp only [vw, show c.toTW.dropWs = true from rfl, if_true] at h
          rw [hsp.1] at h
          match ls, hlen1, h with
          | [], _, h => simpa using h
          | [l], _, h => simpa using h
        · right
          refine ⟨p, ?_⟩
          match ls, hlen1, h with
          | [], _, h => simp at h
          | [l], _, h =>
            simp only [List.getLast?_singleton, Option.some.injEq] at h
            simp only [List.intercalate_singleton, h]
            rw [show c.toTW.placeholder = [32, 91, 46, 46, 46, 93] from rfl, lstrip_ph]

end PyLean.TextLibs.Textwrap
