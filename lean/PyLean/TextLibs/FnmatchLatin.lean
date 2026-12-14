import PyLean.TextLibs.FnmatchTranslate

/-! Every character of `globRe s` is below 256 when every character of `s` is: the bytes branch of
`_compile_pattern` (`Lib/fnmatch.py:44-47`) never meets the `UnicodeEncodeError` of
`bytes(res_str, 'ISO-8859-1')`. -/

namespace PyLean.TextLibs.Fnmatch

open PyLean

set_option linter.unusedSimpArgs false

/-- Every character is below 256. -/
def Lt256 (l : S) : Prop := ∀ c ∈ l, c < 256

theorem lt_append {a b : S} (ha : Lt256 a) (hb : Lt256 b) : Lt256 (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

theorem lt_lit (l : S) (h : ∀ c ∈ l, c < 256 := by decide) : Lt256 l := h

theorem lt_flatMap (s : S) (f : Nat → S) (hs : Lt256 s) (hf : ∀ c, c < 256 → Lt256 (f c)) :
    Lt256 (s.flatMap f) := by
  intro c hc
  simp only [List.mem_flatMap] at hc
  obtain ⟨x, hx, hc⟩ := hc
  exact hf x (hs x hx) c hc

theorem lt_replace1 (s : S) (a : Nat) (b : S) (hs : Lt256 s) (hb : Lt256 b) : Lt256 (replace1 s a b) := by
  apply lt_flatMap s _ hs
  intro c hc
  split
  · exact hb
  · intro d hd; simp at hd; omega

theorem lt_setops (s : S) (hs : Lt256 s) : Lt256 (setopsSub s) := by
  apply lt_flatMap s _ hs
  intro c hc
  split
  · intro d hd; simp at hd; omega
  · intro d hd; simp at hd; omega

theorem lt_esc (s : S) (hs : Lt256 s) : Lt256 (escChunk s) :=
  lt_replace1 _ _ _ (lt_replace1 _ _ _ hs (lt_lit _)) (lt_lit _)

theorem lt_tail (s : S) (hs : Lt256 s) : Lt256 s.tail := by
  intro c hc; exact hs c (List.mem_of_mem_tail hc)

theorem lt_stuffPart (x : S) (hx : Lt256 x) : Lt256 (stuffPart x) := by
  unfold stuffPart
  split
  · exact lt_lit _
  · split
    · exact lt_lit _
    · have h1 := lt_setops x hx
      simp only []
      split
      · intro c hc
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
        rcases hc with h | h | h | h
        · omega
        · omega
        · exact lt_tail _ h1 c h
        · simp at h; omega
      · split
        · intro c hc
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
          rcases hc with h | h | h | h
          · omega
          · omega
          · exact h1 c h
          · simp at h; omega
        · intro c hc
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
          rcases hc with h | h | h
          · omega
          · exact h1 c h
          · simp at h; omega

theorem lt_take (s : S) (n : Nat) (hs : Lt256 s) : Lt256 (s.take n) :=
  fun c hc => hs c (List.mem_of_mem_take hc)

theorem lt_drop (s : S) (n : Nat) (hs : Lt256 s) : Lt256 (s.drop n) :=
  fun c hc => hs c (List.mem_of_mem_drop hc)

theorem lt_chunkSplit (m : Nat) (t : S) (ht : Lt256 t) :
    (∀ x ∈ (chunkSplit m t).1, Lt256 x) ∧ Lt256 (chunkSplit m t).2 := by
  rw [chunkSplit]
  split
  · exact ⟨by simp, ht⟩
  · rename_i d hd
    have hdl : d < t.length - m := by
      have := (firstIdx_some 45 _ d hd).1
      rwa [List.length_drop] at this
    have ih := lt_chunkSplit 2 (t.drop (m + d + 1)) (lt_drop _ _ ht)
    refine ⟨?_, ih.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · subst e; exact lt_take _ _ ht
    · exact ih.1 x e
termination_by t.length
decreasing_by simp only [List.length_drop]; omega

theorem lt_getLast (cs : List S) (h : ∀ x ∈ cs, Lt256 x) : Lt256 (cs.getLast?.getD []) := by
  cases hc : cs.getLast? with
  | none => intro c hc'; simp at hc'
  | some l =>
    have : l ∈ cs := List.mem_of_getLast? hc
    simpa using h l this

theorem lt_fixLast (cs : List S) (last : S) (h : ∀ x ∈ cs, Lt256 x) (hl : Lt256 last) :
    ∀ x ∈ fixLast cs last, Lt256 x := by
  unfold fixLast
  split
  · intro x hx
    rcases List.mem_append.mp hx with e | e
    · exact h x e
    · simp at e; subst e; exact hl
  · intro x hx
    rcases List.mem_append.mp hx with e | e
    · exact h x (mem_dropLast' _ _ e)
    · simp at e; subst e; exact lt_append (lt_getLast cs h) (lt_lit _)

theorem lt_combine (c : S) (ds : List S) (hc : Lt256 c) (hd : ∀ x ∈ ds, Lt256 x) :
    ∀ x ∈ combine c ds, Lt256 x := by
  cases ds with
  | nil => intro x hx; simp [combine] at hx; subst hx; exact hc
  | cons d ds =>
    by_cases hg : c.getLast?.getD 0 > d.head?.getD 0
    · intro x hx
      simp only [combine, hg, if_true] at hx
      rcases List.mem_cons.mp hx with e | e
      · subst e
        exact lt_append (fun c' h' => hc c' (mem_dropLast' _ _ h'))
          (lt_drop _ _ (hd d (by simp)))
      · exact hd x (by simp [e])
    · intro x hx
      simp only [combine, hg, if_false] at hx
      rcases List.mem_cons.mp hx with e | e
      · subst e; exact hc
      · exact hd x e

theorem lt_mergeR : ∀ (cs : List S), (∀ x ∈ cs, Lt256 x) → ∀ x ∈ mergeR cs, Lt256 x
  | [], _ => by simp [mergeR]
  | c :: cs, h => by
    simp only [mergeR]
    exact lt_combine c _ (h c (by simp)) (lt_mergeR cs (fun x hx => h x (by simp [hx])))

theorem lt_intercalate : ∀ (xs : List S), (∀ x ∈ xs, Lt256 x) → Lt256 (([45] : S).intercalate xs)
  | [], _ => by intro c hc; simp at hc
  | [x], h => by simpa using h x (by simp)
  | x :: y :: r, h => by
    rw [List.intercalate_cons_cons]
    exact lt_append (lt_append (h x (by simp)) (lt_lit _))
      (lt_intercalate (y :: r) (fun z hz => h z (by simp_all)))

theorem lt_hyphenSpec (st : S) (h : Lt256 st) : Lt256 (hyphenSpec st) := by
  unfold hyphenSpec
  simp only []
  have hc := lt_chunkSplit (if st.head? = some 33 then 2 else 1) st h
  apply lt_intercalate
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact lt_esc _ (lt_mergeR _ (lt_fixLast _ _ hc.1 hc.2) y hy)

theorem lt_setPart (st : S) (h : Lt256 st) : Lt256 (setPart st) := by
  unfold setPart
  apply lt_stuffPart
  split
  · exact lt_replace1 _ _ _ h (lt_lit _)
  · exact lt_hyphenSpec _ h

/-- A token whose characters are below 256. -/
def TokLt : Tok → Prop
  | .lit c => c < 256
  | .set st => Lt256 st
  | _ => True

theorem closeBr_lt (r st rest : S) (hr : Lt256 r) (h : closeBr r = some (st, rest)) :
    Lt256 st ∧ Lt256 rest := by
  unfold closeBr at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨lt_append (lt_take _ _ hr) ?_, lt_drop _ _ ?_⟩
    · exact fun c hc => lt_drop _ _ hr c ((List.takeWhile_prefix _).subset hc)
    · exact fun c hc => lt_drop _ _ hr c ((List.dropWhile_suffix _).subset hc)

theorem tokens_lt (s : S) (hs : Lt256 s) : ∀ t ∈ tokens s, TokLt t := by
  match s with
  | [] => rw [tokens_nil]; simp
  | c :: r =>
    have hr : Lt256 r := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have hc : c < 256 := hs c (by simp)
    by_cases h42 : c = 42
    · subst h42
      rw [tokens_star]
      have := tokens_lt (r.dropWhile (fun x => decide (x = 42)))
        (fun x hx => hr x ((List.dropWhile_suffix _).subset hx))
      intro t ht
      rcases List.mem_cons.mp ht with e | e
      · subst e; trivial
      · exact this t e
    · by_cases h63 : c = 63
      · subst h63
        rw [tokens_qm]
        intro t ht
        rcases List.mem_cons.mp ht with e | e
        · subst e; trivial
        · exact tokens_lt r hr t e
      · by_cases h91 : c = 91
        · subst h91
          cases hcb : closeBr r with
          | none =>
            rw [tokens_br_none r hcb]
            intro t ht
            rcases List.mem_cons.mp ht with e | e
            · subst e; show 91 < 256; omega
            · exact tokens_lt r hr t e
          | some p =>
            obtain ⟨st, rest⟩ := p
            have hl := closeBr_rest_lt r st rest hcb
            obtain ⟨h1, h2⟩ := closeBr_lt r st rest hr hcb
            rw [tokens_br_some r st rest hcb]
            intro t ht
            rcases List.mem_cons.mp ht with e | e
            · subst e; exact h1
            · exact tokens_lt rest h2 t e
        · rw [tokens_lit c r h42 h63 h91]
          intro t ht
          rcases List.mem_cons.mp ht with e | e
          · subst e; exact hc
          · exact tokens_lt r hr t e
termination_by s.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := (List.dropWhile_suffix (p := fun x => decide (x = 42)) (l := r)).length_le; omega)

theorem lt_partOf (t : Tok) (h : TokLt t) : Lt256 (partOf [42] [46] t) := by
  cases t with
  | star => exact lt_lit _
  | qm => exact lt_lit _
  | set st => exact lt_setPart st h
  | lit c =>
    show Lt256 (reEscape1 c)
    have hc : c < 256 := h
    unfold reEscape1
    split
    · intro d hd; simp at hd; omega
    · intro d hd; simp at hd; omega

theorem splitStars_mem : ∀ (ts : List Tok) (g : List Tok), g ∈ splitStars ts → ∀ t ∈ g, t ∈ ts
  | [], g, hg, t, ht => by simp [splitStars] at hg; subst hg; simp at ht
  | u :: ts, g, hg, t, ht => by
    obtain ⟨h0, hs, hsp⟩ := splitStars_ne ts
    by_cases hu : u = .star
    · simp only [splitStars, hu, if_true] at hg
      rcases List.mem_cons.mp hg with e | e
      · subst e; simp at ht
      · exact List.mem_cons_of_mem _ (splitStars_mem ts g e t ht)
    · simp only [splitStars, hu, if_false, hsp] at hg
      rcases List.mem_cons.mp hg with e | e
      · subst e
        rcases List.mem_cons.mp ht with e' | e'
        · subst e'; simp
        · exact List.mem_cons_of_mem _ (splitStars_mem ts h0 (by rw [hsp]; simp) t e')
      · exact List.mem_cons_of_mem _ (splitStars_mem ts g (by rw [hsp]; simp [e]) t ht)

theorem lt_segRe (g : List Tok) (h : ∀ t ∈ g, TokLt t) : Lt256 (segRe g) := by
  intro c hc
  simp only [segRe, List.mem_flatten, List.mem_map] at hc
  obtain ⟨x, ⟨t, ht, rfl⟩, hc⟩ := hc
  exact lt_partOf t (h t ht) c hc

theorem lt_tailRe : ∀ (gs : List (List Tok)), (∀ g ∈ gs, ∀ t ∈ g, TokLt t) → Lt256 (tailRe gs)
  | [], _ => by intro c hc; simp [tailRe] at hc
  | [g], h => by
    show Lt256 (dotStar ++ segRe g)
    exact lt_append (lt_lit _) (lt_segRe g (h g (by simp)))
  | g :: g' :: gs, h => by
    show Lt256 (atomOpen ++ segRe g ++ [41] ++ tailRe (g' :: gs))
    exact lt_append (lt_append (lt_append (lt_lit _) (lt_segRe g (h g (by simp)))) (lt_lit _))
      (lt_tailRe (g' :: gs) (fun x hx => h x (by simp_all)))

theorem lt_globRe (s : S) (hs : Lt256 s) : Lt256 (globRe s) := by
  have ht := tokens_lt s hs
  have hg : ∀ g ∈ splitStars (tokens s), ∀ t ∈ g, TokLt t :=
    fun g hg t htg => ht t (splitStars_mem _ g hg t htg)
  unfold globRe
  split
  · exact lt_append (lt_lit _) (lt_lit _)
  · rename_i g gs hsp
    rw [hsp] at hg
    exact lt_append (lt_append (lt_append (lt_lit _) (lt_segRe g (hg g (by simp))))
      (lt_tailRe gs (fun x hx => hg x (by simp [hx])))) (lt_lit _)

theorem latin1Encode_ok (s : S) (h : Lt256 s) : latin1Encode s = .ok s := by
  unfold latin1Encode
  cases hf : s.find? (· > 255) with
  | none => rfl
  | some c =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    have := h c hm
    simp at hp
    omega

end PyLean.TextLibs.Fnmatch
