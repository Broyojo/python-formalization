import PyLean.TextLibs.Em.FoldText
import PyLean.TextLibs.Em.FoldTree

/-! `BaseHeader.fold` and `_refold_parse_tree` on a header with a text, like `Subject: ...`: the lines are read back as the text, whatever characters it has (Lib/email/_header_value_parser.py:2836-3141, Lib/email/headerregistry.py:225-251) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Fr

open PyLean.UnicodeObj PyLean.TextLibs.Email PyLean.TextLibs.Email.Fd

/-- The tree that `get_unstructured` makes of the word w0 and the pairs r of blanks and a word -/
def textTree (w0 : Str) (r : List (Str × Str)) : Tok := nod (wt w0 :: tparts r)
/-- The name of a field: printable ASCII characters -/
def Name (name : Str) : Prop := name ≠ [] ∧ ∀ c ∈ name, 33 ≤ c ∧ c < 127
/-- A header `name: text`, the text being the word w0 and then the pairs r of blanks and a word, folded with a limit of at least 25 (the shortest that has room for an encoded word with one character, whatever it is) and at least the name, the colon and one blank, and no run of blanks that is as long as a line: every line ends with `linesep`, none is over the limit, none holds a CR or LF of its own, nor a character that is not ASCII if the policy is not utf8, and all but the first start with a blank; put together they are `name: v`, and `get_unstructured` reads v as the text. If every word can be written with the encoding of the policy and is shorter than the limit, then v is the text itself -/
def TextLaw (f : HFold) : Prop := ∀ (cfg : Cfg) (pol : Pol) (name w0 : Str) (r : List (Str × Str)), 25 ≤ limit pol → name.length + 2 ≤ limit pol → Name name → Word w0 →
  (∀ p ∈ r, Blank p.1 ∧ p.1.length < limit pol ∧ Word p.2) → Right cfg (w0 ++ tail_ r) →
  (∀ m, (w0 ++ tail_ r).length < m → getUnstructured cfg m (w0 ++ tail_ r) = .ok (textTree w0 r)) ∧
  ∀ n, limit pol + (w0 ++ tail_ r).length + 6 * r.length + 20 ≤ n → ∃ ls v, f cfg pol n name (textTree w0 r) = .ok (ended pol.linesep ls) ∧ ls.flatten = name ++ S ": " ++ v ∧
    (∀ l ∈ ls, l.length ≤ limit pol ∧ ∀ c ∈ l, c ≠ 10 ∧ c ≠ 13 ∧ (pol.utf8 = true ∨ c < 128)) ∧ (∀ l ∈ ls.tail, headIs isWsp l = true) ∧
    (∀ m, v.length < m → ∃ u, getUnstructured cfg m v = .ok u ∧ u.str = w0 ++ tail_ r) ∧
    ((∀ w ∈ w0 :: r.map (·.2), encodable pol.encoding w = true ∧ w.length < limit pol) → v = w0 ++ tail_ r)

theorem next_tail {r : List (Str × Str)} (h : ∀ p ∈ r, Blank p.1) : Next (tail_ r) := by
  cases r with
  | nil => exact .inl rfl
  | cons p r => simp only [tail_, List.flatMap_cons]; rw [List.append_assoc]; exact next_blank (h p (.head _)) _
theorem tree_loop (cfg : Cfg) : ∀ (r : List (Str × Str)) (K : List Tok) (n : Nat), 2 * r.length < n → (∀ p ∈ r, Blank p.1 ∧ Word p.2) → unstructLoop cfg n (tail_ r) (nod K) = .ok (nod (K ++ tparts r))
  | [], K, n, hn, _ => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [tail_, tparts, unstructLoop]; rfl
  | (b, w) :: r, K, n, hn, h => by
    simp only [List.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    obtain ⟨hb, hw⟩ := h _ (.head _)
    have e : tail_ ((b, w) :: r) = b ++ (w ++ tail_ r) := by simp [tail_]
    rw [e, step_blank cfg _ K hb (word_head hw _), step_word cfg _ _ hw (next_tail fun p hp => (h p (.tail _ hp)).1), tree_loop cfg r _ m (by omega) fun p hp => h p (.tail _ hp)]
    simp [tparts, bt, wt]
theorem reads_tail (cfg : Cfg) : ∀ (r : List (Str × Str)) (s : Str), (∀ p ∈ r, Blank p.1 ∧ Word p.2) → Reads cfg s s false → Reads cfg (s ++ tail_ r) (s ++ tail_ r) false
  | [], s, _, h => by simpa [tail_] using h
  | (b, w) :: r, s, hr, h => by
    have := reads_tail cfg r (s ++ b ++ w) (fun p hp => hr p (.tail _ hp)) (reads_word h (hr _ (.head _)).1 (hr _ (.head _)).2)
    simpa [tail_] using this
theorem tail_len (r : List (Str × Str)) (h : ∀ p ∈ r, Blank p.1 ∧ Word p.2) : 2 * r.length ≤ (tail_ r).length := by
  induction r with
  | nil => simp
  | cons p r ih =>
    have a := List.length_pos_iff.mpr (h p (.head _)).1.1; have b := List.length_pos_iff.mpr (h p (.head _)).2.1
    have := ih fun q hq => h q (.tail _ hq)
    simp only [tail_, List.flatMap_cons, List.length_append, List.length_cons] at *; omega
theorem kids_mem {w0 : Str} {r : List (Str × Str)} (hw : Word w0) (h : ∀ p ∈ r, Blank p.1 ∧ Word p.2) : ∀ k ∈ wt w0 :: tparts r, ∃ c s ty ds, k = .term c s ty ds ∧ ty ≠ "vtext" ∧ ty ≠ "list-separator" ∧ (ds.any (·.cls == "UndecodableBytesDefect")) = false := by
  have W : ∀ w, Word w → ∃ c s ty ds, wt w = .term c s ty ds ∧ ty ≠ "vtext" ∧ ty ≠ "list-separator" ∧ (ds.any (·.cls == "UndecodableBytesDefect")) = false := fun w hw => by
    obtain ⟨ds, a, b⟩ := wt_form fun c hc => (hw.2.2.2.2 c hc).2.2.1
    exact ⟨_, _, _, ds, a, by decide, by decide, b⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact W _ hw
  · unfold tparts at hk; rw [List.mem_flatMap] at hk
    obtain ⟨p, hp, hk⟩ := hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, _, _, _, rfl, by decide, by decide, rfl⟩
    · exact W _ (h p hp).2
theorem parts_str {w0 : Str} {r : List (Str × Str)} : strs (wt w0 :: tparts r) = w0 ++ tail_ r := by
  have x : ∀ r, strs (tparts r) = tail_ r := by
    intro r
    induction r with
    | nil => rfl
    | cons p r ih => simp only [tparts, tail_, List.flatMap_cons] at *; rw [strs_append, ih]; simp [strs, bt, WT, Tok.str, wt, xt_str]
  simp [strs, x, wt, xt_str]
theorem terms_facts : ∀ ks : List Tok, (∀ k ∈ ks, ∃ c s ty ds, k = .term c s ty ds ∧ ty ≠ "vtext" ∧ ty ≠ "list-separator" ∧ (ds.any (·.cls == "UndecodableBytesDefect")) = false) →
    hasTyL "vtext" ks = false ∧ hasMpT.hasMpL ks = false ∧ (ks.any fun x => !x.asEw) = false ∧ (allDefectsL ks).any (·.cls == "UndecodableBytesDefect") = false
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | k :: ks, h => by
    obtain ⟨a, b, c, d⟩ := terms_facts ks fun x hx => h x (.tail _ hx)
    obtain ⟨tc, s, ty, ds, rfl, h1, h2, h3⟩ := h k (.head _)
    refine ⟨by simp [hasTyL, Tok.hasTy, a, h1], by simp [hasMpT.hasMpL, hasMpT, b], by rw [List.any_cons, c]; simp [Tok.asEw, h2], ?_⟩
    simp only [allDefectsL, Tok.allDefects, List.any_append, h3, d, Bool.false_or]
theorem ended_out (pol : Pol) (ls : List Str) : outOf pol (.ok ls) = .ok (ended pol.linesep ls) := rfl
theorem box_out {pol : Pol} {name : Str} {I : List Str} {l v : Str} (b : Box pol (name ++ S ": ") I l v) : (I ++ [l]).flatten = name ++ S ": " ++ v ∧
    (∀ x ∈ I ++ [l], x.length ≤ limit pol ∧ ∀ c ∈ x, c ≠ 10 ∧ c ≠ 13 ∧ (pol.utf8 = true ∨ c < 128)) ∧ ∀ x ∈ (I ++ [l]).tail, headIs isWsp x = true := by
  refine ⟨by simpa using b.flat, fun x hx => ⟨b.len x hx, fun c hc => b.chars c ?_⟩, fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_flatten.mpr ⟨x, hx, hc⟩)
    · rw [← List.mem_singleton.mp hx]; exact List.mem_append_right _ hc
  · have := b.cont
    cases I with
    | nil => simp at hx
    | cons i r =>
      simp only [List.cons_append, List.tail_cons] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact this.2.1 x hx
      · rw [List.mem_singleton.mp hx]; exact this.2.2

theorem textLaw_proven : TextLaw headerFold := by
  intro cfg pol name w0 r h25 hname hN hw hr hR
  have hr' : ∀ p ∈ r, Blank p.1 ∧ Word p.2 := fun p hp => ⟨(hr p hp).1, (hr p hp).2.2⟩
  have tl := tail_len r hr'
  have w1 := List.length_pos_iff.mpr hw.1
  rw [← limit_eq] at *
  refine ⟨fun m hm => ?_, fun n hn => ?_⟩
  · simp only [List.length_append] at hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    show unstructLoop cfg _ _ (nod []) = _
    rw [step_word cfg m [] hw (next_tail fun p hp => (hr' p hp).1), tree_loop cfg r _ m (by omega) hr']; rfl
  generalize tx : w0 ++ tail_ r = text at *
  obtain ⟨f1, f2, f3, f4⟩ := terms_facts _ (kids_mem hw hr')
  have fine : Fine text := by
    intro c hc; rw [← tx] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ⟨(hw.2.2.2.2 c hc).2.2.2, (hw.2.2.2.2 c hc).2.2.1⟩
    · unfold tail_ at hc; rw [List.mem_flatMap] at hc
      obtain ⟨p, hp, hc⟩ := hc
      rcases List.mem_append.mp hc with hc | hc
      · have := (hr' p hp).1.2 c hc; unfold isWsp at this; unfold isSurr; simp at this ⊢; omega
      · exact ⟨((hr' p hp).2.2.2.2.2 c hc).2.2.2, ((hr' p hp).2.2.2.2.2 c hc).2.2.1⟩
  have tstr : (textTree w0 r).str = text := by rw [← tx, ← parts_str]; rfl
  have nl : hasNl text = false := word_nonl fun c hc => by
    rw [← tx] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ⟨(hw.2.2.2.2 c hc).1, (hw.2.2.2.2 c hc).2.1⟩
    · unfold tail_ at hc; rw [List.mem_flatMap] at hc
      obtain ⟨p, hp, hc⟩ := hc
      rcases List.mem_append.mp hc with hc | hc
      · have := (hr' p hp).1.2 c hc; unfold isWsp at this; simp at this; omega
      · exact ⟨((hr' p hp).2.2.2.2.2 c hc).1, ((hr' p hp).2.2.2.2.2 c hc).2.1⟩
  have mp : hasMpT (textTree w0 r) = false := by unfold textTree nod hasMpT; exact f2
  have ty : (textTree w0 r).ty ≠ "mime-parameters" := by unfold textTree nod; simp [Tok.ty]
  have wo : wantOf (textTree w0 r) = false := by
    unfold wantOf; rw [tstr]
    have : (textTree w0 r).hasTy "vtext" = false := by unfold textTree nod Tok.hasTy; rw [f1]; decide
    rw [this]; rw [if_neg (by unfold textTree nod; simp [Tok.ty])]; exact nl
  have pc : ∀ c ∈ name ++ [58, 32], okc pol c := by
    intro c hc; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc
    · have := hN.2 c hc; exact ⟨by omega, by omega, .inr (by omega)⟩
    all_goals subst hc; exact ⟨by decide, by decide, .inr (by decide)⟩
  have nn := List.length_pos_iff.mpr hN.1
  have bx0 : Box pol (name ++ S ": ") [] (name ++ [58] ++ [32]) [] := ⟨by simp [S], fun x hx => by rw [List.mem_singleton.mp hx]; simpa using hname, by simpa using pc, by simp [Cont]⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 + 1 := ⟨n - 7, by omega⟩
  have hd : headed name (textTree w0 r) = [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], textTree w0 r] := by
    unfold headed; rw [if_neg (by unfold textTree nod; simp [Tok.kids])]; rfl
  have ne : encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") name = true := by
    cases pol.utf8 with
    | true =>
      simp only [if_true]; unfold encodable; rw [if_pos (by decide)]
      simp only [Bool.not_eq_true']; rw [List.any_eq_false]; intro c hc; have := hN.2 c hc; unfold isSurr; simp; omega
    | false =>
      simp only [Bool.false_eq_true, if_false]; unfold encodable; rw [if_neg (by decide)]
      rw [List.all_eq_true]; intro c hc; have := hN.2 c hc; simp; omega
  have p1 := label_plain pol name ne (word_nonl fun c hc => by have := hN.2 c hc; omega)
  have p2 := blank_plain pol
  have P : ∀ p, Fd.Plain pol p → ∀ st : WState, st.want = false → Email.Plain pol st p := fun p ⟨a, b, c, d⟩ st hs => ⟨hs, by
      unfold wantOf; split
      · next h => exact d (by simpa using h)
      · exact c, by rw [enc_eq]; exact b⟩
  have s1 : (Tok.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] []).str = name ++ [58] := by simp [Tok.str, strs, VT]
  have s2 : (Tok.node .cfws "cfws" [WT [32] "fws"] [] []).str = [32] := by simp [Tok.str, strs, WT]
  have start : headerFold cfg pol (k + 6 + 1) name (textTree w0 r) = outOf pol (refoldWith cfg pol (k + 2) [.t (textTree w0 r)] [name ++ [58] ++ [32]] {}) := by
    rw [(headerFoldLaw_proven cfg pol (k + 6) name (textTree w0 r) mp).1, hd]
    simp only [List.map_cons, List.map_nil]
    rw [step_plain cfg pol (k + 5) _ _ _ {} p1.1 (P _ p1 _ rfl), tail_fit cfg pol (k + 4) _ _ _ _ (by simp) (by rw [s1]; simp; omega), s1]
    rw [step_plain cfg pol (k + 3) _ _ _ _ p2.1 (P _ p2 _ rfl), tail_fit cfg pol (k + 2) _ _ _ _ (by simp) (by rw [s2]; simp; omega), s2]
    simp
  rw [start]
  have plainR : Reads cfg text text false := by rw [← tx]; exact reads_tail cfg r w0 hr' (reads_word0 cfg hw)
  -- the words one by one
  have byWord : ∀ N, k ≤ N → ∃ ls v, outOf pol (refoldWith cfg pol N ((wt w0 :: tparts r).map .t ++ []) [name ++ [58] ++ [32]] {}) = .ok (ended pol.linesep ls) ∧ ls.flatten = name ++ S ": " ++ v ∧
      (∀ l ∈ ls, l.length ≤ pol.maxlen ∧ ∀ c ∈ l, c ≠ 10 ∧ c ≠ 13 ∧ (pol.utf8 = true ∨ c < 128)) ∧ (∀ l ∈ ls.tail, headIs isWsp l = true) ∧
      (∀ m, v.length < m → ∃ u, getUnstructured cfg m v = .ok u ∧ u.str = text) ∧
      ((∀ w ∈ w0 :: r.map (·.2), encodable pol.encoding w = true ∧ w.length < pol.maxlen) → v = text) := fun N hN => by
    have mid : Mid cfg pol (name ++ S ": ") (∀ w ∈ w0 :: r.map (·.2), encodable pol.encoding w = true ∧ w.length < pol.maxlen) [] (name ++ [58] ++ [32]) {} [] [] :=
      ⟨bx0, ⟨_, 32, rfl, by decide⟩, rfl, rfl, fun w hw => reads_word0 cfg hw, .inl ⟨rfl, rfl, fun x E hE => reads_enc0 cfg hE⟩, fun _ => rfl⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
    obtain ⟨j, I, l, v, st, hj, e, a⟩ := step_w text hR fine h25 mid hw (by rw [← tx]; exact (List.prefix_append _ _).isInfix) (fun h => h w0 (.head _)) M (by omega) ((tparts r).map .t)
    obtain ⟨I', l', v', e', g1, g2, g3, g4⟩ := loop text hR fine h25 r (M + j) I l v _ st a (fun p hp => ⟨(hr p hp).1, (hr p hp).2.1, (hr p hp).2.2, fun h => h p.2 (.tail _ (List.mem_map.mpr ⟨p, hp, rfl⟩))⟩) (by simpa using tx) (by omega)
    obtain ⟨o1, o2, o3⟩ := box_out g2
    refine ⟨I' ++ [l'], v', ?_, o1, o2, o3, fun m hm => reads_done g3 m hm, g4⟩
    simp only [List.map_cons, List.append_nil]
    simp only [List.nil_append] at e
    rw [e, g1]; rfl
  by_cases en : encodable pol.encoding text = true
  · have toc : ∀ c ∈ text, okc pol c := fun c hc => by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; unfold hasNl at nl; rw [List.any_eq_false] at nl; exact absurd (nl 10 hc) (by decide)
      · rintro rfl; unfold hasNl at nl; rw [List.any_eq_false] at nl; exact absurd (nl 13 hc) (by decide)
      · cases u : pol.utf8 with
        | true => exact .inl rfl
        | false =>
          unfold Pol.encoding at en; rw [u] at en
          unfold encodable at en; rw [if_neg (by decide)] at en
          exact .inr (by simpa using List.all_eq_true.mp en c hc)
    rw [step_plain cfg pol (k + 1) _ _ _ {} ty ⟨rfl, wo, by rw [tstr]; exact en⟩]
    by_cases fit : text.length + (name.length + 2) ≤ pol.maxlen
    · rw [tail_fit cfg pol k _ _ _ _ (by simp) (by rw [tstr]; simpa using fit), tstr]
      obtain ⟨o1, o2, o3⟩ := box_out (box_add bx0 (x := text) (by simp; omega) toc)
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact ⟨[name ++ [58] ++ [32] ++ text], text, by simp [refoldWith]; rfl, by simpa using o1, by rw [← limit_eq] at o2; simpa using o2, by simp, fun m hm => reads_done plainR m hm, fun _ => rfl⟩
    · by_cases own : text.length + 1 ≤ pol.maxlen
      · obtain ⟨J, st, jn, bx⟩ := box_steal bx0 (by decide) (x := text) (by simpa using own) toc
        rw [List.nil_append] at st
        rw [tail_newline cfg pol k _ _ _ _ (by simp) (by rw [tstr]; simp; omega) (by unfold textTree nod; rfl) (by rw [tstr]; exact own) (.inl (by rw [st]; simp)), st, tstr]
        obtain ⟨o1, o2, o3⟩ := box_out bx
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact ⟨J ++ [32 :: text], text, by simp [refoldWith]; rfl, by simpa using o1, o2, o3, fun m hm => reads_done plainR m hm, fun _ => rfl⟩
      · rw [tail_noroom cfg pol k _ _ _ _ (by simp) ⟨by rw [tstr]; simp; omega, .inr (.inl (by rw [tstr]; omega))⟩]
        exact byWord k (by omega)
  · rw [refoldWith_step cfg pol (k + 1) _ _ _ _ ty, if_pos (by unfold wantFull; rw [tstr]; simp [en])]
    unfold wantArm textTree nod
    dsimp only
    rw [f3]
    exact byWord (k + 1) (by omega)
end PyLean.TextLibs.Email.Fr
