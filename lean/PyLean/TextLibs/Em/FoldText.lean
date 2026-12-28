import PyLean.TextLibs.Em.FoldRead
import PyLean.TextLibs.EmailFoldWith

/-! `_refold_parse_tree` on a text: the lines that a header like `Subject: ...` is folded into, whatever characters its words have, are read back as the text (Lib/email/_header_value_parser.py:2836-3141) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Fr

open PyLean.UnicodeObj PyLean.TextLibs.Email

/-- What a line may hold: no CR, no LF, and only ASCII if the policy is not utf8 -/
def okc (pol : Pol) (c : Nat) : Prop := c ≠ 10 ∧ c ≠ 13 ∧ (pol.utf8 = true ∨ c < 128)
/-- The lines I and then l: every line but the first starts with a blank -/
def Cont : List Str → Str → Prop
  | [], l => 2 ≤ l.length
  | i0 :: r, l => i0 ≠ [] ∧ (∀ x ∈ r, headIs isWsp x = true) ∧ headIs isWsp l = true
theorem head_add {l : Str} (h : headIs isWsp l = true) (x : Str) : headIs isWsp (l ++ x) = true := by cases l <;> simp_all [headIs]
theorem cont_add {I : List Str} {l : Str} (h : Cont I l) (x : Str) : Cont I (l ++ x) := by
  cases I with
  | nil => simp only [Cont, List.length_append] at *; omega
  | cons i r => exact ⟨h.1, h.2.1, head_add h.2.2 x⟩
theorem cont_new {I : List Str} {l b : Str} (h : Cont I l) (hb : headIs isWsp b = true) : Cont (I ++ [l]) b := by
  cases I with
  | nil => simp only [Cont] at h; exact ⟨by rintro rfl; simp at h, by simp, hb⟩
  | cons i r => refine ⟨h.1, fun x hx => ?_, hb⟩
                rcases List.mem_append.mp hx with hx | hx
                · exact h.2.1 x hx
                · rw [List.mem_singleton.mp hx]; exact h.2.2
/-- The lines I and l hold `pre` and v; none is over the limit -/
structure Box (pol : Pol) (pre : Str) (I : List Str) (l v : Str) : Prop where
  flat : I.flatten ++ l = pre ++ v
  len : ∀ x ∈ I ++ [l], x.length ≤ pol.maxlen
  chars : ∀ c ∈ I.flatten ++ l, okc pol c
  cont : Cont I l
def EndB (l : Str) : Prop := ∃ m c, l = m ++ [c] ∧ isWsp c = true
def EndW (l : Str) : Prop := ∃ m c, l = m ++ [c] ∧ isWsp c = false
theorem endB_add (l : Str) {b : Str} (h : Blank b) : EndB (l ++ b) := by
  rcases List.eq_nil_or_concat b with rfl | ⟨m, c, rfl⟩
  · exact absurd rfl h.1
  · exact ⟨l ++ m, c, by simp, h.2 c (by simp)⟩
theorem endW_add (l : Str) {w : Str} (n : w ≠ []) (h : ∀ c ∈ w, isWsp c = false) : EndW (l ++ w) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨m, c, rfl⟩
  · exact absurd rfl n
  · exact ⟨l ++ m, c, by simp, h c (by simp)⟩
variable {pol : Pol} {pre : Str} {cfg : Cfg}
theorem box_add {I : List Str} {l v x : Str} (h : Box pol pre I l v) (hl : (l ++ x).length ≤ pol.maxlen) (hx : ∀ c ∈ x, okc pol c) : Box pol pre I (l ++ x) (v ++ x) := by
  refine ⟨by rw [← List.append_assoc, h.flat, List.append_assoc], fun y hy => ?_, fun c hc => ?_, cont_add h.cont x⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact h.len y (List.mem_append_left _ hy)
    · rw [List.mem_singleton.mp hy]; exact hl
  · rw [← List.append_assoc] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h.chars c hc
    · exact hx c hc
theorem box_new {I : List Str} {l v b : Str} (h : Box pol pre I l v) (hb : headIs isWsp b = true) (hl : b.length ≤ pol.maxlen) (hx : ∀ c ∈ b, okc pol c) : Box pol pre (I ++ [l]) b (v ++ b) := by
  refine ⟨by simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]; rw [h.flat, List.append_assoc], fun y hy => ?_, fun c hc => ?_, cont_new h.cont hb⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact h.len y hy
    · rw [List.mem_singleton.mp hy]; exact hl
  · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h.chars c hc
    · exact hx c hc
theorem box_steal {I : List Str} {m v x : Str} {c : Nat} (h : Box pol pre I (m ++ [c]) v) (hc : isWsp c = true) (hl : (c :: x).length ≤ pol.maxlen) (hx : ∀ c ∈ x, okc pol c) :
    ∃ J, steal (I ++ [m ++ [c]]) = ([c], J) ∧ J ≠ [] ∧ Box pol pre J (c :: x) (v ++ x) := by
  have fl := h.flat
  have cx : ∀ y ∈ c :: x, okc pol y := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.chars y (by simp)
    · exact hx y hy
  by_cases em : m = []
  · subst em
    refine ⟨I, by simp [steal, hc], ?_, by simp only [List.nil_append] at fl; rw [← List.append_assoc, ← fl]; simp, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · rintro rfl; have := h.cont; simp [Cont] at this
    · rcases List.mem_append.mp hy with hy | hy
      · exact h.len y (List.mem_append_left _ hy)
      · rw [List.mem_singleton.mp hy]; exact hl
    · rcases List.mem_append.mp hy with hy | hy
      · exact h.chars y (List.mem_append_left _ hy)
      · exact cx y hy
    · have := h.cont
      cases I with
      | nil => simp [Cont] at this
      | cons i r => exact ⟨this.1, this.2.1, hc⟩
  · refine ⟨I ++ [m], by simp [steal, hc, em], by simp, by rw [← List.append_assoc, ← fl]; simp, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact h.len y (List.mem_append_left _ hy)
        · have := h.len (m ++ [c]) (by simp)
          rw [List.mem_singleton.mp hy]; simp at this; omega
      · rw [List.mem_singleton.mp hy]; exact hl
    · rcases List.mem_append.mp hy with hy | hy
      · exact h.chars y (by simp at hy ⊢; rcases hy with hy | hy; · exact .inl hy
                            · exact .inr (.inl hy))
      · exact cx y hy
    · have := h.cont
      cases I with
      | nil => exact ⟨em, by simp, hc⟩
      | cons i r =>
        refine ⟨this.1, fun y hy => ?_, hc⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact this.2.1 y hy
        · rw [List.mem_singleton.mp hy]
          have h3 := this.2.2
          cases m with
          | nil => exact absurd rfl em
          | cons a z => exact h3

/-- An encoded word may come behind `v`, which is read as `s` -/
def Slot (cfg : Cfg) (v s : Str) : Prop := ∀ x E, Enc cfg x E → Reads cfg (v ++ E) (s ++ x) true
/-- `_ew.decode` reads back what `_ew.encode` writes for the parts of this text -/
def Right (cfg : Cfg) (text : Str) : Prop := ∀ x E, x <:+: text → ewEncode (S "utf-8") x = .ok E → ∃ cs l ds, cfg.dec E = .ok x cs l ds
def Fine (text : Str) : Prop := ∀ c ∈ text, c < 0x110000 ∧ isSurr c = false
/-- From column k of the last line on there is something that is read on its own, with an encoded word in front -/
def EwPart (cfg : Cfg) (I : List Str) (l : Str) (k : Nat) (v s : Str) : Prop :=
  ∃ v1 s1 q e, v = v1 ++ l.drop k ∧ s = s1 ++ q ∧ k ≤ l.length ∧ Slot cfg v1 s1 ∧ Reads cfg (l.drop k) q e ∧ EndB (l.take k) ∧ Cont I (l.take k)
theorem blank1 : Blank [32] := ⟨by simp, by decide⟩
theorem enc_ok (pol : Pol) {x E : Str} (h : Enc cfg x E) : (∀ c ∈ E, okc pol c) ∧ (∀ c ∈ E, isWsp c = false) ∧ E ≠ [] := by
  obtain ⟨e, t, r, _, _, _, a⟩ := enc_word h.1 h.2.1
  refine ⟨fun c hc => ⟨by have := a c hc; omega, by have := a c hc; omega, .inr (by have := a c hc; omega)⟩, fun c hc => by have := a c hc; unfold isWsp; simp; omega, ?_⟩
  rw [r]; simp [ewWord]
theorem words_box (text : Str) (hR : Right cfg text) (hF : Fine text) (h25 : 25 ≤ pol.maxlen) : ∀ (es : List Str) (e rest : Str) (room : Nat) (I : List Str) (h v1 s1 : Str),
    Words (S "utf-8") pol.maxlen 12 room rest (e :: es) → rest <:+: text → h.length + room ≤ pol.maxlen → Box pol pre I h v1 → EndB h → Slot cfg v1 s1 →
    ∃ I' l' v', I ++ [h ++ e] ++ es.map (fun x => [32] ++ x) = I' ++ [l'] ∧ Box pol pre I' l' v' ∧ Reads cfg v' (s1 ++ rest) true ∧ EwPart cfg I' l' (if es = [] then h.length else 1) v' (s1 ++ rest) ∧ EndW l'
  | [], e, rest, room, I, h, v1, s1, hw, ht, hr, hb, he, hs => by
    obtain ⟨_, _, a, b, _⟩ := hw
    have en : Enc cfg rest e := ⟨a, fun c hc => hF c (ht.subset hc), hR _ _ ht a⟩
    obtain ⟨o1, o2, o3⟩ := enc_ok pol en
    refine ⟨I, h ++ e, v1 ++ e, by simp, box_add hb (by simp only [List.length_append]; omega) o1, hs _ _ en, ⟨v1, s1, rest, true, by simp, rfl, by simp, hs, by simpa using reads_enc0 cfg en, by simpa using he, by simpa using hb.cont⟩, endW_add _ o3 o2⟩
  | e' :: es, e, rest, room, I, h, v1, s1, hw, ht, hr, hb, he, hs => by
    obtain ⟨w, hlt, ⟨pw, _, a, b, _⟩, hw'⟩ := hw
    have wi : w <:+: text := by rw [pw]; exact (List.take_prefix _ _).isInfix.trans ht
    have en : Enc cfg w e := ⟨a, fun c hc => hF c (wi.subset hc), hR _ _ wi a⟩
    obtain ⟨o1, o2, o3⟩ := enc_ok pol en
    have b1 := box_add hb (x := e) (by simp only [List.length_append]; omega) o1
    have b2 := box_new b1 (b := [32]) (by decide) (by simp; omega) (by intro c hc; rw [List.mem_singleton.mp hc]; exact ⟨by decide, by decide, .inr (by decide)⟩)
    have sl : Slot cfg (v1 ++ e ++ [32]) (s1 ++ w) := fun x E hE => reads_enc2 (hs _ _ en) blank1 hE
    obtain ⟨I', l', v', q1, q2, q3, q4, q5⟩ := words_box text hR hF h25 es e' (rest.drop w.length) (pol.maxlen - 1) _ [32] _ _ hw' ((List.drop_suffix _ _).isInfix.trans ht) (by simp; omega) b2 ⟨[], 32, rfl, by decide⟩ sl
    have jn : s1 ++ w ++ rest.drop w.length = s1 ++ rest := by
      rw [List.append_assoc]; congr 1; conv => lhs; arg 1; rw [pw]
      exact List.take_append_drop _ _
    rw [jn] at q3 q4
    refine ⟨I', l', v', by rw [← q1]; simp, q2, q3, ?_, q5⟩
    rw [if_neg (by simp)]; simpa using q4

theorem last_app (I : List Str) (l : Str) : (I ++ [l]).getLast?.getD [] = l := by simp
theorem drop_app (I : List Str) (l : Str) : (I ++ [l]).dropLast = I := by simp
/-- `_fold_as_ew` behind its first `if`, for a text t that does not end with a blank -/
theorem tail_box (text : Str) (hR : Right cfg text) (hF : Fine text) (h25 : 25 ≤ pol.maxlen) {f : Nat} {le : Option Nat} {cs t h v1 s1 : Str} {I : List Str}
    (hcs : cs = S "us-ascii" ∨ cs = S "utf-8") (ht : t <:+: text) (tw : EndW t) (hf : t.length + 3 ≤ f) (hle : le.getD h.length = h.length) (hb : Box pol pre I h v1) (he : EndB h) (hs : Slot cfg v1 s1) :
    ∃ I' l' v' k, foldAsEwTail f pol.maxlen le true cs t (I ++ [h]) = .ok (I' ++ [l'], some k) ∧ Box pol pre I' l' v' ∧ Reads cfg v' (s1 ++ t) true ∧ EwPart cfg I' l' k v' (s1 ++ t) ∧ EndW l' := by
  obtain ⟨tm, tc, te, tn⟩ := tw
  have tne : t ≠ [] := by rw [te]; simp
  have cE : (if cs = S "us-ascii" then S "utf-8" else cs) = S "utf-8" := by rcases hcs with rfl | rfl <;> decide
  obtain ⟨⟨out, r⟩, hr⟩ := tail_ok f pol.maxlen le true cs t (I ++ [h]) (by simp) tne (by rw [List.all_eq_true]; intro c hc; simp [(hF c (ht.subset hc)).2]) (by rw [cE]; exact h25) hf
  obtain ⟨_, _, out0, nle', lo, oe, re⟩ := foldAsEwTail_spec _ _ _ _ _ _ _ _ _ (by simp) hr
  have hl : t.getLast?.getD 0 = tc := by rw [te]; simp
  rw [hl, tn] at lo oe
  simp only [cE, Bool.false_eq_true, if_false, List.append_nil, last_app, hle] at lo oe
  have o0 : out0 ≠ [] := loopOut_ne (by simp) lo
  have oo : out = out0 := by
    rw [oe]; rcases List.eq_nil_or_concat out0 with rfl | ⟨a, b, rfl⟩
    · exact absurd rfl o0
    · simp
  subst oo
  unfold LoopOut at lo
  rw [if_neg tne] at lo
  simp only [last_app, drop_app, show (S "utf-8").length + 7 = 12 from by decide] at lo
  obtain ⟨m, c, rfl, hc⟩ := he
  rw [hr]
  by_cases full : pol.maxlen ≤ (m ++ [c]).length + 12
  · obtain ⟨J, s1', jn, bx⟩ := box_steal hb hc (x := []) (by simp; omega) (by simp)
    simp only [full, decide_true, if_true, s1', List.cons_ne_nil, if_false] at lo
    obtain ⟨e, es, W, oe', ne⟩ := lo
    rw [List.append_nil] at bx
    obtain ⟨I', l', v', q1, q2, q3, q4, q5⟩ := words_box text hR hF h25 es e t _ J [c] v1 s1 W ht (by simp; omega) bx ⟨[], c, rfl, hc⟩ hs
    exact ⟨I', l', v', nle', by rw [oe', re, q1]; rfl, q2, q3, by rw [ne]; simpa using q4, q5⟩
  · simp only [full, decide_false, Bool.false_eq_true, if_false] at lo
    obtain ⟨e, es, W, oe', ne⟩ := lo
    obtain ⟨I', l', v', q1, q2, q3, q4, q5⟩ := words_box text hR hF h25 es e t _ I (m ++ [c]) v1 s1 W ht (by omega) hb ⟨m, c, rfl, hc⟩ hs
    exact ⟨I', l', v', nle', by rw [oe', re, q1]; rfl, q2, q3, by rw [ne]; exact q4, q5⟩

/-! ### The state between two words -/
def Lcs (st : WState) : Prop := st.lastCharset = some (S "us-ascii") ∨ st.lastCharset = some (S "utf-8")
/-- Behind a word: the lines I and l hold v, which is read as s -/
structure Aft (cfg : Cfg) (pol : Pol) (pre : Str) (A : Prop) (I : List Str) (l : Str) (st : WState) (v s : Str) : Prop where
  box : Box pol pre I l v
  endw : EndW l
  want : st.want = false
  blk : st.blocked = 0
  rd : Reads cfg v s st.lastWordIsEw
  ew : (st.lastEw = none ∧ st.lastWordIsEw = false) ∨ ∃ k, st.lastEw = some k ∧ Lcs st ∧ EwPart cfg I l k v s
  pl : A → v = s
/-- Behind a blank, or in front of the first word -/
structure Mid (cfg : Cfg) (pol : Pol) (pre : Str) (A : Prop) (I : List Str) (h : Str) (st : WState) (v s : Str) : Prop where
  box : Box pol pre I h v
  endb : EndB h
  want : st.want = false
  blk : st.blocked = 0
  rd : ∀ w, Word w → Reads cfg (v ++ w) (s ++ w) false
  ew : (st.lastEw = none ∧ st.lastWordIsEw = false ∧ Slot cfg v s) ∨
    (st.lastEw = none ∧ st.lastWordIsEw = true ∧ ∃ v0 s0, Blank h ∧ v = v0 ++ h ∧ s = s0 ++ h ∧ Reads cfg v0 s0 true ∧ I ≠ []) ∨
    ∃ k, st.lastEw = some k ∧ Lcs st ∧ ∃ v1 s1 q, v = v1 ++ h.drop k ∧ s = s1 ++ q ∧ k ≤ h.length ∧ Slot cfg v1 s1 ∧ (∀ w, Word w → Reads cfg (h.drop k ++ w) (q ++ w) false) ∧ EndB (h.take k) ∧ Cont I (h.take k)
  pl : A → v = s
/-- The two terminals of a text -/
def wt (w : Str) : Tok := validateXtext (VT w "utext")
def bt (b : Str) : Tok := WT b "fws"
theorem wt_form {w : Str} (h : ∀ c ∈ w, isSurr c = false) : ∃ ds, wt w = .term .val w "utext" ds ∧ (ds.any (·.cls == "UndecodableBytesDefect")) = false := by
  have : hasSurrogates w = false := by
    unfold hasSurrogates; rw [List.any_eq_false]; intro c hc; have := h c hc; unfold isSurr at this; simpa using this
  unfold wt VT validateXtext
  simp only [this, Bool.false_eq_true, if_false]
  exact ⟨_, rfl, by split <;> simp [nonPrintableDefect]⟩
theorem word_nonl {w : Str} (h : ∀ c ∈ w, c ≠ 10 ∧ c ≠ 13) : hasNl w = false := by
  unfold hasNl; rw [List.any_eq_false]; intro c hc; have := h c hc; simp; exact this
theorem blank_facts (pol : Pol) {b : Str} (h : Blank b) : hasNl b = false ∧ encodable pol.encoding b = true ∧ hasNonWsp b = false ∧ headIs isWsp b = true ∧ ∀ c ∈ b, okc pol c := by
  have a : ∀ c ∈ b, c = 32 ∨ c = 9 := fun c hc => by have := h.2 c hc; unfold isWsp at this; simpa using this
  refine ⟨word_nonl fun c hc => by have := a c hc; omega, ?_, ?_, ?_, fun c hc => ⟨by have := a c hc; omega, by have := a c hc; omega, .inr (by have := a c hc; omega)⟩⟩
  · unfold encodable; split
    · simp only [Bool.not_eq_true']; rw [List.any_eq_false]; intro c hc; have := a c hc; unfold isSurr; simp; omega
    · rw [List.all_eq_true]; intro c hc; have := a c hc; simp; omega
  · unfold hasNonWsp; rw [List.any_eq_false]; intro c hc; simp [h.2 c hc]
  · obtain ⟨n, x⟩ := h; cases b with
    | nil => exact absurd rfl n
    | cons c t => exact x c (.head _)
theorem enc_okc {w : Str} (hw : Word w) (he : encodable pol.encoding w = true) : ∀ c ∈ w, okc pol c := fun c hc => by
  refine ⟨(hw.2.2.2.2 c hc).1, (hw.2.2.2.2 c hc).2.1, ?_⟩
  cases u : pol.utf8 with
  | true => exact .inl rfl
  | false =>
    unfold Pol.encoding at he; rw [u] at he
    unfold encodable at he; rw [if_neg (by decide)] at he
    exact .inr (by simpa using List.all_eq_true.mp he c hc)
theorem hasNon {w : Str} (hw : Word w) (x : Str) : hasNonWsp (x ++ w) = true := by
  unfold hasNonWsp; rw [List.any_eq_true]
  obtain ⟨c, t, r⟩ := List.exists_cons_of_ne_nil hw.1
  exact ⟨c, by rw [r]; simp, by simp [hw.2.1 c (by rw [r]; simp)]⟩

/-- A blank behind a word: on the line, or at the start of the next one -/
theorem step_b {A : Prop} {I : List Str} {l v s b : Str} {st : WState} (h : Aft cfg pol pre A I l st v s) (hb : Blank b) (hl : b.length + 1 ≤ pol.maxlen) (n : Nat) (parts : List Item) :
    ∃ I' h' st', refoldWith cfg pol (n + 2) (.t (bt b) :: parts) (I ++ [l]) st = refoldWith cfg pol n parts (I' ++ [h']) st' ∧ Mid cfg pol pre A I' h' st' (v ++ b) (s ++ b) := by
  obtain ⟨nl, en, nw, hd, oc⟩ := blank_facts pol hb
  have rd : ∀ w, Word w → Reads cfg (v ++ b ++ w) (s ++ b ++ w) false := fun w hw => reads_word h.rd hb hw
  rw [step_plain cfg pol (n + 1) (bt b) parts _ st (by simp [bt, WT, Tok.ty]) ⟨h.want, by unfold wantOf; simpa [bt, WT, Tok.ty, Tok.hasTy, Tok.str] using nl, en⟩]
  by_cases fit : b.length + l.length ≤ pol.maxlen
  · rw [tail_fit cfg pol n (bt b) parts _ st (by simp) (by simpa [bt, WT, Tok.str] using fit)]
    simp only [last_app, drop_app]
    refine ⟨I, l ++ b, _, rfl, box_add h.box (by simp; omega) oc, endB_add _ hb, h.want, h.blk, rd, ?_, fun a => by rw [h.pl a]⟩
    have wv : (st.lastWordIsEw && !hasNonWsp b) = st.lastWordIsEw := by rw [nw]; simp
    show (st.lastEw = none ∧ (st.lastWordIsEw && !hasNonWsp b) = false ∧ _) ∨ _
    rw [wv]
    rcases h.ew with ⟨a, c⟩ | ⟨k, a, c, v1, s1, q, e, r1, r2, r3, r4, r5, r6, r7⟩
    · exact .inl ⟨a, c, fun x E hE => reads_enc (by have := h.rd; rwa [c] at this) hb hE⟩
    · refine .inr (.inr ⟨k, a, c, v1, s1, q ++ b, ?_, ?_, by simp; omega, r4, fun w hw => ?_, ?_, ?_⟩)
      · rw [List.drop_append_of_le_length r3, ← List.append_assoc, ← r1]
      · rw [r2]; simp
      · rw [List.drop_append_of_le_length r3]; exact reads_word r5 hb hw
      · rw [List.take_append_of_le_length r3]; exact r6
      · rw [List.take_append_of_le_length r3]; exact r7
  · obtain ⟨m, c, lm, nc⟩ := h.endw
    have ste : steal (I ++ [l]) = ([], I ++ [l]) := by rw [lm]; simp [steal, nc]
    rw [tail_newline cfg pol n (bt b) parts _ st (by simp) (by simp only [last_app]; show _ < b.length + _; omega) (by simp [bt, WT, Tok.synBreak]) hl (.inr (by
      show pure (headIs isWsp b) = _; rw [hd]; rfl))]
    rw [ste]
    refine ⟨I ++ [l], b, _, rfl, box_new h.box hd (by omega) oc, by simpa using endB_add [] hb, h.want, h.blk, rd, ?_, fun a => by rw [h.pl a]⟩
    have wv : (st.lastWordIsEw && !hasNonWsp ([] ++ b)) = st.lastWordIsEw := by rw [List.nil_append, nw]; simp
    show ((none : Option Nat) = none ∧ (st.lastWordIsEw && !hasNonWsp ([] ++ b)) = false ∧ _) ∨ ((none : Option Nat) = none ∧ (st.lastWordIsEw && !hasNonWsp ([] ++ b)) = true ∧ _) ∨ _
    rw [wv]
    cases c : st.lastWordIsEw with
    | false => exact .inl ⟨rfl, rfl, fun x E hE => reads_enc (by have := h.rd; rwa [c] at this) hb hE⟩
    | true => exact .inr (.inl ⟨rfl, rfl, v, s, hb, rfl, rfl, by have := h.rd; rwa [c] at this, by simp⟩)

theorem box_cut {I : List Str} {h v1 : Str} {k : Nat} (b : Box pol pre I h (v1 ++ h.drop k)) (c : Cont I (h.take k)) : Box pol pre I (h.take k) v1 := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, c⟩
  · have := b.flat
    rw [← List.append_assoc] at this
    conv at this => lhs; arg 2; rw [← List.take_append_drop k h]
    rw [← List.append_assoc] at this
    exact List.append_cancel_right this
  · rcases List.mem_append.mp hx with hx | hx
    · exact b.len x (List.mem_append_left _ hx)
    · have := b.len h (by simp); rw [List.mem_singleton.mp hx]; simp; omega
  · refine b.chars x ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_of_mem_take hx)
theorem rstrip_blank {b : Str} (h : ∀ c ∈ b, isWsp c = true) : rstripWsp b = [] := by
  unfold rstripWsp; rw [dropWhile_all (fun c hc => h c (List.mem_reverse.mp hc))]; rfl
/-- `_fold_as_ew` for a word behind a blank -/
theorem enc_box {A : Prop} (text : Str) (hR : Right cfg text) (hF : Fine text) (h25 : 25 ≤ pol.maxlen) {I : List Str} {h v s w cs : Str} {st : WState} (m : Mid cfg pol pre A I h st v s) (hw : Word w)
    (ht : s ++ w <:+: text) (hcs : cs = S "us-ascii" ∨ cs = S "utf-8") {f : Nat} (hf : pol.maxlen + text.length + 3 ≤ f) :
    ∃ I' l' v' k, foldAsEw cfg f w (I ++ [h]) pol.maxlen st.lastEw true cs st.lastWordIsEw = .ok (I' ++ [l'], some k) ∧ Box pol pre I' l' v' ∧ Reads cfg v' (s ++ w) true ∧ EwPart cfg I' l' k v' (s ++ w) ∧ EndW l' := by
  have tl := ht.length_le; simp only [List.length_append] at tl
  have hl : h.length ≤ pol.maxlen := m.box.len h (by simp)
  rcases m.ew with ⟨a, c, sl⟩ | ⟨a, c, v0, s0, hb, r1, r2, r3, r4⟩ | ⟨k, a, c, v1, s1, q, r1, r2, r3, r4, r5, r6, r7⟩
  · rw [a, c, foldAsEw_plain _ _ _ _ _ _ _ _ _ (.inl rfl)]
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hw.1
    rw [plain_other _ _ _ _ (hw.2.1 x (.head _))]
    exact tail_box text hR hF h25 hcs (le := none) (f := f) (t := x :: t) ((List.suffix_append s _).isInfix.trans ht) (by simpa using endW_add [] hw.1 hw.2.1) (by omega) rfl m.box m.endb sl
  · rw [a, c, foldAsEw_plain _ _ _ _ _ _ _ _ _ (.inl rfl), plain_lwe _ _ _ (by simp)]
    simp only [last_app, drop_app, rstrip_blank hb.2, List.length_nil, List.drop_zero, if_neg hb.1, List.nil_append]
    have bx : Box pol pre I [32] (v0 ++ [32]) := by
      have b := m.box; rw [r1] at b
      have fl := b.flat
      rw [← List.append_assoc] at fl
      refine ⟨by rw [List.append_cancel_right fl]; simp, fun x hx => ?_, fun x hx => ?_, ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact b.len x (List.mem_append_left _ hx)
        · rw [List.mem_singleton.mp hx]; simp; omega
      · rcases List.mem_append.mp hx with hx | hx
        · exact b.chars x (List.mem_append_left _ hx)
        · rw [List.mem_singleton.mp hx]; exact ⟨by decide, by decide, .inr (by decide)⟩
      · have := b.cont
        cases I with
        | nil => exact absurd rfl r4
        | cons i r => exact ⟨this.1, this.2.1, by decide⟩
    subst r2
    obtain ⟨I', l', v', k, q1, q2, q3, q4, q5⟩ := tail_box text hR hF h25 (le := none) hcs (t := h ++ w) (by rw [List.append_assoc] at ht; exact (List.suffix_append s0 _).isInfix.trans ht) (endW_add _ hw.1 hw.2.1) (f := f) (by simp at tl ⊢; omega) rfl bx ⟨[], 32, rfl, by decide⟩ (fun x E hE => reads_enc2 r3 blank1 hE)
    rw [← List.append_assoc] at q3 q4
    exact ⟨I', l', v', k, q1, q2, q3, q4, q5⟩
  · rw [a, foldAsEw_comb _ _ _ _ _ _ _ _ (by simp)]
    simp only [last_app, drop_app]
    have dl : (h.drop k ++ w).length < f := by simp; omega
    obtain ⟨u, g, us⟩ := reads_done (r5 w hw) f dl
    rw [g]
    simp only [us]
    subst r2
    obtain ⟨I', l', v', k', q1, q2, q3, q4, q5⟩ := tail_box text hR hF h25 (le := some k) hcs (t := q ++ w) (by rw [List.append_assoc] at ht; exact (List.suffix_append s1 _).isInfix.trans ht) (endW_add _ hw.1 hw.2.1) (f := f) (by simp at tl ⊢; omega) (by simp; omega) (box_cut (by rw [← r1]; exact m.box) r7) r6 r4
    rw [← List.append_assoc] at q3 q4
    exact ⟨I', l', v', k', q1, q2, q3, q4, q5⟩
theorem lcs_keep {st : WState} {cs : Str} (hcs : cs = S "us-ascii" ∨ cs = S "utf-8") (h : st.lastEw = none ∨ Lcs st) :
    (if st.lastEw.isSome && some cs != st.lastCharset && (st.lastCharset == some (S "unknown-8bit") || st.lastCharset == some (S "utf-8") && cs != S "us-ascii") then none else st.lastEw) = st.lastEw := by
  rcases h with h | h | h
  · rw [h]; simp
  · rw [h]; rw [if_neg]; have a : (some (S "us-ascii") == some (S "unknown-8bit")) = false := by decide
    have b : (some (S "us-ascii") == some (S "utf-8")) = false := by decide
    rw [a, b]; simp
  · rw [h]; rw [if_neg]; have a : (some (S "utf-8") == some (S "unknown-8bit")) = false := by decide
    rw [a]; rcases hcs with rfl | rfl
    · simp
    · simp
/-- A word: on the line, at the start of the next one, or in encoded words -/
theorem step_w {A : Prop} (text : Str) (hR : Right cfg text) (hF : Fine text) (h25 : 25 ≤ pol.maxlen) {I : List Str} {h v s w : Str} {st : WState} (m : Mid cfg pol pre A I h st v s) (hw : Word w)
    (ht : s ++ w <:+: text) (hA : A → encodable pol.encoding w = true ∧ w.length + 1 ≤ pol.maxlen) (n : Nat) (hn : pol.maxlen + text.length + 3 ≤ n) (parts : List Item) :
    ∃ j I' l' v' st', j ≤ 3 ∧ refoldWith cfg pol (n + 4) (.t (wt w) :: parts) (I ++ [h]) st = refoldWith cfg pol (n + j) parts (I' ++ [l']) st' ∧ Aft cfg pol pre A I' l' st' v' (s ++ w) := by
  obtain ⟨ds, wf, nd⟩ := wt_form fun c hc => (hw.2.2.2.2 c hc).2.2.1
  have nl : hasNl w = false := word_nonl fun c hc => ⟨(hw.2.2.2.2 c hc).1, (hw.2.2.2.2 c hc).2.1⟩
  have str : (wt w).str = w := by rw [wf]; rfl
  have wo : wantOf (wt w) = false := by rw [wf]; unfold wantOf; simp [Tok.ty, Tok.hasTy, Tok.str]; exact nl
  have ty : (wt w).ty ≠ "mime-parameters" := by rw [wf]; simp [Tok.ty]
  obtain ⟨cs, hcs, ce⟩ : ∃ cs, (cs = S "us-ascii" ∨ cs = S "utf-8") ∧ charsetOf pol (wt w) = cs := by
    refine ⟨_, ?_, rfl⟩
    have un : undecodable (wt w) = false := by rw [wf]; unfold undecodable Tok.allDefects; exact nd
    unfold charsetOf; rw [un]; unfold Pol.encoding
    simp only [Bool.false_eq_true, if_false]
    cases pol.utf8 <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split <;> first | exact .inl rfl | exact .inr rfl
  have lk := lcs_keep (st := st) hcs (by
    rcases m.ew with h | h | ⟨_, _, h, _⟩
    · exact .inl h.1
    · exact .inl h.1
    · exact .inr h)
  have go : ∀ N, pol.maxlen + text.length + 3 ≤ N → ∀ st2 : WState, st2 = { st with want := st2.want } → (encodable pol.encoding w = false ∨ pol.maxlen < w.length + 1) → ∃ I' l' v' st', wantArm cfg pol N (wt w) cs parts (I ++ [h]) st2 = refoldWith cfg pol N parts (I' ++ [l']) st' ∧ Aft cfg pol pre A I' l' st' v' (s ++ w) := fun N hN st2 e2 bad => by
    obtain ⟨I', l', v', k, q1, q2, q3, q4, q5⟩ := enc_box text hR hF h25 m hw ht hcs hN
    have lc : Lcs { st2 with lastEw := some k, lastWordIsEw := true, lastCharset := some cs, want := false } := by
      unfold Lcs; rcases hcs with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    have pl : A → v' = s ++ w := fun a => by
      have := hA a
      rcases bad with b | b
      · rw [this.1] at b; cases b
      · omega
    refine ⟨I', l', v', { st2 with lastEw := some k, lastWordIsEw := true, lastCharset := some cs, want := false }, ?_, q2, q5, rfl, by rw [e2]; exact m.blk, q3, .inr ⟨k, rfl, lc, q4⟩, pl⟩
    have x1 : st2.lastEw = st.lastEw := by rw [e2]
    have x2 : st2.lastCharset = st.lastCharset := by rw [e2]
    have x3 : st2.lastWordIsEw = st.lastWordIsEw := by rw [e2]
    unfold wantArm
    rw [str, x1, x2, x3, wf]
    dsimp only
    rw [lk, show (Tok.term .val w "utext" ds).asEw = true from rfl, show (Tok.term .val w "utext" ds).ewCombine = true from rfl, q1]
    rfl
  by_cases en : encodable pol.encoding w = true
  · rw [step_plain cfg pol (n + 3) (wt w) parts _ st ty ⟨m.want, wo, by rw [str]; exact en⟩]
    have oc := enc_okc hw en
    by_cases fit : w.length + h.length ≤ pol.maxlen
    · rw [tail_fit cfg pol (n + 2) (wt w) parts _ st (by simp) (by simpa [str] using fit)]
      simp only [last_app, drop_app, str]
      have wv : (st.lastWordIsEw && !hasNonWsp w) = false := by have := hasNon hw []; rw [List.nil_append] at this; rw [this]; simp
      refine ⟨2, I, h ++ w, v ++ w, _, by omega, rfl, box_add m.box (by simp; omega) oc, endW_add _ hw.1 hw.2.1, m.want, m.blk, ?_, ?_, fun a => by rw [m.pl a]⟩
      · show Reads cfg _ _ (st.lastWordIsEw && !hasNonWsp w); rw [wv]; exact m.rd w hw
      · rcases m.ew with ⟨a, c, _⟩ | ⟨a, c, _⟩ | ⟨k, a, c, v1, s1, q, r1, r2, r3, r4, r5, r6, r7⟩
        · exact .inl ⟨a, wv⟩
        · exact .inl ⟨a, wv⟩
        · refine .inr ⟨k, a, c, v1, s1, q ++ w, false, ?_, by rw [r2]; simp, by simp; omega, r4, ?_, ?_, ?_⟩
          · rw [List.drop_append_of_le_length r3, ← List.append_assoc, ← r1]
          · rw [List.drop_append_of_le_length r3]; exact r5 w hw
          · rw [List.take_append_of_le_length r3]; exact r6
          · rw [List.take_append_of_le_length r3]; exact r7
    · obtain ⟨x, c, hx, wc⟩ := m.endb
      by_cases own : w.length + 1 ≤ pol.maxlen
      · obtain ⟨J, s1, jn, bx⟩ := box_steal (by rw [← hx]; exact m.box) wc (x := w) (by simpa using own) oc
        rw [← hx] at s1
        rw [tail_newline cfg pol (n + 2) (wt w) parts _ st (by simp) (by simp only [last_app, str]; omega) (by rw [wf]; rfl) (by rw [str]; exact own) (.inl (by rw [s1]; simp))]
        rw [s1, str]
        have wv : (st.lastWordIsEw && !hasNonWsp ([c] ++ w)) = false := by rw [hasNon hw]; simp
        refine ⟨2, J, c :: w, v ++ w, _, by omega, rfl, bx, by simpa using endW_add [c] hw.1 hw.2.1, m.want, m.blk, ?_, .inl ⟨rfl, wv⟩, fun a => by rw [m.pl a]⟩
        show Reads cfg _ _ (st.lastWordIsEw && !hasNonWsp ([c] ++ w)); rw [wv]; exact m.rd w hw
      · rw [tail_noroom cfg pol (n + 2) (wt w) parts _ st (by simp) ⟨by simp only [last_app, str]; omega, .inr (.inl (by rw [str]; omega))⟩]
        have : tailRest cfg pol (n + 2) (wt w) (wt w).str parts (I ++ [h]) st = refoldWith cfg pol (n + 2) (.t (wt w) :: parts) (I ++ [h]) { st with want := true } := by
          rw [wf]; unfold tailRest; dsimp only
          rw [show (Tok.term .val w "utext" ds).asEw = true from rfl, m.blk]; rfl
        rw [this, refoldWith_step cfg pol (n + 1) _ _ _ _ ty, if_pos (by unfold wantFull; simp [m.blk]), ce]
        obtain ⟨I', l', v', st', e1, e2⟩ := go (n + 1) (by omega) { st with want := true } rfl (.inr (by omega))
        exact ⟨1, I', l', v', st', by omega, e1, e2⟩
  · rw [refoldWith_step cfg pol (n + 3) _ _ _ _ ty, if_pos (by unfold wantFull; rw [str]; simp [m.blk, en]), ce]
    obtain ⟨I', l', v', st', e1, e2⟩ := go (n + 3) (by omega) st (by cases st; rfl) (.inl (by simpa using en))
    exact ⟨3, I', l', v', st', by omega, e1, e2⟩

/-- The text of blanks and words -/
def tail_ (r : List (Str × Str)) : Str := r.flatMap fun p => p.1 ++ p.2
def tparts (r : List (Str × Str)) : List Tok := r.flatMap fun p => [bt p.1, wt p.2]
theorem loop {A : Prop} (text : Str) (hR : Right cfg text) (hF : Fine text) (h25 : 25 ≤ pol.maxlen) : ∀ (r : List (Str × Str)) (n : Nat) (I : List Str) (l v s : Str) (st : WState), Aft cfg pol pre A I l st v s →
    (∀ p ∈ r, Blank p.1 ∧ p.1.length + 1 ≤ pol.maxlen ∧ Word p.2 ∧ (A → encodable pol.encoding p.2 = true ∧ p.2.length + 1 ≤ pol.maxlen)) → s ++ tail_ r = text → pol.maxlen + text.length + 6 * r.length + 4 ≤ n →
    ∃ I' l' v' e, refoldWith cfg pol n ((tparts r).map .t) (I ++ [l]) st = .ok (I' ++ [l']) ∧ Box pol pre I' l' v' ∧ Reads cfg v' text e ∧ (A → v' = text)
  | [], n, I, l, v, s, st, h, _, ht, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [tail_, List.flatMap_nil, List.append_nil] at ht; subst ht
    exact ⟨I, l, v, _, by simp [tparts, refoldWith]; rfl, h.box, h.rd, h.pl⟩
  | (b, w) :: r, n, I, l, v, s, st, h, hr, ht, hn => by
    obtain ⟨hb, bl, hw, wA⟩ := hr _ (.head _)
    simp only [List.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 + 2 := ⟨n - 6, by omega⟩
    have pe : (tparts ((b, w) :: r)).map Item.t = .t (bt b) :: .t (wt w) :: (tparts r).map .t := by simp [tparts]
    have te : s ++ b ++ w ++ tail_ r = text := by rw [← ht]; simp [tail_]
    rw [pe]
    obtain ⟨I1, h1, st1, e1, m1⟩ := step_b h hb bl (m + 4) (.t (wt w) :: (tparts r).map .t)
    obtain ⟨j, I2, l2, v2, st2, hj, e2, m2⟩ := step_w text hR hF h25 m1 hw (by rw [← te]; exact (List.prefix_append _ _).isInfix) wA m (by omega) ((tparts r).map .t)
    rw [e1, e2]
    exact loop text hR hF h25 r (m + j) I2 l2 v2 _ st2 m2 (fun p hp => hr p (.tail _ hp)) te (by omega)
end PyLean.TextLibs.Email.Fr
