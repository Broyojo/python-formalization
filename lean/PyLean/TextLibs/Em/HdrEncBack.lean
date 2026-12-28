import PyLean.TextLibs.Em.HdrEncLaw

/-! `Header.encode` loses nothing: the lines of a us-ascii text are the text, and `decode_header` reads an encoded text back; and wrong functions -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Enc

open PyLean PyLean.TextLibs.Em PyLean.TextLibs.Em.Dec
open PyLean.TextLibs.Binascii
open PyLean.UnicodeObj (isSpace isLinebreak)

/-- One chunk of text without a line break in a charset that is not encoded: the lines put together are the text, or a blank and the text, which only is so if the first part does not fit behind the name of the header -/
def KeepsText (f : Args → Res) : Prop := ∀ (a : Args) (t : Str) (c : Cset), a.chunks = [(t, c)] → c.henc = none → linesT t = [t] →
  ∃ ls : List Str, (ls.flatten = t ∨ a.headerlen ≠ 0 ∧ ls.flatten = 32 :: t) ∧ f a = ([(t, c)], if embedded (joinT a.linesep ls) = true then .error (.embedded (joinT a.linesep ls)) else .ok (joinT a.linesep ls))
/-- What is asked of a charset: `_encode` works on the text, the bytes of a text are those of its parts in a row, its name has no `?`, no line break and no upper case, and the output charset has the name of the codec -/
def Plain (c : Cset) (t : Str) : Prop := c.bad t = none ∧ (∀ x y, c.enc (x ++ y) = c.enc x ++ c.enc y) ∧ (∀ x, c.enc x = [] ↔ x = []) ∧ (∀ x, Oct (c.enc x)) ∧ CsOk c.codec ∧ c.out = c.codec ∧ c.encOut = c.enc
/-- One chunk of text without a line break in a charset that is encoded, with any limit and any header name: `decode_header` gives the bytes of the text and the charset. The white space of the later lines is blanks and tabs, at least one. -/
def GivesBack (f : Args → Res) : Prop := ∀ (a : Args) (t : Str) (c : Cset), a.chunks = [(t, c)] → c.henc ≠ none → linesT t = [t] → Plain c t → a.linesep = [10] → a.ws ≠ [] → (∀ x ∈ a.ws, isF x = true) →
  ∃ v, f a = ([(t, c)], .ok v) ∧ ∀ codec, decodeHeader codec (.text v) = .ok [(.bytes (some (c.enc t)), some c.codec)]

/-! ### us-ascii -/
theorem curT_append (a b) : curT (a ++ b) = curT a ++ curT b := List.flatMap_append ..
theorem newline_trans (s : Fmt) : (s.push [32] []).newline.lines.flatten = s.lines.flatten ++ curT s.cur := by
  unfold Fmt.newline Fmt.push; dsimp only
  have e : (s.cur ++ [(([32] : Str), ([] : Str))]).getLast? = some ([32], []) := by simp
  simp only [e, if_true, List.dropLast_concat]
  split
  · split
    · next h =>
      obtain ⟨_, _, h⟩ := h
      rcases List.eq_nil_or_concat s.lines with e | ⟨m, z, e⟩
      · exact absurd e h
      · rw [e, List.concat_eq_append, List.dropLast_concat]; simp
    · simp
  · next h => have : curT s.cur = [] := List.eq_nil_of_length_eq_zero (by omega)
              simp [this]
def flat (s : Fmt) : Str := s.lines.flatten ++ curT s.cur
def Inv (h0 : Nat) (s : Fmt) (d : Str) : Prop := (flat s = d ∨ s.init = 0 ∧ h0 ≠ 0 ∧ flat s = 32 :: d) ∧ (s.init ≠ 0 → s.lines = [] ∧ h0 ≠ 0)
theorem flat_push (s : Fmt) (w t) : flat (s.push w t) = flat s ++ w ++ t := by simp [flat, Fmt.push, curT, List.append_assoc]
theorem put_inv {h0 k s w t s' d} (h : Put k s w t s') (hi : Inv h0 s d) (h1 : w = [] → d = []) (h2 : ∀ q ∈ s.cur, q.2 ≠ []) : Inv h0 s' (d ++ w ++ t) := by
  have p : Inv h0 (s.push w t) (d ++ w ++ t) := by
    refine ⟨?_, hi.2⟩; rw [flat_push]
    rcases hi.1 with e | ⟨a, b, e⟩
    · left; rw [e]
    · right; exact ⟨a, b, by rw [e]; rfl⟩
  cases h with
  | fits _ => exact p
  | long _ _ _ => exact p
  | cut i _ _ =>
    have e : flat ⟨s.lines ++ [curT ((s.push w t).cur.take i)], (s.push w t).cur.drop i, 0⟩ = flat (s.push w t) := by
      show (s.lines ++ [curT ((s.push w t).cur.take i)]).flatten ++ curT ((s.push w t).cur.drop i) = s.lines.flatten ++ curT (s.push w t).cur
      rw [List.flatten_append, List.append_assoc]; congr 1
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [← curT_append, List.take_append_drop]
    refine ⟨?_, fun h => absurd rfl h⟩
    rcases p.1 with q | ⟨a, b, q⟩
    · left; rw [e, q]
    · right; exact ⟨rfl, b, by rw [e, q]⟩
  | below _ _ hz =>
    obtain ⟨l0, hh⟩ := hi.2 hz
    have hd : curT s.cur = d := by rcases hi.1 with e | ⟨a, _⟩; simpa [flat, l0] using e; exact absurd a hz
    have nl : s.newline.lines = [curT s.cur] := by
      unfold Fmt.newline; dsimp only
      have : s.cur.getLast? ≠ some ([32], []) := fun e => h2 _ (List.mem_of_getLast? e) rfl
      rw [if_neg this, if_pos (by omega), if_neg (by simp [hz]), l0]; rfl
    rw [push_newline, nl]
    refine ⟨?_, fun h => absurd rfl h⟩
    by_cases hw : w = []
    · right; rw [if_pos hw]; refine ⟨rfl, hh, ?_⟩; simp [flat, curT, hd, h1 hw, hw]
      have := h1 hw; subst this; simpa [curT] using hd
    · left; rw [if_neg hw]; simp only [flat, List.flatten_cons, List.flatten_nil, List.append_nil, hd]; simp [curT]
theorem put_cur {k s w t s'} (h : Put k s w t s') (ht : t ≠ []) (h2 : ∀ q ∈ s.cur, q.2 ≠ []) : ∀ q ∈ s'.cur, q.2 ≠ [] := by
  have p : ∀ q ∈ (s.push w t).cur, q.2 ≠ [] := by
    intro q hq; rcases List.mem_append.1 hq with h | h
    · exact h2 q h
    · rw [List.mem_singleton.1 h]; exact ht
  cases h with
  | fits _ => exact p
  | long _ _ _ => exact p
  | cut i _ _ => exact fun q hq => p q (List.mem_of_mem_drop hq)
  | below _ _ _ => intro q hq; rw [push_newline] at hq; rw [List.mem_singleton.1 hq]; exact ht
theorem puts_inv {h0 k t l} (hp : Pieces t l) : ∀ {s s' d}, Puts k s l s' → Inv h0 s d → (d = [] ∨ ∀ x, t.head? = some x → isF x = true) → (t = [] ∨ ∀ q ∈ s.cur, q.2 ≠ []) → Inv h0 s' (d ++ t) := by
  induction hp with
  | nil => intro s s' d h hi _ _; cases h; simpa using hi
  | cons w p r l h1 h2 h3 h4 _ ih =>
    intro s s' d h hi hd hc
    cases h with
    | cons _ _ _ s1 _ _ hput hrest =>
      have c0 : ∀ q ∈ s.cur, q.2 ≠ [] := by rcases hc with e | h; exact absurd (List.append_eq_nil_iff.1 e).1 h3; exact h
      have w0 : w = [] → d = [] := by
        rintro rfl; rcases hd with h | h
        · exact h
        · cases p with
          | nil => exact absurd rfl h3
          | cons y p => have := h y rfl; rw [h2 y (.head _)] at this; cases this
      have := ih hrest (put_inv hput hi w0 c0) (by
        rcases h4 with rfl | ⟨_, x, hx, hf⟩
        · right; simp
        · right; intro y hy; rw [hx] at hy; cases hy; exact hf) (by
        rcases h4 with rfl | ⟨hp0, _⟩
        · exact .inl rfl
        · exact .inr (put_cur hput hp0 c0))
      simpa using this
theorem single {a : Args} {t : Str} {c : Cset} (h : a.chunks = [(t, c)]) (hl : linesT t = [t]) {s} (hs : feed (confOf a) ⟨[], [], a.headerlen⟩ [] t c = .ok s) :
    headerEncode a = ([(t, c)], if embedded (joinT a.linesep (s.push [32] []).newline.lines) = true then .error (.embedded (joinT a.linesep (s.push [32] []).newline.lines)) else .ok (joinT a.linesep (s.push [32] []).newline.lines)) := by
  have n : normalize a.chunks = [(t, c)] := by rw [h]; rfl
  unfold headerEncode; dsimp only; rw [n]
  have : chunkLoop (confOf a) none ⟨[], [], a.headerlen⟩ [(t, c)] = .ok s := by
    rw [chunkLoop, step_none, chunk_ok (.one t c t hl), runF]; dsimp only; rw [hs]; rfl
  rw [this]; rfl
theorem keepsText_proven : KeepsText headerEncode := by
  intro a t c h hc hl
  obtain ⟨l, hp⟩ := pieces_ex _ t (Nat.le_refl _)
  obtain ⟨s, hs⟩ := puts_ex (confOf a) l ⟨[], [], a.headerlen⟩
  have f : feed (confOf a) ⟨[], [], a.headerlen⟩ [] t c = .ok s := by
    unfold feed; rw [if_pos hc, asciiSplit, List.nil_append, pieces_ok hp _ (Nat.lt_succ_self _), puts_ok hs]
  refine ⟨_, ?_, single h hl f⟩
  have := puts_inv (h0 := a.headerlen) (d := []) hp hs ⟨.inl rfl, fun h => ⟨rfl, h⟩⟩ (.inl rfl) (.inr (by simp))
  rw [newline_trans]
  rcases this.1 with e | ⟨_, h0, e⟩
  · left; simpa [flat] using e
  · right; exact ⟨h0, by simpa [flat] using e⟩

/-! ### Encoded words -/
theorem pay_len (q : Bool) {b : List Nat} (h : Oct b) : (payOf q b).length = hLen q b := by
  cases q
  · show (one64 b).length = _; rw [one64, b2aLength_proven b h]; simp [hLen] <;> omega
  · rfl
theorem word_len (q : Bool) (c : Str) {b : List Nat} (h : Oct b) (hb : b ≠ []) : (word q c b).length = hLen q b + c.length + 7 := by
  rw [word, if_neg hb, ← pay_len q h]; simp [Dec.wordOf]; omega
/-- Texts that begin with an encoded word, perhaps behind white space, or with a line feed and white space -/
theorem back_plain (codec) (b : Str) (hb : ∀ x ∈ b, isSpace x = true ∧ isLinebreak x = false ∧ x ≠ 13) (q : Bool) (c : Str) (d : List Nat) (l : List Item) (R) (hd : Oct d) (hc : CsOk c) (hl : ∀ i ∈ l, Good i)
    (hR : Runs ((d, some c) :: l.map fun i => (i.2.2.2, some i.2.2.1)) R) : decodeHeader codec (.text (b ++ wordOf q c d ++ itemsText l)) = .ok (R.map fun q => (.bytes (some q.1), q.2)) := by
  obtain ⟨a, b', h1, h2, h3⟩ := items_read l hl
  have E := word_ew q hc hd ((linesT (itemsText l)).headD [])
  have ln := lines_put (itemsText l) (b ++ wordOf q c d) (by simp [Dec.wordOf]) (fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · exact (hb x h).2
    · exact word_plain q hc hd x h)
  have L := Line.word true b _ c _ _ _ a (blank_clear (fun x hx => (hb x hx).1) _) E h1
  have st : Email.lstrip b = [] := by unfold Email.lstrip; exact dw_nil _ fun x hx => (hb x hx).1
  rw [hc.2.2, if_pos rfl, st] at L
  refine read_ok codec (.ok ((ewW q c d :: a) ++ b') _ R ⟨b, _, _, _, _, _, List.append_assoc .., word_ew q hc hd (itemsText l)⟩ ?_ ?_ hR)
  · rw [ln]; refine .cons _ _ _ _ ?_ h2; rw [List.append_assoc]; exact L
  · rw [List.cons_append, h3, kept, if_neg (by simp)]
    show decodeAll (ewW q c d :: kept true _) = _
    rw [kept_items l hl, decodeAll, dec_item q c hd]; simp only [dec_items l hl]; rfl
theorem back_nl (codec) (b : Str) (hb : ∀ x ∈ b, isSpace x = true ∧ isLinebreak x = false ∧ x ≠ 13) (q : Bool) (c : Str) (d : List Nat) (l : List Item) (R) (hd : Oct d) (hc : CsOk c) (hl : ∀ i ∈ l, Good i)
    (hR : Runs ((d, some c) :: l.map fun i => (i.2.2.2, some i.2.2.1)) R) : decodeHeader codec (.text (10 :: (b ++ wordOf q c d ++ itemsText l))) = .ok (R.map fun q => (.bytes (some q.1), q.2)) := by
  obtain ⟨a, b', h1, h2, h3⟩ := items_read l hl
  have E := word_ew q hc hd ((linesT (itemsText l)).headD [])
  have ln := lines_put (itemsText l) (b ++ wordOf q c d) (by simp [Dec.wordOf]) (fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · exact (hb x h).2
    · exact word_plain q hc hd x h)
  have L := Line.word true b _ c _ _ _ a (blank_clear (fun x hx => (hb x hx).1) _) E h1
  have st : Email.lstrip b = [] := by unfold Email.lstrip; exact dw_nil _ fun x hx => (hb x hx).1
  rw [hc.2.2, if_pos rfl, st] at L
  refine read_ok codec (.ok ([] ++ ((ewW q c d :: a) ++ b')) _ R ⟨10 :: b, _, _, _, _, _, by simp, word_ew q hc hd (itemsText l)⟩ ?_ ?_ hR)
  · rw [linesT.eq_3 _ _ (fun t' h => absurd h (by decide)), if_pos (by decide +kernel), ln]
    refine .cons _ _ _ _ (.last true [] fun a b e n => absurd (List.append_eq_nil_iff.1 e.symm).2 n) (.cons _ _ _ _ ?_ h2); rw [List.append_assoc]; exact L
  · rw [List.nil_append, List.cons_append, h3, kept, if_neg (by simp)]
    show decodeAll (ewW q c d :: kept true _) = _
    rw [kept_items l hl, decodeAll, dec_item q c hd]; simp only [dec_items l hl]; rfl
theorem isF_ok {x : Nat} (h : isF x = true) : isSpace x = true ∧ isLinebreak x = false ∧ x ≠ 13 := by
  have : x = 32 ∨ x = 9 := by simpa [isF] using h
  rcases this with rfl | rfl <;> decide +kernel
theorem join_flat (c : Str) : ∀ l : List (List Nat), join (some c) l = l.flatten
  | [] => rfl
  | [a] => by simp [join]
  | a :: b :: l => by rw [join, join_flat c (b :: l)] <;> simp
theorem enc_flat {c : Cset} {t} (h : Plain c t) : ∀ l : List Str, c.enc l.flatten = (l.map c.enc).flatten
  | [] => (h.2.2.1 []).2 rfl
  | x :: l => by rw [List.flatten_cons, h.2.1, enc_flat h l]; rfl
theorem parts_flat {size room j a t l} (h : Parts size room j a t l) : l.flatten = a ++ t := by
  induction h with
  | last => simp
  | more j a p c r l _ _ ih => rw [List.flatten_cons, ih]; simp
theorem parts_tail {size room j a t l} (h : Parts size room j a t l) : (a ≠ [] → ∀ x ∈ l, x ≠ []) ∧ ∀ x ∈ l.tail, x ≠ [] := by
  induction h with
  | last j a p _ => exact ⟨fun h x hx => by rw [List.mem_singleton.1 hx]; simp [h], by simp⟩
  | more j a p c r l _ _ ih =>
    have := ih.1 (by simp)
    exact ⟨fun h x hx => by rcases List.mem_cons.1 hx with rfl | hx; simp [h]; exact this x hx, this⟩
theorem parts_first {size room t a l} (h : Parts size room 0 [] t (a :: l)) (ha : a ≠ []) : (size a : Int) ≤ room 0 := by
  cases h with
  | last _ _ _ h => simpa using h.1 t [] (by simp) (by simpa using ha)
  | more _ _ p c r _ h _ => exact h.1 p [] (by simp) ha
def itemOf (ws : Str) (q : Bool) (c : Cset) (x : Str) : Item := (10 :: ws, q, c.codec, c.enc x)
theorem join_items {ws q} {c : Cset} : ∀ (l : List Str) (u : Str), (∀ x ∈ l, c.enc x ≠ []) → joinT [10] (u :: l.map fun x => ws ++ word q c.codec (c.enc x)) = u ++ itemsText (l.map (itemOf ws q c))
  | [], u, _ => by simp [joinT, itemsText]
  | x :: l, u, h => by
    rw [List.map_cons, joinT, join_items l _ fun y hy => h y (.tail _ hy), word, if_neg (h x (.head _))]; simp [itemsText, itemOf]
    simp
theorem no_embedded : ∀ (ls : List Str) (u : Str), 10 ∉ u → (∀ l ∈ ls, 10 ∉ l ∧ ∃ x r, l = x :: r ∧ isF x = true) → embedded (joinT [10] (u :: ls)) = false := by
  have pre : ∀ (u v : Str), 10 ∉ u → embedded v = false → embedded (u ++ v) = false := by
    intro u; induction u with
    | nil => intro v _ h; exact h
    | cons c u ih => intro v h hv; rw [List.cons_append, emb_cons, ih v (fun hx => h (.tail _ hx)) hv]; have : c ≠ 10 := fun e => h (e ▸ .head _); simp [this]
  intro ls
  induction ls with
  | nil => intro u h _; have := pre u [] h rfl; simpa [joinT] using this
  | cons l ls ih =>
    intro u h h2
    obtain ⟨h3, x, r, rfl, h4⟩ := h2 l (.head _)
    have := ih (x :: r) h3 fun y hy => h2 y (.tail _ hy)
    rw [joinT, List.append_assoc]; refine pre u _ h ?_
    rw [List.singleton_append, emb_cons, this]
    obtain ⟨w, hw⟩ : ∃ w, joinT [10] ((x :: r) :: ls) = x :: w := by cases ls <;> simp [joinT]
    rw [hw]; simp [nameAt, h4]
    simp
theorem last_newline' (L : List Str) (w u : Str) (i : Nat) (hu : isSpaceT (w ++ u) = false) (hn : u ≠ []) : ((⟨L, [(w, u)], i⟩ : Fmt).push [32] []).newline.lines = L ++ [w ++ u] ∧ ((⟨L, [(w, u)], i⟩ : Fmt).newline).lines = L ++ [w ++ u] := by
  have e : curT [(w, u)] = w ++ u := by simp [curT]
  have n : i + (w ++ u).length > 0 := by have : 0 < u.length := List.length_pos_iff.2 hn; simp; omega
  have c : ¬ (i = 0 ∧ ([(w, u)] = [] ∨ isSpaceT (w ++ u) = true) ∧ L ≠ []) := by rw [hu]; simp
  constructor
  · have g : ([(w, u)] ++ [(([32] : Str), ([] : Str))]).getLast? = some ([32], []) := by simp
    unfold Fmt.newline Fmt.push; dsimp only; rw [if_pos g, List.dropLast_concat, e, if_pos n, if_neg c]
  · have g : ([(w, u)] : List (Str × Str)).getLast? ≠ some ([32], []) := by simp [hn]
    unfold Fmt.newline; dsimp only; rw [if_neg g, e, if_pos n, if_neg c]
theorem word_dark (w : Str) (q c) (d : List Nat) : isSpaceT (w ++ wordOf q c d) = false := by
  unfold isSpaceT; simp [Dec.wordOf, show isSpace 61 = false by decide +kernel]
theorem word10 (q : Bool) {c : Str} (hc : CsOk c) {d : List Nat} (hd : Oct d) : 10 ∉ wordOf q c d := fun h => by
  have := (word_plain q hc hd 10 h).1; exact absurd this (by decide +kernel)
theorem givesBack_proven : GivesBack headerEncode := by
  intro a t c h hc hl hp hsep hws hwf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := id hp
  have t0 : t ≠ [] := by rintro rfl; simp [linesT] at hl
  let k := confOf a
  let s0 : Fmt := ⟨[], [], a.headerlen⟩
  let q := useQ c (c.enc t)
  let mk : Str → Str := fun x => word q c.codec (c.enc x)
  have kw : k.ws = a.ws := rfl
  obtain ⟨l, hP⟩ := parts_ex (fun x => hLen q (c.encOut x)) (roomOf k s0 c) t 0 []
  obtain ⟨s, hW⟩ := words_ex k s0 [] t c mk (parts_ne hP)
  have f : feed k s0 [] t c = .ok s := by rw [feed_enc hc h1]; unfold encodeLines; dsimp only; rw [parts_ok hP]; exact congrArg _ (words_ok hW)
  have res := single h hl f
  rw [hsep] at res
  have fl := parts_flat hP
  have tl := (parts_tail hP).2
  have mkE : ∀ {x : Str}, x ≠ [] → mk x = wordOf q c.codec (c.enc x) := fun hx => if_neg (mt (h3 _).1 hx)
  have mkN : ∀ {x : Str}, x ≠ [] → mk x ≠ [] := fun hx => by rw [mkE hx]; simp [Dec.wordOf]
  have dark : ∀ (w : Str) {x : Str}, x ≠ [] → isSpaceT (w ++ mk x) = false := fun w x hx => by rw [mkE hx]; exact word_dark ..
  have ten : ∀ {x : Str}, x ≠ [] → 10 ∉ mk x := fun hx => by rw [mkE hx]; exact word10 q h5 (h4 _)
  have w10 : 10 ∉ a.ws := fun hx => absurd (hwf 10 hx) (by decide)
  have lineOk : ∀ {x : Str}, x ≠ [] → 10 ∉ a.ws ++ mk x ∧ ∃ y r, a.ws ++ mk x = y :: r ∧ isF y = true := fun hx =>
    ⟨fun h => by rcases List.mem_append.1 h with h | h; exact w10 h; exact ten hx h, by
      cases e : a.ws with
      | nil => exact absurd e hws
      | cons y r => exact ⟨y, _, rfl, hwf y (by rw [e]; exact .head _)⟩⟩
  have good : ∀ L : List Str, ∀ i ∈ L.map (itemOf a.ws q c), Good i := by
    intro L i hi; obtain ⟨x, _, rfl⟩ := List.mem_map.1 hi
    exact ⟨.nl _ fun y hy => isF_ok (hwf y hy), h5, h4 x⟩
  have runs : ∀ (x : Str) (L : List Str), x ++ L.flatten = t → Runs ((c.enc x, some c.codec) :: (L.map (itemOf a.ws q c)).map fun i => (i.2.2.2, some i.2.2.1)) [(c.enc t, some c.codec)] := by
    intro x L e
    have := Runs.run (some c.codec) (c.enc x :: L.map c.enc) [] [] (by simp) .nil (by simp)
    rw [join_flat] at this
    have e2 : (c.enc x :: L.map c.enc).flatten = c.enc t := by rw [← e, h2, enc_flat hp L]; rfl
    rw [e2] at this
    simpa [itemOf, Function.comp_def] using this
  have wsOk : ∀ x ∈ a.ws, isSpace x = true ∧ isLinebreak x = false ∧ x ≠ 13 := fun x hx => isF_ok (hwf x hx)
  have e0 : ∀ {L : List Str}, (∀ x ∈ L, x ≠ []) → ∀ x ∈ L, c.enc x ≠ [] := fun H x hx => mt (h3 x).1 (H x hx)
  -- the first word fits
  have putE : ∀ {x l' s'}, Parts (fun x => hLen q (c.encOut x)) (roomOf k s0 c) 0 [] t (x :: l') → x ≠ [] → Put k s0 [] (mk x) s' → s' = ⟨[], [([], mk x)], a.headerlen⟩ := by
    intro x l' s' hP' hx hput
    have r := parts_first hP' hx
    have wl := word_len q c.codec (h4 x) (mt (h3 x).1 hx)
    have fit : ((s0.push [] (mk x)).len : Int) ≤ k.maxlen := by
      have : (s0.push [] (mk x)).len = a.headerlen + (mk x).length := by simp [Fmt.len, Fmt.push, curT, s0]
      rw [this]; simp only [roomOf, h6, h7, if_true] at r
      have sl : s0.len = a.headerlen := by simp [Fmt.len, curT, s0]
      rw [sl] at r; have : (mk x).length = hLen q (c.enc x) + c.codec.length + 7 := wl
      omega
    cases hput with
    | fits _ => rfl
    | cut i h _ => omega
    | long h _ _ => omega
    | below h _ _ => omega
  -- the value from the lines, for each of the three forms
  have fin : ∀ {ls : List Str}, (s.push [32] []).newline.lines = ls → embedded (joinT [10] ls) = false → (∀ codec, decodeHeader codec (.text (joinT [10] ls)) = .ok [(.bytes (some (c.enc t)), some c.codec)]) →
      ∃ v, headerEncode a = ([(t, c)], .ok v) ∧ ∀ codec, decodeHeader codec (.text v) = .ok [(.bytes (some (c.enc t)), some c.codec)] := by
    intro ls e1 e2 e3; subst e1
    exact ⟨_, by rw [res, if_neg (by simp [e2])], e3⟩
  cases hW with
  | only x _ hput =>
    have hx : x ≠ [] := by rintro rfl; simp at fl; exact t0 (by simp [← fl])
    obtain rfl := putE hP hx hput
    have ln := (last_newline' [] [] (mk x) a.headerlen (dark [] hx) (mkN hx)).1
    refine fin ln (no_embedded [] _ (by simpa using ten hx) (by simp)) fun codec => ?_
    have := back_plain codec [] (by simp) q c.codec (c.enc x) [] _ (h4 x) h5 (by simp) (runs x [] (by simpa using fl))
    simpa [joinT, itemsText, mkE hx] using this
  | rest x mids z s' hx hput =>
    obtain rfl := putE hP hx hput
    have hm : ∀ y ∈ mids ++ [z], y ≠ [] := tl
    have hz : z ≠ [] := hm z (by simp)
    have l1 := (last_newline' [] [] (mk x) a.headerlen (dark [] hx) (mkN hx)).2
    have l2 := (last_newline' ([mk x] ++ mids.map fun y => a.ws ++ mk y) a.ws (mk z) 0 (dark _ hz) (mkN hz)).1
    have ln : ((⟨(⟨[], [([], mk x)], a.headerlen⟩ : Fmt).newline.lines ++ mids.map fun y => k.ws ++ mk y, [(k.ws, mk z)], 0⟩ : Fmt).push [32] []).newline.lines = mk x :: (mids ++ [z]).map fun y => a.ws ++ mk y := by
      rw [l1]; refine Eq.trans l2 ?_; simp
    refine fin ln (no_embedded _ _ (ten hx) ?_) fun codec => ?_
    · intro y hy; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy; exact lineOk (hm u hu)
    · rw [join_items _ _ (e0 hm), mkE hx]
      have := back_plain codec [] (by simp) q c.codec (c.enc x) _ _ (h4 x) h5 (good (mids ++ [z])) (runs x _ (by simpa using fl))
      simpa using this
  | below mids z =>
    have hm : ∀ y ∈ mids ++ [z], y ≠ [] := tl
    have hz : z ≠ [] := hm z (by simp)
    have l2 := (last_newline' (s0.newline.lines ++ mids.map fun y => a.ws ++ mk y) a.ws (mk z) 0 (dark _ hz) (mkN hz)).1
    have ln : ((⟨s0.newline.lines ++ mids.map fun y => k.ws ++ mk y, [(k.ws, mk z)], 0⟩ : Fmt).push [32] []).newline.lines = s0.newline.lines ++ (mids ++ [z]).map fun y => a.ws ++ mk y := by
      refine Eq.trans l2 ?_; simp
    obtain ⟨u, L, e⟩ : ∃ u L, mids ++ [z] = u :: L := by cases mids <;> simp
    rw [e] at ln hm fl
    have hu := hm u (.head _)
    have hL : ∀ y ∈ L, y ≠ [] := fun y hy => hm y (.tail _ hy)
    have r := runs u L (by simpa using fl)
    by_cases h0 : a.headerlen = 0
    · have n0 : s0.newline.lines = [] := by simp [Fmt.newline, s0, curT, h0]
      refine fin (ls := (a.ws ++ mk u) :: L.map fun y => a.ws ++ mk y) (ln.trans (by rw [n0]; rfl)) (no_embedded _ _ (lineOk hu).1 ?_) fun codec => ?_
      · intro y hy; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy; exact lineOk (hL u hu)
      · rw [join_items _ _ (e0 hL), mkE hu]
        exact back_plain codec a.ws wsOk q c.codec (c.enc u) _ _ (h4 u) h5 (good L) r
    · have n0 : s0.newline.lines = [[]] := by unfold Fmt.newline; simp [s0, curT, Nat.pos_of_ne_zero h0, h0]
      refine fin (ls := [] :: (u :: L).map fun y => a.ws ++ mk y) (ln.trans (by rw [n0]; rfl)) (no_embedded _ _ (by simp) ?_) fun codec => ?_
      · intro y hy; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy; exact lineOk (hm u hu)
      · rw [join_items _ _ (e0 hm)]
        have := back_nl codec a.ws wsOk q c.codec (c.enc u) _ _ (h4 u) h5 (good L) r
        simpa [itemsText, itemOf] using this

/-! ### Wrong functions -/
theorem encode_eq {f} (h : EncodeLaw f) (a) : f a = headerEncode a := by obtain ⟨R, r⟩ := (h a).1; rw [(h a).2 R r, (encodeLaw_proven a).2 R r]
def outS (r : Res) : Option Str := match r.2 with | .ok v => some v | .error _ => none
theorem refuteE {f} (a : Args) (n : outS (f a) ≠ outS (headerEncode a)) : ¬ EncodeLaw f := fun h => n (by rw [encode_eq h])
def T (s : String) : Str := s.toList.map Char.toNat
def asc : Cset := ⟨ascii, ascii, ascii, none, fun _ => none, id, id⟩
/-- latin-1, with Q -/
def lat : Cset := ⟨T "l", T "l", T "l", some 1, fun _ => none, id, id⟩
def arg (l : List (String × Cset)) (hl : Nat) (m : Int) : Args := ⟨l.map fun q => (T q.1, q.2), hl, m, [32], T ";, \t", none, [10]⟩
/-- the first place to split in place of the last -/
def firstAt (cur : List (Str × Str)) : Str → Option Nat
  | [] => none
  | ch :: r => match (List.range cur.length).find? fun i => 1 ≤ i ∧ isPoint cur ch i with
    | some i => some i
    | none => firstAt cur r
/-- the body with another way to put a part on the line, for one us-ascii chunk of one line -/
def withPut (g : Conf → Fmt → Str → Str → Fmt) (a : Args) : Res := match a.chunks with
  | [(t, c)] => if c.henc = none ∧ linesT t = [t] then
      let s := (pieces (t.length + 1) t).foldl (fun s q => g (confOf a) s q.1 q.2) ⟨[], [], a.headerlen⟩
      ([(t, c)], .ok (joinT a.linesep (s.push [32] []).newline.lines)) else headerEncode a
  | _ => headerEncode a
/-- the lines are never split -/
theorem he_wrong1 : ¬ EncodeLaw (withPut fun _ s w t => s.push w t) := refuteE (arg [("aa bb", asc)] 0 4) (by decide +kernel)
/-- a split at the first place -/
theorem he_wrong2 : ¬ EncodeLaw (withPut fun k s w t => let s1 := s.push w t; if (s1.len : Int) > k.maxlen then match firstAt s1.cur k.splits with | some i => ⟨s1.lines ++ [curT (s1.cur.take i)], s1.cur.drop i, 0⟩ | none => s1 else s1) :=
  refuteE (arg [("a b c", asc)] 0 4) (by decide +kernel)
/-- white space is preferred to a semicolon -/
theorem he_wrong3 : ¬ EncodeLaw (fun a => headerEncode { a with splits := a.splits.reverse }) := refuteE (arg [("a; b c", asc)] 0 5) (by decide +kernel)
/-- the name of the header is not counted -/
theorem he_wrong4 : ¬ EncodeLaw (fun a => headerEncode { a with headerlen := 0 }) := refuteE (arg [("aa bb", asc)] 4 6) (by decide +kernel)
/-- a limit of 0 taken as it is -/
theorem he_wrong5 : ¬ EncodeLaw (fun a => headerEncode { a with maxlinelen := some (if a.maxlinelen.getD a.ownMax = 0 then -1 else a.maxlinelen.getD a.ownMax) }) := refuteE (arg [("a b", asc)] 0 0) (by decide +kernel)
/-- no blank between a text and an encoded word -/
theorem he_wrong6 : ¬ EncodeLaw (fun a => match a.chunks with | [p, q] => (normalize a.chunks, match (headerEncode { a with chunks := [p] }).2, (headerEncode { a with chunks := [q] }).2 with | .ok x, .ok y => .ok (x ++ y) | _, _ => .ok []) | _ => headerEncode a) :=
  refuteE (arg [("a", asc), ("b", lat)] 0 78) (by decide +kernel)
/-- chunks of one charset not put together -/
theorem he_wrong7 : ¬ EncodeLaw (fun a => (a.chunks, (headerEncode a).2)) := fun h => by
  have := congrArg (fun r : Res => r.1.length) (encode_eq h (arg [("a", asc), ("b", asc)] 0 78))
  exact absurd this (by decide +kernel)
/-- the check for a header inside the value left out -/
theorem he_wrong8 : ¬ EncodeLaw (fun a => ((headerEncode a).1, match (headerEncode a).2 with | .error (.embedded v) => .ok v | r => r)) := refuteE (arg [("a\nb:", asc)] 0 78) (by decide +kernel)
/-- the exception of the codec is not raised -/
theorem he_wrong9 : ¬ EncodeLaw (fun a => headerEncode { a with chunks := a.chunks.map fun q => (q.1, { q.2 with bad := fun _ => none }) }) :=
  refuteE ⟨[(T "a", { lat with bad := fun _ => some (.valueError "") })], 0, 78, [32], [], none, [10]⟩ (by decide +kernel)

def EncodeLawHere : Prop := EncodeLaw headerEncode ∧ KeepsText headerEncode ∧ GivesBack headerEncode
theorem encodeLawHere : EncodeLawHere := ⟨encodeLaw_proven, keepsText_proven, givesBack_proven⟩
end PyLean.TextLibs.Em.Enc
