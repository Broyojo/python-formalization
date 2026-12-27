import PyLean.TextLibs.Em.QuoEval2

/-! The laws of quoprimime: header and body encoding are undone by decoding, the lengths, the lines, the checks. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### Body -/

/-- For a text `t` of characters below 256, `m >= 4` and `eol` `'\n'` or `'\r\n'`: `body_encode` gives a text whose lines have at most `m`
characters, and `decode` of it gives `t` with `eol` for every line end. The text with its escapes is no longer than `PY_SSIZE_T_MAX`. -/
def BodyLaw : Prop := ∀ (t : PStr), Oct t → t ≠ [] → (((transT encCh t).length : Int) ≤ ssizeMax) → ∀ (m : Nat), 4 ≤ m → ∀ eol, IsEol eol → ∃ e : PStr,
  (∀ l ∈ linesT e, l.length ≤ m) ∧
  (∀ fuel, (transT encCh t).length < fuel → ∀ s, (bodyEncodeP fuel emQ (.str t, .int m, .str eol) s).1 = .ok (.str e)) ∧
  ((e.length : Int) ≤ ssizeMax → ∀ fuel, e.length < fuel → ∀ s, (decodeP fuel emQ (.str e, .str eol) s).1 = .ok (.str (withEol eol t)))

theorem bodyLaw_proven : BodyLaw := by
  intro t ho ht hb m hm eol he
  obtain ⟨h1, -, h3⟩ := round_trip m hm eol he t ht ho
  refine ⟨encodeT m eol t, h1, fun fuel hf s => encode_text t eol ht m hm hb fuel hf s, fun hl fuel hf s => ?_⟩
  rw [decode_text _ eol hl fuel hf s, h3]

/-- `withEol` changes nothing in a text in which every `'\r'` and `'\n'` is part of an `eol`. -/
def EolLaw : Prop := (∀ t : PStr, 13 ∉ t → withEol [10] t = t) ∧ (∀ L : List PStr, (∀ l ∈ L, 13 ∉ l ∧ 10 ∉ l) → withEol [13, 10] (joinT [13, 10] L) = joinT [13, 10] L)

theorem eolLaw_proven : EolLaw := by
  constructor
  · intro t
    induction t with
    | nil => intro _; rfl
    | cons c t ih =>
      intro h; simp at h
      rw [withEol.eq_3 _ _ _ (fun u a _ => h.1 a.symm), ih h.2]
      by_cases hc : c = 10 <;> simp [hc, Ne.symm h.1]
  · have plain : ∀ (l u : PStr), 13 ∉ l → 10 ∉ l → withEol [13, 10] (l ++ u) = l ++ withEol [13, 10] u := by
      intro l u; induction l with
      | nil => intros; rfl
      | cons c l ih =>
        intro h1 h2; simp at h1 h2
        rw [List.cons_append, withEol.eq_3 _ _ _ (fun u a _ => h1.1 a.symm), ih h1.2 h2.2]; simp [Ne.symm h1.1, Ne.symm h2.1]
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a L ih =>
      intro h
      have ha := h a (by simp)
      cases L with
      | nil => have := plain a [] ha.1 ha.2; simpa [joinT, withEol] using this
      | cons b L =>
        have := ih fun l hl => h l (by simp [hl])
        show withEol [13, 10] (a ++ [13, 10] ++ joinT [13, 10] (b :: L)) = a ++ [13, 10] ++ joinT [13, 10] (b :: L)
        rw [List.append_assoc, plain a _ ha.1 ha.2]
        show a ++ withEol [13, 10] (13 :: 10 :: joinT [13, 10] (b :: L)) = _
        rw [withEol.eq_2, this]

/-! ### Header -/

/-- The characters that RFC 2047, section 5 (3), allows in an encoded word within a phrase. -/
def phraseChar (x : Nat) : Bool := (65 ≤ x && x ≤ 90) || (97 ≤ x && x ≤ 122) || (48 ≤ x && x ≤ 57) || (cs "!*+-/=_").contains x

def under (x : Nat) : PStr := if x = 95 then [32] else [x]
/-- What `header_decode` makes of one character. -/
theorem head_facts : ∀ c < 256, (headCh c).all phraseChar = true ∧
    ((headCh c).flatMap under = [c] ∧ c ≠ 61 ∨ ∃ a b, (headCh c).flatMap under = [61, a, b] ∧ (match hexD a, hexD b with | some x, some y => 16 * x + y = c | _, _ => False)) := by
  have h : ∀ c < 256, (headCh c).all phraseChar = true ∧ (((headCh c).flatMap under = [c] ∧ c ≠ 61) ∨ (headCh c).flatMap under = [61, hexUp (c / 16), hexUp (c % 16)] ∧
      hexD (hexUp (c / 16)) = some (c / 16) ∧ hexD (hexUp (c % 16)) = some (c % 16)) := by decide +kernel
  intro c hc
  obtain ⟨h1, h2 | ⟨h2, h3, h4⟩⟩ := h c hc
  · exact ⟨h1, .inl h2⟩
  · refine ⟨h1, .inr ⟨_, _, h2, ?_⟩⟩
    rw [h3, h4]; dsimp only; omega

theorem repl_under : ∀ (n : Nat) (t : PStr), t.length ≤ n → replT [95] [32] n t = t.flatMap under
  | 0, t, h => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]; rfl
  | n + 1, [], _ => rfl
  | n + 1, c :: t, h => by
    have ih := repl_under n t (by simpa using h)
    rw [replT, List.flatMap_cons, under]
    by_cases hc : c = 95
    · subst hc; simp [List.isPrefixOf, ih]
    · have : [95].isPrefixOf (c :: t) = false := by simp [List.isPrefixOf]; omega
      rw [this]; simp [hc, ih]

theorem sub_back : ∀ (d : PStr), Oct d → subQ ((transT headCh d).flatMap under) = d
  | [], _ => rfl
  | c :: d, h => by
    have ih := sub_back d fun x hx => h x (by simp [hx])
    have hc := h c (by simp)
    have e : transT headCh (c :: d) = headCh c ++ transT headCh d := by simp [transT, hc]
    rw [e, List.flatMap_append]
    rcases (head_facts c hc).2 with ⟨h1, h2⟩ | ⟨a, b, h1, h2⟩
    · rw [h1]
      show subQ (c :: (transT headCh d).flatMap under) = _
      rw [subQ.eq_2 _ _ (fun _ _ _ a _ => h2 a), ih]
    · rw [h1]
      show subQ (61 :: a :: b :: (transT headCh d).flatMap under) = _
      rw [subQ, ih]
      cases ha : hexD a with
      | none => simp [ha] at h2
      | some x => cases hb : hexD b with
        | none => simp [ha, hb] at h2
        | some y => simp only [ha, hb] at h2 ⊢; rw [h2]

/-- For `bytes` `d`: `header_encode(d, charset)` is `''` for no bytes, else `=?charset?q?e?=`, where `e` has only characters that RFC 2047 allows, its
length is `header_length(d)`, and `header_decode(e)` is the text whose characters are the bytes of `d`. -/
def HeaderLaw : Prop := ∀ (d : List Nat), Oct d → ∀ charset : PStr, ∃ e : PStr, (∀ x ∈ e, phraseChar x = true) ∧
  (∀ s, headerEncodeP emQ (.bytes d, .str charset) s = (.ok (.str (if d = [] then [] else cs "=?" ++ charset ++ cs "?q?" ++ e ++ cs "?=")), s)) ∧
  (∀ s, headerDecodeP emQ (.str e) s = (.ok (.str d), s)) ∧ ∀ n, d.length < n → ∀ s, (lengthP "_QUOPRI_HEADER_MAP" n emQ (.bytes d) s).1 = .ok (.int e.length)

/-- The number of characters of the body encoding: that of the text `body_encode` makes of `d` without line ends, before it is cut into lines. -/
def LengthLaw : Prop := ∀ (d : List Nat), Oct d → ∀ n, d.length < n → ∀ s,
  (lengthP "_QUOPRI_BODY_MAP" n emQ (.bytes d) s).1 = .ok (.int (d.flatMap bodyCh).length)

theorem table_item (map : String) (f : Nat → PStr) (hm : tableOf map = some f) (c : Nat) (hc : c < 256) (s : St) :
    emQ.op .item [emQ.glob map, .int c] s = (.ok (.str (f c)), s) := by
  show (match tableOf map with
    | some f => tapeItem (.list (.chain ((List.range 256).map fun c => .str (f c)))) (.int c)
    | none => outside : JM St V V) s = _
  rw [hm]
  show itemAt (V.chain ((List.range 256).map fun c => V.str (f c))).items c "list" s = _
  rw [items_chain, itemAt_ok _ c (by simpa using hc) (by simp [ssizeMax]; omega)]; simp

theorem length_run (map : String) (f : Nat → PStr) (hm : tableOf map = some f) (d : List Nat) (hd : Oct d) (n : Nat) (hn : d.length < n) (s : St) :
    (lengthP map n emQ (.bytes d) s).1 = .ok (.int (d.flatMap f).length) := by
  have it : emQ.op .iter [.bytes d] s = (.ok (.it s.its.length), { s with its := s.its ++ [d.map fun c => V.int (Int.ofNat c)] }) := rfl
  obtain ⟨s', h⟩ := for_list emQ rfl s.its.length (fun acc octet => do emQ.op .add [acc, ← lenItem emQ map octet]) V.int (fun c : Nat => V.int (Int.ofNat c))
    (fun (a : Int) c => a + (f c).length) (fun c => c < 256) (fun a c s hc => by
      have e1 := table_item map f hm c hc s
      have e2 : g emQ "len" [.str (f c)] s = (.ok (.int (f c).length), s) := rfl
      have e3 : lenItem emQ map (.int (Int.ofNat c)) s = (.ok (.int (f c).length), s) := by
        show inGen emQ (do g emQ "len" [← emQ.op .item [emQ.glob map, .int c]]) s = _
        unfold inGen tryX
        simp only [bind_run, e1, e2]
      rw [bind_run, e3]; exact q_add _ _ s) d 0 n { s with its := s.its ++ [d.map fun c => V.int (Int.ofNat c)] } hd (by simp [List.getD_eq_getElem?_getD]) hn
  have z : emQ.int 0 = V.int 0 := rfl
  simp only [lengthP, bind_run, it, z]
  rw [h]
  have : ∀ (d : List Nat) (a : Int), d.foldl (fun a c => a + ((f c).length : Int)) a = a + (d.flatMap f).length := by
    intro d; induction d with
    | nil => simp
    | cons c d ih => intro a; rw [List.foldl_cons, ih]; simp; omega
  rw [this]; simp

theorem headerLaw_proven : HeaderLaw := by
  intro d hd charset
  have tr : transT headCh d = d.flatMap headCh := by
    induction d with
    | nil => rfl
    | cons c d ih =>
      have := ih fun x hx => hd x (by simp [hx])
      simp only [transT] at this ⊢
      rw [List.flatMap_cons, List.flatMap_cons, this, if_pos (hd c (by simp))]
  refine ⟨transT headCh d, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [tr] at hx
    obtain ⟨c, h1, h2⟩ := List.mem_flatMap.1 hx
    exact List.all_eq_true.1 (head_facts c (hd c h1)).1 x h2
  · intro s
    by_cases h : d = []
    · subst h; rfl
    have e0 : emQ.truth (.bytes d) s = (.ok (decide (d ≠ [])), s) := rfl
    have e1 : ∀ u, emQ.op (.meth "decode") [.bytes u, emQ.str (cs "latin1")] s = (.ok (.str u), s) := fun _ => rfl
    have e2 : emQ.op (.meth "translate") [.str d, emQ.glob "_QUOPRI_HEADER_MAP"] s = (.ok (.str (transT headCh d)), s) := rfl
    have e3 : ∀ u : PStr, strF emQ (.str u) s = (.ok u, s) := fun _ => rfl
    simp only [headerEncodeP, chromeP, bind_run, e0, h, ne_eq, not_false_eq_true, decide_true, ite_true, e1, e2, e3, pure_run, ite_false]
    rfl
  · intro s
    have e1 : ∀ u, emQ.op (.meth "replace") [.str u, emQ.str (cs "_"), emQ.str (cs " ")] s = (.ok (.str (replT [95] [32] u.length u)), s) := fun _ => rfl
    have e2 : ∀ a b c u, g emQ "re.sub" [a, b, .str u, c] s = (.ok (.str (subQ u)), s) := fun _ _ _ _ => rfl
    simp only [headerDecodeP, bind_run, e1, e2, repl_under _ _ (Nat.le_refl _), sub_back d hd]
  · intro n hn s
    rw [tr]; exact length_run _ _ rfl d hd n hn s

theorem lengthLaw_proven : LengthLaw := fun d hd n hn s => length_run _ _ rfl d hd n hn s

/-! ### One character -/

theorem chr_callQ (n : Int) (s : St) : g emQ "chr" [.int n] s = chrV n s := by
  have h : g emQ "chr" [.int n] = emBuiltin (.glob "chr") [.int n] := by simp only [g, emQ, quoCall]; rfl
  rw [h]; rfl

/-- For an octet: `header_check` is false exactly for letters, digits and `-!*+/`; `body_check` is false exactly for the tab and the characters from
U+0020 to U+007E except `'='`. `quote` gives `=` and two upper case hexadecimal digits, and `unquote` takes it back. -/
def OctetLaw : Prop := ∀ c : Nat, c < 256 → ∀ s,
  checkP "_QUOPRI_HEADER_MAP" emQ (.int c) s = (.ok (.bool !(phraseChar c && c != 61 && c != 95)), s) ∧
  checkP "_QUOPRI_BODY_MAP" emQ (.int c) s = (.ok (.bool !(c == 9 || (32 ≤ c && c ≤ 126 && c != 61))), s) ∧
  ∃ h l : Nat, (cs "0123456789ABCDEF").contains h = true ∧ (cs "0123456789ABCDEF").contains l = true ∧
    quoteP emQ (.str [c]) s = (.ok (.str [61, h, l]), s) ∧ unquoteP emQ (.str [61, h, l]) s = (.ok (.str [c]), s)

theorem octet_table : ∀ c < 256, decide (([c] : PStr) ≠ headCh c) = !(phraseChar c && c != 61 && c != 95) ∧
      decide (([c] : PStr) ≠ bodyCh c) = !(c == 9 || (32 ≤ c && c ≤ 126 && c != 61)) ∧ (cs "0123456789ABCDEF").contains (hexUp (c / 16)) = true ∧
      (cs "0123456789ABCDEF").contains (hexUp (c % 16)) = true ∧ hexD (hexUp (c / 16)) = some (c / 16) ∧ hexD (hexUp (c % 16)) = some (c % 16) := by decide +kernel

theorem chr_run (c : Nat) (hc : c < 256) (s : St) : g emQ "chr" [.int c] s = (.ok (.str [c]), s) := by
  rw [chr_callQ, chrV_ok c (Nat.lt_trans hc (by decide))]

theorem ne_run (a b : PStr) (s : St) : emQ.prim "!=" [.str a, .str b] s = (.ok (.bool (decide (a ≠ b))), s) := by
  show ((.ok (.bool (decide (V.str a ≠ V.str b))), s) : Out St V V) = _
  simp [V.str.injEq]

theorem run_ok {α β : Type} {m : JM St V α} (f : α → JM St V β) {s s' : St} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]

theorem check_run (map : String) (f : Nat → PStr) (hm : tableOf map = some f) (c : Nat) (hc : c < 256) (s : St) :
    checkP map emQ (.int c) s = (.ok (.bool (decide (([c] : PStr) ≠ f c))), s) := by
  exact (run_ok _ (chr_run c hc s)).trans ((run_ok _ (table_item map f hm c hc s)).trans (ne_run _ _ _))

theorem quote_run (c : Nat) (hc : c < 256) (s : St) : quoteP emQ (.str [c]) s = (.ok (.str (escT c)), s) := by
  have e : g emQ "ord" [.str [c]] s = (.ok (.int c), s) := rfl
  simp only [quoteP, bind_run, e, table_item _ _ (show tableOf "_QUOPRI_MAP" = some escT from rfl) c hc]

theorem unquote_run (a b x y : Nat) (ha : hexD a = some x) (hb : hexD b = some y) (s : St) : unquoteP emQ (.str [61, a, b]) s = (.ok (.str [16 * x + y]), s) := by
  have u : unquoteP emQ (.str [61, a, b]) s = g emQ "unquote" [.str [61, a, b]] s := by
    show _ = unquoteP emR0 (.str [61, a, b]) s
    simp only [unquoteP]; rfl
  rw [u, q_unquote _ _ _ _ ha hb s]

theorem octetLaw_proven : OctetLaw := by
  intro c hc s
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := octet_table c hc
  refine ⟨?_, ?_, _, _, t3, t4, quote_run c hc s, ?_⟩
  · rw [check_run _ headCh rfl c hc, t1]
  · rw [check_run _ bodyCh rfl c hc, t2]
  · rw [unquote_run _ _ _ _ t5 t6 s, show 16 * (c / 16) + c % 16 = c by omega]

end PyLean.TextLibs.Em
