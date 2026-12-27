import PyLean.PyGrammar.Support.LexLaw

/-! What `verify_identifier` does, `Parser/lexer/lexer.c:322-368`, for every state. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_ERROR E_DECODE utf8Encode utf8Enc isXidStart isXidContinue)

theorem or192 : ∀ x, x < 32 → 192 ||| x = 192 + x := by decide
theorem or224 : ∀ x, x < 16 → 224 ||| x = 224 + x := by decide
theorem or240 : ∀ x, x < 8 → 240 ||| x = 240 + x := by decide
theorem or128 : ∀ x, x < 64 → 128 ||| x = 128 + x := by decide
theorem and63 (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6

/-- One round of the decoder is undone by the encoder, and takes at least one byte. -/
theorem u8step_enc {b : Nat} {r : List Nat} {cp n : Nat} (h : u8step (b :: r) = .ok cp n) :
    utf8Enc cp = (b :: r).take n ∧ 0 < n ∧ n ≤ (b :: r).length := by
  simp only [u8step] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := U8.ok.inj h
    rename_i h1
    simp [utf8Enc, h1]
  split at h
  · cases h
  split at h
  · rename_i h1 h2 h3
    split at h
    · cases h
    · rename_i c r'
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, rfl⟩ := U8.ok.inj h
        have a1 : ¬ (b - 192) * 64 + (c - 128) < 128 := by omega
        have a2 : (b - 192) * 64 + (c - 128) < 2048 := by omega
        simp only [utf8Enc, a1, a2, ite_false, ite_true, Nat.shiftRight_eq_div_pow, and63]
        rw [or192 _ (by omega), or128 _ (by omega)]
        refine ⟨?_, by omega, by simp⟩
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
        omega
      · cases h
  split at h
  · rename_i h1 h2 h3 h4
    split at h
    · cases h
    · rename_i c r'
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hc, hs⟩, _⟩ := hc
        split at h
        · cases h
        · rename_i d r''
          split at h
          · rename_i hd
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
            obtain ⟨rfl, rfl⟩ := U8.ok.inj h
            have hb : b = 224 → 160 ≤ c := by intro e; exact Decidable.byContradiction fun k => hs ⟨by omega, e⟩
            have a1 : ¬ (b - 224) * 4096 + (c - 128) * 64 + (d - 128) < 128 := by
              by_cases e : b = 224
              · have := hb e; omega
              · omega
            have a2 : ¬ (b - 224) * 4096 + (c - 128) * 64 + (d - 128) < 2048 := by
              by_cases e : b = 224
              · have := hb e; omega
              · omega
            have a3 : (b - 224) * 4096 + (c - 128) * 64 + (d - 128) < 65536 := by omega
            simp only [utf8Enc, a1, a2, a3, ite_false, ite_true, Nat.shiftRight_eq_div_pow, and63]
            rw [or224 _ (by omega), or128 _ (by omega), or128 _ (by omega)]
            refine ⟨?_, by omega, by simp⟩
            simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
            omega
          · cases h
  split at h
  · rename_i h1 h2 h3 h4 h5
    split at h
    · cases h
    · rename_i c r'
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hc, hs⟩, _⟩ := hc
        split at h
        · cases h
        · rename_i d r''
          split at h
          · cases h
          · rename_i hd
            simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hd
            split at h
            · cases h
            · rename_i e r3
              split at h
              · rename_i he
                simp only [Bool.and_eq_true, decide_eq_true_eq] at he
                obtain ⟨rfl, rfl⟩ := U8.ok.inj h
                have hb : b = 240 → 144 ≤ c := by intro e; exact Decidable.byContradiction fun k => hs ⟨by omega, e⟩
                have a3 : ¬ (b - 240) * 262144 + (c - 128) * 4096 + (d - 128) * 64 + (e - 128) < 65536 := by
                  by_cases e : b = 240
                  · have := hb e; omega
                  · omega
                have a1 : ¬ (b - 240) * 262144 + (c - 128) * 4096 + (d - 128) * 64 + (e - 128) < 128 := by omega
                have a2 : ¬ (b - 240) * 262144 + (c - 128) * 4096 + (d - 128) * 64 + (e - 128) < 2048 := by omega
                simp only [utf8Enc, a1, a2, a3, ite_false, Nat.shiftRight_eq_div_pow, and63]
                rw [or240 _ (by omega), or128 _ (by omega), or128 _ (by omega), or128 _ (by omega)]
                refine ⟨?_, by omega, by simp⟩
                simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
                omega
              · cases h
  · cases h

theorem strict_enc : ∀ (f i : Nat) (bs cs : List Nat), bs.length ≤ f → strictLoop f i bs = .ok cs → utf8Encode cs = bs
  | 0, _, bs, cs, hf, h => by
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [strictLoop, Except.ok.injEq] at h
    subst h; rfl
  | f + 1, _, [], cs, _, h => by
    simp only [strictLoop, Except.ok.injEq] at h
    subst h; rfl
  | f + 1, i, b :: r, cs, hf, h => by
    rw [strictLoop] at h
    cases hu : u8step (b :: r) with
    | bad n why => rw [hu] at h; cases h
    | ok cp n =>
      rw [hu] at h
      obtain ⟨h1, h2, h3⟩ := u8step_enc hu
      simp only at h
      cases hq : strictLoop f (i + n) ((b :: r).drop n) with
      | error e => rw [hq] at h; cases h
      | ok cs' =>
        rw [hq] at h
        obtain rfl : cp :: cs' = cs := Except.ok.inj h
        have := strict_enc f (i + n) ((b :: r).drop n) cs' (by simp only [List.length_drop]; simp only [List.length_cons] at hf ⊢; omega) hq
        simp only [utf8Encode, List.flatMap_cons] at this ⊢
        rw [this, h1, List.take_append_drop]

theorem decode_enc {bs cs : List Nat} (h : decodeStrict bs = .ok cs) : utf8Encode cs = bs := strict_enc _ _ _ _ (Nat.le_refl _) h

theorem strict_err : ∀ (f i : Nat) (bs : List Nat) (e : Exn), strictLoop f i bs = .error e → e.isA "UnicodeDecodeError" = true
  | 0, _, _, _, h => by simp [strictLoop] at h
  | f + 1, _, [], _, h => by simp [strictLoop] at h
  | f + 1, i, b :: r, e, h => by
    rw [strictLoop] at h
    cases hu : u8step (b :: r) with
    | bad n why =>
      rw [hu] at h
      obtain rfl := Except.error.inj h
      simp [Exn.isA, utf8Exn]
    | ok cp n =>
      rw [hu] at h
      simp only at h
      cases hq : strictLoop f (i + n) ((b :: r).drop n) with
      | error e' => rw [hq] at h; obtain rfl := Except.error.inj h; exact strict_err _ _ _ _ hq
      | ok cs' => rw [hq] at h; cases h

/-- The beginning of an identifier (PEP 3131: a character of `XID_Start` or `_`, then characters of `XID_Continue`), or nothing. -/
def idPrefix : List Nat → Prop
  | [] => True
  | c :: w => isXidStart c = true ∧ ∀ x ∈ w, isXidContinue x = true

/-- `ch` may not come after `pre`. -/
def badAfter (pre : List Nat) (ch : Nat) : Prop := if pre = [] then isXidStart ch = false else isXidContinue ch = false

/-- The bytes of the token read so far. -/
def tokenBytes (s : Tok) : List Nat := s.bytes (s.start.getD 0) (s.cur - s.start.getD 0)

/-- `verify_identifier(tok)`. With `tok_extra_tokens` any text passes, and after a decoding error none does. Malformed UTF-8 sets the
`UnicodeDecodeError` and `E_DECODE`. A text that is an identifier passes and changes nothing. Otherwise the first character that may not
stand where it is, `ch` after `pre`, is reported: `cur` is moved to right after it, in bytes (it is there already when `ch` is the last
one), so that the `SyntaxError` points to it. -/
def IdentIs (f : Tok → Bool × Tok) : Prop := ∀ s,
  (s.extra = true → f s = (true, s)) ∧
  (s.extra = false → s.decodingErred = true → f s = (false, s)) ∧
  (s.extra = false → s.decodingErred = false →
    (∀ e, decodeStrict (tokenBytes s) = .error e → f s = (false, { s with err := some e, done := E_DECODE })) ∧
    ∀ cs, decodeStrict (tokenBytes s) = .ok cs →
      (idPrefix cs → f s = (true, s)) ∧
      ∀ pre ch post, cs = pre ++ ch :: post → idPrefix pre → badAfter pre ch →
        f s = (false, (syntaxerror { s with cur := s.start.getD 0 + (utf8Encode (pre ++ [ch])).length } (charMsg ch)).2))

theorem scan_good : ∀ cs, idPrefix cs → scanIdentifier cs = cs.length
  | [], _ => rfl
  | c :: w, ⟨h1, h2⟩ => by
    have : w.takeWhile isXidContinue = w := by simpa using List.takeWhile_append_of_pos (l₂ := []) h2
    simp only [scanIdentifier, h1, ite_true, this, List.length_cons]; omega

theorem scan_bad (pre : List Nat) (ch : Nat) (post : List Nat) (h1 : idPrefix pre) (h2 : badAfter pre ch) :
    scanIdentifier (pre ++ ch :: post) = pre.length := by
  cases pre with
  | nil =>
    have : isXidStart ch = false := h2
    simp [scanIdentifier, this]
  | cons c w =>
    have h2 : isXidContinue ch = false := h2
    have : (w ++ ch :: post).takeWhile isXidContinue = w := by
      rw [List.takeWhile_append_of_pos h1.2, List.takeWhile_cons, h2]; simp
    simp only [List.cons_append, scanIdentifier, h1.1, ite_true, this, List.length_cons]; omega

theorem id_split : ∀ cs, idPrefix cs ∨ ∃ pre ch post, cs = pre ++ ch :: post ∧ idPrefix pre ∧ badAfter pre ch
  | [] => .inl trivial
  | c :: w => by
    by_cases hc : isXidStart c = true
    · have key : ∀ w : List Nat, (∀ x ∈ w, isXidContinue x = true) ∨
          ∃ a ch post, w = a ++ ch :: post ∧ (∀ x ∈ a, isXidContinue x = true) ∧ isXidContinue ch = false := by
        intro w
        induction w with
        | nil => exact .inl (by simp)
        | cons x w ih =>
          by_cases hx : isXidContinue x = true
          · rcases ih with h | ⟨a, ch, post, rfl, h1, h2⟩
            · exact .inl (by simpa [hx] using h)
            · exact .inr ⟨x :: a, ch, post, rfl, by simpa [hx] using h1, h2⟩
          · exact .inr ⟨[], x, w, rfl, by simp, by simpa using hx⟩
      rcases key w with h | ⟨a, ch, post, rfl, h1, h2⟩
      · exact .inl ⟨hc, h⟩
      · exact .inr ⟨c :: a, ch, post, rfl, ⟨hc, h1⟩, h2⟩
    · exact .inr ⟨[], c, w, rfl, trivial, by simpa [badAfter] using hc⟩

theorem ident_is : IdentIs verifyIdentifier := by
  intro s
  refine ⟨fun h => by simp [verifyIdentifier, h], fun h h' => by simp [verifyIdentifier, h, h'], fun h h' => ⟨fun e he => ?_, fun cs hcs => ⟨fun hg => ?_, ?_⟩⟩⟩
  · have hm := strict_err _ _ _ _ he
    simp only [tokenBytes] at he
    simp [verifyIdentifier, h, h', he, hm]
  · simp only [tokenBytes] at hcs
    simp [verifyIdentifier, h, h', hcs, scan_good cs hg]
  · rintro pre ch post rfl hp hb
    have hen := congrArg List.length (decode_enc hcs)
    simp only [tokenBytes] at hcs
    have hl : (pre ++ ch :: post).length = pre.length + 1 + post.length := by simp; omega
    have ht : (pre ++ ch :: post).take (pre.length + 1) = pre ++ [ch] := by
      rw [show pre ++ ch :: post = (pre ++ [ch]) ++ post by simp, show pre.length + 1 = (pre ++ [ch]).length by simp, List.take_left]
    have hg : (pre ++ ch :: post).getD pre.length 0 = ch := by simp [List.getD_eq_getElem?_getD]
    simp only [verifyIdentifier, h, h', hcs, scan_bad pre ch post hp hb, hg, ht, Bool.false_eq_true, ite_false]
    rw [ite_eq_left (by omega)]
    cases post with
    | cons x post => rw [ite_eq_left (by simp only [List.length_cons] at hl; omega)]
    | nil =>
      rw [ite_eq_right (by simp only [List.length_nil] at hl; omega)]
      have h3 : 0 < (utf8Encode (pre ++ [ch])).length := by
        have : ∀ c, 0 < (utf8Enc c).length := by intro c; unfold utf8Enc; split <;> (try split) <;> (try split) <;> simp
        have := this ch
        simp only [utf8Encode, List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
      simp only [tokenBytes, Tok.bytes, List.length_map, List.length_range] at hen
      have : s.start.getD 0 + (utf8Encode (pre ++ [ch])).length = s.cur := by omega
      rw [this]
      cases s; simp only at h h' ⊢; subst h; subst h'; rfl

/-- Wrong: the error points to the end of the token. -/
def identEnd (s : Tok) : Bool × Tok :=
  let r := verifyIdentifier s
  if r.1 || r.2.done ≠ E_ERROR || s.done = E_ERROR then r else (false, { r.2 with cur := s.cur })
/-- Wrong: a digit may come first. -/
def identDigit (s : Tok) : Bool × Tok := if s.at (s.start.getD 0) = 49 then (true, s) else verifyIdentifier s
/-- Wrong: malformed text is an ordinary error. -/
def identDecode (s : Tok) : Bool × Tok :=
  let r := verifyIdentifier s
  (r.1, if r.2.done = E_DECODE then { r.2 with done := E_ERROR } else r.2)

def exTok (w : List Nat) : Tok := { mem := w, cur := w.length, inp := w.length, start := some 0 }

def IdentLaw : Prop :=
  IdentIs verifyIdentifier ∧ (∀ g, IdentIs g → g = verifyIdentifier) ∧ (∀ bs cs, decodeStrict bs = .ok cs → utf8Encode cs = bs) ∧
  ¬ IdentIs identEnd ∧ ¬ IdentIs identDigit ∧ ¬ IdentIs identDecode

theorem identLaw_proven : IdentLaw := by
  refine ⟨ident_is, fun g h => ?_, fun _ _ => decode_enc, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext s
    have a := h s
    have b := ident_is s
    by_cases h1 : s.extra = true
    · rw [a.1 h1, b.1 h1]
    · have h1 : s.extra = false := by simpa using h1
      by_cases h2 : s.decodingErred = true
      · rw [a.2.1 h1 h2, b.2.1 h1 h2]
      · have h2 : s.decodingErred = false := by simpa using h2
        have a := a.2.2 h1 h2
        have b := b.2.2 h1 h2
        cases hd : decodeStrict (tokenBytes s) with
        | error e => rw [a.1 e hd, b.1 e hd]
        | ok cs =>
          rcases id_split cs with hg | ⟨pre, ch, post, e, hp, hb⟩
          · rw [(a.2 cs hd).1 hg, (b.2 cs hd).1 hg]
          · rw [(a.2 cs hd).2 pre ch post e hp hb, (b.2 cs hd).2 pre ch post e hp hb]
  · have h := (((h (exTok [97, 36, 98])).2.2 rfl rfl).2 [97, 36, 98] rfl).2 [97] 36 [98] rfl (by simp [idPrefix]; decide) (by unfold badAfter; decide)
    exact absurd (congrArg (fun r => r.2.cur) h) (by decide)
  · have h := (((h (exTok [49, 97])).2.2 rfl rfl).2 [49, 97] rfl).2 [] 49 [97] rfl trivial (by unfold badAfter; decide)
    exact absurd (congrArg (fun r => r.1) h) (by decide)
  · have h := ((h (exTok [97, 255])).2.2 rfl rfl).1 (utf8Exn 255 1 1 "invalid start byte") rfl
    exact absurd (congrArg (fun r => r.2.done) h) (by decide)

end PyLean.PyGrammar.Support
