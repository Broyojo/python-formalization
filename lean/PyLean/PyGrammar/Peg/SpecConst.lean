import PyLean.PyGrammar.Peg.HelperProps
import PyLean.PyGrammar.Support.OffsetLaw
import PyLean.PyGrammar.Unparse.ReprRound

/-!
`_PyPegen_decoded_constant_from_token` (Parser/action_helpers.c:1457-1482), the literal text in the format spec of an
f-string or t-string, and what `_PyPegen_decode_string` (Parser/string_parser.c:242-248) makes of a text without a
backslash.
-/

namespace PyLean.PyGrammar.Peg

open Lexer Unparse

/-! ## UTF-8 of scalar values -/

/-- A code point that UTF-8 has: no surrogate. -/
def Scalar (c : Nat) : Prop := c < 0xD800 ∨ (0xE000 ≤ c ∧ c ≤ 0x10FFFF)

theorem and31 : ∀ a, a < 32 → (192 + a) &&& 31 = a := by decide
theorem and15 : ∀ a, a < 16 → (224 + a) &&& 15 = a := by decide
theorem and7 : ∀ a, a < 8 → (240 + a) &&& 7 = a := by decide
theorem and63 : ∀ a, a < 64 → (128 + a) &&& 63 = a := by decide

theorem or_lt (a b k : Nat) (h : b < 2 ^ k) : (a <<< k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

/-- One character. -/
theorem decode_enc (c : Nat) (hc : Scalar c) (f : Nat) (r : List Nat) :
    decodeReplace (f + 1) (utf8Enc c ++ r) = c :: decodeReplace f r := by
  unfold Scalar at hc
  rcases Support.enc_shape (c := c) (by omega) with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ <;> rw [e]
  · simp [decodeReplace, h]
  · have a1 : c / 64 < 32 := by omega
    have a2 : c % 64 < 64 := Nat.mod_lt _ (by decide)
    have v : (((192 + c / 64) &&& 31) <<< 6) ||| ((128 + c % 64) &&& 63) = c := by
      rw [and31 _ a1, and63 _ a2, or_lt _ _ 6 a2]; omega
    have n1 : ¬ 192 + c / 64 < 128 := by omega
    have n2 : 194 ≤ 192 + c / 64 := by omega
    have n3 : 192 + c / 64 < 224 := by omega
    have n4 : 128 + c % 64 < 192 := by omega
    simp only [List.cons_append, List.nil_append, decodeReplace, n1, n2, n3, n4, Nat.le_add_right, decide_true, Bool.and_self, if_true,
      if_false, v]
  · have a1 : c / 4096 < 16 := by omega
    have a2 : c / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
    have a3 : c % 64 < 64 := Nat.mod_lt _ (by decide)
    have v : (((224 + c / 4096) &&& 15) <<< 12) ||| (((128 + c / 64 % 64) &&& 63) <<< 6) ||| ((128 + c % 64) &&& 63) = c := by
      rw [and15 _ a1, and63 _ a2, and63 _ a3, Nat.or_assoc, or_lt _ _ 6 a3, or_lt _ _ 12 (by omega)]; omega
    have n1 : ¬ 224 + c / 4096 < 128 := by omega
    have n2 : ¬ 224 + c / 4096 < 224 := by omega
    have n3 : 224 + c / 4096 < 240 := by omega
    have n4 : 128 + c % 64 < 192 := by omega
    have lo : (if (224 + c / 4096 == 224) = true then 160 else 128) ≤ 128 + c / 64 % 64 := by
      split
      · rename_i h; simp only [beq_iff_eq] at h; omega
      · omega
    have hi : 128 + c / 64 % 64 ≤ (if (224 + c / 4096 == 237) = true then 159 else 191) := by
      split
      · rename_i h; simp only [beq_iff_eq] at h; omega
      · omega
    simp only [List.cons_append, List.nil_append, decodeReplace, n1, n2, n3, n4, lo, hi, Nat.le_add_right, decide_true, decide_false,
      Bool.and_self, Bool.and_false, Bool.false_eq_true, if_true, if_false, v]
  · have a1 : c / 262144 < 8 := by omega
    have a2 : c / 4096 % 64 < 64 := Nat.mod_lt _ (by decide)
    have a3 : c / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
    have a4 : c % 64 < 64 := Nat.mod_lt _ (by decide)
    have v : (((240 + c / 262144) &&& 7) <<< 18) ||| (((128 + c / 4096 % 64) &&& 63) <<< 12) ||| (((128 + c / 64 % 64) &&& 63) <<< 6) |||
        ((128 + c % 64) &&& 63) = c := by
      rw [and7 _ a1, and63 _ a2, and63 _ a3, and63 _ a4, Nat.or_assoc, Nat.or_assoc, or_lt _ _ 6 a4, or_lt _ _ 12 (by omega),
        or_lt _ _ 18 (by omega)]; omega
    have n1 : ¬ 240 + c / 262144 < 128 := by omega
    have n2 : ¬ 240 + c / 262144 < 224 := by omega
    have n3 : ¬ 240 + c / 262144 < 240 := by omega
    have n5 : 240 + c / 262144 < 245 := by omega
    have n4 : 128 + c % 64 < 192 := by omega
    have n6 : 128 + c / 64 % 64 < 192 := by omega
    have lo : (if (240 + c / 262144 == 240) = true then 144 else 128) ≤ 128 + c / 4096 % 64 := by
      split
      · rename_i h; simp only [beq_iff_eq] at h; omega
      · omega
    have hi : 128 + c / 4096 % 64 ≤ (if (240 + c / 262144 == 244) = true then 143 else 191) := by
      split
      · rename_i h; simp only [beq_iff_eq] at h; omega
      · omega
    simp only [List.cons_append, List.nil_append, decodeReplace, n1, n2, n3, n4, n5, n6, lo, hi, Nat.le_add_right, decide_true, decide_false,
      Bool.and_self, Bool.and_false, Bool.false_eq_true, if_true, if_false, v]

theorem decode_encode : ∀ (l : List Nat), (∀ c ∈ l, Scalar c) → ∀ f, l.length < f → decodeReplace f (utf8Encode l) = l
  | [], _, f + 1, _ => by simp [utf8Encode, decodeReplace]
  | c :: l, h, f + 1, hf => by
    rw [Support.enc_cons, decode_enc c (h c (by simp)), decode_encode l (fun x hx => h x (by simp [hx])) f (by simpa using hf)]

theorem encode_length : ∀ l : List Nat, l.length ≤ (utf8Encode l).length
  | [] => Nat.le_refl _
  | c :: l => by
    have := Support.enc_pos c
    have := encode_length l
    rw [Support.enc_cons, List.length_append, List.length_cons]; omega

theorem utf8_round (l : List Nat) (h : ∀ c ∈ l, Scalar c) : utf8Decode (utf8Encode l) = l :=
  decode_encode l h _ (by have := encode_length l; omega)

/-! ## A text without a backslash -/

/-- What `decode_unicode_with_escapes` writes for one character. -/
def esc8 (c : Nat) : List Nat := if c < 128 then [c] else 92 :: 85 :: hexN c 8

theorem hexN_zero : ∀ w, hexN 0 w = List.replicate w 48
  | 0 => rfl
  | w + 1 => by
    show hexN 0 w ++ [48] = _
    rw [hexN_zero w, List.replicate_succ']

theorem digitChar_hex : ∀ d, d < 16 → (Nat.digitChar d).toNat = hexDigit d := by decide

theorem toDigits_hexN : ∀ (w n : Nat), n < 16 ^ (w + 1) →
    (List.replicate (w + 1 - (Nat.toDigits 16 n).length) '0' ++ Nat.toDigits 16 n).map Char.toNat = hexN n (w + 1) ∧
      (Nat.toDigits 16 n).length ≤ w + 1 := by
  intro w
  induction w with
  | zero =>
    intro n h
    have h : n < 16 := by simpa using h
    rw [Nat.toDigits_of_lt_base h]
    refine ⟨?_, Nat.le_refl _⟩
    show [(Nat.digitChar n).toNat] = [hexDigit (n &&& 15)]
    rw [digitChar_hex n h, show n &&& 15 = n % 16 from Nat.and_two_pow_sub_one_eq_mod n 4, Nat.mod_eq_of_lt h]
  | succ w ih =>
    intro n h
    have hand : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4
    have hsh : n >>> 4 = n / 16 := by simp [Nat.shiftRight_eq_div_pow]
    by_cases hn : n < 16
    · rw [Nat.toDigits_of_lt_base hn]
      refine ⟨?_, by simp⟩
      show _ = hexN (n >>> 4) (w + 1) ++ [hexDigit (n &&& 15)]
      rw [hsh, Nat.div_eq_of_lt hn, hexN_zero, hand, Nat.mod_eq_of_lt hn, ← digitChar_hex n hn, List.map_append, List.map_replicate]
      rfl
    · have hq : n / 16 < 16 ^ (w + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h; exact h
      obtain ⟨i1, i2⟩ := ih (n / 16) hq
      have e : Nat.toDigits 16 n = Nat.toDigits 16 (n / 16) ++ [Nat.digitChar (n % 16)] := Nat.toDigits_of_base_le (by decide) (by omega)
      rw [e]
      refine ⟨?_, by rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega⟩
      show _ = hexN (n >>> 4) (w + 1) ++ [hexDigit (n &&& 15)]
      rw [hsh, hand, ← i1, ← digitChar_hex _ (Nat.mod_lt n (by decide)), ← List.append_assoc, List.map_append, List.length_append]
      have : w + 1 + 1 - ((Nat.toDigits 16 (n / 16)).length + [Nat.digitChar (n % 16)].length) =
          w + 1 - (Nat.toDigits 16 (n / 16)).length := by simp only [List.length_cons, List.length_nil]; omega
      rw [this]; rfl

theorem hex8_eq (c : Nat) (h : c < 16 ^ 8) : hex8 c = hexN c 8 := (toDigits_hexN 7 c h).1

theorem enc_low {c : Nat} (h : c < 128) : utf8Enc c = [c] := by simp [utf8Enc, h]

theorem enc_high {c : Nat} (hc : Scalar c) (h : ¬ c < 128) : ∀ b ∈ utf8Enc c, 128 ≤ b := by
  unfold Scalar at hc
  rcases Support.enc_shape (c := c) (by omega) with ⟨h1, -⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩
  · exact absurd h1 h
  all_goals
    intro b hb
    rw [e] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega

/-- The run of bytes above 127 is the run of characters above 127. -/
theorem run_split : ∀ (l : List Nat), (∀ c ∈ l, Scalar c) →
    (utf8Encode l).takeWhile (fun b => decide (b ≥ 0x80)) = utf8Encode (l.takeWhile fun c => decide (128 ≤ c)) ∧
    (utf8Encode l).drop ((utf8Encode l).takeWhile (fun b => decide (b ≥ 0x80))).length = utf8Encode (l.dropWhile fun c => decide (128 ≤ c))
  | [], _ => ⟨rfl, rfl⟩
  | c :: l, h => by
    obtain ⟨i1, i2⟩ := run_split l fun x hx => h x (by simp [hx])
    rw [Support.enc_cons]
    by_cases hc : c < 128
    · have hd : decide (128 ≤ c) = false := by simpa using hc
      rw [enc_low hc, List.takeWhile_cons_of_neg (by simpa using hc), List.dropWhile_cons_of_neg (by simpa using hc)]
      refine ⟨?_, ?_⟩
      · rw [List.cons_append, List.takeWhile_cons_of_neg (by simpa using hc)]; rfl
      · rw [List.cons_append, List.takeWhile_cons_of_neg (by simpa using hc), Support.enc_cons, enc_low hc]; rfl
    · have ha : ∀ b ∈ utf8Enc c, decide (b ≥ 0x80) = true := fun b hb => by
        simpa using enc_high (h c (by simp)) hc b hb
      rw [List.takeWhile_append_of_pos ha, List.takeWhile_cons_of_pos (by simpa using hc), List.dropWhile_cons_of_pos (by simpa using hc),
        i1, Support.enc_cons]
      refine ⟨rfl, ?_⟩
      rw [List.length_append, ← List.drop_drop, List.drop_left, ← i1, i2]

theorem flat_run (l : List Nat) (h : ∀ c ∈ l, Scalar c) (h2 : ∀ c ∈ l, 128 ≤ c) :
    l.flatMap (fun x => 92 :: 85 :: hex8 x) = l.flatMap esc8 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hs := h c (by simp)
    have hc := h2 c (by simp)
    unfold Scalar at hs
    rw [List.flatMap_cons, List.flatMap_cons, ih (fun x hx => h x (by simp [hx])) (fun x hx => h2 x (by simp [hx])),
      hex8_eq c (by omega), esc8, if_neg (by omega)]

/-- One round of the loop on a byte that is no backslash. -/
theorem escape_step (f b : Nat) (r : List Nat) (h : b ≠ 92) :
    escapeNonAscii (f + 1) (b :: r) =
      if b ≥ 0x80 then (utf8Decode ((b :: r).takeWhile fun b => decide (b ≥ 0x80))).flatMap (fun x => 92 :: 85 :: hex8 x) ++
        escapeNonAscii f ((b :: r).drop ((b :: r).takeWhile fun b => decide (b ≥ 0x80)).length)
      else b :: escapeNonAscii f r := by
  have e : ∀ x, b :: r = 92 :: x → False := fun x hx => h (by cases hx; rfl)
  rw [escapeNonAscii.eq_def]
  simp only [e, imp_false, not_false_eq_true, implies_true, List.nil_append]

theorem escape_text : ∀ (n : Nat) (l : List Nat), l.length ≤ n → (∀ c ∈ l, Scalar c) → 92 ∉ l → ∀ f, (utf8Encode l).length < f →
    escapeNonAscii f (utf8Encode l) = l.flatMap esc8 := by
  intro n
  induction n with
  | zero =>
    intro l hl _ _ f hf
    cases l with
    | nil => cases f with
      | zero => cases hf
      | succ f => simp [utf8Encode, escapeNonAscii]
    | cons => simp at hl
  | succ n ih =>
    intro l hl hs hb f hf
    cases f with
    | zero => cases hf
    | succ f =>
    cases l with
    | nil => simp [utf8Encode, escapeNonAscii]
    | cons c l =>
      have hb1 : c ≠ 92 := fun h => hb (by simp [h])
      have hb2 : 92 ∉ l := fun h => hb (by simp [h])
      have hs2 : ∀ x ∈ l, Scalar x := fun x hx => hs x (by simp [hx])
      by_cases hc : c < 128
      · have e : utf8Encode (c :: l) = c :: utf8Encode l := by rw [Support.enc_cons, enc_low hc]; rfl
        rw [e] at hf ⊢
        have hc' : ¬ c ≥ 0x80 := by omega
        have := ih l (by simpa using hl) hs2 hb2 f (by simpa using hf)
        rw [escape_step f c _ hb1, if_neg hc', this, List.flatMap_cons, esc8, if_pos hc]
        rfl
      · obtain ⟨r1, r2⟩ := run_split (c :: l) hs
        have hp := Support.enc_pos c
        obtain ⟨b, bs, hbs⟩ : ∃ b bs, utf8Encode (c :: l) = b :: bs := by
          rw [Support.enc_cons]
          cases he : utf8Enc c with
          | nil => rw [he] at hp; cases hp
          | cons b bs => exact ⟨b, bs ++ utf8Encode l, rfl⟩
        have hbh : b ≥ 0x80 := by
          refine enc_high (hs c (by simp)) hc b ?_
          rw [Support.enc_cons] at hbs
          cases he : utf8Enc c with
          | nil => rw [he] at hp; cases hp
          | cons x xs => rw [he] at hbs; cases hbs; simp
        have hb92 : b ≠ 92 := by omega
        have hstep : escapeNonAscii (f + 1) (utf8Encode (c :: l)) =
            (utf8Decode ((utf8Encode (c :: l)).takeWhile fun b => decide (b ≥ 0x80))).flatMap (fun x => 92 :: 85 :: hex8 x) ++
              escapeNonAscii f ((utf8Encode (c :: l)).drop ((utf8Encode (c :: l)).takeWhile fun b => decide (b ≥ 0x80)).length) := by
          rw [hbs, escape_step f b bs hb92, if_pos hbh]
        have hsub : (c :: l).takeWhile (fun c => decide (128 ≤ c)) ++ (c :: l).dropWhile (fun c => decide (128 ≤ c)) = c :: l :=
          List.takeWhile_append_dropWhile
        have hts : ∀ x ∈ (c :: l).takeWhile (fun c => decide (128 ≤ c)), Scalar x := fun x hx =>
          hs x (List.takeWhile_subset _ hx)
        have hth : ∀ x ∈ (c :: l).takeWhile (fun c => decide (128 ≤ c)), 128 ≤ x := fun x hx => by
          have := List.all_takeWhile (p := fun c => decide (128 ≤ c)) (l := c :: l)
          simpa using List.all_eq_true.1 this x hx
        have hdw : (c :: l).dropWhile (fun c => decide (128 ≤ c)) = l.dropWhile fun c => decide (128 ≤ c) :=
          List.dropWhile_cons_of_pos (by simpa using hc)
        have hlen : (l.dropWhile fun c => decide (128 ≤ c)).length ≤ l.length := (List.dropWhile_sublist _).length_le
        have hdl : (utf8Encode (l.dropWhile fun c => decide (128 ≤ c))).length < f := by
          have h1 := congrArg List.length r2
          rw [List.length_drop, hdw] at h1
          have h3 : 0 < (utf8Encode (c :: l)).length := by rw [hbs]; simp
          have h2 : 0 < ((utf8Encode (c :: l)).takeWhile fun b => decide (b ≥ 0x80)).length := by
            rw [hbs, List.takeWhile_cons_of_pos (by simpa using hbh)]; simp
          omega
        rw [hstep, r2, r1, utf8_round _ hts, flat_run _ hts hth, hdw,
          ih _ (by simp only [List.length_cons] at hl; omega) (fun x hx => hs2 x (List.dropWhile_subset _ hx))
            (fun h => hb2 (List.dropWhile_subset _ h)) f hdl, ← hdw, ← List.flatMap_append, hsub]

theorem esc8_length (c : Nat) : 0 < (esc8 c).length := by unfold esc8; split <;> simp

theorem dec_esc8 (ucn : List (List Nat × Nat)) (buf : Array Nat) : ∀ (l : List Nat) (f p : Nat) (acc : List Nat),
    (∀ c ∈ l, Scalar c) → 92 ∉ l → At buf p (l.flatMap esc8) → p + (l.flatMap esc8).length = buf.size → l.length < f →
    decodeUnicodeEscape ucn buf f p acc none = .ok (acc.reverse ++ l, none)
  | [], f + 1, p, acc, _, _, _, hp, _ => by
    have : p ≥ buf.size := by simp at hp; omega
    rw [decodeUnicodeEscape, if_pos this, List.append_nil]
  | c :: l, f + 1, p, acc, hs, hb, ha, hp, hf => by
    have hb1 : c ≠ 92 := fun h => hb (by simp [h])
    have hsc := hs c (by simp)
    rw [List.flatMap_cons] at ha hp
    have ih := dec_esc8 ucn buf l f (p + (esc8 c).length) (c :: acc) (fun x hx => hs x (by simp [hx])) (fun h => hb (by simp [h]))
      ha.right (by rw [List.length_append] at hp; omega) (by simpa using hf)
    have hstep : decodeUnicodeEscape ucn buf (f + 1) p acc none = decodeUnicodeEscape ucn buf f (p + (esc8 c).length) (c :: acc) none := by
      have hl := ha.left
      unfold esc8 at hl ⊢
      split
      · rename_i h
        rw [if_pos h] at hl
        obtain ⟨h1, h2⟩ := hl 0 (by simp)
        exact dec_plain ucn buf f p acc none c (by simpa using h1) (by simpa using h2) hb1
      · rename_i h
        rw [if_neg h] at hl
        obtain ⟨h1, h2, h3⟩ := at_pair hl
        have hr : At buf (p + 2) (hexN c 8) := At.right (a := [92, 85]) hl
        have hc16 : c < 16 ^ 8 := by unfold Scalar at hsc; omega
        have hd := hexDigits_hexN buf 8 c (p + 2) 0 hc16 hr
        rw [Nat.zero_mul, Nat.zero_add] at hd
        rw [dec_hex ucn buf f p acc none 85 8 c h1 h2 h3 (.inr (.inr ⟨rfl, rfl⟩)) hd (by unfold Scalar at hsc; omega)]
        simp [hexN_length]
    rw [hstep, ih]
    simp

theorem flat_len (l : List Nat) : l.length ≤ (l.flatMap esc8).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons c l ih =>
    have := esc8_length c
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- A text without a backslash is what it says, for the raw and for the other decoder, and nothing is warned of. -/
theorem decode_text (raw : Bool) (l : List Nat) (hs : ∀ c ∈ l, Scalar c) (hb : raw = true ∨ 92 ∉ l) (t : Option Token) (p : PS) :
    decodeString raw (utf8Encode l) t p = (some l, p) := by
  cases raw with
  | true => show (some (utf8Decode (utf8Encode l)), p) = _; rw [utf8_round l hs]
  | false =>
    have hb : 92 ∉ l := hb.resolve_left (by decide)
    have he := escape_text l.length l (Nat.le_refl _) hs hb ((utf8Encode l).length + 1) (Nat.lt_succ_self _)
    have hd := dec_esc8 p.cfg.ucn (l.flatMap esc8).toArray l ((l.flatMap esc8).toArray.size + 1) 0 [] hs hb (at_toArray _)
      (by simp) (by have := flat_len l; rw [List.size_toArray]; omega)
    simp only [decodeString, Bool.false_eq_true, if_false, decodeUnicodeWithEscapes, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, he]
    rw [hd]
    rfl

/-! ## `_PyPegen_decoded_constant_from_token` -/

/-- The token `t` is the plain literal `'''...'''`, or `r'''...'''`, with the text of `m`. -/
def SameText (raw : Bool) (m t : Token) : Prop :=
  t.bytes = (if raw then [114] else []) ++ [39, 39, 39] ++ m.bytes ++ [39, 39, 39]

/-- What `_PyPegen_decoded_constant_from_token(p, m)` gives. Whether the text is raw is `tok_mode->raw` of the f-string that
the tokenizer is in. (1) With the plain string literal of the same text: its value in a `Constant` without a kind at the place of
`m`, and `NULL` where the literal does not decode. (2) The state left, with the warnings and the exception that is set, is the
literal's too, if that is on the same line and of the same token type; the type matters for `\\{` and `\\}` only, of which an
f-string does not warn. (A plain literal without a backslash is decoded as raw, this text is not: (3) covers it.) (3) A text
without a backslash, or a raw one, is its characters, and nothing else changes. -/
def FormatConstOf (f : Token → PM Ast) : Prop := ∀ (m : Token) (p : PS),
  let raw := p.tok.insideFString && p.tok.mode.raw
  (∀ t, SameText raw m t → (raw = true ∨ 92 ∈ m.bytes) →
    (f m p).1 = (match (parseString t p).1 with
      | .str v => .node .Constant [.const (.str v), .null] (some (tokLoc m))
      | _ => .null) ∧
    (t.lineno = m.lineno → t.type = m.type → (f m p).2 = (parseString t p).2)) ∧
  (∀ l, m.bytes = utf8Encode l → (∀ c ∈ l, Scalar c) → (raw = true ∨ 92 ∉ l) →
    f m p = (.node .Constant [.const (.str l), .null] (some (tokLoc m)), p))

/-- The action of the rules `fstring_format_spec` and `tstring_format_spec`. -/
def formatConst (m : Token) : PM Ast := callHelper .decoded_constant_from_token [.tok m]

theorem formatConst_eq (m : Token) (p : PS) :
    formatConst m p = match decodeString (p.tok.insideFString && p.tok.mode.raw) m.bytes (some m) p with
      | (some v, q) => (.node .Constant [.const (.str v), .null] (some (tokLoc m)), q)
      | (none, q) => (.null, q) := by
  show (match decodeString (p.tok.insideFString && p.tok.mode.raw) m.bytes (some m) p with
    | (r, q) => (match r with
      | none => (pure Ast.null : PM Ast)
      | some s => pure (mkAt .Constant [.const (.str s), .null] (tokLoc m))) q) = _
  rcases decodeString (p.tok.insideFString && p.tok.mode.raw) m.bytes (some m) p with ⟨_ | v, q⟩
  · rfl
  · show (mkAt .Constant [.const (.str v), .null] (tokLoc m), q) = _
    rw [mkAt_const_str]

/-- The token given to the decoder matters for its line and type only. -/
theorem decodeString_tok (r : Bool) (s : List Nat) (t m : Token) (h : t.lineno = m.lineno) (h2 : t.type = m.type) (p : PS) :
    decodeString r s (some t) p = decodeString r s (some m) p := by
  cases r
  · have w : ∀ buf ptr, warnInvalidEscapeSeq buf ptr t = warnInvalidEscapeSeq buf ptr m := by
      intro buf ptr; unfold warnInvalidEscapeSeq; rw [h, h2]
    simp only [decodeString, Bool.false_eq_true, ↓reduceIte, decodeUnicodeWithEscapes, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure]
    cases decodeUnicodeEscape p.cfg.ucn (escapeNonAscii (s.length + 1) s).toArray
      ((escapeNonAscii (s.length + 1) s).toArray.size + 1) 0 [] none with
    | error e => rfl
    | ok vi =>
      obtain ⟨v, _ | ptr⟩ := vi
      · rfl
      · dsimp only; rw [w]
  · rfl

theorem formatConst_spec : FormatConstOf formatConst := by
  intro m p raw
  refine ⟨fun t ht hr => ?_, fun l hm hs hb => ?_⟩
  · have hraw : (raw || !m.bytes.contains 92) = raw := by
      rcases hr with h | h
      · rw [h]; rfl
      · have : m.bytes.contains 92 = true := by simpa using h
        rw [this]; exact Bool.or_false _
    have hv := decodeString_val raw m.bytes (some t) (some m) p
    have hf := formatConst_eq m p
    rw [show (p.tok.insideFString && p.tok.mode.raw) = raw from rfl] at hf
    have hp := parseString_triple t m.bytes raw ht p
    rw [hraw] at hp
    rw [hf, hp]
    refine ⟨?_, fun h2 h3 => ?_⟩
    · revert hv
      rcases decodeString raw m.bytes (some m) p with ⟨r1, q1⟩
      rcases decodeString raw m.bytes (some t) p with ⟨r2, q2⟩
      intro hv
      simp only at hv
      subst hv
      cases r2 <;> rfl
    · rw [decodeString_tok raw m.bytes t m h2 h3 p]
      rcases decodeString raw m.bytes (some m) p with ⟨_ | v, q⟩ <;> rfl
  · rw [formatConst_eq, hm, decode_text _ l hs hb]

/-- `FormatConstOf` of the function that the parser runs. -/
def FormatConst : Prop := FormatConstOf formatConst
theorem formatConst_proven : FormatConst := formatConst_spec

/-! ### Wrong functions -/

/-- The text as it stands, escapes and all: `_PyPegen_constant_from_token`. -/
def constVerbatim (m : Token) : PM Ast := callHelper .constant_from_token [.tok m]
/-- Never raw. -/
def constNoRaw (m : Token) : PM Ast := do
  match ← decodeString false m.bytes (some m) with
  | none => return .null
  | some s => return mkAt .Constant [.const (.str s), .null] (tokLoc m)
/-- Always raw. -/
def constRaw (m : Token) : PM Ast := do
  match ← decodeString true m.bytes (some m) with
  | none => return .null
  | some s => return mkAt .Constant [.const (.str s), .null] (tokLoc m)
/-- A decode error made a `SyntaxError`, as the parts of an f-string have it. -/
def constSyntax (m : Token) : PM Ast := do
  match ← formatConst m with
  | .null => do let _ ← raiseDecodeKnown (tokLoc m); return .null
  | v => return v
/-- Always fails. -/
def constFails (_ : Token) : PM Ast := do setErr { cls := "UnicodeDecodeError", msg := "" }; return .null
/-- At the start of the file. -/
def constPlace (m : Token) : PM Ast := do
  match ← formatConst m with
  | .node k a _ => return .node k a (some ⟨1, 0, 1, 0⟩)
  | v => return v

/-- In an f-string, raw or not. -/
def inF (raw : Bool) : PS := { (default : PS) with tok := { (default : TokState) with modeIndex := 1, modes := [{ (default : Mode) with raw := raw }] } }
def tokOf (b : List Nat) : Token := { (default : Token) with type := TokKind.FSTRING_MIDDLE.num, bytes := b, lineno := 7, colOffset := 3, endLineno := 7, endColOffset := 5 }
/-- `\\t`, `\\x`, `>3`. -/
def tabT : Token := tokOf [92, 116]
def badT : Token := tokOf [92, 120]
def plainT : Token := tokOf [62, 51]
def lit (r : Bool) (b : List Nat) : Token :=
  { tokOf ((if r then [114] else []) ++ [39, 39, 39] ++ b ++ [39, 39, 39]) with colOffset := 0 }

/-- The text and the place of a `Constant`, and the class of the exception that is set. -/
def look (r : Ast × PS) : Option (List Nat × Int × Int) × Option String :=
  (match r.1 with
    | .node _ (.const (.str s) :: _) (some l) => some (s, l.lineno, l.colOffset)
    | _ => none, r.2.tok.err.map (·.cls))

theorem const_at {f : Token → PM Ast} (h : FormatConstOf f) (raw : Bool) (b : List Nat) (hb : 92 ∈ b) :
    look (f (tokOf b) (inF raw)) = look (formatConst (tokOf b) (inF raw)) := by
  obtain ⟨a1, a2⟩ := (h (tokOf b) (inF raw)).1 (lit raw b) rfl (.inr hb)
  obtain ⟨b1, b2⟩ := (formatConst_spec (tokOf b) (inF raw)).1 (lit raw b) rfl (.inr hb)
  have e : f (tokOf b) (inF raw) = formatConst (tokOf b) (inF raw) :=
    Prod.ext (a1.trans b1.symm) ((a2 rfl rfl).trans (b2 rfl rfl).symm)
  rw [e]

theorem not_verbatim : ¬ FormatConstOf constVerbatim := fun h => absurd (const_at h false [92, 116] (by decide)) (by decide +kernel)
theorem not_noRaw : ¬ FormatConstOf constNoRaw := fun h => absurd (const_at h true [92, 116] (by decide)) (by decide +kernel)
theorem not_raw : ¬ FormatConstOf constRaw := fun h => absurd (const_at h false [92, 116] (by decide)) (by decide +kernel)
theorem not_syntax : ¬ FormatConstOf constSyntax := fun h => absurd (const_at h false [92, 120] (by decide)) (by decide +kernel)
theorem not_fails : ¬ FormatConstOf constFails := fun h => absurd (const_at h false [92, 116] (by decide)) (by decide +kernel)
theorem not_place : ¬ FormatConstOf constPlace := fun h => absurd (const_at h false [92, 116] (by decide)) (by decide +kernel)

end PyLean.PyGrammar.Peg
