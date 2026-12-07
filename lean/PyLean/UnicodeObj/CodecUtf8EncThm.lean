import PyLean.UnicodeObj.CodecUtf8EncStd

/-!
The statements about the 3.15 UTF-8 encoder (CodecUtf8Enc.lean): no write past the writer, what it
does at the first surrogate for any handler, the inline handlers in closed form, `strict`, and the
round trip through the decoder of CodecUtf8Dec.lean.
-/

namespace PyLean.UnicodeObj

open PyLean

/-! ## The first surrogate, and the cache -/

theorem first_sur : ∀ (s : Str), (∃ c ∈ s, isSurrogate c = true) →
    ∃ pre c r, s = pre ++ c :: r ∧ (∀ x ∈ pre, isSurrogate x = false) ∧ isSurrogate c = true
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: t, h => by
    by_cases ha : isSurrogate a = true
    · exact ⟨[], a, t, rfl, by simp, ha⟩
    · obtain ⟨c, hc, hs⟩ := h
      rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd hs ha
      · obtain ⟨pre, c', r, h1, h2, h3⟩ := first_sur t ⟨c, hc, hs⟩
        refine ⟨a :: pre, c', r, by simp [h1], ?_, h3⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa using ha
        · exact h2 x hx

/-- `strict` at the first surrogate, from the start. -/
theorem strict_out (nameOf : Nat → Option Str) (pre : Str) (c : Nat) (r : Str) (mcs fuel : Nat)
    (hpre : ∀ x ∈ pre, isSurrogate x = false) (hc : isSurrogate c = true) (hf : pre.length < fuel) :
    u8Out (.std .strict) nameOf (pre ++ c :: r) mcs fuel [] 0 =
      .error (encodeError "utf-8" (pre ++ c :: r) pre.length (pre.length + 1 + surRunLen r)
        "surrogates not allowed") := by
  rw [out_prefix _ nameOf _ mcs [] pre (c :: r) fuel 0 (by simp) hpre (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, fuel - pre.length = k + 1 := ⟨fuel - pre.length - 1, by omega⟩
  rw [hk, Nat.zero_add, run_step _ nameOf _ mcs k [] pre.length c r (by simp) hc]
  simp [u8Inline, u8AfterCall, encHandlerStep, encodeHandlerCall, Except.map]

/-- `unicode_fill_utf8` refuses a string with a surrogate. -/
theorem fill_ne_ok (pre : Str) (c : Nat) (r : Str) (hpre : ∀ x ∈ pre, isSurrogate x = false)
    (hc : isSurrogate c = true) : ∀ b, unicodeFillUtf8 (pre ++ c :: r) ≠ .ok b := by
  intro b
  unfold unicodeFillUtf8 utf8Encoder
  dsimp only
  by_cases hb : ((pre ++ c :: r).length : Int) > ssizeMax / (mcsOf (canonicalKind (pre ++ c :: r)) : Int)
  · simp only [hb, ↓reduceIte]; intro h; cases h
  · simp only [hb, ↓reduceIte]
    have key := loop_u8Out (.std .strict) (fun _ => none) (pre ++ c :: r)
      (mcsOf (canonicalKind (pre ++ c :: r))) ((pre ++ c :: r).length + 1) [] 0
      { out := [], size := ((mcsOf (canonicalKind (pre ++ c :: r)) * (pre ++ c :: r).length : Nat) : Int) }
    rw [strict_out _ pre c r _ _ hpre hc (by simp; omega)] at key
    generalize u8EncLoop (.std .strict) (fun _ => none) (pre ++ c :: r)
      (mcsOf (canonicalKind (pre ++ c :: r))) ((pre ++ c :: r).length + 1) [] 0
      { out := [], size := ((mcsOf (canonicalKind (pre ++ c :: r)) * (pre ++ c :: r).length : Nat) : Int) } = q
      at key ⊢
    obtain ⟨w, x⟩ := q
    cases x with
    | error e => simp
    | ok u => simp [Except.map] at key

theorem cache_none (pre : Str) (c : Nat) (r : Str) (filled : Bool) (hpre : ∀ x ∈ pre, isSurrogate x = false)
    (hc : isSurrogate c = true) : utf8CacheOf (pre ++ c :: r) filled = none :=
  cache_none_sur _ filled (c := c) (by simp) hc (fill_ne_ok pre c r hpre hc)

/-! ## The writer -/

/-- `STRINGLIB(utf8_encoder)` (Objects/stringlib/codecs.h:258-482) never writes past the end of its
`PyBytesWriter`, whatever the error handler does: a registered function may be called any number
of times, return any replacement, and any position, behind the error included. So
`PyBytesWriter_FinishWithPointer` never refuses (bytesobject.c:3877-3880, :3933-3937), and when
there is no UTF-8 cache, `unicode_encode_utf8` (unicodeobject.c:5739-5782) is the size check of
codecs.h:282 and otherwise what the loop writes. -/
def Utf8EncodeFits : Prop :=
  ∀ (s : Str) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat),
    (utf8Encoder s H nameOf fuel).1.fits = true ∧
      ((utf8Encoder s H nameOf fuel).1.out.length : Int) ≤ (utf8Encoder s H nameOf fuel).1.size ∧
    ∀ filled, utf8CacheOf s filled = none →
      unicodeEncodeUtf8 (.str s filled) H nameOf fuel =
        if u8TooBig s then .error wideMemoryError else u8Out H nameOf s (u8Mcs s) fuel [] 0

theorem utf8EncodeFits_proven : Utf8EncodeFits := fun s H nameOf fuel =>
  ⟨(utf8Encoder_fits s H nameOf fuel).1, (utf8Encoder_fits s H nameOf fuel).2,
    fun filled hc => encode_loop s filled H nameOf fuel hc⟩

/-! ## Any handler -/

theorem map_match (g : Bytes → Bytes) (o : Option PyExc) (y : Py Bytes) :
    (match o with | some x => (.error x : Py Bytes) | none => y).map g =
      match o with | some x => .error x | none => y.map g := by
  cases o <;> rfl

/-- What `unicode_encode_utf8` does at the first surrogate of a string, for every error handler.
Up to it, Table 3-6 of each character. Then the run of surrogates `p..e` goes to the handler in
one call: C's own refusals first (`u8Inline`: the size check of the `backslashreplace` and
`xmlcharrefreplace` helpers, and `surrogateescape` reaching a surrogate outside U+DC80..U+DCFF),
then `unicode_encode_call_errorhandler` with `surrogates not allowed`; its exception is the
result; a `str` replacement that is not ASCII raises `UnicodeEncodeError` over `p..e`; otherwise
the replacement's bytes are written and the encoder goes on from the returned position, with the
handler's view of the exception. All under the size check of codecs.h:282. -/
def Utf8EncodeResume : Prop :=
  ∀ (pre : Str) (c : Nat) (r : Str) (filled : Bool) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat),
    (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true → pre.length < fuel →
    unicodeEncodeUtf8 (.str (pre ++ c :: r) filled) H nameOf fuel =
      if u8TooBig (pre ++ c :: r) then .error wideMemoryError
      else match u8Inline H (pre ++ c :: r) pre.length (pre.length + 1 + surRunLen r) with
        | some x => .error x
        | none => (u8AfterCall H nameOf (pre ++ c :: r) (u8Mcs (pre ++ c :: r)) (fuel - pre.length - 1) []
            pre.length (pre.length + 1 + surRunLen r)).map (pre.flatMap specUtf8 ++ ·)

theorem utf8EncodeResume_proven : Utf8EncodeResume := by
  intro pre c r filled H nameOf fuel hpre hc hf
  rw [encode_loop _ filled H nameOf fuel (cache_none pre c r filled hpre hc)]
  split
  · rfl
  · rw [out_prefix _ nameOf _ _ [] pre (c :: r) fuel 0 (by simp) hpre (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, fuel - pre.length = k + 1 := ⟨fuel - pre.length - 1, by omega⟩
    rw [hk, Nat.zero_add, run_step _ nameOf _ _ k [] pre.length c r (by simp) hc,
      show k + 1 - 1 = k by omega]
    have : pre.flatMap utf8EncodeChar = pre.flatMap specUtf8 :=
      flatMap_congr' (fun x _ => (specUtf8_eq x).symm)
    rw [this]
    cases u8Inline H (pre ++ c :: r) pre.length (pre.length + 1 + surRunLen r) <;> rfl

/-! ## The inline handlers -/

/-- Table 3-6 for the other characters, `f` for a surrogate. -/
def encG (f : Nat → Bytes) (c : Nat) : Bytes := if isSurrogate c then f c else specUtf8 c

theorem encode_closed (s : Str) (filled : Bool) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat)
    (f : Nat → Bytes) (hf : s.length < fuel)
    (hstep : ∀ hist i ch rest, s.drop i = ch :: rest → isSurrogate ch = true →
      ∃ ops, surStep H nameOf s (u8Mcs s) hist i rest = .go hist (i + 1 + surRunLen rest) ops ∧
        opsBytes ops = ((s.drop i).take (i + 1 + surRunLen rest - i)).flatMap f) :
    unicodeEncodeUtf8 (.str s filled) H nameOf fuel =
      if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError else .ok (s.flatMap (encG f)) := by
  by_cases hsur : ∃ c ∈ s, isSurrogate c = true
  · obtain ⟨pre, c, r, hs, hpre, hc⟩ := first_sur s hsur
    obtain ⟨c0, hc0, hs0⟩ := hsur
    have hna := not_ascii_of_sur hc0 hs0
    rw [encode_loop s filled H nameOf fuel (by rw [hs]; exact cache_none pre c r filled hpre hc)]
    simp only [hna, ne_eq, not_false_eq_true, true_and]
    split
    · rfl
    · rw [closed_out H nameOf s (u8Mcs s) f hstep fuel [] 0 (by simpa using hf)]
      rfl
  · have hs : ∀ c ∈ s, isSurrogate c = false := by
      intro c hc
      by_cases h : isSurrogate c = true
      · exact absurd ⟨c, hc, h⟩ hsur
      · simpa using h
    rw [utf8EncodeExact_proven s filled H nameOf fuel hf hs]
    split
    · rfl
    · congr 1
      exact flatMap_congr' (fun c hc => by simp [encG, hs c hc])

set_option maxRecDepth 10000 in
theorem or80 : ∀ x < 64, 0x80 ||| x = 0x80 + x := by decide
set_option maxRecDepth 10000 in
theorem orc0 : ∀ x < 32, 0xc0 ||| x = 0xc0 + x := by decide
set_option maxRecDepth 10000 in
theorem ore0 : ∀ x < 16, 0xe0 ||| x = 0xe0 + x := by decide
set_option maxRecDepth 10000 in
theorem orf0 : ∀ x < 8, 0xf0 ||| x = 0xf0 + x := by decide

theorem and3f (x : Nat) : x &&& 0x3f = x % 64 := by
  first
  | exact Nat.and_two_pow_sub_one_eq_mod x 6
  | exact Nat.and_pow_two_sub_one_eq_mod x 6

theorem shr (x n : Nat) : x >>> n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n

theorem bytes3 (ch : Nat) (h : ch < 0x10000) :
    [0xe0 ||| (ch >>> 12), 0x80 ||| ((ch >>> 6) &&& 0x3f), 0x80 ||| (ch &&& 0x3f)] =
      [0xe0 + ch / 4096, 0x80 + ch / 64 % 64, 0x80 + ch % 64] := by
  rw [shr, shr, and3f, and3f, ore0 _ (by simp only [Nat.reducePow]; omega), or80 _ (by omega),
    or80 _ (by omega)]

/-- `surrogatepass` writes Table 3-6 applied to the surrogate code point. -/
theorem pass_spec (c : Nat) (hs : isSurrogate c = true) : surrogatePassBytes .utf8 c = specUtf8 c := by
  simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hs
  rw [specUtf8_eq]
  unfold surrogatePassBytes utf8EncodeChar
  rw [bytes3 c (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- The handlers C writes out inline, over the whole string. `surrogatepass` gives Table 3-6
applied to every code point, surrogates included; `replace` one `?` per surrogate; `ignore`
nothing; `surrogateescape`, on a string whose surrogates are all U+DC80..U+DCFF, the byte each one
stands for; `backslashreplace` and `xmlcharrefreplace` the escape of each surrogate (`\udXXX`,
`&#NNNNN;`) when their size check cannot fire, that is when `10 * len ≤ PY_SSIZE_T_MAX`
(`Utf8EncodeResume` says what happens when it can, and what `surrogateescape` does at a surrogate
outside U+DC80..U+DCFF). A string above `PY_SSIZE_T_MAX / max_char_size` that is not ASCII gets
`MemoryError` (codecs.h:282). -/
def Utf8EncodeStd : Prop :=
  ∀ (s : Str) (filled : Bool) (nameOf : Nat → Option Str) (fuel : Nat), s.length < fuel →
    let enc (h : ErrHandler) := unicodeEncodeUtf8 (.str s filled) (.std h) nameOf fuel
    let mem := canonicalKind s ≠ .ascii ∧ u8TooBig s
    let out (f : Nat → Bytes) : Py Bytes := if mem then .error wideMemoryError else .ok (s.flatMap (encG f))
    enc .surrogatepass = (if mem then .error wideMemoryError else .ok (s.flatMap specUtf8)) ∧
    enc .replace = out (fun _ => [63]) ∧
    enc .ignore = out (fun _ => []) ∧
    ((∀ c ∈ s, isSurrogate c = true → escapable c = true) →
      enc .surrogateescape = out (fun c => [c - 0xdc00])) ∧
    (10 * (s.length : Int) ≤ ssizeMax →
      enc .backslashreplace = out escapeEncodeChar ∧ enc .xmlcharrefreplace = out xmlRef)

theorem utf8EncodeStd_proven : Utf8EncodeStd := by
  intro s filled nameOf fuel hf
  dsimp only
  refine ⟨?_, encode_closed s filled _ nameOf fuel _ hf (step_replace nameOf s _),
    encode_closed s filled _ nameOf fuel _ hf (step_ignore nameOf s _),
    fun h => encode_closed s filled _ nameOf fuel _ hf (step_se nameOf s _ h),
    fun h => ⟨encode_closed s filled _ nameOf fuel _ hf (step_bs nameOf s _ h),
      encode_closed s filled _ nameOf fuel _ hf (step_xml nameOf s _ h)⟩⟩
  rw [encode_closed s filled _ nameOf fuel _ hf (step_pass nameOf s _)]
  split
  · rfl
  · congr 1
    exact flatMap_congr' (fun c _ => by
      unfold encG
      by_cases h : isSurrogate c = true
      · simp [h, pass_spec c h]
      · simp [h])

/-! ## `strict` -/

/-- `strict`, which `PyUnicode_AsUTF8String` (unicodeobject.c:5843-5846) passes as NULL: the
`UnicodeEncodeError` names `utf-8`, the string, the first surrogate and the end of its run, and
`surrogates not allowed`; a string with no surrogate is Table 3-6 of each character. Any object
that is not a `str` gets `TypeError` (`PyUnicode_Check`, unicodeobject.c:5745-5748). -/
def Utf8EncodeStrict : Prop :=
  (∀ (pre : Str) (c : Nat) (r : Str) (filled : Bool) (fuel : Nat),
    (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true → pre.length < fuel →
    asUtf8String (.str (pre ++ c :: r) filled) fuel =
      if u8TooBig (pre ++ c :: r) then .error wideMemoryError
      else .error (encodeError "utf-8" (pre ++ c :: r) pre.length (pre.length + 1 + surRunLen r)
        "surrogates not allowed")) ∧
  (∀ (s : Str) (filled : Bool) (fuel : Nat), s.length < fuel → (∀ c ∈ s, isSurrogate c = false) →
    asUtf8String (.str s filled) fuel =
      if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError else .ok (s.flatMap specUtf8)) ∧
  (∀ (H : EH) (nameOf : Nat → Option Str) (fuel : Nat),
    unicodeEncodeUtf8 .nonStr H nameOf fuel = .error badArgument)

theorem utf8EncodeStrict_proven : Utf8EncodeStrict := by
  refine ⟨?_, fun s filled fuel hf hs => utf8EncodeExact_proven s filled _ _ fuel hf hs, fun _ _ _ => rfl⟩
  intro pre c r filled fuel hpre hc hf
  unfold asUtf8String asUtf8StringErr
  rw [utf8EncodeResume_proven pre c r filled _ _ fuel hpre hc hf]
  split
  · rfl
  · simp [u8Inline, u8AfterCall, encHandlerStep, encodeHandlerCall, Except.map]

/-! ## Round trip through the decoder -/

theorem spec_lt256 (c : Nat) (hc : c ≤ maxUnicode) : ∀ x ∈ specUtf8 c, x < 256 := by
  unfold maxUnicode at hc
  intro x hx
  unfold specUtf8 at hx
  simp only [Nat.reducePow] at hx
  split at hx <;> (try split at hx) <;> (try split at hx) <;> simp at hx <;> omega

/-- For a string of scalar values, whatever the encoding handler and the cache, the bytes
`unicode_encode_utf8` returns decode back to the string, all of them consumed, whatever the decoding
handler and `final`. -/
def Utf8EncodeRoundTrip : Prop :=
  ∀ (s : Str) (filled : Bool) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) (b : Bytes),
    Scalar s → s.length < fuel → unicodeEncodeUtf8 (.str s filled) H nameOf fuel = .ok b →
    ∀ (Hd : DH) (final : Bool) (fuel' : Nat), b.length < fuel' →
      utf8DecodeX b Hd (!final) fuel' = .ok (s, b.length)

theorem utf8EncodeRoundTrip_proven : Utf8EncodeRoundTrip := by
  intro s filled H nameOf fuel b hs hf henc Hd final fuel' hf'
  rw [utf8EncodeExact_proven s filled H nameOf fuel hf hs.2] at henc
  have hb : b = s.flatMap specUtf8 := by
    split at henc
    · cases henc
    · cases henc; rfl
  have hv : Bytes.Valid b := by
    rw [hb]
    intro x hx
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact spec_lt256 c (hs.1 c hc) x hx
  obtain ⟨s', r, hs', hsr, hno, heq⟩ := utf8DecodeExact_proven b Hd final fuel' hv hf'
  have hnil : ∀ k, wfSeq (([] : List Nat).take k) = false := by
    intro k; simp only [List.take_nil]; decide
  obtain ⟨h1, h2⟩ := utf8_split_unique hs hs' (by rw [List.append_nil, ← hb, ← hsr]) hnil hno
  subst h1; subst h2
  rw [heq]
  simp [bad8]

end PyLean.UnicodeObj
