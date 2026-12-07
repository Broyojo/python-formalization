import PyLean.UnicodeObj.CodecUcs1Props

/-!
The statements about the 3.15.2 Latin-1 and ASCII codecs (CodecUcs1.lean), for every string and
every error handler.

The specification is ISO/IEC 8859-1 and ASCII (and the Unicode Standard, whose first 256 code
points are Latin-1): a code point below 256 (Latin-1) or 128 (ASCII) is the byte of the same value,
and a byte is the code point of the same value. The handlers' replacements are those of the codecs
documentation (`?`, nothing, `\xhh`/`\uhhhh`/`\Uhhhhhhhh`, `&#NNN;`, `\N{name}`, the byte a
U+DC80..U+DCFF stands for), as Python/codecs.c's registered handlers write them
(CodecHandlers.lean).
-/

namespace PyLean.UnicodeObj

open PyLean

/-- `_PyUnicode_AsLatin1String` for `limit` 256, `_PyUnicode_AsASCIIString` for 128. -/
def ucs1Api (limit : Nat) : U1Arg → EH → (Nat → Option Str) → Nat → Py Bytes :=
  if limit = 256 then asLatin1StringErr else asAsciiStringErr

/-- `PyUnicode_AsLatin1String` for `limit` 256, `PyUnicode_AsASCIIString` for 128. -/
def ucs1Strict (limit : Nat) : U1Arg → Nat → Py Bytes :=
  if limit = 256 then asLatin1String else asAsciiString

theorem maxChar_lt_iff (s : Str) (n : Nat) (hn : 0 < n) : maxCharOf s < n ↔ ∀ c ∈ s, c < n := by
  constructor
  · intro h c hc
    exact Nat.lt_of_le_of_lt (foldl_max_mem s 0 c hc) h
  · intro h
    have := foldl_max_le s 0 (n - 1) (by omega) (fun c hc => by have := h c hc; omega)
    unfold maxCharOf
    omega

theorem width1_iff (s : Str) : ((canonicalKind s).width == 1) = true ↔ ∀ c ∈ s, c < 256 := by
  rw [← maxChar_lt_iff s 256 (by omega)]
  unfold canonicalKind kindOfMax
  by_cases a : maxCharOf s < 128
  · simp [a, Kind.width]; omega
  · by_cases b : maxCharOf s < 256
    · simp [a, b, Kind.width]
    · by_cases d : maxCharOf s < 65536 <;> simp [a, b, d, Kind.width]

theorem ascii_iff (s : Str) : (canonicalKind s == .ascii) = true ↔ ∀ c ∈ s, c < 128 := by
  rw [← maxChar_lt_iff s 128 (by omega)]
  unfold canonicalKind kindOfMax
  by_cases a : maxCharOf s < 128
  · simp [a]
  · by_cases b : maxCharOf s < 256
    · simp [a, b]
    · by_cases d : maxCharOf s < 65536 <;> simp [a, b, d]

/-- When the string is not empty, `unicode_encode_ucs1` is what the loop writes:
`PyBytesWriter_FinishWithPointer` never refuses (`ucs1Encoder_fits`). -/
theorem u1_encodeC (s : Str) (limit : Nat) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat)
    (hv : Str.Valid s) (hne : s ≠ []) :
    ucs1EncodeC s limit H nameOf fuel = u1Out H nameOf s limit fuel [] 0 := by
  have hfits := ucs1Encoder_fits s limit H nameOf fuel hv
  unfold ucs1EncodeC
  have he : s.isEmpty = false := by cases s; exact absurd rfl hne; rfl
  simp only [he, Bool.false_eq_true, if_false]
  rw [finish_eq _ _ hfits.2]
  unfold ucs1Encoder
  rw [loop_u1Out]
  simp only [List.nil_append]
  exact map_id' _

theorem api_eq (limit : Nat) (hl : limit = 128 ∨ limit = 256) (s : Str) (H : EH) (nameOf : Nat → Option Str)
    (fuel : Nat) (hv : Str.Valid s) :
    ucs1Api limit (.str s) H nameOf fuel =
      if ∀ c ∈ s, c < limit then .ok s else u1Out H nameOf s limit fuel [] 0 := by
  have hne : ¬ (∀ c ∈ s, c < limit) → s ≠ [] := by intro h e; subst e; exact h (by simp)
  rcases hl with rfl | rfl
  · simp only [ucs1Api, show ¬ (128 = 256) by omega, if_false, asAsciiStringErr]
    by_cases h : ∀ c ∈ s, c < 128
    · rw [if_pos ((ascii_iff s).2 h), if_pos h]
    · rw [if_neg (fun e => h ((ascii_iff s).1 e)), if_neg h, u1_encodeC s 128 H nameOf fuel hv (hne h)]
  · simp only [ucs1Api, if_true, asLatin1StringErr]
    by_cases h : ∀ c ∈ s, c < 256
    · rw [if_pos ((width1_iff s).2 h), if_pos h]
    · rw [if_neg (fun e => h ((width1_iff s).1 e)), if_neg h, u1_encodeC s 256 H nameOf fuel hv (hne h)]

/-! ## The buffer -/

/-- `unicode_encode_ucs1` (unicodeobject.c:7245-7425) never writes past the end of its
`PyBytesWriter`, for every string and every error handler: a registered function may be called any
number of times, return any replacement and any position, behind the error included, and
`writer->size` still covers every write. The writer starts at one byte per character; every
`replace` run writes into the bytes reserved for it; `backslashreplace` and `xmlcharrefreplace`
take back the run's bytes and grow by what they write; a handler that moves back grows the writer by
one byte per character it goes back over, one that skips forward takes back one byte per character
skipped, and each replacement grows it by its length. So `PyBytesWriter_FinishWithPointer` never
refuses, and the encoder is what the loop writes. Type invariant: a `str` holds code points (the
`xmlcharrefreplace` size table stops at seven digits). -/
def Ucs1EncodeFits : Prop :=
  ∀ (s : Str) (limit : Nat) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), Str.Valid s →
    (ucs1Encoder s limit H nameOf fuel).1.fits = true ∧
      ((ucs1Encoder s limit H nameOf fuel).1.out.length : Int) ≤ (ucs1Encoder s limit H nameOf fuel).1.size ∧
    (s ≠ [] → ucs1EncodeC s limit H nameOf fuel = u1Out H nameOf s limit fuel [] 0)

theorem ucs1EncodeFits_proven : Ucs1EncodeFits := fun s limit H nameOf fuel hv =>
  ⟨(ucs1Encoder_fits s limit H nameOf fuel hv).1, (ucs1Encoder_fits s limit H nameOf fuel hv).2,
    fun hne => u1_encodeC s limit H nameOf fuel hv hne⟩

/-! ## Any handler -/

/-- What the Latin-1 (`limit` 256) and ASCII (128) encoders do, for every error handler. From any
position, characters below `limit` are copied as the byte of the same value. At the first character
at or above `limit`, at `p`, the run of such characters `p..e` goes to the handler in one call: C's
own refusals first (`u1Inline`: the size check of the `backslashreplace`/`xmlcharrefreplace`
helpers, and `surrogateescape` reaching a character outside U+DC80..U+DCFF, which raises
`UnicodeEncodeError` from that character to `e`), then `unicode_encode_call_errorhandler` with the
codec's name and reason; its exception is the result; a `str` replacement with a character at or
above `limit` raises `UnicodeEncodeError` over `p..e`; otherwise the replacement is written and the
same loop goes on from the returned position, with the handler's view of the exception
(`u1AfterCall`). A tail with nothing to replace is copied. From the start of a `str`, through
`_PyUnicode_AsLatin1String`/`_PyUnicode_AsASCIIString` and their fast paths. -/
def Ucs1EncodeResume : Prop :=
  ∀ (limit : Nat), limit = 128 ∨ limit = 256 →
  (∀ (H : EH) (nameOf : Nat → Option Str) (input : Str) (i : Nat) (hist : List EncView) (pre : Str)
      (c : Nat) (r : Str) (fuel : Nat),
    input.drop i = pre ++ c :: r → (∀ x ∈ pre, x < limit) → limit ≤ c → pre.length < fuel →
    u1Out H nameOf input limit fuel hist i =
      match u1Inline H input limit (i + pre.length) (i + pre.length + 1 + u1RunLen limit r) with
      | some x => .error x
      | none => (u1AfterCall H nameOf input limit (fuel - pre.length - 1) hist (i + pre.length)
          (i + pre.length + 1 + u1RunLen limit r)).map (pre ++ ·)) ∧
  (∀ (H : EH) (nameOf : Nat → Option Str) (input : Str) (i : Nat) (hist : List EncView) (fuel : Nat),
    (∀ x ∈ input.drop i, x < limit) → (input.drop i).length < fuel →
    u1Out H nameOf input limit fuel hist i = .ok (input.drop i)) ∧
  (∀ (H : EH) (nameOf : Nat → Option Str) (pre : Str) (c : Nat) (r : Str) (fuel : Nat),
    Str.Valid (pre ++ c :: r) → (∀ x ∈ pre, x < limit) → limit ≤ c → pre.length < fuel →
    ucs1Api limit (.str (pre ++ c :: r)) H nameOf fuel =
      match u1Inline H (pre ++ c :: r) limit pre.length (pre.length + 1 + u1RunLen limit r) with
      | some x => .error x
      | none => (u1AfterCall H nameOf (pre ++ c :: r) limit (fuel - pre.length - 1) [] pre.length
          (pre.length + 1 + u1RunLen limit r)).map (pre ++ ·))

theorem u1_resume_loop (limit : Nat) (hl : 128 ≤ limit) (H : EH) (nameOf : Nat → Option Str) (input : Str)
    (i : Nat) (hist : List EncView) (pre : Str) (c : Nat) (r : Str) (fuel : Nat)
    (hd : input.drop i = pre ++ c :: r) (hpre : ∀ x ∈ pre, x < limit) (hc : limit ≤ c) (hf : pre.length < fuel) :
    u1Out H nameOf input limit fuel hist i =
      match u1Inline H input limit (i + pre.length) (i + pre.length + 1 + u1RunLen limit r) with
      | some x => .error x
      | none => (u1AfterCall H nameOf input limit (fuel - pre.length - 1) hist (i + pre.length)
          (i + pre.length + 1 + u1RunLen limit r)).map (pre ++ ·) := by
  rw [u1_out_prefix H nameOf input limit hist pre (c :: r) fuel i hd hpre (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, fuel - pre.length = k + 1 := ⟨fuel - pre.length - 1, by omega⟩
  have hd' : input.drop (i + pre.length) = c :: r := by
    rw [← List.drop_drop, hd, List.drop_append_of_le_length (by omega)]; simp
  rw [hk, u1_run_step H nameOf input limit k hl hist (i + pre.length) c r hd' (by omega),
    show k = fuel - pre.length - 1 by omega]
  exact map_match _ _ _

theorem ucs1EncodeResume_proven : Ucs1EncodeResume := by
  intro limit hl
  have hl' : 128 ≤ limit := by omega
  refine ⟨fun H nameOf input i hist pre c r fuel hd hpre hc hf =>
      u1_resume_loop limit hl' H nameOf input i hist pre c r fuel hd hpre hc hf,
    fun H nameOf input i hist fuel hs hf => u1_out_clean H nameOf input limit hist i fuel hs hf, ?_⟩
  intro H nameOf pre c r fuel hv hpre hc hf
  rw [api_eq limit hl _ H nameOf fuel hv, if_neg (fun h => by have := h c (by simp); omega)]
  have := u1_resume_loop limit hl' H nameOf (pre ++ c :: r) 0 [] pre c r fuel (by simp) hpre hc hf
  simpa using this

/-! ## Exact on encodable strings -/

theorem flat_self (limit : Nat) (f : Nat → Bytes) (s : Str) (h : ∀ c ∈ s, c < limit) :
    s.flatMap (u1G limit f) = s := by
  rw [flatMap_congr' (g := fun c => [c]) (fun c hc => by simp [u1G, h c hc])]
  simp

/-- A string whose every character is below `limit` (256 for Latin-1, 128 for ASCII) encodes to
the bytes of the same values, for every error handler: through the fast path of
`_PyUnicode_AsLatin1String`/`_PyUnicode_AsASCIIString`, and through `unicode_encode_ucs1`'s own loop.
An object that is not a `str` gets `TypeError` (`PyUnicode_Check`, unicodeobject.c:7431-7434,
:7555-7558). -/
def Ucs1EncodeExact : Prop :=
  ∀ (limit : Nat), limit = 128 ∨ limit = 256 →
  (∀ (s : Str) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), s.length < fuel → Str.Valid s →
    (∀ c ∈ s, c < limit) →
    ucs1EncodeC s limit H nameOf fuel = .ok s ∧ ucs1Api limit (.str s) H nameOf fuel = .ok s) ∧
  (∀ (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), ucs1Api limit .nonStr H nameOf fuel = .error badArgument)

theorem ucs1EncodeExact_proven : Ucs1EncodeExact := by
  intro limit hl
  refine ⟨fun s H nameOf fuel hf hv hs => ⟨?_, ?_⟩, fun H nameOf fuel => ?_⟩
  · by_cases hne : s = []
    · subst hne; rfl
    · rw [u1_encodeC s limit H nameOf fuel hv hne]
      have := u1_out_clean H nameOf s limit [] 0 fuel (by simpa using hs) (by simpa using hf)
      simpa using this
  · rw [api_eq limit hl s H nameOf fuel hv, if_pos hs]
  · rcases hl with rfl | rfl <;> rfl

/-! ## The handlers by name -/

/-- Over the whole string, with the handlers by name (limit 256 for `str.encode('latin-1', errors)`,
128 for `'ascii'`): every character below `limit` is its byte, and each other one is `?` with
`replace`, nothing with `ignore`, the byte `c - 0xDC00` with `surrogateescape` when every such
character is U+DC80..U+DCFF, `\xhh`/`\uhhhh`/`\Uhhhhhhhh` with `backslashreplace` and `&#NNN;` with
`xmlcharrefreplace` when their size check cannot fire (`10 * len ≤ PY_SSIZE_T_MAX`), and `\N{name}`
(or the escape, for a character with no name) with `namereplace`, the names being ASCII as in the
Unicode name database. (`Ucs1EncodeResume` says what happens otherwise, and `Ucs1EncodeStrict`
pins `strict` and `surrogatepass`.) -/
def Ucs1EncodeStd : Prop :=
  ∀ (limit : Nat), limit = 128 ∨ limit = 256 →
  ∀ (s : Str) (nameOf : Nat → Option Str) (fuel : Nat), s.length < fuel → Str.Valid s →
    let enc (h : ErrHandler) := ucs1Api limit (.str s) (.std h) nameOf fuel
    let out (f : Nat → Bytes) : Py Bytes := .ok (s.flatMap (u1G limit f))
    enc .replace = out (fun _ => [63]) ∧
    enc .ignore = out (fun _ => []) ∧
    ((∀ c ∈ s, limit ≤ c → escapable c = true) → enc .surrogateescape = out (fun c => [c - 0xdc00])) ∧
    (10 * (s.length : Int) ≤ ssizeMax →
      enc .backslashreplace = out escapeEncodeChar ∧ enc .xmlcharrefreplace = out xmlRef) ∧
    ((∀ c n, nameOf c = some n → ∀ x ∈ n, x < 128) → enc .namereplace = out (nameRep nameOf))

theorem ucs1EncodeStd_proven : Ucs1EncodeStd := by
  intro limit hl s nameOf fuel hf hv
  have hl' : 128 ≤ limit := by omega
  dsimp only
  have key : ∀ (h : ErrHandler) (f : Nat → Bytes),
      (∀ hist i ch rest, s.drop i = ch :: rest → ¬ ch < limit →
        ∃ ops, u1Step (.std h) nameOf s limit hist i rest = .go hist (i + 1 + u1RunLen limit rest) ops ∧
          opsBytes ops = ((s.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap f) →
      ucs1Api limit (.str s) (.std h) nameOf fuel = .ok (s.flatMap (u1G limit f)) := by
    intro h f hstep
    rw [api_eq limit hl s _ nameOf fuel hv]
    split
    · rename_i hs; rw [flat_self limit f s hs]
    · have := u1_closed_out (.std h) nameOf s limit f hstep fuel [] 0 (by simpa using hf)
      simpa using this
  refine ⟨key _ _ (u1_step_replace nameOf s limit), key _ _ (u1_step_ignore nameOf s limit),
    fun he => key _ _ (u1_step_se nameOf s limit he),
    fun hb => ⟨key _ _ (u1_step_bs nameOf s limit hb), key _ _ (u1_step_xml nameOf s limit hb)⟩,
    fun hn => key _ _ (u1_step_name nameOf s limit hl' hn)⟩

/-! ## `strict` -/

/-- `PyUnicode_AsLatin1String` and `PyUnicode_AsASCIIString` (`errors` NULL, so strict), and
`surrogatepass` through `_PyUnicode_AsLatin1String`/`_PyUnicode_AsASCIIString` (it is not one of
the handlers C writes out, and the registered one refuses every codec it does not know): at the
first character at or above `limit`, `UnicodeEncodeError` naming `latin-1`/`ascii`, the string, the
run of unencodable characters `p..e`, and `ordinal not in range(256)`/`(128)`; a string with no such
character is its bytes; an object that is not a `str` gets `TypeError`. -/
def Ucs1EncodeStrict : Prop :=
  ∀ (limit : Nat), limit = 128 ∨ limit = 256 →
  (∀ (pre : Str) (c : Nat) (r : Str) (nameOf : Nat → Option Str) (fuel : Nat),
    Str.Valid (pre ++ c :: r) → (∀ x ∈ pre, x < limit) → limit ≤ c → pre.length < fuel →
    ucs1Strict limit (.str (pre ++ c :: r)) fuel =
        .error (encodeError (u1Enc limit) (pre ++ c :: r) pre.length (pre.length + 1 + u1RunLen limit r)
          (u1Reason limit)) ∧
    ucs1Api limit (.str (pre ++ c :: r)) (.std .surrogatepass) nameOf fuel =
        .error (encodeError (u1Enc limit) (pre ++ c :: r) pre.length (pre.length + 1 + u1RunLen limit r)
          (u1Reason limit))) ∧
  (∀ (s : Str) (fuel : Nat), s.length < fuel → Str.Valid s → (∀ c ∈ s, c < limit) →
    ucs1Strict limit (.str s) fuel = .ok s) ∧
  (∀ (fuel : Nat), ucs1Strict limit .nonStr fuel = .error badArgument)

theorem ucs1Strict_api (limit : Nat) (hl : limit = 128 ∨ limit = 256) (a : U1Arg) (fuel : Nat) :
    ucs1Strict limit a fuel = ucs1Api limit a (.std .strict) (fun _ => none) fuel := by
  rcases hl with rfl | rfl <;> rfl

theorem ucs1EncodeStrict_proven : Ucs1EncodeStrict := by
  intro limit hl
  refine ⟨fun pre c r nameOf fuel hv hpre hc hf => ⟨?_, ?_⟩, fun s fuel hf hv hs => ?_, fun fuel => ?_⟩
  · rw [ucs1Strict_api limit hl, (ucs1EncodeResume_proven limit hl).2.2 _ _ pre c r fuel hv hpre hc hf]
    simp [u1Inline, u1AfterCall, encHandlerStep, encodeHandlerCall, Except.map]
  · rw [(ucs1EncodeResume_proven limit hl).2.2 _ _ pre c r fuel hv hpre hc hf]
    simp [u1Inline, u1AfterCall, encHandlerStep, encodeHandlerCall, Except.map]
  · rw [ucs1Strict_api limit hl]
    exact ((ucs1EncodeExact_proven limit hl).1 s _ _ fuel hf hv hs).2
  · rw [ucs1Strict_api limit hl]
    exact (ucs1EncodeExact_proven limit hl).2 _ _ fuel

/-! ## The decoder -/

/-- `PyUnicode_DecodeLatin1` (unicodeobject.c:7136-7142) gives, for every `bytes` and whatever
`errors` names, the string whose code points are the bytes (ISO/IEC 8859-1 is the first 256 code
points of Unicode), with its canonical kind (ASCII when every byte is below 128); the only refusal is
`PyUnicode_New`'s `MemoryError` for a size whose object would not fit in `Py_ssize_t`
(`sizeof(PyASCIIObject)` or `sizeof(PyCompactUnicodeObject)` plus one byte per character and the
NUL). Encoding that string back with `_PyUnicode_AsLatin1String` gives the bytes, with every
handler. -/
def Latin1Decode : Prop :=
  ∀ (b : Bytes) (errors : DH), Bytes.Valid b →
    latin1DecodeC b errors =
      (if 2 ≤ b.length ∧ ssizeMax < (if maxCharOf b < 128 then asciiStructSize else compactStructSize) + b.length + 1
       then .error memoryError else .ok (b, canonicalKind b)) ∧
    ∀ (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), asLatin1StringErr (.str b) H nameOf fuel = .ok b

theorem latin1Decode_proven : Latin1Decode := by
  intro b errors hb
  have hm : maxCharOf b < 256 := (maxChar_lt_iff b 256 (by omega)).2 hb
  refine ⟨?_, fun H nameOf fuel => ?_⟩
  · unfold latin1DecodeC fromUCS1
    by_cases h0 : b.length = 0
    · rw [if_pos h0, if_neg (by omega)]
      rw [List.length_eq_zero_iff] at h0
      subst h0; rfl
    · rw [if_neg h0]
      by_cases h1 : b.length = 1
      · rw [if_pos h1, if_neg (by omega)]
        obtain ⟨x, rfl⟩ : ∃ x, b = [x] := by
          match b, h1 with
          | [x], _ => exact ⟨x, rfl⟩
        rfl
      · rw [if_neg h1]
        dsimp only
        unfold pyUnicodeNew newSizes
        have hne : ¬ ((b.length : Int) = 0) := by omega
        simp only [hne, if_false]
        by_cases a : maxCharOf b < 128
        · simp only [a, if_true]
          rw [if_neg (by omega), if_neg (by omega), Int.ediv_one]
          by_cases c : (b.length : Int) > ssizeMax - asciiStructSize - 1
          · rw [if_pos c, if_pos ⟨by omega, by omega⟩]
          · rw [if_neg c, if_neg (fun ⟨_, h⟩ => c (by omega))]; rfl
        · simp only [a, if_false, hm, if_true]
          rw [if_neg (by omega), if_neg (by omega), Int.ediv_one]
          by_cases c : (b.length : Int) > ssizeMax - compactStructSize - 1
          · rw [if_pos c, if_pos ⟨by omega, by omega⟩]
          · rw [if_neg c, if_neg (fun ⟨_, h⟩ => c (by omega))]; rfl
  · simp only [asLatin1StringErr]
    rw [if_pos ((width1_iff b).2 hb)]

end PyLean.UnicodeObj
