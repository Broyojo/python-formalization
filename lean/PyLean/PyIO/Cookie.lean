import PyLean.PyIO.NewlineProps

/-!
Pure helpers of `Lib/_pyio.py` (3.15.2): `TextIOWrapper._pack_cookie` /
`_unpack_cookie` (:2392-2407), `_new_buffersize` (:1490-1498), `text_encoding`
(:41-65) and `IncrementalNewlineDecoder.newlines` (:2044-2054).
-/

namespace PyLean.PyIO

/-! ## Python's `|` and `<<` on ints (two's complement of unbounded width) -/

/-- `a | b`: `~m` is `negSucc m`, so `~m | n = ~(m & ~n)` and `~m | ~n = ~(m & n)`,
where `m & ~n` is `m ^ (m & n)`. -/
def pyOr : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ (m &&& n))
  | .ofNat m, .negSucc n => .negSucc (n ^^^ (n &&& m))
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

/-- `a << k` for `k >= 0`. -/
def pyShl (a : Int) (k : Nat) : Int := a * 2 ^ k

/-- `TextIOWrapper._pack_cookie`, _pyio.py:2392-2400:
`position | (dec_flags<<64) | (bytes_to_feed<<128) | (chars_to_skip<<192) |
bool(need_eof)<<256`, evaluated left to right. -/
def packCookie (position decFlags bytesToFeed : Int) (needEof : Bool) (charsToSkip : Int) : Int :=
  pyOr (pyOr (pyOr (pyOr position (pyShl decFlags 64)) (pyShl bytesToFeed 128))
    (pyShl charsToSkip 192)) (pyShl (if needEof then 1 else 0) 256)

/-- `divmod(a, 1<<64)`: floor division, which for a positive divisor is Lean's `/`
and `%` on `Int`. -/
def divmod64 (a : Int) : Int × Int := (a / 2 ^ 64, a % 2 ^ 64)

/-- `TextIOWrapper._unpack_cookie`, _pyio.py:2402-2407. -/
def unpackCookie (bigint : Int) : Int × Int × Int × Bool × Int :=
  let (rest, position) := divmod64 bigint
  let (rest, decFlags) := divmod64 rest
  let (rest, bytesToFeed) := divmod64 rest
  let (needEof, charsToSkip) := divmod64 rest
  (position, decFlags, bytesToFeed, needEof != 0, charsToSkip)

theorem or_shift_add (a : Nat) {b i : Nat} (h : b < 2 ^ i) :
    pyOr (Int.ofNat b) (pyShl (Int.ofNat a) i) = Int.ofNat (b + 2 ^ i * a) := by
  unfold pyShl pyOr
  have : (Int.ofNat a) * 2 ^ i = Int.ofNat (a * 2 ^ i) := by simp
  rw [this]
  simp only
  congr 1
  rw [Nat.add_comm, Nat.mul_comm a, Nat.two_pow_add_eq_or_of_lt h, Nat.or_comm]

/-- The cookie layout: with every field a 64-bit unsigned value (the width the format
gives each field), the bitwise or is the sum of the shifted fields, so no field
overwrites another. -/
def CookiePackSum : Prop := ∀ (p d b c : Int) (e : Bool),
  0 ≤ p → p < 2 ^ 64 → 0 ≤ d → d < 2 ^ 64 → 0 ≤ b → b < 2 ^ 64 → 0 ≤ c → c < 2 ^ 64 →
  packCookie p d b e c = p + 2 ^ 64 * d + 2 ^ 128 * b + 2 ^ 192 * c + 2 ^ 256 * (if e then 1 else 0)

theorem cookiePackSum_proven : CookiePackSum := by
  intro p d b c e hp0 hp1 hd0 hd1 hb0 hb1 hc0 hc1
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  have hp : p < 2 ^ 64 := by omega
  have hd : d < 2 ^ 64 := by omega
  have hb : b < 2 ^ 64 := by omega
  have hc : c < 2 ^ 64 := by omega
  unfold packCookie
  have e1 := or_shift_add d (i := 64) hp
  simp only [Int.ofNat_eq_natCast] at e1
  simp only [Int.ofNat_eq_natCast, e1]
  have h2 : p + 2 ^ 64 * d < 2 ^ 128 := by
    have : 2 ^ 64 * d ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e2 := or_shift_add b (i := 128) h2
  simp only [Int.ofNat_eq_natCast] at e2
  rw [e2]
  have h3 : p + 2 ^ 64 * d + 2 ^ 128 * b < 2 ^ 192 := by
    have : 2 ^ 128 * b ≤ 2 ^ 128 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e3 := or_shift_add c (i := 192) h3
  simp only [Int.ofNat_eq_natCast] at e3
  rw [e3]
  have h4 : p + 2 ^ 64 * d + 2 ^ 128 * b + 2 ^ 192 * c < 2 ^ 256 := by
    have : 2 ^ 192 * c ≤ 2 ^ 192 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e4 := or_shift_add (if e then 1 else 0) (i := 256) h4
  simp only [Int.ofNat_eq_natCast] at e4
  cases e <;> simp at e4 ⊢ <;> omega

/-- `_unpack_cookie` inverts `_pack_cookie` on every cookie whose fields are 64-bit
unsigned values: position, decoder flags, bytes to feed, the `need_eof` flag and chars
to skip all come back. -/
def CookieRoundTrip : Prop := ∀ (p d b c : Int) (e : Bool),
  0 ≤ p → p < 2 ^ 64 → 0 ≤ d → d < 2 ^ 64 → 0 ≤ b → b < 2 ^ 64 → 0 ≤ c → c < 2 ^ 64 →
  unpackCookie (packCookie p d b e c) = (p, d, b, e, c)

theorem cookieRoundTrip_proven : CookieRoundTrip := by
  intro p d b c e hp0 hp1 hd0 hd1 hb0 hb1 hc0 hc1
  rw [cookiePackSum_proven p d b c e hp0 hp1 hd0 hd1 hb0 hb1 hc0 hc1]
  unfold unpackCookie divmod64
  cases e <;> simp only [Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- `_pack_cookie` inverts `_unpack_cookie` on every int in `[0, 2 ** 257)`: those
are exactly the ints whose `need_eof` part is 0 or 1 (`bool()` loses the rest), and
every field `_unpack_cookie` returns lies in `[0, 2 ** 64)`. -/
def CookieUnpackPack : Prop := ∀ x : Int, 0 ≤ x → x < 2 ^ 257 →
  let u := unpackCookie x
  packCookie u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 = x

theorem cookieUnpackPack_proven : CookieUnpackPack := by
  intro x h0 h1
  simp only [unpackCookie, divmod64]
  rw [cookiePackSum_proven] <;> try omega
  by_cases hz : x / 2 ^ 64 / 2 ^ 64 / 2 ^ 64 / 2 ^ 64 = 0
  · simp [hz]; omega
  · simp [hz]; omega

/-! ## `_new_buffersize` -/

/-- `_new_buffersize(bytes_read)`, _pyio.py:1490-1498. -/
def newBuffersize (bytesRead : Int) : Int :=
  let addend := if bytesRead > 65536 then bytesRead / 2 ^ 3 else 256 + bytesRead
  let addend := if addend < 131072 then 131072 else addend
  bytesRead + addend

/-- `FileIO.readall`'s growth step (:1743): for every count of bytes read so far, the
new size is that count plus `max(DEFAULT_BUFFER_SIZE, bytes_read // 8)`: below 1 MiB it
grows by exactly `DEFAULT_BUFFER_SIZE` (131072), above it by an eighth, so every
`readinto` asks for at least `DEFAULT_BUFFER_SIZE` bytes. -/
def NewBuffersizeSpec : Prop := ∀ n : Int, 0 ≤ n → newBuffersize n = n + max 131072 (n / 8)

theorem newBuffersizeSpec_proven : NewBuffersizeSpec := by
  intro n h
  unfold newBuffersize
  simp only [show (2 : Int) ^ 3 = 8 by rfl]
  split <;> split <;> omega

/-! ## `text_encoding` -/

/-- `text_encoding(encoding, stacklevel)`, _pyio.py:41-65, with `sys.flags.utf8_mode`
and `sys.flags.warn_default_encoding` as `utf8` and `warn`. The warning is a callback
that may raise (`-W error::EncodingWarning`): `warnFails`. The result is the encoding
and the warnings emitted, each as its message and the `stacklevel` passed to
`warnings.warn` (always `EncodingWarning`). -/
def textEncoding (encoding : Option Atom) (stacklevel : Int) (utf8 warn warnFails : Bool) :
    Py (Atom × List (String × Int)) :=
  match encoding with
  | some e => .ok (e, [])
  | none =>
    let enc : Atom := .str ((if utf8 then "utf-8" else "locale").toList.map Char.toNat)
    if warn then
      if warnFails then .error (.named "EncodingWarning" "'encoding' argument not specified.")
      else .ok (enc, [("'encoding' argument not specified.", stacklevel + 1)])
    else .ok (enc, [])

/-- `text_encoding`: any encoding other than `None` (a str or any other object) comes
back unchanged with no warning; `None` becomes `'utf-8'` in UTF-8 mode and `'locale'`
otherwise, and only then, when `-X warn_default_encoding` is set, is exactly one
`EncodingWarning("'encoding' argument not specified.")` emitted, one frame above the
`stacklevel` given (its exception propagates when warnings are errors). -/
def TextEncodingSpec : Prop := ∀ (stacklevel : Int) (utf8 warn warnFails : Bool),
  (∀ e : Atom, textEncoding (some e) stacklevel utf8 warn warnFails = .ok (e, [])) ∧
  (∀ r, textEncoding none stacklevel utf8 warn warnFails = .ok r →
    r.1 = .str ((if utf8 then "utf-8" else "locale").toList.map Char.toNat) ∧
    r.2 = (if warn then [("'encoding' argument not specified.", stacklevel + 1)] else [])) ∧
  ((∃ e, textEncoding none stacklevel utf8 warn warnFails = .error e) ↔ (warn ∧ warnFails))

theorem textEncodingSpec_proven : TextEncodingSpec := by
  intro sl u w f
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro r h
    cases u <;> cases w <;> cases f <;> simp [textEncoding] at h <;> subst h <;> simp
  · cases w <;> cases f <;> simp [textEncoding]

/-! ## `IncrementalNewlineDecoder.newlines` -/

/-- `self.seennl` as the int of _pyio.py:2040-2042 (`_LF = 1`, `_CR = 2`, `_CRLF = 4`). -/
def seennlInt (k : NlKinds) : Nat :=
  (if k.lf then 1 else 0) + (if k.cr then 2 else 0) + (if k.crlf then 4 else 0)

/-- The tuple of _pyio.py:2046-2054. -/
def newlinesTuple : List Val :=
  [.none, .str [10], .str [13], .list [.str [13], .str [10]], .str [13, 10],
   .list [.str [10], .str [13, 10]], .list [.str [13], .str [13, 10]],
   .list [.str [13], .str [10], .str [13, 10]]]

/-- `IncrementalNewlineDecoder.newlines`, _pyio.py:2044-2054: `(...)[self.seennl]`. -/
def newlinesPy (k : NlKinds) : Val := newlinesTuple.getD (seennlInt k) .none

/-- The newline kinds of `k`, in the order `'\r'`, `'\n'`, `'\r\n'`: `None` for none,
the str for one, a tuple for several (Doc/library/io.rst, TextIOBase.newlines:
"a string, a tuple of strings, or None"). -/
def canonNewlines (k : NlKinds) : Val :=
  let l := (if k.cr then [[13]] else []) ++ (if k.lf then [[10]] else []) ++
    (if k.crlf then [[13, 10]] else [])
  match l with
  | [] => .none
  | [s] => .str s
  | l => .list (l.map Atom.str)

/-- `newlines` names exactly the kinds of newline the decoder has seen: for every state
the tuple lookup is `canonNewlines` of `seennl` (the C twin's table, `newlinesVal`, is
the same), and after decoding any text in any chunks (`NDecodeChunks`) it is
`canonNewlines` of the kinds in the whole text. -/
def NDecNewlines : Prop :=
  (∀ k, newlinesPy k = canonNewlines k) ∧ (∀ k, newlinesVal k = newlinesPy k) ∧
  ∀ (translate : Bool) (cs : List (List Nat)), ∃ d os,
    NP.decodeAll (NDec.fresh none translate) cs = .ok (d, os) ∧
    newlinesPy d.seennl = canonNewlines (nlKinds cs.flatten)

theorem nDecNewlines_proven : NDecNewlines := by
  have h1 : ∀ k, newlinesPy k = canonNewlines k := by
    intro k; rcases k with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  refine ⟨h1, ?_, ?_⟩
  · intro k; rcases k with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  · intro t cs
    obtain ⟨d, os, h, _, hs, _⟩ := nDecodeChunks_proven t cs
    exact ⟨d, os, h, by rw [hs, h1]⟩

end PyLean.PyIO
