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

/-- `(x >> i) & 1` in Python: bit `i` of `x`'s unbounded two's complement (floor
division by `2 ** i`, then the remainder mod 2). -/
def pyBit (x : Int) (i : Nat) : Bool := x / 2 ^ i % 2 == 1

theorem two_pow_pos' (i : Nat) : (0 : Int) < 2 ^ i := by
  have h : (0 : Nat) < 2 ^ i := Nat.two_pow_pos i
  have e : ((2 ^ i : Nat) : Int) = (2 : Int) ^ i := by simp
  omega

theorem nat_testBit_divmod (n i : Nat) : n.testBit i = (n / 2 ^ i % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

theorem pyBit_ofNat (n i : Nat) : pyBit (Int.ofNat n) i = n.testBit i := by
  rw [nat_testBit_divmod, pyBit]
  have : (Int.ofNat n) / 2 ^ i % 2 = ((n / 2 ^ i % 2 : Nat) : Int) := by
    simp [Int.ofNat_eq_natCast]
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

theorem pyBit_negSucc (n i : Nat) : pyBit (Int.negSucc n) i = !n.testBit i := by
  rw [nat_testBit_divmod, pyBit]
  have hp : (0 : Int) < 2 ^ i := two_pow_pos' _
  rw [Int.negSucc_ediv _ hp]
  have : (↑n : Int).ediv (2 ^ i) = ((n / 2 ^ i : Nat) : Int) := by
    show (↑n : Int) / 2 ^ i = _
    norm_cast
  rw [this]
  generalize n / 2 ^ i = q
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have h' : (-((q : Int) + 1)) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (-((q : Int) + 1)) % 2 = 0 := by omega
    simp [h, h']

theorem pyBit_or (a b : Int) (i : Nat) : pyBit (pyOr a b) i = (pyBit a i || pyBit b i) := by
  cases a <;> cases b <;>
    simp only [pyOr, pyBit_ofNat, pyBit_negSucc, Nat.testBit_or,
      Nat.testBit_xor, Nat.testBit_and] <;>
    cases Nat.testBit _ i <;> cases Nat.testBit _ i <;> rfl

theorem pyBit_shl (a : Int) (k i : Nat) :
    pyBit (a * 2 ^ k) i = (decide (k ≤ i) && pyBit a (i - k)) := by
  by_cases h : k ≤ i
  · simp only [h, decide_true, Bool.true_and, pyBit]
    have : (2 : Int) ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Int.pow_add]; congr 1; omega
    rw [this, Int.mul_comm a, Int.mul_ediv_mul_of_pos _ _ (two_pow_pos' _)]
  · simp only [h, decide_false, Bool.false_and, pyBit]
    have : a * (2 : Int) ^ k = a * 2 ^ (k - i - 1) * 2 * 2 ^ i := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.pow_succ', ← Int.pow_add]; congr 2; omega
    rw [this, Int.mul_ediv_cancel _ (by have := two_pow_pos' i; omega), Int.mul_emod_left]
    rfl

theorem pyBit_one (j : Nat) : pyBit 1 j = (j == 0) := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [pyBit]
    have h := two_pow_pos' j
    rw [Int.ediv_eq_zero_of_lt (by omega) (by rw [Int.pow_succ]; omega)]
    rfl

theorem pyBit_zero (j : Nat) : pyBit 0 j = false := by simp [pyBit]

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

/-- `_pack_cookie` for every int argument (negative, or 64 bits or wider, as a decoder's
`getstate()` flags may be): bit `i` of the cookie is set exactly when bit `i` of
`position`, bit `i - 64` of `dec_flags`, bit `i - 128` of `bytes_to_feed` or bit
`i - 192` of `chars_to_skip` is (for `i` past each shift), or `i == 256` and
`need_eof` is true. An int is determined by its bits, so this is the whole result;
overlapping fields are or-ed, not added. -/
def CookiePackBits : Prop := ∀ (p d b c : Int) (e : Bool) (i : Nat),
  pyBit (packCookie p d b e c) i =
    (pyBit p i || (decide (64 ≤ i) && pyBit d (i - 64)) || (decide (128 ≤ i) && pyBit b (i - 128)) ||
     (decide (192 ≤ i) && pyBit c (i - 192)) || (e && i == 256))

theorem cookiePackBits_proven : CookiePackBits := by
  intro p d b c e i
  simp only [packCookie, pyShl, pyBit_or, pyBit_shl]
  have key : (decide (256 ≤ i) && (i - 256 == 0)) = (i == 256) := by
    by_cases h : 256 ≤ i
    · simp only [h, decide_true, Bool.true_and]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    · simp only [h, decide_false, Bool.false_and]
      have : i ≠ 256 := by omega
      simp [this]
  cases e <;> simp only [↓reduceIte, Bool.false_eq_true, pyBit_one, pyBit_zero, key, Bool.true_and,
    Bool.false_and, Bool.and_false, Bool.or_false]

/-- `_unpack_cookie(x)` for every int `x`: the four 64-bit fields are `x mod 2**64`,
`x // 2**64 mod 2**64`, `x // 2**128 mod 2**64`, `x // 2**192 mod 2**64` (floor division
and a non-negative remainder) and `need_eof` is `bool(x // 2**256)`, true for any
nonzero rest, not only 1. -/
def CookieUnpack : Prop := ∀ x : Int,
  unpackCookie x = (x % 2 ^ 64, x / 2 ^ 64 % 2 ^ 64, x / 2 ^ 128 % 2 ^ 64, x / 2 ^ 256 != 0,
    x / 2 ^ 192 % 2 ^ 64)

theorem cookieUnpack_proven : CookieUnpack := by
  intro x
  have e : ∀ (y : Int) (a b : Nat), y / 2 ^ a / 2 ^ b = y / 2 ^ (a + b) := by
    intro y a b
    rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt (two_pow_pos' a)), Int.pow_add]
  simp only [unpackCookie, divmod64, e]

/-- `_pack_cookie(*_unpack_cookie(x)) == x` holds exactly for `0 <= x < 2**257`: every
negative int and every int from `2**257` up comes back changed (the `bool()` of
`need_eof` drops the rest above bit 256). -/
def CookieUnpackPack : Prop := ∀ x : Int,
  (let u := unpackCookie x; packCookie u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 = x) ↔ (0 ≤ x ∧ x < 2 ^ 257)

theorem cookieUnpackPack_proven : CookieUnpackPack := by
  intro x
  simp only [cookieUnpack_proven x]
  rw [cookiePackSum_proven] <;> try omega
  by_cases hz : x / 2 ^ 256 = 0
  · simp [hz]; omega
  · simp; omega

/-- `_pack_cookie`, whole: the bitwise characterisation for every int, and the layout
(the or is the sum) for fields in `[0, 2**64)`. -/
def CookiePack : Prop := CookiePackBits ∧ CookiePackSum

theorem cookiePack_proven : CookiePack := ⟨cookiePackBits_proven, cookiePackSum_proven⟩

/-- `_unpack_cookie`, whole: its fields for every int, and when packing them back gives
the same int. -/
def CookieUnpackAll : Prop := CookieUnpack ∧ CookieUnpackPack

theorem cookieUnpackAll_proven : CookieUnpackAll := ⟨cookieUnpack_proven, cookieUnpackPack_proven⟩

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

/-- `warnings.warn(message, category, stacklevel)` as a fallible callback (user code:
a filter, `showwarning`, or `-W error` turning the warning into an exception): it gets
the message, the category's name and the stacklevel, and returns (its value is ignored)
or raises. -/
abbrev WarnFn := String → String → Int → Py Unit

/-- The default encoding, _pyio.py:56-59. -/
def defaultEnc (utf8 : Bool) : Atom :=
  .str ((if utf8 then "utf-8" else "locale").toList.map Char.toNat)

def encodingMsg : String := "'encoding' argument not specified."

/-- `text_encoding(encoding, stacklevel)`, _pyio.py:41-65, with `sys.flags.utf8_mode`
and `sys.flags.warn_default_encoding` as `utf8` and `warnFlag`. `encoding` is any object:
`Atom.none` is Python's `None` (the only object `is None` holds for), every other `Atom`
some other object (a str, an int, `False`, ...). The result is the outcome and the calls
of `warnings.warn` made, each as (message, category name, stacklevel). Scope: the
stacklevel is an int and `import warnings` (:61) succeeds. -/
def textEncoding (encoding : Atom) (stacklevel : Int) (utf8 warnFlag : Bool) (warn : WarnFn) :
    Py Atom × List (String × String × Int) :=
  -- :55 `if encoding is None:`
  if encoding = .none then
    -- :56-59
    let enc := defaultEnc utf8
    -- :60-63
    if warnFlag then
      ((warn encodingMsg "EncodingWarning" (stacklevel + 1)).map (fun _ => enc),
       [(encodingMsg, "EncodingWarning", stacklevel + 1)])
    else (.ok enc, [])
  -- :64
  else (.ok encoding, [])

/-- `text_encoding`, for every object, flags and `warnings.warn` behaviour:
* any object other than `None` comes back unchanged (the same value, `False` and `''`
  included) and `warnings.warn` is not called;
* `None` with `warn_default_encoding` unset gives `'utf-8'` in UTF-8 mode and
  `'locale'` otherwise, with no call;
* `None` with it set makes exactly one call
  `warnings.warn("'encoding' argument not specified.", EncodingWarning, stacklevel + 1)`;
  if it returns, the result is that default encoding; if it raises, that very exception
  propagates unchanged. -/
def TextEncodingSpec : Prop := ∀ (stacklevel : Int) (utf8 warnFlag : Bool) (warn : WarnFn),
  (∀ e : Atom, e ≠ .none → textEncoding e stacklevel utf8 warnFlag warn = (.ok e, [])) ∧
  (warnFlag = false → textEncoding .none stacklevel utf8 warnFlag warn = (.ok (defaultEnc utf8), [])) ∧
  (warnFlag = true →
    (textEncoding .none stacklevel utf8 warnFlag warn).2 =
      [("'encoding' argument not specified.", "EncodingWarning", stacklevel + 1)] ∧
    (∀ x, warn "'encoding' argument not specified." "EncodingWarning" (stacklevel + 1) = .ok x →
      (textEncoding .none stacklevel utf8 warnFlag warn).1 = .ok (defaultEnc utf8)) ∧
    (∀ ex, warn "'encoding' argument not specified." "EncodingWarning" (stacklevel + 1) = .error ex →
      (textEncoding .none stacklevel utf8 warnFlag warn).1 = .error ex))

theorem textEncodingSpec_proven : TextEncodingSpec := by
  intro sl u w warn
  refine ⟨fun e he => by simp [textEncoding, he], fun h => by simp [textEncoding, h], ?_⟩
  intro h
  refine ⟨by simp [textEncoding, h, encodingMsg], ?_, ?_⟩
  · intro x hx; simp [textEncoding, h, encodingMsg, hx]; rfl
  · intro ex hx; simp [textEncoding, h, encodingMsg, hx]; rfl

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
