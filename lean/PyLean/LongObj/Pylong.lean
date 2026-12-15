import PyLean.LongObj.FromString

/-!
`Lib/_pylong.py` (CPython 3.15.2), the Python half of the int/str conversions and
of fast division, and the knots with the C code that calls it and that it calls.

The two functions that use `decimal` are mirrored for the C `_decimal` (libmpdec)
that a standard build has. The operations they use are modelled from the General
Decimal Arithmetic rules libmpdec implements (`Modules/_decimal/libmpdec/mpdecimal.c`):

* `Decimal(int)` (`mpd_qset_i64`/`PyDecType_FromLongExact`): sign, `|n|`, exponent 0.
  `Decimal(s)` for a non-empty string of ASCII digits: that coefficient, exponent 0
  (`mpd_qset_string`); `Decimal('')` signals `InvalidOperation` (`ConversionSyntax`).
* `+`, `*`, `**` of finite operands (`mpd_qadd`, `mpd_qmul`, `mpd_qpow` with an
  integral exponent): the exact result (exponent `min(ea, eb)`, `ea + eb`, `e * n`),
  then `mpd_qfinalize`, which keeps `prec` coefficient digits. Under `ROUND_DOWN` that
  is truncation, and it signals `Rounded` exactly when digits are dropped. Unary
  minus is `mpd_qminus` (a zero becomes `+0` outside `ROUND_FLOOR`).
* `x.adjusted()` is `exp + digits - 1`; `to_integral_value()` under `ROUND_DOWN`
  truncates and keeps a non-negative exponent; `str` of an exponent-0 value is its
  sign and digits (`mpd_to_sci`, `Dec.toSciStr`).
* A trapped signal raises its class with the list of trapped signals as message
  (`dec_addstatus`), e.g. `[<class 'decimal.Rounded'>]`.

Scope limits, each unreachable for an `int` that fits in memory: no coefficient here
reaches `MAX_PREC` (`10**18 - 1`) digits, so the `Inexact` trap of `int_to_decimal`
never fires and nothing overflows `MAX_EMAX`. `_unbounded_dec_context` is a copy of
the importing thread's context (`_pylong.py:133`), so its rounding and traps are those
of whoever first imported `_pylong`, plus `prec`, `Emax`, `Emin` and the `Inexact`
trap set at :134-137. The model takes the `Rounded` and `InvalidOperation` traps as
parameters (`DecTraps`); the rounding mode matters only for the sign of a zero sum
or negation, which never arises here, and no other signal occurs.

The float estimates `int(w * 0.3010299956639812 + 1)` (:207) and
`lenS * _LOG_10_BASE_256` (:354) are computed exactly: `decEstimate` uses the exact
double constant and leaves out the rounding of the product (it only sizes a
recursion, and `int_to_decimal_string` strips the zeros a too-large estimate adds);
`byteEstimate` rounds as binary64 does (`rne53`), because its result is observable
through the ValueError of :361-363.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-! ## `compute_powers` -/

/-- A `dict` from exponents, in insertion order. -/
abbrev PowDict (α : Type) := List (Nat × α)

def dGet {α : Type} (k : Nat) (d : PowDict α) : Option α := d.lookup k

/-- The first `while ws` loop of `compute_powers`, _pylong.py:61-73. `ws.pop()` may
return any element; the model takes the head. Returns `need`. -/
def cpWork (needHi : Bool) (moreThan : Nat) :
    Nat → List Nat → List Nat → List Nat → Py (List Nat)
  | 0, _, _, _ => .error .modelFuel
  | _ + 1, [], _, need => .ok need
  | f + 1, w :: ws, seen, need =>
    if w ∈ seen ∨ w ≤ moreThan then cpWork needHi moreThan f ws seen need
    else
      let lo := w >>> 1
      let hi := w - lo
      let which := if needHi then hi else lo
      let ws' := List.insert which ws
      let ws'' := if lo ≠ hi then List.insert (w - which) ws' else ws'
      cpWork needHi moreThan f ws'' (w :: seen) (List.insert which need)

/-- The second loop, _pylong.py:90-96. Returns `extra`. -/
def cpExtra (moreThan : Nat) : Nat → List Nat → List Nat → Py (List Nat)
  | 0, _, _ => .error .modelFuel
  | _ + 1, [], extra => .ok extra
  | f + 1, c :: cs, extra =>
    let w := (c :: cs).foldl max 0
    let cands := (c :: cs).erase w
    let lo := w >>> 1
    if lo > moreThan ∧ w - 1 ∉ cands ∧ lo ∉ cands then
      cpExtra moreThan f (List.insert lo cands) (List.insert lo extra)
    else cpExtra moreThan f cands extra

section
variable {α : Type} (mul : α → α → α) (pow : α → Nat → α) (base : α)

/-- The third loop, _pylong.py:100-124. `pow` is `**`. `-1 in d` is false at `n = 0`;
the model reads `d[0]` there, which is absent because `0` sorts first. -/
def cpBuild : List Nat → PowDict α → Py (PowDict α)
  | [], d => .ok d
  | n :: ns, d =>
    let lo := n >>> 1
    let hi := n - lo
    match dGet (n - 1) d with
    | some v => cpBuild ns (d ++ [(n, mul v base)])
    | none =>
      match dGet lo d with
      | some v =>
        let r := mul v v
        if hi ≠ lo then
          if 2 * lo + 1 = n then cpBuild ns (d ++ [(n, mul r base)])
          else .error (.assertionError "")
        else cpBuild ns (d ++ [(n, r)])
      | none => cpBuild ns (d ++ [(n, pow base n)])

/-- `compute_powers(w, base, more_than, need_hi=...)`, _pylong.py:57-131. -/
def computePowers (w moreThan : Nat) (needHi : Bool) : Py (PowDict α) := do
  let need ← cpWork needHi moreThan (4 * w + 4) [w] [] []
  let extra ← cpExtra moreThan ((need.map (· + 1)).sum + 1) need []
  if ¬ (needHi = true ∨ extra = []) then throw (.assertionError "")
  else
    let keys := (need.foldr List.insert extra).mergeSort (· ≤ ·)
    let d ← cpBuild mul pow base keys []
    if ¬ need.all (fun k => (dGet k d).isSome) then throw (.assertionError "")
    else
      let excess := d.filter (fun kv => kv.1 ∉ need)
      if excess ≠ [] ∧ ¬ needHi = true then throw (.assertionError "")
      else return d.filter (fun kv => kv.1 ∈ need)

end

/-- `compute_powers` over the `int`s. -/
def computePowersNat (w : Nat) (base moreThan : Nat) (needHi : Bool) : Py (PowDict Nat) :=
  computePowers (· * ·) (· ^ ·) base w moreThan needHi

/-! ## int to decimal string -/

/-- `str.zfill(w)` on a string without a sign. -/
def zfill (s : List Char) (w : Nat) : List Char := List.replicate (w - s.length) '0' ++ s

/-! ## `Decimal` values -/

/-- A finite `decimal.Decimal`: `(-1)**neg * coeff * 10**exp`. The sign of a zero and
the exponent are part of the value (`as_tuple()`, `str`). -/
structure Dec where
  neg : Bool
  coeff : Nat
  exp : Int
  deriving DecidableEq, Repr

/-- `Decimal(n)` for an `int` `n`: exponent 0 (`PyDecType_FromLongExact`). -/
def Dec.ofInt (n : Int) : Dec := ⟨decide (n < 0), n.natAbs, 0⟩

/-- The signed coefficient of `d` aligned to exponent `e ≤ d.exp`. -/
def Dec.alignTo (d : Dec) (e : Int) : Int :=
  (if d.neg then -1 else 1) * ((d.coeff * 10 ^ (d.exp - e).toNat : Nat) : Int)

/-- `a + b`, exact (`mpd_qadd`; the context precision is never reached here): the sum
at exponent `min(ea, eb)`; a zero sum is `+0` unless both operands are negative (the
rule outside `ROUND_FLOOR`). -/
def Dec.add (a b : Dec) : Dec :=
  let e := min a.exp b.exp
  let s := a.alignTo e + b.alignTo e
  if s = 0 then ⟨a.neg && b.neg, 0, e⟩ else ⟨decide (s < 0), s.natAbs, e⟩

/-- `a * b`, exact (`mpd_qmul`). -/
def Dec.mul (a b : Dec) : Dec := ⟨a.neg != b.neg, a.coeff * b.coeff, a.exp + b.exp⟩

/-- `a ** n` for an `int` `n ≥ 1`, exact (`mpd_qpow` → `_mpd_qpow_int`, binary
exponentiation by exact multiplications). -/
def Dec.pow (a : Dec) (n : Nat) : Dec := ⟨a.neg && n % 2 == 1, a.coeff ^ n, a.exp * n⟩

/-- `-a` (`mpd_qminus`): a zero becomes `+0` outside `ROUND_FLOOR`. -/
def Dec.negate (a : Dec) : Dec := if a.coeff = 0 then { a with neg := false } else { a with neg := !a.neg }

/-- `str(d)`, `mpd_to_sci` with `capitals=1`, for a finite `d`. -/
def Dec.toSciStr (d : Dec) : List Char :=
  let ds := Nat.toDigits 10 d.coeff
  let sign := if d.neg then ['-'] else []
  let adj : Int := d.exp + ds.length - 1
  if d.exp ≤ 0 ∧ -6 ≤ adj then
    if d.exp = 0 then sign ++ ds
    else
      let k := (-d.exp).toNat
      if k < ds.length then sign ++ ds.take (ds.length - k) ++ ['.'] ++ ds.drop (ds.length - k)
      else sign ++ ['0', '.'] ++ List.replicate (k - ds.length) '0' ++ ds
  else
    sign ++ ds.take 1 ++ (if 1 < ds.length then '.' :: ds.drop 1 else []) ++ ['E'] ++
      (if adj < 0 then ['-'] else ['+']) ++ Nat.toDigits 10 adj.natAbs

/-- `inner` of `int_to_decimal`, _pylong.py:157-163, in `_unbounded_dec_context`.
The operands evaluate in the source order: `inner(lo, w2)`, then `inner(hi, w - w2)`,
then `w2pow[w2]`, then `*`, then `+`. -/
def itdecInner (w2pow : PowDict Dec) : Nat → Nat → Nat → Py Dec
  | 0, _, _ => .error .modelFuel
  | f + 1, n, w =>
    if w ≤ 200 then .ok (Dec.ofInt n)
    else do
      let w2 := w >>> 1
      let hi := n >>> w2
      let lo := n &&& ((1 <<< w2) - 1)
      let l ← itdecInner w2pow f lo w2
      let h ← itdecInner w2pow f hi (w - w2)
      match dGet w2 w2pow with
      | some p => return l.add (h.mul p)
      | none => throw (.keyError (toString w2))

/-- `int_to_decimal(n)`, _pylong.py:139-176. `compute_powers(nbits, D(2), BITLIM)`
runs over `Decimal`s (:167); the sign test comes after it (:168-172). -/
def intToDecimal (n : Int) : Py Dec := do
  let nbits := bitLength n.natAbs
  let w2pow ← computePowers Dec.mul Dec.pow (Dec.ofInt 2) nbits 200 false
  let (negate, m) := if n < 0 then (true, n.natAbs) else (false, n.natAbs)
  let r ← itdecInner w2pow (nbits + 1) m nbits
  return if negate then r.negate else r

/-- `inner` of `int_to_decimal_string`, _pylong.py:193-198. `strf` is `str`. -/
def itdsInner (strf : Int → Py (List Char)) (pow10 : PowDict Nat) :
    Nat → Nat → Nat → Py (List Char)
  | 0, _, _ => .error .modelFuel
  | f + 1, n, w =>
    if w ≤ 1000 then strf n
    else
      let w2 := w >>> 1
      match dGet w2 pow10 with
      | none => .error (.keyError (toString w2))
      | some p => do
        let a ← itdsInner strf pow10 f (n / p) (w - w2)
        let b ← itdsInner strf pow10 f (n % p) w2
        return a ++ zfill b w2

/-- `int(w * 0.3010299956639812 + 1)`, _pylong.py:207, with the exact value of the
double constant. -/
def decEstimate (w : Nat) : Nat := w * 5422874305198591 / 2 ^ 54 + 1

/-- The decimal digits of an integer with its sign, which is how `str` prints a
`Decimal` of exponent 0 and also what `str(int)` is specified to return. -/
def decStr (v : Int) : List Char :=
  (if v < 0 then ['-'] else []) ++ Nat.toDigits 10 v.natAbs

/-- `int_to_decimal_string(n)`, _pylong.py:178-221, for a build with `_decimal`. -/
def intToDecimalString (strf : Int → Py (List Char)) (n : Int) : Py (List Char) :=
  let w := bitLength n.natAbs
  if w > 450000 then do
    let d ← intToDecimal n
    return d.toSciStr
  else do
    let w := decEstimate w
    let pow10 ← computePowersNat w 5 1000 false
    let pow10 := pow10.map (fun kv => (kv.1, kv.2 <<< kv.1))
    let m := n.natAbs
    let sign := if n < 0 then ['-'] else []
    let s ← itdsInner strf pow10 (w + 1) m w
    let s := if s.head? = some '0' ∧ m ≠ 0 then s.dropWhile (· == '0') else s
    return sign ++ s

/-! ## str to int -/

/-- `s[a:b]` for `a <= b`. -/
def slice (s : List Nat) (a b : Nat) : List Nat := (s.drop a).take (b - a)

/-- `inner` of `_str_to_int_inner`, _pylong.py:238-244. `leaf` is `int`. -/
def stiInner (leaf : List Nat → Py Int) (w5pow : PowDict Nat) (s : List Nat) :
    Nat → Nat → Nat → Py Int
  | 0, _, _ => .error .modelFuel
  | f + 1, a, b =>
    if b - a ≤ 2048 then leaf (slice s a b)
    else do
      let mid := (a + b + 1) >>> 1
      let x ← stiInner leaf w5pow s f mid b
      let y ← stiInner leaf w5pow s f a mid
      match dGet (b - mid) w5pow with
      | some p => return x + y * (p : Int) * (2 ^ (b - mid) : Nat)
      | none => throw (.keyError (toString (b - mid)))

/-- `_str_to_int_inner(s)`, _pylong.py:223-247. -/
def strToIntInner (leaf : List Nat → Py Int) (s : List Nat) : Py Int := do
  let w5pow ← computePowersNat s.length 5 2048 false
  stiInner leaf w5pow s (s.length + 1) 0 s.length

/-- Search for the first `k` with `n < 10^k`. -/
def decLenGo : Nat → Nat → Nat → Nat
  | 0, k, _ => k
  | f + 1, k, n => if n < 10 ^ k then k else decLenGo f (k + 1) n

/-- Number of decimal digits of `n`, one for zero: `n.adjusted() + 1`, the length of
`Nat.toDigits 10 n` (`decLen_eq`). The search starts from `⌊b·1233/4096⌋ ≤ b·log10 2`
for the bit length `b`, so that it is fast on large values. -/
def decLen (n : Nat) : Nat :=
  let k0 := bitLength n * 1233 / 4096
  decLenGo (bitLength n + 2) (max k0 1) n

/-- `Decimal.adjusted()` of an integer. -/
def adjusted (n : Nat) : Nat := decLen n - 1

/-- Unary `+` under `ROUND_DOWN`: keep `prec` significant digits, as a value. -/
def chop (prec x : Nat) : Nat :=
  let d := decLen x - prec
  x / 10 ^ d * 10 ^ d

/-- `int.to_bytes(w)`, big-endian, for `n < 256^w`. -/
def toBytesBE (w n : Nat) : List Nat :=
  (List.range w).reverse.map (fun i => n / 256 ^ i % 256)

/-- `toBytesBE`, split in halves so that it runs in quasi-linear time; `toBytesBE_fast`
shows it is the same function, and the compiler uses it in its place. -/
def toBytesAux : Nat → Nat → Nat → List Nat
  | 0, w, n => toBytesBE w n
  | f + 1, w, n =>
    if w ≤ 64 then toBytesBE w n
    else toBytesAux f (w - w / 2) (n / 256 ^ (w / 2)) ++ toBytesAux f (w / 2) (n % 256 ^ (w / 2))

theorem toBytesBE_split (n a h : Nat) :
    toBytesBE (a + h) n = toBytesBE a (n / 256 ^ h) ++ toBytesBE h (n % 256 ^ h) := by
  unfold toBytesBE
  rw [Nat.add_comm a h, List.range_add, List.reverse_append, List.map_append]
  congr 1
  · rw [List.map_reverse, List.map_reverse, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  · rw [List.map_reverse, List.map_reverse]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < h := by simpa using hi
    have e : 256 ^ h = 256 ^ i * 256 ^ (h - i) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
    have := Nat.pow_dvd_pow 256 (by omega : 1 ≤ h - i)
    rwa [Nat.pow_one] at this

theorem toBytesAux_eq : ∀ f w n, toBytesAux f w n = toBytesBE w n
  | 0, _, _ => rfl
  | f + 1, w, n => by
    rw [toBytesAux]
    split
    · rfl
    · rw [toBytesAux_eq f, toBytesAux_eq f, ← toBytesBE_split, Nat.sub_add_cancel (Nat.div_le_self _ _)]

/-- `toBytesBE` as the compiler runs it. -/
def toBytesFast (w n : Nat) : List Nat := toBytesAux 64 w n

@[csimp] theorem toBytesBE_fast : @toBytesBE = @toBytesFast := by
  funext w n; exact (toBytesAux_eq 64 w n).symm

/-- The traps of `_unbounded_dec_context` that can matter in `_dec_str_to_int_inner`:
the context is a copy of the importing thread's (_pylong.py:133), so a `Rounded` trap
set there before the import stays set; `InvalidOperation` is trapped by default. -/
structure DecTraps where
  rounded : Bool
  invalid : Bool
  deriving DecidableEq, Repr

/-- The default context's traps (`decimal.DefaultContext`). -/
def DecTraps.default : DecTraps := ⟨false, true⟩

/-- `decimal.Rounded` raised by a trapped signal. -/
def roundedExc : PyExc := .named "Rounded" "[<class 'decimal.Rounded'>]"

/-- `Decimal('')`: `InvalidOperation` with `ConversionSyntax`. -/
def conversionSyntaxExc : PyExc := .named "InvalidOperation" "[<class 'decimal.ConversionSyntax'>]"

/-- A non-negative finite `Decimal` `c * 10**e`. -/
structure DecFin where
  c : Nat
  e : Int

/-- `mpd_qfinalize` under `ROUND_DOWN` at precision `prec`: keep `prec` coefficient
digits. The `Bool` is the `Rounded` signal: digits were dropped. -/
def chopD (prec : Nat) (x : DecFin) : DecFin × Bool :=
  let d := decLen x.c - prec
  (⟨x.c / 10 ^ d, x.e + d⟩, decide (0 < d))

/-- Raise `Rounded` when it is signalled and trapped (`dec_addstatus`). -/
def sigRounded (trap : DecTraps) (r : Bool) : Py Unit :=
  if trap.rounded = true ∧ r = true then throw roundedExc else pure ()

/-- `MAX_PREC` on a 64-bit build. -/
def decMaxPrec : Nat := 999999999999999999

/-- `ctx.prec = p` (`context_setprec`): `PyLong_AsSsize_t`, then `mpd_qsetprec`. -/
def setPrec (p : Nat) : Py Unit :=
  if p > 2 ^ 63 - 1 then throw (.overflowError "Python int too large to convert to C ssize_t")
  else if p > decMaxPrec then throw (.valueError "valid range for prec is [1, MAX_PREC]")
  else pure ()

/-- `x.to_integral_value()` under `ROUND_DOWN`, as the integer it equals. -/
def intPart (x : DecFin) : Nat :=
  if 0 ≤ x.e then x.c * 10 ^ x.e.toNat else x.c / 10 ^ (-x.e).toNat

/-- `int(...).to_bytes(w)` (`int_to_bytes`, unsigned, big-endian). -/
def intToBytes (w : Nat) (v : Int) : Py (List Nat) :=
  if v < 0 then throw (.overflowError "can't convert negative int to unsigned")
  else if v.toNat < 256 ^ w then pure (toBytesBE w v.toNat)
  else throw (.overflowError "int too big to convert")

/-- `str(n)` of an exponent-0 `Decimal` `n ≥ 0`, as code points. -/
def decDigits (n : Nat) : List Nat := (Nat.toDigits 10 n).map Char.toNat

/-- `hi`, `lo` and `count` after the corrections of _pylong.py:312-331, from the
lower bound `hi0` (`lo = n - hi * p256` at :312). -/
def dsiCorrect (n p hi0 : Nat) : Nat × Nat × Nat :=
  let lo0 := n - hi0 * p
  if lo0 ≥ p then
    let lo1 := lo0 - p
    let hi1 := hi0 + 1
    if lo1 ≥ p then (hi1 + lo1 / p, lo1 % p, 999) else (hi1, lo1, 1)
  else (hi0, lo0, 0)

/-- `inner` of `_dec_str_to_int_inner`, _pylong.py:283-338. `leaf` is `int` of a
`str`. Returns the bytes `result.extend` appends (:291) and the keys of `_spread`
incremented (:332), in call order.

Every `Decimal` here is an integer of exponent 0, held as a `Nat`, except the
reciprocal and the chopped operands of :309 (`DecFin`). `hi` gets exponent 0 from
`to_integral_value` because the product's exponent is at most 0: with `prec` digits
it keeps every integer digit of `n / p256`, of which there are at most
`n.adjusted() - p256.adjusted() + 1 ≤ prec` (`GUARD ≥ 1`). `lo`, `hi + 1` and the
`divmod` results are exact differences, sums and quotients of exponent-0 values. -/
def dsiInner (leaf : List Nat → Py Int) (trap : DecTraps) (pow256 : PowDict (Nat × DecFin))
    (GUARD : Nat) : Nat → Nat → Nat → Py (List Nat × List Nat)
  | 0, _, _ => .error .modelFuel
  | f + 1, n, w =>
    if w ≤ 100000 then do
      let v ← leaf (decDigits n)
      let b ← intToBytes w v
      return (b, [])
    else
      let w1 := w >>> 1
      let w2 := w - w1
      match dGet w2 pow256 with
      | none => .error (.keyError (toString w2))
      | some (p, recip) => do
        let prec := (adjusted n - adjusted p) + GUARD
        setPrec prec
        let a := chopD prec ⟨n, 0⟩
        sigRounded trap a.2
        let b := chopD prec recip
        sigRounded trap b.2
        let c := chopD prec ⟨a.1.c * b.1.c, a.1.e + b.1.e⟩
        sigRounded trap c.2
        let hi0 := intPart c.1
        if hi0 * p > n then throw (.assertionError "")
        let q := dsiCorrect n p hi0
        let ra ← dsiInner leaf trap pow256 GUARD f q.1 w1
        let rb ← dsiInner leaf trap pow256 GUARD f q.2.1 w2
        return (ra.1 ++ rb.1, q.2.2 :: ra.2 ++ rb.2)

/-- `float(x)` for an `int` `x ≥ 0` below `2**1024`, as the integer it equals: round to
53 significant bits, ties to even (`PyLong_AsDouble`). Also the rounding of an exact
product of doubles, scaled to an integer. -/
def rne53 (x : Nat) : Nat :=
  let b := bitLength x
  if b ≤ 53 then x
  else
    let s := b - 53
    let q := x >>> s
    let r := x % 2 ^ s
    let h := 2 ^ (s - 1)
    (if r > h ∨ (r = h ∧ q % 2 = 1) then q + 1 else q) <<< s

/-- `w` of `_dec_str_to_int_inner`, _pylong.py:353-356, in binary64.
`_LOG_10_BASE_256` is `7480317065143153 * 2**-54`; `log_ub` is
`rne53(float(lenS) * 7480317065143153) * 2**-54`; `log_ub - log_ub_as_int` is exact;
`0.9` is `8106479329266893 * 2**-53`. -/
def byteEstimate (lenS : Nat) : Nat :=
  let R := rne53 (rne53 lenS * 7480317065143153)
  R / 2 ^ 54 + 1 + (if R % 2 ^ 54 > 16212958658533786 then 1 else 0)

/-- _pylong.py:353-363: `w`, or the ValueError for a string too long. -/
def decStrW (lenS : Nat) : Py Nat :=
  let w := byteEstimate lenS
  if bitLength w ≥ 46 then throw (.valueError s!"cannot convert string of len {lenS} to int")
  else pure w

/-- `int.from_bytes(result)`: big-endian. -/
def fromBytesBE (l : List Nat) : Nat := l.foldl (fun acc b => acc * 256 + b) 0

theorem foldl_bytes (s : List Nat) : ∀ a : Nat,
    s.foldl (fun acc b => acc * 256 + b) a =
      a * 256 ^ s.length + s.foldl (fun acc b => acc * 256 + b) 0 := by
  induction s with
  | nil => intro a; simp
  | cons c s ih =>
    intro a
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (a * 256 + c), ih (0 * 256 + c), Nat.pow_succ]
    grind

theorem fromBytesBE_append (l₁ l₂ : List Nat) :
    fromBytesBE (l₁ ++ l₂) = fromBytesBE l₁ * 256 ^ l₂.length + fromBytesBE l₂ := by
  unfold fromBytesBE
  rw [List.foldl_append, foldl_bytes]

/-- `fromBytesBE`, split in halves (as `toBytesAux`). -/
def fromBytesAux : Nat → List Nat → Nat
  | 0, l => fromBytesBE l
  | f + 1, l =>
    if l.length ≤ 64 then fromBytesBE l
    else fromBytesAux f (l.take (l.length / 2)) * 256 ^ (l.length - l.length / 2) +
      fromBytesAux f (l.drop (l.length / 2))

theorem fromBytesAux_eq : ∀ f l, fromBytesAux f l = fromBytesBE l
  | 0, _ => rfl
  | f + 1, l => by
    rw [fromBytesAux]
    split
    · rfl
    · rw [fromBytesAux_eq f, fromBytesAux_eq f]
      conv => rhs; rw [← List.take_append_drop (l.length / 2) l]
      rw [fromBytesBE_append, List.length_drop]

/-- `fromBytesBE` as the compiler runs it. -/
def fromBytesFast (l : List Nat) : Nat := fromBytesAux 64 l

@[csimp] theorem fromBytesBE_fast : @fromBytesBE = @fromBytesFast := by
  funext l; exact (fromBytesAux_eq 64 l).symm

/-- The value of a string of ASCII digits, split in halves (`digitsVal_eq`: it is the
left-to-right `acc * 10 + digit`). -/
def decValAux : Nat → List Nat → Nat
  | 0, s => s.foldl (fun acc c => acc * 10 + (c - 48)) 0
  | f + 1, s =>
    if s.length ≤ 64 then s.foldl (fun acc c => acc * 10 + (c - 48)) 0
    else
      let m := s.length / 2
      decValAux f (s.take m) * 10 ^ (s.length - m) + decValAux f (s.drop m)

/-- `Decimal(s)` of a non-empty string of ASCII digits: its coefficient (exponent 0). -/
def decVal (s : List Nat) : Nat := decValAux 64 s

/-- `1 / D256` (:367): `0.00390625`, exact. -/
def recip256 : Dec := ⟨false, 390625, -8⟩

/-- The setup loop of :375-383: each `pow256[k]` becomes `(v, +rpow256[k])` with
`prec = v.adjusted() + GUARD + 1`. -/
def dsiSetup (trap : DecTraps) (GUARD : Nat) (rpow : PowDict Dec) :
    PowDict Nat → Py (PowDict (Nat × DecFin))
  | [] => pure []
  | (k, v) :: rest => do
    let prec := adjusted v + GUARD + 1
    setPrec prec
    match dGet k rpow with
    | none => throw (.keyError (toString k))
    | some r => do
      let rc := chopD prec ⟨r.coeff, r.exp⟩
      sigRounded trap rc.2
      let tl ← dsiSetup trap GUARD rpow rest
      return (k, (v, rc.1)) :: tl

/-- `_dec_str_to_int_inner(s, GUARD=...)`, _pylong.py:271-387, on a string of ASCII
digits (the input `int_from_string` gives it; `Decimal`'s other string syntax is out
of scope). `leaf` is `int` of a `str`. Returns the value and the `_spread` keys. -/
def decStrToIntInner (leaf : List Nat → Py Int) (trap : DecTraps) (s : List Nat)
    (GUARD : Int := 8) : Py (Nat × List Nat) := do
  if ¬ GUARD > 0 then throw (.assertionError "")
  let G := GUARD.toNat
  let w ← decStrW s.length
  -- `compute_powers(w, D256, ...)`: `Decimal(256)**k` is exact with exponent 0.
  let pow256 ← computePowersNat w 256 100000 true
  let rpow256 ← computePowers Dec.mul Dec.pow recip256 w 100000 true
  let pairs ← dsiSetup trap G rpow256 pow256
  if s = [] then
    if trap.invalid then throw conversionSyntaxExc
    else do
      -- `Decimal('')` is a quiet NaN; `inner(NaN, 1)` takes `int('NaN')`.
      let v ← leaf ("NaN".toList.map Char.toNat)
      let b ← intToBytes w v
      return (fromBytesBE b, [])
  else
    let r ← dsiInner leaf trap pairs G (w + 1) (decVal s) w
    return (fromBytesBE r.1, r.2)

/-- `str.rstrip()`. -/
def rstripU (s : List Nat) : List Nat :=
  (s.reverse.dropWhile (fun c => StrSearch.uniSpace c)).reverse

/-- `int_from_string(s)`, _pylong.py:389-400. `cdec` is `_decimal is not None`;
`trap` the traps `_unbounded_dec_context` inherited. -/
def intFromString (cdec : Bool) (trap : DecTraps) (leaf : List Nat → Py Int) (s : List Nat) :
    Py Int := do
  let s := (rstripU s).filter (· ≠ uscore)
  if s.length ≥ 2000000 ∧ cdec = true then
    let v ← decStrToIntInner leaf trap s
    return (v.1 : Int)
  else strToIntInner leaf s

/-- The group `([+-]?)` of the pattern below: an optional sign, and what follows it. -/
def signSplit : List Nat → List Nat × List Nat
  | 43 :: t => ([43], t)
  | 45 :: t => ([45], t)
  | t => ([], t)

/-- The match of `re.match(r'\s*([+-]?)([0-9_]+)\s*', s)`, _pylong.py:405: the sign
group and the digits group. `\s` of a `str` pattern is `Py_UNICODE_ISSPACE`; `[0-9]`
is the ASCII range. -/
def strToIntMatch (s : List Nat) : Option (List Nat × List Nat) :=
  let r0 := s.dropWhile (fun c => StrSearch.uniSpace c)
  let (sign, r1) := signSplit r0
  let g2 := r1.takeWhile (fun c => (48 ≤ c ∧ c ≤ 57) ∨ c = uscore)
  if g2 = [] then none else some (sign, g2)

/-- `str_to_int(s)`, _pylong.py:402-411. -/
def strToInt (cdec : Bool) (trap : DecTraps) (leaf : List Nat → Py Int) (s : List Nat) : Py Int :=
  match strToIntMatch s with
  | none => .error (.valueError "invalid literal for int() with base 10")
  | some (sign, g2) => do
    let v ← intFromString cdec trap leaf g2
    return if sign = [45] then -v else v

/-! ## Burnikel-Ziegler division -/

/-- `while r < 0: q -= 1; r += b`, _pylong.py:459-461. -/
def div3Loop (b : Int) : Nat → Int → Int → Py (Int × Int)
  | 0, _, _ => .error .modelFuel
  | f + 1, q, r => if r < 0 then div3Loop b f (q - 1) (r + b) else .ok (q, r)

mutual
  /-- `_div2n1n(a, b, n)`, _pylong.py:422-449, on non-negative ints. -/
  def div2n1n : Nat → Nat → Nat → Nat → Py (Nat × Nat)
    | 0, _, _, _ => .error .modelFuel
    | f + 1, a, b, n =>
      if (bitLength a : Int) - n ≤ 4000 then .ok (a / b, a % b)
      else
        let pad := n &&& 1
        let a' := if pad ≠ 0 then a <<< 1 else a
        let b' := if pad ≠ 0 then b <<< 1 else b
        let n' := if pad ≠ 0 then n + 1 else n
        let half := n' >>> 1
        let mask := (1 <<< half) - 1
        let b1 := b' >>> half
        let b2 := b' &&& mask
        do
          let (q1, r) ← div3n2n f (a' >>> n') ((a' >>> half) &&& mask) b' b1 b2 half
          let (q2, r) ← div3n2n f r (a' &&& mask) b' b1 b2 half
          let r := if pad ≠ 0 then r >>> 1 else r
          return ((q1 <<< half) ||| q2, r)

  /-- `_div3n2n(a12, a3, b, b1, b2, n)`, _pylong.py:452-462. -/
  def div3n2n : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Py (Nat × Nat)
    | 0, _, _, _, _, _, _ => .error .modelFuel
    | f + 1, a12, a3, b, b1, b2, n => do
      let (q, r) ←
        if a12 >>> n = b1 then pure ((1 <<< n) - 1, a12 - (b1 <<< n) + b1)
        else div2n1n f a12 b1 n
      let r' : Int := (((r <<< n) ||| a3 : Nat) : Int) - (q : Int) * (b2 : Int)
      let (q', r'') ← div3Loop b 4 q r'
      return (q'.toNat, r''.toNat)
end

/-- `inner` of `_int2digits`, _pylong.py:480-489: fills `a_digits[L:R]`. -/
def i2dInner (n : Nat) : Nat → Nat → Nat → Nat → Py (List Nat)
  | 0, _, _, _ => .error .modelFuel
  | f + 1, x, L, R =>
    if L + 1 = R then .ok [x]
    else do
      let mid := (L + R) >>> 1
      let shift := (mid - L) * n
      let upper := x >>> shift
      let lower := x ^^^ (upper <<< shift)
      let a ← i2dInner n f lower L mid
      let b ← i2dInner n f upper mid R
      return a ++ b

/-- `_int2digits(a, n)`, _pylong.py:465-493. -/
def int2digits (a n : Nat) : Py (List Nat) :=
  let len := (bitLength a + n - 1) / n
  if a ≠ 0 then i2dInner n (len + 1) a 0 len else .ok (List.replicate len 0)

/-- `inner` of `_digits2int`, _pylong.py:501-506. -/
def d2iInner (digits : List Nat) (n : Nat) : Nat → Nat → Nat → Py Nat
  | 0, _, _ => .error .modelFuel
  | f + 1, L, R =>
    if L + 1 = R then
      match digits[L]? with
      | some d => .ok d
      | none => .error (.indexError "list index out of range")
    else do
      let mid := (L + R) >>> 1
      let shift := (mid - L) * n
      let h ← d2iInner digits n f mid R
      let l ← d2iInner digits n f L mid
      return (h <<< shift) + l

/-- `_digits2int(digits, n)`, _pylong.py:496-508. -/
def digits2int (digits : List Nat) (n : Nat) : Py Nat :=
  if digits ≠ [] then d2iInner digits n (digits.length + 1) 0 digits.length else .ok 0

/-- The loop of `_divmod_pos`, _pylong.py:520-522, over `reversed(a_digits)`.
`q_digits` is in append order. -/
def dmLoop (b n fuel : Nat) : List Nat → Nat → List Nat → Py (List Nat × Nat)
  | [], r, qs => .ok (qs, r)
  | d :: ds, r, qs => do
    let (q, r') ← div2n1n fuel ((r <<< n) + d) b n
    dmLoop b n fuel ds r' (qs ++ [q])

/-- `_divmod_pos(a, b)`, _pylong.py:511-525. -/
def divmodPos (a b : Nat) : Py (Nat × Nat) := do
  let n := bitLength b
  let aDigits ← int2digits a n
  let (qs, r) ← dmLoop b n (2 * n + 2) aDigits.reverse 0 []
  let q ← digits2int qs.reverse n
  return (q, r)

/-! ## `consumer`, _pylong.py:706-722 -/

/-- `inner` of `consumer`: the set `need` that recursion needs. -/
def consumerInner (limit : Nat) (needHi : Bool) :
    Nat → Nat → List Nat × List Nat → List Nat × List Nat
  | 0, _, st => st
  | f + 1, w, (seen, need) =>
    if w ≤ limit then (seen, need)
    else if w ∈ seen then (seen, need)
    else
      let lo := w >>> 1
      let hi := w - lo
      let st := (w :: seen, List.insert (if needHi then hi else lo) need)
      consumerInner limit needHi f hi (consumerInner limit needHi f lo st)

/-! ## The knots with the C code -/

/-- What `PyObject_CallMethod(mod, "int_to_decimal_string", "O", aa)` returns when it
does not raise: a `str` (any object passing `PyUnicode_Check`, so a subclass too), or
any other object. -/
inductive PylongStrRes where
  | str (s : List Char)
  | other

/-- `pylong_int_to_decimal_string(aa, ...)`, longobject.c:2026-2088. `imp` is
`PyImport_ImportModule("_pylong")` (:2033-2036), which raises if the import fails or
`sys.modules['_pylong']` is `None`; `call` is the method call (:2037-2040), which can
raise or return anything when `_pylong.int_to_decimal_string` has been replaced. A
non-`str` result is the TypeError of :2041-2045. All three output targets
(:2046-2075) receive the same characters; `_PyUnicodeWriter_Prepare`'s and
`PyBytesWriter_GrowAndUpdatePointer`'s MemoryError are out of scope. -/
def pylongIntToDecimalString (imp : Py Unit) (call : Long → Py PylongStrRes) (x : Long) :
    Py (List Char) := do
  imp
  match ← call x with
  | .str s => pure s
  | .other => throw (.typeError "_pylong.int_to_decimal_string did not return a str")

/-- The real `_pylong.int_to_decimal_string`, which always returns a `str`. -/
def pylongCallStr (strf : Int → Py (List Char)) (y : Long) : Py PylongStrRes := do
  let s ← intToDecimalString strf y.toInt
  return .str s

theorem pylongIntToDecimalString_real (strf : Int → Py (List Char)) (x : Long) :
    pylongIntToDecimalString (.ok ()) (pylongCallStr strf) x = intToDecimalString strf x.toInt := by
  unfold pylongIntToDecimalString pylongCallStr
  cases intToDecimalString strf x.toInt <;> rfl

/-- `str(a)` with fuel for the mutual recursion between C and `_pylong`:
`long_to_decimal_string_internal` switches to `pylong_int_to_decimal_string`, whose
`int_to_decimal_string` calls `str` on pieces. -/
def longStrF : Nat → Nat → Long → Py (List Char)
  | 0, _, _ => .error .modelFuel
  | f + 1, lim, x =>
    longToDecimalWith
      (pylongIntToDecimalString (.ok ()) (pylongCallStr (fun n => longStrF f lim (Long.ofInt n))))
      lim x

/-- `long_to_decimal_string(aa)`, longobject.c:2321-2327. -/
def longToDecimalString (lim : Nat) (x : Long) : Py (List Char) := longStrF 3 lim x

/-- `_PyLong_Format(obj, base)`. -/
def pyLongFormat (lim : Nat) (x : Long) (base : Nat) : Py (List Char) :=
  if base = 10 then longToDecimalString lim x else longFormatBinary x base true

/-- `_PyLong_FormatWriter` and `_PyLong_FormatBytesWriter`. -/
def pyLongFormatW (lim : Nat) (x : Long) (base : Nat) (alternate : Bool) : Py (List Char) :=
  if base = 10 then longToDecimalString lim x else longFormatBinary x base alternate

/-- `pylong_int_from_string(start, end, res)`, longobject.c:2657-2685, calling the real
`_pylong.int_from_string` of a standard build (C `_decimal`), imported under the default
decimal context. -/
def pylongHook (leaf : List Nat → Py Int) (body : List Nat) : Py (List Nat) := do
  let v ← intFromString true DecTraps.default leaf body
  return digitsOf v.natAbs

/-- `int(s, base)` for a `str`, with fuel for the recursion through `_pylong`. -/
def intOfStrF : Nat → Nat → List Nat → Int → Py Long
  | 0, _, _, _ => .error .modelFuel
  | f + 1, lim, u, base =>
    pyLongFromUnicodeObject
      (pylongHook (fun s => do let v ← intOfStrF f lim s 10; return v.toInt)) lim u base

/-- The leaf `int(s)` used by `_pylong`, one level of recursion down from `fuel`. -/
def pylongLeaf (fuel lim : Nat) (s : List Nat) : Py Int := do
  let v ← intOfStrF fuel lim s 10
  return v.toInt

/-- `PyLong_FromUnicodeObject(u, base)`. -/
def intOfStr (lim : Nat) (u : List Nat) (base : Int) : Py Long := intOfStrF 3 lim u base

/-- `_PyLong_FromBytes(s, len, base)`. -/
def intOfBytes (lim : Nat) (s : List Nat) (base : Int) : Py Long :=
  pyLongFromBytes (pylongHook (pylongLeaf 2 lim)) lim s base

/-- `PyLong_FromString(str, pend, base)`. -/
def intOfCStr (lim : Nat) (s : List Nat) (base : Int) : Py Long × Option (List Nat) :=
  pyLongFromString (pylongHook (pylongLeaf 2 lim)) lim s base

end PyLean.LongObj
