import PyLean.Ipaddress.Exploded
import PyLean.Ipaddress.Parse4Props

/-!
Embedded IPv4 addresses and IPv4 reverse pointers, CPython 3.15.2 `Lib/ipaddress.py`:
`IPv6Address.teredo` (:2178-2191), `IPv6Address.sixtofour` (:2193-2204),
`_IPAddressBase.reverse_pointer` (:396-405) and `_BaseV4._reverse_pointer` (:1254-1261).
-/

namespace PyLean.Ipaddress

open PyLean

/-- `IPv6Address.sixtofour`, :2193-2204, of an address with `_ip` `ip`: `None` unless
`self._ip >> 112 == 0x2002` (:2202-2203), else `IPv4Address((self._ip >> 80) & 0xFFFFFFFF)` (:2204),
given by its `_ip` (always below `2**32`, so the constructor cannot fail). -/
def sixtofour (ip : Nat) : Option Nat :=
  if ip >>> 112 ≠ 0x2002 then none
  else some ((ip >>> 80) &&& 0xFFFFFFFF)

/-- `IPv6Address.teredo`, :2178-2191: `None` unless `self._ip >> 96 == 0x20010000` (:2187-2188),
else `(IPv4Address((self._ip >> 64) & 0xFFFFFFFF), IPv4Address(~self._ip & 0xFFFFFFFF))`
(:2189-2190), by their `_ip`s. For a Python int `~x & 0xFFFFFFFF` is `0xFFFFFFFF - x % 2**32`
(`~x = -x - 1` in two's complement; its low 32 bits are those of `x` inverted). -/
def teredo (ip : Nat) : Option (Nat × Nat) :=
  if ip >>> 96 ≠ 0x20010000 then none
  else some ((ip >>> 64) &&& 0xFFFFFFFF, 0xFFFFFFFF - ip % 2 ^ 32)

theorem and_ffffffff (x : Nat) : x &&& 0xFFFFFFFF = x % 2 ^ 32 := by
  have : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- `IPv6Address.sixtofour` ("Return the IPv4 6to4 embedded address ... or None if the address
doesn't appear to contain a 6to4 embedded address"), for every address: it is `None` exactly
outside `2002::/16`, and inside it is the 32 bits after the first 16 (RFC 3056 2); and every
IPv4 address `v`, placed after `2002` with any 80 low bits, is read back. -/
def SixtofourSpec : Prop :=
  (∀ ip, ip < 2 ^ 128 →
    sixtofour ip = if 0x2002 * 2 ^ 112 ≤ ip ∧ ip < 0x2003 * 2 ^ 112 then some (ip / 2 ^ 80 % 2 ^ 32) else none) ∧
  (∀ v low, v < 2 ^ 32 → low < 2 ^ 80 → sixtofour (0x2002 * 2 ^ 112 + v * 2 ^ 80 + low) = some v)

theorem e112 : (2 : Nat) ^ 112 = 5192296858534827628530496329220096 := rfl
theorem e96 : (2 : Nat) ^ 96 = 79228162514264337593543950336 := rfl
theorem e80 : (2 : Nat) ^ 80 = 1208925819614629174706176 := rfl
theorem e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
theorem e32 : (2 : Nat) ^ 32 = 4294967296 := rfl

theorem sixtofourSpec_proven : SixtofourSpec := by
  refine ⟨fun ip _ => ?_, fun v low hv hl => ?_⟩
  · simp only [sixtofour, Nat.shiftRight_eq_div_pow, and_ffffffff]
    rw [e112, e80, e32]
    by_cases h : 0x2002 * 5192296858534827628530496329220096 ≤ ip ∧ ip < 0x2003 * 5192296858534827628530496329220096
    · have : ip / 5192296858534827628530496329220096 = 0x2002 := by omega
      simp [h, this]
    · have : ip / 5192296858534827628530496329220096 ≠ 0x2002 := by omega
      simp [h, this]
  · simp only [sixtofour, Nat.shiftRight_eq_div_pow, and_ffffffff]
    rw [e112, e80, e32] at *
    have h1 : (0x2002 * 5192296858534827628530496329220096 + v * 1208925819614629174706176 + low) /
        5192296858534827628530496329220096 = 0x2002 := by omega
    have h2 : (0x2002 * 5192296858534827628530496329220096 + v * 1208925819614629174706176 + low) /
        1208925819614629174706176 % 4294967296 = v := by omega
    simp [h1, h2]

/-- `IPv6Address.teredo` ("Tuple of the (server, client) IPs or None if the address doesn't
appear to be a teredo address (doesn't start with 2001::/32)"), for every address: `None` exactly
outside `2001::/32`; inside it, the server is bits 64-95 and the client the low 32 bits inverted
(RFC 4380 4); and every server `s` and client `c`, encoded that way after `2001:0000` with any
32 middle bits (flags and port), are read back. -/
def TeredoSpec : Prop :=
  (∀ ip, ip < 2 ^ 128 →
    teredo ip = if 0x20010000 * 2 ^ 96 ≤ ip ∧ ip < 0x20010001 * 2 ^ 96
      then some (ip / 2 ^ 64 % 2 ^ 32, 2 ^ 32 - 1 - ip % 2 ^ 32) else none) ∧
  (∀ s c mid, s < 2 ^ 32 → c < 2 ^ 32 → mid < 2 ^ 32 →
    teredo (0x20010000 * 2 ^ 96 + s * 2 ^ 64 + mid * 2 ^ 32 + (2 ^ 32 - 1 - c)) = some (s, c))

theorem teredoSpec_proven : TeredoSpec := by
  refine ⟨fun ip _ => ?_, fun s c mid hs hc hm => ?_⟩
  · simp only [teredo, Nat.shiftRight_eq_div_pow, and_ffffffff]
    rw [e96, e64, e32]
    by_cases h : 0x20010000 * 79228162514264337593543950336 ≤ ip ∧ ip < 0x20010001 * 79228162514264337593543950336
    · have : ip / 79228162514264337593543950336 = 0x20010000 := by omega
      simp [h, this]
    · have : ip / 79228162514264337593543950336 ≠ 0x20010000 := by omega
      simp [h, this]
  · simp only [teredo, Nat.shiftRight_eq_div_pow, and_ffffffff]
    rw [e96, e64, e32] at *
    have h1 : (0x20010000 * 79228162514264337593543950336 + s * 18446744073709551616 + mid * 4294967296 +
        (4294967296 - 1 - c)) / 79228162514264337593543950336 = 0x20010000 := by omega
    have h2 : (0x20010000 * 79228162514264337593543950336 + s * 18446744073709551616 + mid * 4294967296 +
        (4294967296 - 1 - c)) / 18446744073709551616 % 4294967296 = s := by omega
    have h3 : 4294967295 - (0x20010000 * 79228162514264337593543950336 + s * 18446744073709551616 +
        mid * 4294967296 + (4294967296 - 1 - c)) % 4294967296 = c := by omega
    simp [h1, h2, h3]

/-! ## IPv4 reverse pointers -/

/-- `_BaseV4._reverse_pointer`, :1254-1261, given `str(self)`:
`'.'.join(str(self).split('.')[::-1]) + '.in-addr.arpa'`. -/
def revPtr4 (s : List Char) : List Char :=
  joinOn1 '.' (splitOn1 '.' s).reverse ++ ".in-addr.arpa".toList

/-- `self.reverse_pointer`, :396-405 (`return self._reverse_pointer()`), of an IPv4 object with
`_ip` `ip` (the network address for a network) and prefix length `p`: `str(self)` is
`_string_from_ip_int(ip)` for an address (:601-602) and that followed by `'/%d' % p` for an
interface (:1427-1429) or network (:674-675). -/
def reversePointer4 (kind : V6Kind) (ip p : Nat) : List Char :=
  revPtr4 (if kind = .address then stringFromIpInt4 ip else withPrefix (stringFromIpInt4 ip) p)

theorem nodot_toDigits : ∀ p, p < 33 → '.' ∉ Nat.toDigits 10 p := by decide

/-- `reverse_pointer` of IPv4 objects, :396-405 and :1254-1261 ("The name of the reverse DNS
pointer for the IP address, e.g. '1.0.0.127.in-addr.arpa'"), for every address and every
interface or network of prefix length at most 32: with `a.b.c.d` the decimal bytes of `_ip`, an
address gives `d.c.b.a.in-addr.arpa` (RFC 1035 3.5); an interface or network splits its text
`a.b.c.d/p` on the dots too, so it gives `d/p.c.b.a.in-addr.arpa` (python/cpython#74713,
#91601: no network form is implemented). -/
def ReversePointer4Spec : Prop :=
  ∀ (kind : V6Kind) (ip p : Nat), ip < 2 ^ 32 → p ≤ 32 →
    let o := (toBytes4 ip).map (fun b => (toString b).toList)
    reversePointer4 kind ip p =
      joinOn1 '.' [o[3]! ++ (if kind = .address then [] else '/' :: Nat.toDigits 10 p), o[2]!, o[1]!, o[0]!] ++
        ".in-addr.arpa".toList

theorem reversePointer4Spec_proven : ReversePointer4Spec := by
  intro kind ip p _ hp
  have d1 := (octet_repr (ip / 2 ^ 24 % 256) (Nat.mod_lt _ (by decide))).2.1
  have d2 := (octet_repr (ip / 2 ^ 16 % 256) (Nat.mod_lt _ (by decide))).2.1
  have d3 := (octet_repr (ip / 2 ^ 8 % 256) (Nat.mod_lt _ (by decide))).2.1
  have d4 := (octet_repr (ip % 256) (Nat.mod_lt _ (by decide))).2.1
  have hs : '.' ∉ (if kind = .address then [] else '/' :: Nat.toDigits 10 p) := by
    split
    · simp
    · simp only [List.mem_cons, not_or]
      exact ⟨by decide, nodot_toDigits p (by omega)⟩
  generalize hsfx : (if kind = .address then [] else '/' :: Nat.toDigits 10 p) = sfx at hs
  have htext : (if kind = .address then stringFromIpInt4 ip else withPrefix (stringFromIpInt4 ip) p) =
      joinOn1 '.' [(toString (ip / 2 ^ 24 % 256)).toList, (toString (ip / 2 ^ 16 % 256)).toList,
        (toString (ip / 2 ^ 8 % 256)).toList, (toString (ip % 256)).toList ++ sfx] := by
    rw [← hsfx]
    split <;> simp [stringFromIpInt4, toBytes4, joinOn1, withPrefix]
  simp only [reversePointer4, revPtr4, htext]
  rw [split_join '.' _ (by simp)]
  · simp [toBytes4, joinOn1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · exact nodot_of_digits _ d1
    · exact nodot_of_digits _ d2
    · exact nodot_of_digits _ d3
    · simp only [List.mem_append, not_or]
      exact ⟨nodot_of_digits _ d4, hs⟩

end PyLean.Ipaddress
