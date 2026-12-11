import PyLean.Ipaddress.FactoryTop

/-!
Packing and integer arithmetic of addresses, CPython 3.15.2 `Lib/ipaddress.py`:
`v4_int_to_packed` (:117-134), `v6_int_to_packed` (:137-150), `IPv4Address.packed`
(:1304-1307), `IPv6Address.packed` (:2032-2035), `_BaseAddress.__add__` (:588-591) and
`_BaseAddress.__sub__` (:593-596).
-/

namespace PyLean.Ipaddress

open PyLean

/-- The argument of `v4_int_to_packed` / `v6_int_to_packed`, which only call `address.to_bytes(k)`
(duck typing): an int (a `bool` is one), or any other object, given by what its `to_bytes(k)` call
returns or raises (`AttributeError` when it has no such method). -/
inductive PackArg where
  | int (v : Int)
  | obj (r : Py (List Nat))

/-- `v4_int_to_packed(address)` (`k = 4`, `ver = 4`, :131-134) and `v6_int_to_packed(address)`
(`k = 16`, `ver = 6`, :147-150): `address.to_bytes(k)` (byte order `'big'` by default, unsigned;
`intToBytesPy`), and an `OverflowError` from it becomes `ValueError("Address negative or too large
for IPvN")`; any other exception propagates. -/
def intToPacked (k ver : Nat) (a : PackArg) : Py (List Nat) :=
  let r := match a with
    | .int v => intToBytesPy k v
    | .obj r => r
  match r with
  | .error (.overflowError _) => .error (.valueError s!"Address negative or too large for IPv{ver}")
  | r => r

/-- `IPv4Address.packed` (:1304-1307, `v4_int_to_packed(self._ip)`) and `IPv6Address.packed`
(:2032-2035, `v6_int_to_packed(self._ip)`), for the class with `max_prefixlen` `bits`. -/
def addrPacked (bits ip : Nat) : Py (List Nat) :=
  if bits = 32 then intToPacked 4 4 (.int ip) else intToPacked 16 6 (.int ip)

/-- The right operand of `address + other` / `address - other`: `isinstance(other, int)` (an int
or a `bool`) or not. -/
inductive IntArg where
  | int (v : Int)
  | other

/-- `_BaseAddress.__add__` (`sub = false`, :588-591) and `__sub__` (`sub = true`, :593-596) of an
address with `max_prefixlen` `bits` and `_ip` `ip`: `NotImplemented` (`none`) for a non-int,
otherwise `self.__class__(int(self) ± other)` (`__int__` is `self._ip`, :566-567), the int path of
the class's `__init__` (`addrInit`): its `_ip` and scope id. -/
def addrArith (sub : Bool) (bits ip : Nat) : IntArg → Py (Option (Nat × Option (List Char)))
  | .other => .ok none
  | .int v => (addrInit bits (.int (if sub then (ip : Int) - v else (ip : Int) + v))).map some

/-! ## Properties -/

/-- `v4_int_to_packed` and `v6_int_to_packed`, :117-150 ("Represent an address as 4 [16] packed
bytes in network (big-endian) order ... Raises: ValueError: If the integer is negative or too large
to be an IPv4 IP address"), for every int (bool included) and every other object: an int in
`[0, 256**k)` gives `k` bytes, each below 256, that read back big-endian as the int; every other
int (negative, too large, of any size) raises `ValueError('Address negative or too large for
IPvN')`; for another object, an `OverflowError` from its `to_bytes` becomes the same `ValueError`,
any other exception or result passes through. -/
def IntToPackedSpec : Prop :=
  ∀ k ver : Nat, (k, ver) = (4, 4) ∨ (k, ver) = (16, 6) →
    (∀ v : Int, intToPacked k ver (.int v) =
      if 0 ≤ v ∧ v < 256 ^ k then .ok (toBytesBE k v.toNat)
      else .error (.valueError s!"Address negative or too large for IPv{ver}")) ∧
    (∀ (v : Int) bs, intToPacked k ver (.int v) = .ok bs →
      bs.length = k ∧ (∀ x ∈ bs, x < 256) ∧ (fromBytesBig bs : Int) = v) ∧
    (∀ m, intToPacked k ver (.obj (.error (.overflowError m))) =
      .error (.valueError s!"Address negative or too large for IPv{ver}")) ∧
    (∀ e, (∀ m, e ≠ .overflowError m) → intToPacked k ver (.obj (.error e)) = .error e) ∧
    (∀ bs, intToPacked k ver (.obj (.ok bs)) = .ok bs)

theorem toBytesBE_lt (k n : Nat) : ∀ x ∈ toBytesBE k n, x < 256 := by
  intro x hx
  simp only [toBytesBE, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact Nat.mod_lt _ (by decide)

theorem intToPacked_int (k ver : Nat) (v : Int) : intToPacked k ver (.int v) =
    if 0 ≤ v ∧ v < 256 ^ k then .ok (toBytesBE k v.toNat)
    else .error (.valueError s!"Address negative or too large for IPv{ver}") := by
  have hc : ((256 : Int) ^ k) = ((256 ^ k : Nat) : Int) := (Int.natCast_pow 256 k).symm
  unfold intToPacked intToBytesPy toBytesPy
  by_cases h0 : v < 0
  · have : ¬ (0 ≤ v ∧ v < 256 ^ k) := by omega
    simp [h0, this]
  · by_cases h1 : 256 ^ k ≤ v.toNat
    · have : ¬ (0 ≤ v ∧ v < 256 ^ k) := by rw [hc]; omega
      simp [h0, h1, this]
    · have : 0 ≤ v ∧ v < 256 ^ k := by rw [hc]; omega
      simp [h0, h1, this]

theorem intToPackedSpec_proven : IntToPackedSpec := by
  intro k ver _
  refine ⟨intToPacked_int k ver, fun v bs h => ?_, fun m => rfl, fun e he => ?_, fun bs => rfl⟩
  · rw [intToPacked_int] at h
    split at h
    · rename_i hv
      cases h
      refine ⟨by simp [toBytesBE], toBytesBE_lt k _, ?_⟩
      have hc : ((256 : Int) ^ k) = ((256 ^ k : Nat) : Int) := (Int.natCast_pow 256 k).symm
      rw [hc] at hv
      rw [fromBytes_toBytesBE, Nat.mod_eq_of_lt (by omega)]
      omega
    · cases h
  · simp only [intToPacked]
    cases e with
    | overflowError m => exact absurd rfl (he m)
    | _ => rfl

/-- `IPv4Address.packed` and `IPv6Address.packed` (:1304-1307, :2032-2035, "The binary
representation of this address"): for every address of either version the packed form is the
`max_prefixlen / 8` big-endian bytes of `_ip`, never an error, and the bytes constructor reads it
back as the same `_ip` with no scope id (`IPv4Address(a.packed) == a`; an IPv6 scope id is not part
of the packed form). -/
def AddrPackedSpec : Prop :=
  ∀ bits ip : Nat, IsVersion bits → ip < 2 ^ bits →
    addrPacked bits ip = .ok (toBytesBE (bits / 8) ip) ∧
    addrInit bits (.bytes (toBytesBE (bits / 8) ip)) = .ok (ip, none)

theorem addrPackedSpec_proven : AddrPackedSpec := by
  intro bits ip hb hip
  rcases hb with rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [addrPacked, ↓reduceIte]
      rw [intToPacked_int, if_pos (by constructor <;> omega)]
      rfl
    · show (ipv4Init (.bytes (toBytesBE 4 ip))).map (·, none) = _
      rw [toBytesBE_four, v4InitIntBytes_proven.2.1 ip hip]; rfl
  · refine ⟨?_, ?_⟩
    · simp only [addrPacked, show ¬ (128 = 32) by decide, ↓reduceIte]
      rw [intToPacked_int, if_pos (by constructor <;> omega)]
      rfl
    · exact v6InitIntBytes_proven.2.2.1 ip hip

/-- `address + n` and `address - n` (`_BaseAddress.__add__` :588-591, `__sub__` :593-596, "Shorthand
for Integer addition and subtraction"), for every address of either version (scope id included,
which the result never keeps), and every right operand: a non-int gives `NotImplemented`; for an int
(or bool) `n` with `r = int(address) ± n`, an `r` in `[0, 2**max_prefixlen)` gives the address `r`
of the same class without a scope id; a negative `r` raises `AddressValueError('<r> (< 0) is not
permitted as an IPvN address')`, a too large one `AddressValueError('<r> (>= 2**B) is not permitted
as an IPvN address')`, and an `r` of more than 4300 digits the plain digit-limit `ValueError`. -/
def AddrArithSpec : Prop :=
  ∀ (sub : Bool) (bits ip : Nat), IsVersion bits → ip < 2 ^ bits →
    addrArith sub bits ip .other = .ok none ∧
    ∀ v : Int, let r : Int := if sub then (ip : Int) - v else (ip : Int) + v
      addrArith sub bits ip (.int v) =
        if 0 ≤ r ∧ r < 2 ^ bits then .ok (some (r.toNat, none))
        else if 10 ^ 4300 ≤ r.natAbs then .error (.valueError intStrLimitMsg)
        else if r < 0 then
          .error (.named "AddressValueError" s!"{r} (< 0) is not permitted as an IPv{versionOf bits} address")
        else .error (.named "AddressValueError"
          s!"{r} (>= 2**{bits}) is not permitted as an IPv{versionOf bits} address")

theorem addrArithSpec_proven : AddrArithSpec := by
  intro sub bits ip hb _
  refine ⟨rfl, fun v => ?_⟩
  simp only [addrArith]
  generalize (if sub then (ip : Int) - v else (ip : Int) + v) = r
  rcases hb with rfl | rfl
  · show ((ipv4Init (.int r)).map (fun x => (x, none))).map some = _
    rw [v4InitIntBytes_proven.1 r]
    by_cases h : 0 ≤ r ∧ r < 2 ^ 32
    · rw [if_neg (by omega), if_pos h]; rfl
    · rw [if_pos (by omega), if_neg h]
      split <;> (try split) <;> rfl
  · show (ipv6Init (.int r)).map some = _
    rw [v6InitIntBytes_proven.1 r]
    by_cases h : 0 ≤ r ∧ r < 2 ^ 128
    · rw [if_neg (by omega), if_pos h]; rfl
    · rw [if_pos (by omega), if_neg h]
      split <;> (try split) <;> rfl

end PyLean.Ipaddress
