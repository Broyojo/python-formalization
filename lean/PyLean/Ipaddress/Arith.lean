import PyLean.Ipaddress.FactoryTop

/-!
Packing and integer arithmetic of addresses, CPython 3.15.2 `Lib/ipaddress.py`:
`v4_int_to_packed` (:117-134), `v6_int_to_packed` (:137-150), `IPv4Address.packed`
(:1304-1307), `IPv6Address.packed` (:2032-2035), `_BaseAddress.__add__` (:588-591) and
`_BaseAddress.__sub__` (:593-596), for address and interface receivers.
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

/-- An object of an address class, the receiver of the methods `_BaseAddress` defines (:555-660).
`IPv4Interface` and `IPv6Interface` subclass the address classes (:1413, :2207) and inherit
`__int__`, `__add__` and `__sub__`. -/
inductive AddrObj where
  /-- An `IPv4Address` or `IPv6Address` with `max_prefixlen` `bits`, `_ip` `ip` and (IPv6)
  `_scope_id` `scope`. -/
  | addr (bits ip : Nat) (scope : Option String)
  /-- An `IPv4Interface` or `IPv6Interface` with `max_prefixlen` `bits`, `_ip` `ip`, (IPv6)
  `_scope_id` `scope` and `_prefixlen` `prefixlen`. -/
  | iface (bits ip : Nat) (scope : Option String) (prefixlen : Nat)
  deriving Repr, DecidableEq

@[simp] def AddrObj.bits : AddrObj → Nat
  | .addr b _ _ | .iface b _ _ _ => b

/-- `int(self)`, `_BaseAddress.__int__` (:566-567), which interfaces inherit: `self._ip`. -/
@[simp] def AddrObj.ip : AddrObj → Nat
  | .addr _ x _ | .iface _ x _ _ => x

/-- The object as an `Operand`. -/
@[simp] def AddrObj.toOperand : AddrObj → Operand
  | .addr b x s => .addr b x s
  | .iface b x s p => .iface b x s p

/-- `_BaseAddress.__add__` (`sub = false`, :588-591) and `__sub__` (`sub = true`, :593-596) for
every receiver, with the receiving class's netmask cache `c`: `NotImplemented` (`none`) unless
`isinstance(other, int)` (:589-590, :594-595); otherwise `self.__class__(int(self) ± other)`
(:591, :596), with `int(self)` the receiver's `_ip`. For an address `self.__class__` is
`IPv4Address`/`IPv6Address`, whose `__init__` takes the int path (`addrInit`, :1286-1288,
:1939-1941); for an interface it is `IPv4Interface`/`IPv6Interface`, whose `__init__` (`ifaceInit`,
:1415-1421, :2209-2215) splits the int with mask `max_prefixlen` (:536-537) and builds the address
and the network from it, so the receiver's prefix length and scope id are not passed on. -/
def addrArith (sub : Bool) (c : NetmaskCache) (self : AddrObj) : IntArg → Py (Option Operand)
  | .other => .ok none
  | .int v =>
    let r : Int := if sub then (self.ip : Int) - v else (self.ip : Int) + v
    match self with
    | .addr bits _ _ =>
      (addrInit bits (.int r)).map fun (ip, sc) => some (.addr bits ip (sc.map String.ofList))
    | .iface bits _ _ _ =>
      (ifaceInit bits c (.one (.int r))).map fun (ip, sc, p) =>
        some (.iface bits ip (sc.map String.ofList) p)

/-- The exception `IPv4Address(r)` / `IPv6Address(r)` raises for an int `r` outside
`[0, 2**bits)`, `_check_int_address` (:407-414): the digit-limit `ValueError` when `%d` cannot
format `r`, else the `AddressValueError` for a negative or a too large `r`. -/
def intAddrErr (bits : Nat) (r : Int) : PyExc :=
  if 10 ^ 4300 ≤ r.natAbs then .valueError intStrLimitMsg
  else if r < 0 then
    .named "AddressValueError" s!"{r} (< 0) is not permitted as an IPv{versionOf bits} address"
  else .named "AddressValueError"
    s!"{r} (>= 2**{bits}) is not permitted as an IPv{versionOf bits} address"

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

theorem addrInit_int (bits : Nat) (hb : IsVersion bits) (r : Int) :
    addrInit bits (.int r) =
      if 0 ≤ r ∧ r < 2 ^ bits then .ok (r.toNat, none) else .error (intAddrErr bits r) := by
  rcases hb with rfl | rfl
  · show (ipv4Init (.int r)).map (fun x => (x, none)) = _
    rw [v4InitIntBytes_proven.1 r]
    by_cases h : 0 ≤ r ∧ r < 2 ^ 32
    · rw [if_neg (by omega), if_pos h]; rfl
    · rw [if_pos (by omega), if_neg h]
      simp only [intAddrErr]
      by_cases h1 : 10 ^ 4300 ≤ r.natAbs <;> by_cases h2 : r < 0 <;> simp only [h1, h2, if_true, if_false] <;> rfl
  · show ipv6Init (.int r) = _
    rw [v6InitIntBytes_proven.1 r]
    by_cases h : 0 ≤ r ∧ r < 2 ^ 128
    · rw [if_neg (by omega), if_pos h]
    · rw [if_pos (by omega), if_neg h]
      simp only [intAddrErr]
      by_cases h1 : 10 ^ 4300 ≤ r.natAbs <;> by_cases h2 : r < 0 <;> simp only [h1, h2, if_true, if_false] <;> rfl

/-- `address + n` and `address - n` (`_BaseAddress.__add__` :588-591, `__sub__` :593-596, "Shorthand
for Integer addition and subtraction"), for every receiver of either version, an address or an
interface (scope id and prefix length included), with a netmask cache that holds only what
`_make_netmask` computed (`CacheOk`, the cache's invariant), and every right operand: a non-int gives
`NotImplemented`; for an int (or bool) `n` with `r = int(self) ± n`, an `r` in `[0, 2**max_prefixlen)`
gives an object of the receiver's class: the address `r` without a scope id, or the interface
`r/max_prefixlen` without a scope id (the receiver's prefix length is not kept,
`ip_interface('10.0.0.1/24') + 1 == IPv4Interface('10.0.0.2/32')`); any other `r` raises the
constructor's exception, `AddressValueError('<r> (< 0) is not permitted as an IPvN address')`,
`AddressValueError('<r> (>= 2**B) is not permitted as an IPvN address')`, or past 4300 digits the
plain digit-limit `ValueError`, for addresses and interfaces alike. -/
def AddrArithSpec : Prop :=
  ∀ (sub : Bool) (c : NetmaskCache) (self : AddrObj), IsVersion self.bits → CacheOk self.bits c →
    addrArith sub c self .other = .ok none ∧
    ∀ v : Int, let r : Int := if sub then (self.ip : Int) - v else (self.ip : Int) + v
      addrArith sub c self (.int v) =
        if 0 ≤ r ∧ r < 2 ^ self.bits then
          .ok (some (match self with
            | .addr b _ _ => .addr b r.toNat none
            | .iface b _ _ _ => .iface b r.toNat none b))
        else .error (intAddrErr self.bits r)

theorem addrArithSpec_proven : AddrArithSpec := by
  intro sub c self hb hc
  refine ⟨rfl, fun v => ?_⟩
  cases self with
  | addr b ip sc =>
    simp only [addrArith, AddrObj.ip, AddrObj.bits] at hb ⊢
    rw [addrInit_int b hb]
    split <;> split <;> rfl
  | iface b ip sc p =>
    simp only [addrArith, AddrObj.ip, AddrObj.bits] at hb hc ⊢
    rw [ifaceInit_int b hb c hc, except_map_map, addrInit_int b hb]
    split <;> split <;> rfl

end PyLean.Ipaddress
