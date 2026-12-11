import PyLean.Ipaddress.AddrOps
import PyLean.Ipaddress.ParseChars

/-!
Text forms and masks of networks and interfaces, CPython 3.15.2 `Lib/ipaddress.py`:
`_BaseNetwork.__str__` (:674-675), `hostmask` (:755-757), `with_prefixlen`, `with_netmask`,
`with_hostmask` (:759-769); `IPv4Interface.hostmask`, `__str__`, `with_*` (:1423-1477) and
`IPv6Interface`'s (:2217-2271); `IPv4Address.ipv6_mapped` (:1402-1410), which interfaces inherit.
-/

namespace PyLean.Ipaddress

open PyLean

/-- `str(IPvXAddress)` with `max_prefixlen` `bits`, `_ip` `ip` and (IPv6) scope id `sc`:
`_BaseAddress.__str__` (:601-602) for IPv4, `IPv6Address.__str__` (:1998-2004) for IPv6. -/
def addrStrPy (bits ip : Nat) (sc : Option (List Char)) : Py (List Char) :=
  if bits = 32 then .ok (ipv4Str ip) else ipv6StrPy ip sc

/-- `cls._string_from_ip_int(ip)`: `_BaseV4._string_from_ip_int` (:1242-1252) or
`_BaseV6._string_from_ip_int` (:1836-1859), which print neither a scope id nor the IPv4-mapped
form. -/
def strFromIpInt (bits ip : Nat) : Py (List Char) :=
  if bits = 32 then stringFromIpInt4Py ip else stringFromIpInt6Py .interface (some ip)

/-- A scope id as characters. -/
def scopeChars (s : Option String) : Option (List Char) := s.map String.toList

/-- `'%s/%d' % (s, n)` (and `'%s/%s'` of an int). -/
def slashNum (s : List Char) (n : Nat) : List Char := s ++ '/' :: Nat.toDigits 10 n

/-! ## Networks -/

/-- `str(network)`, `_BaseNetwork.__str__`, :674-675: `'%s/%d' % (self.network_address,
self.prefixlen)`; the network address carries the network's scope id. -/
def netStrPy (n : Net) : Py (List Char) := do
  let a ← addrStrPy n.bits n.addr (scopeChars n.scope)
  return slashNum a n.prefixlen

/-- `with_prefixlen`, :759-761: `'%s/%d' % (self.network_address, self._prefixlen)`. -/
def netWithPrefixlen (n : Net) : Py (List Char) := do
  let a ← addrStrPy n.bits n.addr (scopeChars n.scope)
  return slashNum a n.prefixlen

/-- `with_netmask`, :763-765: `'%s/%s' % (self.network_address, self.netmask)`; the netmask is an
address built from an int, without a scope id. -/
def netWithNetmask (n : Net) : Py (List Char) := do
  let a ← addrStrPy n.bits n.addr (scopeChars n.scope)
  let m ← addrStrPy n.bits n.netmask none
  return a ++ '/' :: m

/-- `with_hostmask`, :767-769: `'%s/%s' % (self.network_address, self.hostmask)`, with
`hostmask` the address `int(self.netmask) ^ self._ALL_ONES` (:755-757, `Net.hostmask`). -/
def netWithHostmask (n : Net) : Py (List Char) := do
  let a ← addrStrPy n.bits n.addr (scopeChars n.scope)
  let h ← addrStrPy n.bits n.hostmask none
  return a ++ '/' :: h

/-! ## Interfaces -/

/-- `IPv4Interface.hostmask` (:1423-1425) and `IPv6Interface.hostmask` (:2217-2219):
`self.network.hostmask`, the network built in `__init__` (`ifaceNet`). -/
def ifaceHostmask (bits ip : Nat) (sc : Option String) (p : Nat) : Nat :=
  (ifaceNet bits ip sc p).hostmask

/-- `str(interface)`: `IPv4Interface.__str__` (:1427-1429), `'%s/%d' %
(self._string_from_ip_int(self._ip), self._prefixlen)`; `IPv6Interface.__str__` (:2221-2223),
`'%s/%d' % (super().__str__(), self._prefixlen)`, which is `IPv6Address.__str__`: the IPv4-mapped
form and the scope id. -/
def ifaceStrPy (bits ip : Nat) (sc : Option (List Char)) (p : Nat) : Py (List Char) :=
  if bits = 32 then do
    let s ← stringFromIpInt4Py ip
    return slashNum s p
  else do
    let s ← ipv6StrPy ip sc
    return slashNum s p

/-- `with_prefixlen` of an interface, :1464-1467 and :2258-2261:
`'%s/%s' % (self._string_from_ip_int(self._ip), self._prefixlen)`. -/
def ifaceWithPrefixlen (bits ip p : Nat) : Py (List Char) := do
  let s ← strFromIpInt bits ip
  return slashNum s p

/-- `with_netmask` of an interface, :1469-1472 and :2263-2266: `'%s/%s' %
(self._string_from_ip_int(self._ip), self.netmask)`, `self.netmask` being `self.network.netmask`
(:1419, :2213). -/
def ifaceWithNetmask (bits ip : Nat) (sc : Option String) (p : Nat) : Py (List Char) := do
  let s ← strFromIpInt bits ip
  let m ← addrStrPy bits (ifaceNet bits ip sc p).netmask none
  return s ++ '/' :: m

/-- `with_hostmask` of an interface, :1474-1477 and :2268-2271: `'%s/%s' %
(self._string_from_ip_int(self._ip), self.hostmask)`. -/
def ifaceWithHostmask (bits ip : Nat) (sc : Option String) (p : Nat) : Py (List Char) := do
  let s ← strFromIpInt bits ip
  let h ← addrStrPy bits (ifaceHostmask bits ip sc p) none
  return s ++ '/' :: h

/-! ## `ipv6_mapped` -/

/-- `self.ipv6_mapped`, `IPv4Address.ipv6_mapped` (:1402-1410), for an IPv4 address or an
`IPv4Interface`, which inherits it: `IPv6Address(f'::ffff:{self}')`, where `str(self)` of an
interface is `IPv4Interface.__str__` (`ifaceStrPy`), which ends in `/prefixlen`. -/
def ipv6MappedOf (self : AddrObj) : Py (Nat × Option (List Char)) := do
  let s ← match self with
    | .addr _ ip _ => .ok (ipv4Str ip)
    | .iface _ ip _ p => ifaceStrPy 32 ip none p
  ipv6Init (.str ("::ffff:".toList ++ s))

/-! ## Properties -/

theorem hostmask_eq (bits p : Nat) (hp : p ≤ bits) :
    ipIntFromPrefix bits p ^^^ allOnes bits = 2 ^ (bits - p) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_ipIntFromPrefix', allOnes, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < bits <;> by_cases h2 : bits ≤ p + i <;> by_cases h3 : i < bits - p <;>
    simp [h1, h2, h3] <;> omega

theorem hostmask_lt (bits p : Nat) : 2 ^ (bits - p) - 1 < 2 ^ bits := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le bits p)
  have := Nat.one_le_two_pow (n := bits - p)
  omega

/-- `hostmask` of networks (:755-757) and interfaces (:1423-1425, :2217-2219, `self.network.hostmask`),
"the host mask (the inverse of the netmask)", for every network and interface of every prefix
length up to `max_prefixlen`: `2**(max_prefixlen - prefixlen) - 1`, which with the netmask adds up
to all ones; an interface's is its prefix length's, whatever its address and scope id. -/
def HostmaskSpec : Prop :=
  (∀ n : Net, n.prefixlen ≤ n.bits →
    n.hostmask = 2 ^ (n.bits - n.prefixlen) - 1 ∧ n.netmask + n.hostmask = 2 ^ n.bits - 1) ∧
  (∀ bits ip sc p, p ≤ bits → ifaceHostmask bits ip sc p = 2 ^ (bits - p) - 1)

theorem hostmaskSpec_proven : HostmaskSpec := by
  refine ⟨fun n hp => ?_, fun bits ip sc p hp => hostmask_eq bits p hp⟩
  have h := hostmask_eq n.bits n.prefixlen hp
  refine ⟨h, ?_⟩
  have h' : n.hostmask = 2 ^ (n.bits - n.prefixlen) - 1 := h
  have e1 : n.netmask = 2 ^ n.bits - 2 ^ (n.bits - n.prefixlen) := mask_eq_sub _ _ hp
  rw [h', e1]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n.bits n.prefixlen)
  have := Nat.one_le_two_pow (n := n.bits - n.prefixlen)
  omega

/-- The scope ids an address can carry: none for IPv4; for IPv6 none or a non-empty text without
`%` or `/` (`IPv6Address.__init__` refuses the rest, `V6InitStr`). -/
def ScopeOk (bits : Nat) (sc : Option (List Char)) : Prop :=
  (bits = 32 → sc = none) ∧ ∀ x, sc = some x → x ≠ [] ∧ '%' ∉ x ∧ '/' ∉ x

theorem addrStr_readback (bits ip : Nat) (sc : Option (List Char)) (hb : IsVersion bits)
    (hip : ip < 2 ^ bits) (hsc : ScopeOk bits sc) :
    ∃ t, addrStrPy bits ip sc = .ok t ∧ addrInit bits (.str t) = .ok (ip, sc) := by
  rcases hb with rfl | rfl
  · refine ⟨ipv4Str ip, rfl, ?_⟩
    rw [hsc.1 rfl]
    show (ipv4Init (.str (ipv4Str ip))).map (·, none) = _
    rw [v4RoundTrip_proven ip hip]; rfl
  · obtain ⟨t, h1, h2⟩ := v6RoundTrip_proven ip sc hip hsc.2
    exact ⟨t, h1, h2⟩

theorem strFromIpInt_readback (bits ip : Nat) (hb : IsVersion bits) (hip : ip < 2 ^ bits) :
    ∃ t, strFromIpInt bits ip = .ok t ∧ addrInit bits (.str t) = .ok (ip, none) := by
  rcases hb with rfl | rfl
  · refine ⟨stringFromIpInt4 ip, stringFromIpInt4Py_ok ip hip, ?_⟩
    show (ipv4Init (.str (ipv4Str ip))).map (·, none) = _
    rw [v4RoundTrip_proven ip hip]; rfl
  · refine ⟨stringFromIpInt6 ip, stringFromIpInt6Py_nat .interface ip hip, ?_⟩
    show ipv6InitStr (stringFromIpInt6 ip) = _
    have hslash : '/' ∉ stringFromIpInt6 ip := v6C_not _ (plain_chars ip) '/' (by decide)
    have hpct : '%' ∉ stringFromIpInt6 ip := v6C_not _ (plain_chars ip) '%' (by decide)
    simp [ipv6InitStr, splitScopeId, hslash, partition_none _ hpct, plain_roundtrip ip hip, bind,
      Except.bind, pure, Except.pure]

/-! ## The exact texts

`str()` of an address is the dotted quad for IPv4 (`ipv4Str`, the four bytes in decimal joined by
`.`); for IPv6 it is `V6StrForm`'s text: `::ffff:` and the dotted quad for `::ffff:0:0/96`, else
`_string_from_ip_int`'s RFC 5952 text `stringFromIpInt6` (lower-case `'%x'` hextets, the first
longest run of two or more zero hextets as `::`, a single zero hextet kept, which `CompressRFC5952`
pins), then `%` and a non-empty scope id. `_string_from_ip_int` itself (`plainText`) prints neither
the IPv4-mapped form nor a scope id. -/

/-- The text `str(IPv6Address)` gives for `_ip` `ip` and scope id `sc` (`V6StrForm`). -/
def v6Text (ip : Nat) (sc : Option (List Char)) : List Char :=
  addScope (if ip / 2 ^ 32 = 0xFFFF then "::ffff:".toList ++ ipv4Str (ip % 2 ^ 32) else stringFromIpInt6 ip) sc

/-- The text `str()` gives for an address of `max_prefixlen` `bits`. -/
def addrText (bits ip : Nat) (sc : Option (List Char)) : List Char :=
  if bits = 32 then ipv4Str ip else v6Text ip sc

/-- The text `cls._string_from_ip_int(ip)` gives for `0 <= ip < 2**bits`. -/
def plainText (bits ip : Nat) : List Char :=
  if bits = 32 then ipv4Str ip else stringFromIpInt6 ip

theorem addrStrPy_text (bits ip : Nat) (sc : Option (List Char)) (hb : IsVersion bits)
    (hip : ip < 2 ^ bits) : addrStrPy bits ip sc = .ok (addrText bits ip sc) := by
  rcases hb with rfl | rfl
  · simp [addrStrPy, addrText]
  · have h := v6StrForm_proven ip hip
    have e : addrStrPy 128 ip sc = ipv6StrPy ip sc := by simp [addrStrPy]
    rw [e]
    by_cases hq : ip / 2 ^ 32 = 0xFFFF
    · rw [(h.2.1 hq).2 sc]; simp [addrText, v6Text, hq]
    · rw [(h.2.2 hq).2 sc]; simp [addrText, v6Text, hq]

theorem strFromIpInt_text (bits ip : Nat) (hb : IsVersion bits) (hip : ip < 2 ^ bits) :
    strFromIpInt bits ip = .ok (plainText bits ip) := by
  rcases hb with rfl | rfl
  · simp [strFromIpInt, plainText, stringFromIpInt4Py_ok ip hip, ipv4Str]
  · simp [strFromIpInt, plainText, stringFromIpInt6Py_nat .interface ip hip]

theorem addrText_readback (bits ip : Nat) (sc : Option (List Char)) (hb : IsVersion bits)
    (hip : ip < 2 ^ bits) (hsc : ScopeOk bits sc) :
    addrInit bits (.str (addrText bits ip sc)) = .ok (ip, sc) := by
  obtain ⟨t, h1, h2⟩ := addrStr_readback bits ip sc hb hip hsc
  rw [addrStrPy_text bits ip sc hb hip] at h1
  cases h1; exact h2

theorem plainText_readback (bits ip : Nat) (hb : IsVersion bits) (hip : ip < 2 ^ bits) :
    addrInit bits (.str (plainText bits ip)) = .ok (ip, none) := by
  obtain ⟨t, h1, h2⟩ := strFromIpInt_readback bits ip hb hip
  rw [strFromIpInt_text bits ip hb hip] at h1
  cases h1; exact h2

theorem netmask_lt (bits p : Nat) : 2 ^ bits - 2 ^ (bits - p) < 2 ^ bits := by
  have := Nat.one_le_two_pow (n := bits - p)
  have := Nat.one_le_two_pow (n := bits); omega

/-- `str()`, `with_prefixlen`, `with_netmask` and `with_hostmask` of networks (:674-675, :759-769;
docs: "a string representation of the network, with the mask in prefix notation / net mask / host
mask notation"), for every valid IPv4 or IPv6 network with any scope id, as exact text: all four
start with `A = str(self.network_address)` (`addrText`: the dotted quad; for IPv6 `V6StrForm`'s
text, i.e. `::ffff:a.b.c.d` for an address in `::ffff:0:0/96` and `_string_from_ip_int`'s RFC 5952
text otherwise, then `%scope`), then `/`; `str()` and `with_prefixlen` end in the decimal prefix
length, `with_netmask` in `str()` of the netmask `2**B - 2**(B - prefixlen)` and `with_hostmask` in
`str()` of the host mask `2**(B - prefixlen) - 1`, both without scope id (the host mask of an IPv6
`/80` is `::ffff:255.255.255.255`, an IPv4-mapped value). With a scope id the constructors allow,
the three texts read back through the address class as the network address with its scope id, the
netmask and the host mask. -/
def NetTextSpec : Prop :=
  ∀ n : Net, IsVersion n.bits → n.Valid →
    netStrPy n = .ok (slashNum (addrText n.bits n.addr (scopeChars n.scope)) n.prefixlen) ∧
    netWithPrefixlen n = .ok (slashNum (addrText n.bits n.addr (scopeChars n.scope)) n.prefixlen) ∧
    netWithNetmask n = .ok (addrText n.bits n.addr (scopeChars n.scope) ++
      '/' :: addrText n.bits (2 ^ n.bits - 2 ^ (n.bits - n.prefixlen)) none) ∧
    netWithHostmask n = .ok (addrText n.bits n.addr (scopeChars n.scope) ++
      '/' :: addrText n.bits (2 ^ (n.bits - n.prefixlen) - 1) none) ∧
    (ScopeOk n.bits (scopeChars n.scope) →
      addrInit n.bits (.str (addrText n.bits n.addr (scopeChars n.scope))) =
        .ok (n.addr, scopeChars n.scope) ∧
      addrInit n.bits (.str (addrText n.bits (2 ^ n.bits - 2 ^ (n.bits - n.prefixlen)) none)) =
        .ok (2 ^ n.bits - 2 ^ (n.bits - n.prefixlen), none) ∧
      addrInit n.bits (.str (addrText n.bits (2 ^ (n.bits - n.prefixlen) - 1) none)) =
        .ok (2 ^ (n.bits - n.prefixlen) - 1, none))

theorem netTextSpec_proven : NetTextSpec := by
  intro n hb hv
  have hp := hv.1
  have hm : n.netmask = 2 ^ n.bits - 2 ^ (n.bits - n.prefixlen) := mask_eq_sub _ _ hp
  have hh : n.hostmask = 2 ^ (n.bits - n.prefixlen) - 1 := (hostmaskSpec_proven.1 n hp).1
  have h0 : ScopeOk n.bits none := ⟨fun _ => rfl, fun x hx => by cases hx⟩
  have ha := addrStrPy_text n.bits n.addr (scopeChars n.scope) hb hv.2.1
  have hmT : addrStrPy n.bits n.netmask none =
      .ok (addrText n.bits (2 ^ n.bits - 2 ^ (n.bits - n.prefixlen)) none) := by
    rw [hm]; exact addrStrPy_text _ _ _ hb (netmask_lt _ _)
  have hhT : addrStrPy n.bits n.hostmask none =
      .ok (addrText n.bits (2 ^ (n.bits - n.prefixlen) - 1) none) := by
    rw [hh]; exact addrStrPy_text _ _ _ hb (hostmask_lt _ _)
  refine ⟨?_, ?_, ?_, ?_, fun hsc => ⟨addrText_readback _ _ _ hb hv.2.1 hsc,
    addrText_readback _ _ _ hb (netmask_lt _ _) h0, addrText_readback _ _ _ hb (hostmask_lt _ _) h0⟩⟩ <;>
    simp [netStrPy, netWithPrefixlen, netWithNetmask, netWithHostmask, ha, hmT, hhT, bind,
      Except.bind, pure, Except.pure]

/-- `str()`, `with_prefixlen`, `with_netmask` and `with_hostmask` of interfaces (:1427-1477,
:2221-2271; docs: "a string representation of the interface with the mask in prefix notation / net
mask / host mask notation"), for every IPv4 or IPv6 interface (any `_ip`, any prefix length up to
`max_prefixlen`, any scope id), as exact text: `str()` is `str()` of the address (`addrText`, with
the IPv4-mapped spelling and the scope id for IPv6) then `/prefixlen`; the three `with_*` start
with `_string_from_ip_int(self._ip)` (`plainText`: for IPv6 the RFC 5952 text, never the
`::ffff:a.b.c.d` spelling and never a scope id), then `/` and the decimal prefix length, `str()` of
the netmask `2**B - 2**(B - prefixlen)`, or `str()` of the host mask `2**(B - prefixlen) - 1`. For
IPv4 the two address texts agree, so `with_prefixlen == str(self)`; for IPv6 they differ in the
scope id (python/cpython#158725, closed) and in the IPv4-mapped spelling. With a scope id the
constructor allows, the texts read back as the address with and without its scope id and as the
two masks. -/
def IfaceTextSpec : Prop :=
  ∀ bits ip (sc : Option String) p, IsVersion bits → ip < 2 ^ bits → p ≤ bits →
    ifaceStrPy bits ip (scopeChars sc) p = .ok (slashNum (addrText bits ip (scopeChars sc)) p) ∧
    ifaceWithPrefixlen bits ip p = .ok (slashNum (plainText bits ip) p) ∧
    ifaceWithNetmask bits ip sc p =
      .ok (plainText bits ip ++ '/' :: addrText bits (2 ^ bits - 2 ^ (bits - p)) none) ∧
    ifaceWithHostmask bits ip sc p =
      .ok (plainText bits ip ++ '/' :: addrText bits (2 ^ (bits - p) - 1) none) ∧
    (bits = 32 → addrText bits ip (scopeChars sc) = plainText bits ip) ∧
    (ScopeOk bits (scopeChars sc) →
      addrInit bits (.str (addrText bits ip (scopeChars sc))) = .ok (ip, scopeChars sc) ∧
      addrInit bits (.str (plainText bits ip)) = .ok (ip, none) ∧
      addrInit bits (.str (addrText bits (2 ^ bits - 2 ^ (bits - p)) none)) =
        .ok (2 ^ bits - 2 ^ (bits - p), none) ∧
      addrInit bits (.str (addrText bits (2 ^ (bits - p) - 1) none)) = .ok (2 ^ (bits - p) - 1, none))

theorem ifaceTextSpec_proven : IfaceTextSpec := by
  intro bits ip sc p hb hip hp
  have h0 : ScopeOk bits none := ⟨fun _ => rfl, fun x hx => by cases hx⟩
  have hm : (ifaceNet bits ip sc p).netmask = 2 ^ bits - 2 ^ (bits - p) := mask_eq_sub _ _ hp
  have hh : ifaceHostmask bits ip sc p = 2 ^ (bits - p) - 1 := hostmaskSpec_proven.2 bits ip sc p hp
  have hmT : addrStrPy bits (ifaceNet bits ip sc p).netmask none =
      .ok (addrText bits (2 ^ bits - 2 ^ (bits - p)) none) := by
    rw [hm]; exact addrStrPy_text _ _ _ hb (netmask_lt _ _)
  have hhT : addrStrPy bits (ifaceHostmask bits ip sc p) none =
      .ok (addrText bits (2 ^ (bits - p) - 1) none) := by
    rw [hh]; exact addrStrPy_text _ _ _ hb (hostmask_lt _ _)
  have ha := strFromIpInt_text bits ip hb hip
  have hstr : ifaceStrPy bits ip (scopeChars sc) p = .ok (slashNum (addrText bits ip (scopeChars sc)) p) := by
    rcases hb with rfl | rfl
    · simp [ifaceStrPy, addrText, stringFromIpInt4Py_ok ip hip, ipv4Str, bind, Except.bind, pure,
        Except.pure]
    · have hs := addrStrPy_text 128 ip (scopeChars sc) (Or.inr rfl) hip
      simp only [addrStrPy, show ¬ (128 = 32) by decide, ↓reduceIte] at hs
      simp [ifaceStrPy, hs, bind, Except.bind, pure, Except.pure]
  refine ⟨hstr, ?_, ?_, ?_, fun h32 => by subst h32; rfl, fun hsc => ⟨addrText_readback _ _ _ hb hip hsc,
    plainText_readback _ _ hb hip, addrText_readback _ _ _ hb (netmask_lt _ _) h0,
    addrText_readback _ _ _ hb (hostmask_lt _ _) h0⟩⟩
  · simp [ifaceWithPrefixlen, ha, bind, Except.bind, pure, Except.pure]
  · simp [ifaceWithNetmask, ha, hmT, bind, Except.bind, pure, Except.pure]
  · simp [ifaceWithHostmask, ha, hhT, bind, Except.bind, pure, Except.pure]

set_option maxRecDepth 20000 in
/-- The host mask of an IPv6 `/80` prints in the IPv4-mapped spelling. -/
theorem hostmask80_text : addrText 128 (2 ^ 48 - 1) none = "::ffff:255.255.255.255".toList := by decide

set_option maxRecDepth 20000 in
theorem ffff_text : stringFromIpInt6 0xFFFF = "::ffff".toList := by decide

/-- `ipv6_mapped` (:1402-1410, "Return the IPv4-mapped IPv6 address ... per RFC 4291"), for every
IPv4 address `a`: `::ffff:a` (`_ip = 0xffff * 2**32 + a._ip`, no scope id), whose `ipv4_mapped` is
`a` again; for every `IPv4Interface`, which inherits the property, `f'::ffff:{self}'` holds
`/prefixlen` and `IPv6Address` refuses it with `AddressValueError("Unexpected '/' in ...")`. -/
def Ipv6MappedSpec : Prop :=
  ∀ ip, ip < 2 ^ 32 →
    ipv6MappedOf (.addr 32 ip none) = .ok (0xFFFF * 2 ^ 32 + ip, none) ∧
    ipv4Mapped (0xFFFF * 2 ^ 32 + ip) = some ip ∧
    ∀ sc p, ipv6MappedOf (.iface 32 ip sc p) =
      .error (avMsg "Unexpected '/' in " ("::ffff:".toList ++ slashNum (ipv4Str ip) p))

theorem ipv6MappedSpec_proven : Ipv6MappedSpec := by
  intro ip hip
  have hn : 0xFFFF * 2 ^ 32 + ip < 2 ^ 128 := by omega
  refine ⟨?_, ?_, fun sc p => ?_⟩
  · obtain ⟨t, h1, h2⟩ := v6RoundTrip_proven _ none hn (fun x hx => by cases hx)
    rw [ipv6StrPy_eq _ hn] at h1
    cases h1
    have hq : (0xFFFF * 2 ^ 32 + ip) / 2 ^ 32 = 0xFFFF := by omega
    have hr : (0xFFFF * 2 ^ 32 + ip) % 2 ^ 32 = ip := by omega
    have ht : ipv6Str (0xFFFF * 2 ^ 32 + ip) none = "::ffff:".toList ++ ipv4Str ip := by
      simp only [ipv6Str, hq, hr, ↓reduceIte, ffff_text]; rfl
    rw [ht] at h2
    simpa [ipv6MappedOf, bind, Except.bind] using h2
  · simp only [ipv4Mapped, Nat.shiftRight_eq_div_pow]
    have hq : (0xFFFF * 2 ^ 32 + ip) / 2 ^ 32 = 0xFFFF := by omega
    have hr : (0xFFFF * 2 ^ 32 + ip) &&& 0xFFFFFFFF = ip := by
      rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
    simp [hq, hr]
  · have hs : '/' ∈ "::ffff:".toList ++ slashNum (ipv4Str ip) p := by simp [slashNum]
    simp only [ipv6MappedOf, ifaceStrPy, ↓reduceIte, stringFromIpInt4Py_ok ip hip, bind, Except.bind,
      pure, Except.pure]
    exact v6InitStr_proven.1 _ hs

/-- `ipv6_mapped` gives an `IPv6Address` for every object that has it: `IPv4Address` and, as the
docs say interfaces inherit all of its attributes ("IPv4Interface is a subclass of IPv4Address"),
every `IPv4Interface`. -/
def Ipv6MappedTotal : Prop :=
  ∀ self : AddrObj, self.bits = 32 → self.ip < 2 ^ 32 → ∃ v, ipv6MappedOf self = .ok v

/-- `IPv4Interface('1.2.3.4/24').ipv6_mapped` raises `AddressValueError`. -/
theorem ipv6MappedTotal_refuted : ¬Ipv6MappedTotal := by
  intro h
  obtain ⟨v, hv⟩ := h (.iface 32 0x01020304 none 24) rfl (by decide)
  rw [(ipv6MappedSpec_proven 0x01020304 (by decide)).2.2 none 24] at hv
  cases hv

/-! ## `exploded` and `compressed` -/

/-- `str(self)` of an address, interface or network of either version (`addrStrPy`, `ifaceStrPy`,
`netStrPy`). -/
def strOf (bits : Nat) (kind : V6Kind) (ip p : Nat) (sc : Option (List Char)) : Py (List Char) :=
  match kind with
  | .address => addrStrPy bits ip sc
  | .interface => ifaceStrPy bits ip sc p
  | .network => netStrPy ⟨bits, ip, p, sc.map String.ofList⟩

/-- `self.exploded`, `_IPAddressBase.exploded` (:386-389): `self._explode_shorthand_ip_string()`,
which for IPv4 objects is `_BaseV4._explode_shorthand_ip_string` (:1150-1151, `str(self)`) and for
IPv6 ones the `_BaseV6`/`IPv6Address` methods (`explode`, `Exploded`). -/
def explodedOf (bits : Nat) (kind : V6Kind) (ip p : Nat) (sc : Option (List Char)) : Py (List Char) :=
  if bits = 32 then strOf 32 kind ip p sc else explode kind ip p sc

/-- `self.compressed`, `_IPAddressBase.compressed` (:391-394): `str(self)`. -/
def compressedOf (bits : Nat) (kind : V6Kind) (ip p : Nat) (sc : Option (List Char)) : Py (List Char) :=
  strOf bits kind ip p sc

/-- `exploded` and `compressed` (:386-394, "the longhand / shorthand version of the IP address as a
string"), for every IPv4 and IPv6 address, interface and network: an IPv4 object has one spelling,
so `exploded == compressed == str(self)`, the dotted quad followed for an interface or network by
`/prefixlen`; for an IPv6 object `compressed` is `str(self)`, which reads back through
`IPv6Address` as the address and its scope id (followed by `/prefixlen` for an interface or a
network) and is the RFC 5952 text `ipv6Str` (`ipaddress-v6-str-form`), and `exploded` is the 32 hex digits in groups of four by `ExplodedByCase`'s cases: with
the scope id and prefix outside `::ffff:0:0/96` and for an unscoped network, and as the first six
groups and the dotted quad for an IPv4-mapped address or interface. For a network with a scope id
`exploded` raises: `str(self.network_address)` (:1869) keeps `%scope`, and `_ip_int_from_string`
(:1875) accepts only hex digits, `:` and `.` (`ipIntFromString6_chars`), so the result is exactly
the `AddressValueError` that the parser raises on that text, whose message `V6ParseRefusals` gives
(`'Only hex digits permitted in '%e' in '1::%e''` for `IPv6Network('1::%e/128')`). -/
def ExplodedCompressedSpec : Prop :=
  (∀ kind ip p, ip < 2 ^ 32 →
    explodedOf 32 kind ip p none = compressedOf 32 kind ip p none ∧
    compressedOf 32 kind ip p none =
      .ok (if kind = .address then ipv4Str ip else slashNum (ipv4Str ip) p)) ∧
  ∀ ip p (sc : Option (List Char)), ip < 2 ^ 128 → ScopeOk 128 sc →
    (addrInit 128 (.str (ipv6Str ip sc)) = .ok (ip, sc) ∧
      compressedOf 128 .address ip p sc = .ok (ipv6Str ip sc) ∧
      compressedOf 128 .interface ip p sc = .ok (slashNum (ipv6Str ip sc) p) ∧
      compressedOf 128 .network ip p sc = .ok (slashNum (ipv6Str ip sc) p)) ∧
    explodedOf 128 .network ip p none = .ok (withPrefix (explodedHex ip) p) ∧
    (∀ x, sc = some x → ∃ m,
      explodedOf 128 .network ip p sc = .error (.named "AddressValueError" m) ∧
      ipIntFromString6 (v6Text ip sc) = .error (.named "AddressValueError" m)) ∧
    (ipv4Mapped ip = none →
      explodedOf 128 .address ip p sc = .ok (addScope (explodedHex ip) sc) ∧
      explodedOf 128 .interface ip p sc = .ok (withPrefix (addScope (explodedHex ip) sc) p)) ∧
    (∀ v4, ipv4Mapped ip = some v4 →
      explodedOf 128 .address ip p sc = .ok ((addScope (explodedHex ip) sc).take 30 ++ dottedQuad v4) ∧
      explodedOf 128 .interface ip p sc =
        .ok ((withPrefix (addScope (explodedHex ip) sc) p).take 30 ++ dottedQuad v4))

theorem explodedCompressedSpec_proven : ExplodedCompressedSpec := by
  refine ⟨fun kind ip p hip => ?_, fun ip p sc hip hsc => ?_⟩
  · refine ⟨rfl, ?_⟩
    cases kind <;>
      simp [compressedOf, strOf, addrStrPy, ifaceStrPy, netStrPy, stringFromIpInt4Py_ok ip hip, ipv4Str,
        slashNum, bind, Except.bind, pure, Except.pure]
  · have h128 : ¬ (128 = 32) := by decide
    obtain ⟨s, hs1, hs2⟩ := addrStr_readback 128 ip sc (Or.inr rfl) hip hsc
    have hs1' : ipv6StrPy ip sc = .ok s := by simpa [addrStrPy] using hs1
    have hs : s = ipv6Str ip sc := by rw [ipv6StrPy_eq ip hip] at hs1'; cases hs1'; rfl
    subst hs
    have hsc' : (sc.map String.ofList).map String.toList = sc := by cases sc <;> simp
    obtain ⟨_, e2, e3⟩ := explodedByCase_proven ip p sc hip
    refine ⟨⟨hs2, hs1, ?_, ?_⟩, ?_, fun x hx => ?_, ?_, ?_⟩
    · simp [compressedOf, strOf, ifaceStrPy, h128, hs1', bind, Except.bind, pure, Except.pure]
    · simp [compressedOf, strOf, netStrPy, scopeChars, hsc', hs1, bind, Except.bind, pure, Except.pure]
    · simpa [explodedOf, h128] using (explodedByCase_proven ip p none hip).1
    · subst hx
      have hx0 : x ≠ [] := (hsc.2 x rfl).1
      have ht : ipv6StrPy ip (some x) = .ok (v6Text ip (some x)) := by
        have := addrStrPy_text 128 ip (some x) (Or.inr rfl) hip
        simpa [addrStrPy, addrText] using this
      have hpct : '%' ∈ v6Text ip (some x) := by
        have hxe : x.isEmpty = false := by cases x <;> simp_all
        simp [v6Text, addScope, hxe]
      rcases ipIntFromString6_class (v6Text ip (some x)) with ⟨n, hn⟩ | ⟨m, hm⟩
      · exact absurd (ipIntFromString6_chars _ n hn '%' hpct) (by decide)
      · refine ⟨m, ?_, hm⟩
        simp [explodedOf, h128, explode, baseExplode, explodeIpStr, ht, hm, bind, Except.bind]
    · simpa [explodedOf, h128] using e2
    · simpa [explodedOf, h128] using e3

set_option maxRecDepth 20000 in
/-- `IPv6Network('1::%e/128').exploded`, as CPython 3.15.2 prints it. -/
theorem exploded_scoped_msg : explodedOf 128 .network (2 ^ 112) 128 (some ['e']) =
    .error (.named "AddressValueError" "Only hex digits permitted in '%e' in '1::%e'") := by decide

end PyLean.Ipaddress
