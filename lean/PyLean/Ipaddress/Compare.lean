import PyLean.Ipaddress.Spec

/-!
Network comparisons, CPython 3.15.2 `Lib/ipaddress.py`: `_BaseNetwork.__lt__` (:708-718),
`_BaseNetwork.__eq__` (:720-726) and `_BaseNetwork.compare_networks` (:863-909), against every
`Operand`.
-/

namespace PyLean.Ipaddress

open PyLean

/-- `self.__lt__(other)` for a network `s`, :708-718: `NotImplemented` (`none`) unless `other` is
a `_BaseNetwork` (:709-710), `TypeError` for another version (:711-713, the message embeds both
objects), else `netLt` (:714-718). -/
def netLtOp (s : Net) : Operand → Py (Option Bool)
  | .net n =>
    if versionOf s.bits ≠ versionOf n.bits then .error (.typeError "~are not of the same version")
    else .ok (some (netLt s n))
  | .addr _ _ _ | .iface _ _ _ _ | .other _ => .ok none

/-- `self.__eq__(other)` for a network `s`, :720-726: `self.version == other.version and
self.network_address == other.network_address and int(self.netmask) == int(other.netmask)`, with
`AttributeError` turned into `NotImplemented`. An object without `version` raises at once; an
address or interface has `version` but no `network_address`, so it gives `False` for another
version (the `and` stops) and `NotImplemented` for the same version. -/
def netEqOp (s : Net) : Operand → Py (Option Bool)
  | .other _ => .ok none
  | .addr b _ _ | .iface b _ _ _ =>
    if versionOf s.bits ≠ versionOf b then .ok (some false) else .ok none
  | .net n => .ok (some (netEq s n))

/-- `self.compare_networks(other)`, :896-909: `other.version` (`AttributeError` for an object
without it), `TypeError` for another version (:896-898); then `network_address <` (`_ip` only,
:576-584) gives -1, `network_address >` (`total_ordering`'s `not < and !=`, where `!=` compares
the IPv6 scope ids, `addrGt`) gives 1; then the netmasks, which have no scope id, by value. An
address or interface of the same version has no `network_address` (`AttributeError`, whose message
names the operand's class; an interface has `network` but not `network_address`). -/
def compareNetworks (s : Net) : Operand → Py Int
  | .other ty => .error (.named "AttributeError" s!"'{ty}' object has no attribute 'version'")
  | .addr b _ _ =>
    if versionOf s.bits ≠ versionOf b then .error (.typeError "~are not of the same type")
    else .error (.named "AttributeError"
      s!"'IPv{versionOf b}Address' object has no attribute 'network_address'")
  | .iface b _ _ _ =>
    if versionOf s.bits ≠ versionOf b then .error (.typeError "~are not of the same type")
    else .error (.named "AttributeError"
      s!"'IPv{versionOf b}Interface' object has no attribute 'network_address'")
  | .net n =>
    if versionOf s.bits ≠ versionOf n.bits then .error (.typeError "~are not of the same type")
    else if addrLt s.addr n.addr then .ok (-1)
    else if addrGt s.bits s.addr s.scope n.addr n.scope then .ok 1
    else if s.netmask < n.netmask then .ok (-1)
    else if n.netmask < s.netmask then .ok 1
    else .ok 0

/-- `compare_networks`, :863-909 ("-1 if self < other ... 0 if self == other ... 1 if self >
other ... Raises: TypeError if the IP versions are different"), with `__lt__` (:708-718) and
`__eq__` (:720-726), for every network `s` and every operand (networks, addresses, interfaces, and
objects without `version`): two networks of one version compare exactly as the operators do, `-1`
when `s < n`, else `0` when `s == n`, else `1` (`>` is `total_ordering`'s `not < and !=`, so scoped
networks that differ only in the scope id are each "greater" than the other, as the operators say);
an address, interface or network of another version raises `TypeError` in `compare_networks` (and a
network of another version in `__lt__`); `__lt__` returns `NotImplemented` for anything but a
network; `__eq__` returns `NotImplemented` for an object without `version` and for an address or
interface of the same version, and `False` for one of another version; `compare_networks` raises
`AttributeError("'T' object has no attribute 'version'")` for an object of type `T` without
`version`, and `AttributeError("'IPvNAddress' object has no attribute 'network_address'")` or
`AttributeError("'IPvNInterface' object has no attribute 'network_address'")` for an address or an
interface of its version, while the interface's `network` attribute compares as a network. Without
scope ids the order is antisymmetric: swapping the networks negates the result. -/
def NetCompareSpec : Prop :=
  ∀ s : Net,
    (∀ n : Net, compareNetworks s (.net n) =
      if versionOf s.bits ≠ versionOf n.bits then .error (.typeError "~are not of the same type")
      else .ok (if netLt s n then -1 else if netEq s n then 0 else 1)) ∧
    (∀ n : Net, netLtOp s (.net n) =
      if versionOf s.bits ≠ versionOf n.bits then .error (.typeError "~are not of the same version")
      else .ok (some (netLt s n))) ∧
    (∀ n : Net, netEqOp s (.net n) = .ok (some (netEq s n))) ∧
    (∀ b ip sc p, netLtOp s (.addr b ip sc) = .ok none ∧ netLtOp s (.iface b ip sc p) = .ok none) ∧
    (∀ ty, netLtOp s (.other ty) = .ok none ∧ netEqOp s (.other ty) = .ok none ∧
      compareNetworks s (.other ty) =
        .error (.named "AttributeError" s!"'{ty}' object has no attribute 'version'")) ∧
    (∀ b ip sc p, versionOf s.bits = versionOf b →
      netEqOp s (.addr b ip sc) = .ok none ∧ netEqOp s (.iface b ip sc p) = .ok none ∧
      compareNetworks s (.addr b ip sc) = .error (.named "AttributeError"
        s!"'IPv{versionOf b}Address' object has no attribute 'network_address'") ∧
      compareNetworks s (.iface b ip sc p) = .error (.named "AttributeError"
        s!"'IPv{versionOf b}Interface' object has no attribute 'network_address'") ∧
      compareNetworks s (.net (ifaceNet b ip sc p)) =
        .ok (if netLt s (ifaceNet b ip sc p) then -1 else if netEq s (ifaceNet b ip sc p) then 0 else 1)) ∧
    (∀ b ip sc p, versionOf s.bits ≠ versionOf b →
      netEqOp s (.addr b ip sc) = .ok (some false) ∧ netEqOp s (.iface b ip sc p) = .ok (some false) ∧
      compareNetworks s (.addr b ip sc) = .error (.typeError "~are not of the same type") ∧
      compareNetworks s (.iface b ip sc p) = .error (.typeError "~are not of the same type") ∧
      compareNetworks s (.net (ifaceNet b ip sc p)) = .error (.typeError "~are not of the same type")) ∧
    (∀ n : Net, s.scope = none → n.scope = none → versionOf s.bits = versionOf n.bits →
      ∀ r, compareNetworks s (.net n) = .ok r → compareNetworks n (.net s) = .ok (-r))

theorem compare_net_eq (s n : Net) : compareNetworks s (.net n) =
    if versionOf s.bits ≠ versionOf n.bits then .error (.typeError "~are not of the same type")
    else .ok (if netLt s n then -1 else if netEq s n then 0 else 1) := by
  simp only [compareNetworks]
  split
  · rfl
  · rename_i hv
    have hv' : (versionOf s.bits == versionOf n.bits) = true := by simpa using hv
    simp only [netLt, netEq, hv', Bool.true_and, addrGt, addrLt, addrEq]
    by_cases ha : s.addr = n.addr
    · simp only [ha]
      by_cases h6 : versionOf s.bits = 6 <;> by_cases hsc : s.scope = n.scope <;>
        by_cases hm : s.netmask < n.netmask <;> by_cases hm2 : n.netmask < s.netmask <;>
        simp [h6, hsc, hm, hm2] <;> omega
    · by_cases hl : s.addr < n.addr
      · simp [ha, hl]
      · simp [ha, hl]

theorem netCompareSpec_proven : NetCompareSpec := by
  intro s
  refine ⟨compare_net_eq s, fun n => rfl, fun n => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl⟩, fun b ip sc p h => ?_, fun b ip sc p h => ?_, fun n hs hn hv r h => ?_⟩
  · refine ⟨by simp [netEqOp, h], by simp [netEqOp, h], by simp [compareNetworks, h],
      by simp [compareNetworks, h], ?_⟩
    rw [compare_net_eq]
    have : ¬ versionOf s.bits ≠ versionOf (ifaceNet b ip sc p).bits := by simp [ifaceNet, h]
    rw [if_neg this]
  · refine ⟨by simp [netEqOp, h], by simp [netEqOp, h], by simp [compareNetworks, h],
      by simp [compareNetworks, h], ?_⟩
    rw [compare_net_eq]
    have : versionOf s.bits ≠ versionOf (ifaceNet b ip sc p).bits := by simp [ifaceNet, h]
    rw [if_pos this]
  · rw [compare_net_eq] at h ⊢
    have hv' : ¬ versionOf n.bits ≠ versionOf s.bits := by omega
    rw [if_neg (by omega)] at h
    rw [if_neg hv']
    have hb : (versionOf s.bits == versionOf n.bits) = true := by simpa using hv
    have hb' : (versionOf n.bits == versionOf s.bits) = true := by simpa using hv.symm
    simp only [netLt, netEq, addrEq, addrLt, hs, hn, hb, hb', Bool.true_and] at h ⊢
    cases h
    by_cases ha : s.addr = n.addr
    · simp only [ha, bne_self_eq_false, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.instBEq, ite_self, Bool.true_and]
      by_cases hm : s.netmask = n.netmask
      · simp [hm]
      · by_cases hm2 : s.netmask < n.netmask
        · have : ¬ n.netmask < s.netmask := by omega
          simp [hm, hm2, this, Ne.symm hm]
        · have : n.netmask < s.netmask := by omega
          simp [hm, hm2, this, Ne.symm hm]
    · have ha' : n.addr ≠ s.addr := Ne.symm ha
      by_cases hl : s.addr < n.addr
      · have : ¬ n.addr < s.addr := by omega
        simp [ha, ha', hl, this]
      · have : n.addr < s.addr := by omega
        simp [ha, ha', hl, this]

/-! ## Addresses -/

/-- `self.__eq__(other)` for an address with `max_prefixlen` `bits`, `_ip` `ip` and (IPv6)
`_scope_id` `sc`. `_BaseAddress.__eq__`, :569-574: `self._ip == other._ip and self.version ==
other.version`, `AttributeError` (a network or an object without `_ip`) giving `NotImplemented`;
interfaces are addresses and have `_ip`. `IPv6Address.__eq__`, :2009-2015, then passes
`NotImplemented` and `False` on, and otherwise compares `self._scope_id` with
`getattr(other, '_scope_id', None)`. -/
def addrEqOp (bits ip : Nat) (sc : Option String) : Operand → Py (Option Bool)
  | .addr b y sy | .iface b y sy _ =>
    let base := ip == y && versionOf bits == versionOf b
    if versionOf bits = 6 then
      if !base then .ok (some false) else .ok (some (sc == sy))
    else .ok (some base)
  | .net _ | .other _ => .ok none

/-- `self.__lt__(other)` for an address, `_BaseAddress.__lt__`, :576-584: `NotImplemented` unless
`other` is a `_BaseAddress` (an address or interface), `TypeError` for another version, then
`self._ip < other._ip` (`addrLt`). -/
def addrLtOp (bits ip : Nat) : Operand → Py (Option Bool)
  | .addr b y _ | .iface b y _ _ =>
    if versionOf bits ≠ versionOf b then .error (.typeError "~are not of the same version")
    else .ok (some (addrLt ip y))
  | .net _ | .other _ => .ok none

/-- Address `__eq__` (:569-574, and `IPv6Address.__eq__` :2009-2015) and `__lt__` (:576-584), for
every IPv4 or IPv6 address and every operand: against an address or interface of its version,
`==` is "same `_ip`, and for IPv6 the same scope id (`None` for none)" and `<` is `_ip <`, so the
scope id never affects `<`; against an address or an interface of the other version `==` is
`False` and `<` raises `TypeError('<self> and <other> are not of the same version')`; against a
network or an object without `_ip` both return `NotImplemented`. `__lt__` reads only the receiver's
`_ip` and `version`, so this is also `_BaseAddress.__lt__` with an interface receiver, as
`IPv4Interface.__lt__` and `IPv6Interface.__lt__` call it (:1444, :2238). -/
def AddrCompareSpec : Prop :=
  ∀ bits ip sc, IsVersion bits →
    (∀ b y sy p, versionOf bits = versionOf b →
      addrEqOp bits ip sc (.addr b y sy) = .ok (some (decide (ip = y ∧ (bits = 128 → sc = sy)))) ∧
      addrEqOp bits ip sc (.iface b y sy p) = .ok (some (decide (ip = y ∧ (bits = 128 → sc = sy)))) ∧
      addrLtOp bits ip (.addr b y sy) = .ok (some (decide (ip < y))) ∧
      addrLtOp bits ip (.iface b y sy p) = .ok (some (decide (ip < y)))) ∧
    (∀ b y sy p, versionOf bits ≠ versionOf b →
      addrEqOp bits ip sc (.addr b y sy) = .ok (some false) ∧
      addrEqOp bits ip sc (.iface b y sy p) = .ok (some false) ∧
      addrLtOp bits ip (.addr b y sy) = .error (.typeError "~are not of the same version") ∧
      addrLtOp bits ip (.iface b y sy p) = .error (.typeError "~are not of the same version")) ∧
    (∀ n ty, addrEqOp bits ip sc (.net n) = .ok none ∧ addrEqOp bits ip sc (.other ty) = .ok none ∧
      addrLtOp bits ip (.net n) = .ok none ∧ addrLtOp bits ip (.other ty) = .ok none)

theorem addrCompareSpec_proven : AddrCompareSpec := by
  intro bits ip sc hb
  refine ⟨fun b y sy p hv => ?_, fun b y sy p hv => ?_, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · rcases hb with rfl | rfl
    · have h4 : versionOf 32 = 4 := rfl
      rw [h4] at hv
      by_cases h : ip = y
      · subst h; simp [addrEqOp, addrLtOp, addrLt, ← hv, h4]
      · simp [addrEqOp, addrLtOp, addrLt, ← hv, h4, h]
    · have h6 : versionOf 128 = 6 := rfl
      rw [h6] at hv
      by_cases h : ip = y
      · subst h; simp [addrEqOp, addrLtOp, addrLt, ← hv, h6]
        rw [Bool.eq_iff_iff]; simp
      · simp [addrEqOp, addrLtOp, addrLt, ← hv, h6, h]
  · have hv' : (versionOf bits == versionOf b) = false := by simpa using hv
    simp [addrEqOp, addrLtOp, hv, hv']

end PyLean.Ipaddress
