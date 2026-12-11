import PyLean.Ipaddress.Model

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
address or interface of the same version has no `network_address` (`AttributeError`). -/
def compareNetworks (s : Net) : Operand → Py Int
  | .other _ => .error (.named "AttributeError" "~object has no attribute 'version'")
  | .addr b _ _ | .iface b _ _ _ =>
    if versionOf s.bits ≠ versionOf b then .error (.typeError "~are not of the same type")
    else .error (.named "AttributeError" "~object has no attribute 'network_address'")
  | .net n =>
    if versionOf s.bits ≠ versionOf n.bits then .error (.typeError "~are not of the same type")
    else if addrLt s.addr n.addr then .ok (-1)
    else if addrGt s.bits s.addr s.scope n.addr n.scope then .ok 1
    else if s.netmask < n.netmask then .ok (-1)
    else if n.netmask < s.netmask then .ok 1
    else .ok 0

/-- `compare_networks`, :863-909 ("-1 if self < other ... 0 if self == other ... 1 if self >
other ... Raises: TypeError if the IP versions are different"), with `__lt__` (:708-718) and
`__eq__` (:720-726), for every network `s` and every operand: two networks of one version compare
exactly as the operators do, `-1` when `s < n`, else `0` when `s == n`, else `1` (`>` is
`total_ordering`'s `not < and !=`, so scoped networks that differ only in the scope id are each
"greater" than the other, as the operators say); another version raises `TypeError` in
`compare_networks` and `__lt__`; `__lt__` returns `NotImplemented` for anything but a network;
`__eq__` returns `NotImplemented` for an object without `version` and for an address or interface
of the same version, and `False` for one of another version; `compare_networks` raises
`AttributeError` for an object without `version` or an address or interface of its version.
Without scope ids the order is antisymmetric: swapping the networks negates the result. -/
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
      compareNetworks s (.other ty) = .error (.named "AttributeError" "~object has no attribute 'version'")) ∧
    (∀ b ip sc p, versionOf s.bits = versionOf b →
      netEqOp s (.addr b ip sc) = .ok none ∧ netEqOp s (.iface b ip sc p) = .ok none ∧
      compareNetworks s (.addr b ip sc) = .error (.named "AttributeError" "~object has no attribute 'network_address'")) ∧
    (∀ b ip sc p, versionOf s.bits ≠ versionOf b →
      netEqOp s (.addr b ip sc) = .ok (some false) ∧ netEqOp s (.iface b ip sc p) = .ok (some false) ∧
      compareNetworks s (.addr b ip sc) = .error (.typeError "~are not of the same type")) ∧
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
    fun _ => ⟨rfl, rfl, rfl⟩, fun b _ _ _ h => ?_, fun b _ _ _ h => ?_, fun n hs hn hv r h => ?_⟩
  · simp [netEqOp, compareNetworks, h]
  · simp [netEqOp, compareNetworks, h]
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

end PyLean.Ipaddress
